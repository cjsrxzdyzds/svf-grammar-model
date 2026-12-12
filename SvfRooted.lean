import SvfChainSum

/-!
# Byte offsets: the floor and the rooted rule as abstractions of one reference (2026-12-11)

Rules more precise than the floor (SVF-tools/SVF#1988) can give back what it gives up: there, a GEP with a non-zero constant first index, such as
`getelementptr i8, ptr %p, i64 8`, is variant, so the pointer it makes may point to every field of
every object `%p` may point to. Each such rule replaces the floor by one that is sound on its own,
and such rules should mix at any cut. This file states that for the CFL model, before any of
them is built.

`BProg` adds byte GEPs (`bgep q p C`: `q = p + C` bytes) to `SvfGrammar`'s programs, with each
object's layout as a function `fieldAt o f C`: the field of `o` that holds the byte `C` bytes after
the start of field `f`, if that byte is inside `o`. `PtsB` is the reference: a byte GEP lands in
that field, and in every field when the byte is outside the object (an access through such a
pointer, or through one derived from it, is not placed). The address
arithmetic behind `fieldAt` is assumed here, not modelled.

The rules are abstractions of a `BProg` into a `SvfGrammar.Prog`, statement by statement:
- `floorRule`: every byte GEP is a variant GEP (`fi`), as with #1988.
- `rootedRule`: when the builder knows that `p` points exactly to field `f₀` of object
  `o` (`root p = some (o, f₀)`), and the byte lands in field `k ≥ f₀`, a GEP by `k - f₀`;
  otherwise the floor. `RootOK` is the builder's check, statement by statement, as a
  prototype `getRootedField` in SVF computes it: a root is an object's address, or a
  constant GEP, byte GEP or copy from a root that lands where the root's field says.

Results:
- `floor_covers`, `rooted_covers`: each abstraction's points-to facts include the reference's.
- `rooted_le_floor`: the rooted rule's facts are included in the floor's: it only refines.
- `floor_cfl_sound`, `rooted_cfl_sound`: without loads, with the GEP spine of `SvfChainSum` and the
  floor rules, CFL derives every alias of the byte-offset reference under either abstraction.
- `rex_floor_alias`, `rex_rooted_noalias`, `rex_ref_noalias`: in `p = &o; q = p + 8` with
  `o = { int *a; int *b; }`, the floor makes `p` and `q` alias, the rooted rule does not, and
  neither does the reference: the rooted rule gives back a no-alias the floor loses.
- `rooted_without_spine_loses`: the rooted rule labels a byte GEP with one summed field index,
  while Clang emits a nested member access as one GEP per level. Without the spine no grammar
  relates `&o.in.b` (GEPs 1, then 1) to `(char *)&o + 16` (`rex2`), although the reference does
  and the floor finds it (`rex2_floor_finds`); with the spine it is derived (`rooted_with_spine`).
  So in CFL the rooted rule must come after the chain sums (the spine).

What this is not:
- Per-object byte offsets in Andersen, FS and DDA would compute `PtsB` itself; for CFL they
  keep the floor, which `floor_cfl_sound` covers. Per-object resolution in CFL is not modelled.
- `RootOK` asks every statement that defines a root to agree with it; SVF's IR is in SSA form,
  so each value has one. Wrapping offsets are left to `fieldAt`.
- Loads are covered only through the premise `hm` of `unary_sound_loads`, not here.
- CFL's precision relative to the reference is not modelled; `rex_rooted_noalias` is a statement
  about the reference of each abstraction.
-/

namespace SvfRooted

open SvfGrammar SvfChainSum

/-! ## Programs with byte offsets and their reference -/

/-- A reference statement, or `q = p + C` bytes. -/
inductive BStmt (P O : Type) where
  | st (s : Stmt P O)
  | bgep (q p : P) (C : Nat)

/-- A program with byte offsets. `fieldAt o f C` is the field of `o` that holds the byte `C`
    bytes after the start of field `f`, when that byte is inside `o`. -/
structure BProg (P O : Type) where
  stmts : List (BStmt P O)
  size : O → Nat
  fieldAt : O → Nat → Nat → Option Nat
  fieldAt_lt : ∀ o f C f', fieldAt o f C = some f' → f' < size o

/-- The reference with byte offsets. -/
inductive PtsB {P O : Type} (b : BProg P O) : P → O × Nat → Prop where
  | addr {p o} : BStmt.st (.addr p o) ∈ b.stmts → 0 < b.size o → PtsB b p (o, 0)
  | copy {q p l} : BStmt.st (.copy q p) ∈ b.stmts → PtsB b p l → PtsB b q l
  | gep {q p k o f} : BStmt.st (.gep q p k) ∈ b.stmts → PtsB b p (o, f) → f + k < b.size o →
      PtsB b q (o, f + k)
  | fi {q p o f f'} : BStmt.st (.fi q p) ∈ b.stmts → PtsB b p (o, f) → f' < b.size o →
      PtsB b q (o, f')
  | load {q p p' r l l'} : BStmt.st (.load q p) ∈ b.stmts → PtsB b p l →
      BStmt.st (.store p' r) ∈ b.stmts → PtsB b p' l → PtsB b r l' → PtsB b q l'
  | bgep {q p C o f f'} : BStmt.bgep q p C ∈ b.stmts → PtsB b p (o, f) →
      b.fieldAt o f C = some f' → PtsB b q (o, f')
  | bgep_out {q p C o f f'} : BStmt.bgep q p C ∈ b.stmts → PtsB b p (o, f) →
      b.fieldAt o f C = none → f' < b.size o → PtsB b q (o, f')

def MayAliasB {P O : Type} (b : BProg P O) (p q : P) : Prop :=
  ∃ l, PtsB b p l ∧ PtsB b q l

/-! ## Abstractions -/

/-- A statement under a rule for byte GEPs. -/
def abs1 {P O : Type} (rule : P → P → Nat → Stmt P O) : BStmt P O → Stmt P O
  | .st s => s
  | .bgep q p C => rule q p C

/-- The program under a rule for byte GEPs. -/
def absProg {P O : Type} (rule : P → P → Nat → Stmt P O) (b : BProg P O) : Prog P O :=
  ⟨b.stmts.map (abs1 rule), b.size⟩

theorem abs_mem {P O : Type} {rule : P → P → Nat → Stmt P O} {b : BProg P O} {s : Stmt P O}
    (h : s ∈ (absProg rule b).stmts) : ∃ a ∈ b.stmts, abs1 rule a = s :=
  List.mem_map.mp h

theorem abs_of_mem {P O : Type} {rule : P → P → Nat → Stmt P O} {b : BProg P O} {a : BStmt P O}
    (h : a ∈ b.stmts) : abs1 rule a ∈ (absProg rule b).stmts :=
  List.mem_map_of_mem h

/-- The floor: every byte GEP is a variant GEP. -/
def floorRule {P O : Type} : P → P → Nat → Stmt P O := fun q p _ => .fi q p

/-- The builder's roots: `root p = some (o, f₀)` when `p` points exactly to field `f₀` of `o`. -/
abbrev Roots (P O : Type) := P → Option (O × Nat)

/-- The rooted rule: from a root at field `f₀`, a GEP by `k - f₀` to the field `k` that
    holds the byte, when `k ≥ f₀`; otherwise the floor. -/
def rootedRule {P O : Type} (b : BProg P O) (root : Roots P O) : P → P → Nat → Stmt P O :=
  fun q p C =>
    match root p with
    | some (o, f₀) =>
      match b.fieldAt o f₀ C with
      | some k => if f₀ ≤ k then .gep q p (k - f₀) else .fi q p
      | none => .fi q p
    | none => .fi q p

/-- The builder's check of one statement against its roots: a statement that defines a root is
    the address of the root's object at field 0, or a copy, constant GEP or byte GEP from a root
    of the same object that lands at the root's field. Variant GEPs and loads define no root. -/
def RootStep {P O : Type} (b : BProg P O) (root : Roots P O) : BStmt P O → Prop
  | .st (.addr q o') => ∀ o f₀, root q = some (o, f₀) → o' = o ∧ f₀ = 0
  | .st (.copy q p) => ∀ o f₀, root q = some (o, f₀) → root p = some (o, f₀)
  | .st (.gep q p k) => ∀ o f₀, root q = some (o, f₀) → k ≤ f₀ ∧ root p = some (o, f₀ - k)
  | .st (.fi q _) => root q = none
  | .st (.load q _) => root q = none
  | .st (.store _ _) => True
  | .bgep q p C => ∀ o f₀, root q = some (o, f₀) → ∃ g, root p = some (o, g) ∧ b.fieldAt o g C = some f₀

/-- The builder's roots are right for every statement. -/
def RootOK {P O : Type} (b : BProg P O) (root : Roots P O) : Prop :=
  ∀ s ∈ b.stmts, RootStep b root s

/-- **A root points only to its field.** -/
theorem rooted_pts {P O : Type} {b : BProg P O} {root : Roots P O} (hr : RootOK b root)
    {p : P} {l : O × Nat} (h : PtsB b p l) : ∀ {o f₀}, root p = some (o, f₀) → l = (o, f₀) := by
  induction h with
  | addr hs _ =>
    intro o f₀ hp
    obtain ⟨rfl, rfl⟩ := hr _ hs o f₀ hp; rfl
  | copy hs _ ih => intro o f₀ hp; exact ih (hr _ hs o f₀ hp)
  | gep hs _ _ ih =>
    intro o f₀ hp
    obtain ⟨hk, hp'⟩ := hr _ hs o f₀ hp
    have := ih hp'
    cases this
    simp only [Prod.mk.injEq, true_and]; omega
  | fi hs _ _ _ => intro o f₀ hp; have := hr _ hs; simp only [RootStep] at this; rw [this] at hp; cases hp
  | load hs _ _ _ _ _ _ _ =>
    intro o f₀ hp; have := hr _ hs; simp only [RootStep] at this; rw [this] at hp; cases hp
  | bgep hs _ hf ih =>
    intro o f₀ hp
    obtain ⟨g, hg, hfg⟩ := hr _ hs o f₀ hp
    have := ih hg
    cases this
    rw [hf] at hfg; cases hfg; rfl
  | bgep_out hs _ hf _ ih =>
    intro o f₀ hp
    obtain ⟨g, hg, hfg⟩ := hr _ hs o f₀ hp
    have := ih hg
    cases this
    rw [hf] at hfg; cases hfg

/-! ## Each abstraction covers the reference -/

/-- **The floor covers the reference.** -/
theorem floor_covers {P O : Type} {b : BProg P O} {p : P} {l : O × Nat} (h : PtsB b p l) :
    Pts (absProg floorRule b) p l := by
  induction h with
  | addr hs hz => exact .addr (abs_of_mem (rule := floorRule) hs) hz
  | copy hs _ ih => exact .copy (abs_of_mem (rule := floorRule) hs) ih
  | gep hs _ hlt ih => exact .gep (abs_of_mem (rule := floorRule) hs) ih hlt
  | fi hs _ hlt ih => exact .fi (abs_of_mem (rule := floorRule) hs) ih hlt
  | load hl _ hst _ _ ihp ihp' ihr =>
    exact .load (abs_of_mem (rule := floorRule) hl) ihp (abs_of_mem (rule := floorRule) hst) ihp' ihr
  | bgep hs _ hf ih => exact .fi (abs_of_mem (rule := floorRule) hs) ih (b.fieldAt_lt _ _ _ _ hf)
  | bgep_out hs _ _ hlt ih => exact .fi (abs_of_mem (rule := floorRule) hs) ih hlt

/-- **The rooted rule covers the reference**, when the builder's roots are right. -/
theorem rooted_covers {P O : Type} {b : BProg P O} {root : Roots P O} (hr : RootOK b root)
    {p : P} {l : O × Nat} (h : PtsB b p l) : Pts (absProg (rootedRule b root) b) p l := by
  induction h with
  | addr hs hz => exact .addr (abs_of_mem hs) hz
  | copy hs _ ih => exact .copy (abs_of_mem hs) ih
  | gep hs _ hlt ih => exact .gep (abs_of_mem hs) ih hlt
  | fi hs _ hlt ih => exact .fi (abs_of_mem hs) ih hlt
  | load hl _ hst _ _ ihp ihp' ihr => exact .load (abs_of_mem hl) ihp (abs_of_mem hst) ihp' ihr
  | @bgep q p C o f f' hs hp hf ih =>
    have hm := abs_of_mem (rule := rootedRule b root) hs
    simp only [abs1, rootedRule] at hm
    cases hroot : root p with
    | none => rw [hroot] at hm; exact .fi hm ih (b.fieldAt_lt _ _ _ _ hf)
    | some r =>
      obtain ⟨o₀, g⟩ := r
      rw [hroot] at hm
      have he := rooted_pts hr hp hroot
      cases he
      simp only [hf] at hm
      by_cases hle : f ≤ f'
      · rw [if_pos hle] at hm
        have := Pts.gep hm ih
          (show f + (f' - f) < (absProg (rootedRule b root) b).size o by
            have := b.fieldAt_lt _ _ _ _ hf; simp only [absProg]; omega)
        rwa [show f + (f' - f) = f' by omega] at this
      · rw [if_neg hle] at hm; exact .fi hm ih (b.fieldAt_lt _ _ _ _ hf)
  | @bgep_out q p C o f f' hs hp hf hlt ih =>
    have hm := abs_of_mem (rule := rootedRule b root) hs
    simp only [abs1, rootedRule] at hm
    cases hroot : root p with
    | none => rw [hroot] at hm; exact .fi hm ih hlt
    | some r =>
      obtain ⟨o₀, g⟩ := r
      rw [hroot] at hm
      have he := rooted_pts hr hp hroot
      cases he
      simp only [hf] at hm
      exact .fi hm ih hlt

/-- The rooted rule makes only GEPs and variant GEPs. -/
theorem rooted_shape {P O : Type} {b : BProg P O} {root : Roots P O} (q p : P) (C : Nat) :
    (∃ k, rootedRule b root q p C = .gep q p k) ∨ rootedRule b root q p C = .fi q p := by
  simp only [rootedRule]
  rcases root p with _ | ⟨o, f₀⟩
  · exact .inr rfl
  · simp only
    rcases b.fieldAt o f₀ C with _ | k
    · exact .inr rfl
    · simp only
      split
      · exact .inl ⟨_, rfl⟩
      · exact .inr rfl

/-- A statement of the rooted abstraction, and what the floor makes of the same statement. -/
theorem rooted_floor_mem {P O : Type} {b : BProg P O} {root : Roots P O} {s : Stmt P O}
    (h : s ∈ (absProg (rootedRule b root) b).stmts) :
    s ∈ (absProg floorRule b).stmts ∨
      ∃ q p k, s = .gep q p k ∧ Stmt.fi q p ∈ (absProg floorRule b).stmts := by
  obtain ⟨a, ha, he⟩ := abs_mem h
  cases a with
  | st s' =>
    simp only [abs1] at he; subst he
    exact .inl (by simpa [abs1] using abs_of_mem (rule := floorRule) ha)
  | bgep q p C =>
    have hf : Stmt.fi q p ∈ (absProg floorRule b).stmts := by
      simpa [abs1, floorRule] using abs_of_mem (rule := floorRule) ha
    simp only [abs1] at he
    rcases rooted_shape (b := b) (root := root) q p C with ⟨k, hk⟩ | hk
    · exact .inr ⟨q, p, k, by rw [← he, hk], hf⟩
    · rw [← he, hk]; exact .inl hf

/-- **The rooted rule only refines the floor**: every points-to fact of the rooted abstraction is one of the
    floor's. -/
theorem rooted_le_floor {P O : Type} {b : BProg P O} {root : Roots P O} {p : P}
    {l : O × Nat} (h : Pts (absProg (rootedRule b root) b) p l) : Pts (absProg floorRule b) p l := by
  induction h with
  | addr hs hz =>
    rcases rooted_floor_mem hs with hs' | ⟨_, _, _, he, _⟩
    · exact .addr hs' hz
    · cases he
  | copy hs _ ih =>
    rcases rooted_floor_mem hs with hs' | ⟨_, _, _, he, _⟩
    · exact .copy hs' ih
    · cases he
  | gep hs _ hlt ih =>
    rcases rooted_floor_mem hs with hs' | ⟨_, _, _, he, hf⟩
    · exact .gep hs' ih hlt
    · cases he; exact .fi hf ih hlt
  | fi hs _ hlt ih =>
    rcases rooted_floor_mem hs with hs' | ⟨_, _, _, he, _⟩
    · exact .fi hs' ih hlt
    · cases he
  | load hl _ hst _ _ ihp ihp' ihr =>
    rcases rooted_floor_mem hl with hl' | ⟨_, _, _, he, _⟩
    · rcases rooted_floor_mem hst with hst' | ⟨_, _, _, he', _⟩
      · exact .load hl' ihp hst' ihp' ihr
      · cases he'
    · cases he

/-! ## CFL derives every alias of the byte-offset reference -/

theorem abs_noload {P O : Type} {rule : P → P → Nat → Stmt P O} {b : BProg P O}
    (hr : ∀ q p C q' p', rule q p C ≠ .load q' p')
    (hn : ∀ q p, BStmt.st (.load q p) ∉ b.stmts) : NoLoad (absProg rule b) := by
  intro q p h
  obtain ⟨a, ha, he⟩ := abs_mem h
  cases a with
  | st s => simp only [abs1] at he; subst he; exact hn q p ha
  | bgep q' p' C => exact hr q' p' C q p he

/-- **Without loads, under the floor**, the spine and the floor rules derive every alias of the
    byte-offset reference. -/
theorem floor_cfl_sound {P O : Type} {b : BProg P O} (hn : ∀ q p, BStmt.st (.load q p) ∉ b.stmts)
    {p q : P} (h : MayAliasB b p q) :
    D (Edge (un (absProg floorRule b))) .rooted .V (.inl (.inl p)) (.inl (.inl q)) := by
  obtain ⟨l, hp, hq⟩ := h
  exact unary_floor_sound (abs_noload (by intro _ _ _ _ _ h; cases h) hn)
    ⟨l, floor_covers hp, floor_covers hq⟩

/-- **Without loads, under the rooted rule**, the same. -/
theorem rooted_cfl_sound {P O : Type} {b : BProg P O} {root : Roots P O} (hr : RootOK b root)
    (hn : ∀ q p, BStmt.st (.load q p) ∉ b.stmts) {p q : P} (h : MayAliasB b p q) :
    D (Edge (un (absProg (rootedRule b root) b))) .rooted .V (.inl (.inl p)) (.inl (.inl q)) := by
  obtain ⟨l, hp, hq⟩ := h
  refine unary_floor_sound (abs_noload ?_ hn) ⟨l, rooted_covers hr hp, rooted_covers hr hq⟩
  intro q p C q' p' h
  rcases rooted_shape (b := b) (root := root) q p C with ⟨k, hk⟩ | hk <;> rw [hk] at h <;> cases h

/-! ## The rooted rule gives back a no-alias -/

/-- `struct { int *a; int *b; } o; p = &o; q = p + 8`: pointers `p = 0`, `q = 1`; fields are 8
    bytes. -/
def rex : BProg (Fin 2) Unit where
  stmts := [.st (.addr 0 ()), .bgep 1 0 8]
  size := fun _ => 2
  fieldAt := fun _ f C => if f * 8 + C < 16 then some ((f * 8 + C) / 8) else none
  fieldAt_lt := by
    intro o f C f' h
    by_cases hc : f * 8 + C < 16
    · simp only [hc, if_true, Option.some.injEq] at h; omega
    · simp [hc] at h

/-- The builder's view: `p` is the address of `o`. -/
def rroot : Roots (Fin 2) Unit
  | 0 => some ((), 0)
  | 1 => none

theorem rroot_ok : RootOK rex rroot := by
  intro s hs
  simp only [rex, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · intro o f₀ h; simp [rroot] at h; exact ⟨rfl, h.symm⟩
  · intro o f₀ h; simp [rroot] at h

/-- Under the floor, `p` and `q` alias. -/
theorem rex_floor_alias : MayAlias (absProg floorRule rex) 0 1 := by
  have h0 : Pts (absProg floorRule rex) 0 ((), 0) :=
    .addr (by simp [absProg, abs1, rex]) (by simp [absProg, rex])
  exact ⟨((), 0), h0, .fi (by simp [absProg, abs1, floorRule, rex]) h0 (by simp [absProg, rex])⟩

/-- Under the rooted rule the abstraction is `p = &o; q = &p->f1`. -/
theorem rex_rooted_stmts :
    (absProg (rootedRule rex rroot) rex).stmts = [.addr 0 (), .gep 1 0 1] := by
  simp [absProg, abs1, rootedRule, rex, rroot]

theorem rex_rooted_pts {x : Fin 2} {l : Unit × Nat} (h : Pts (absProg (rootedRule rex rroot) rex) x l) :
    l = ((), x.val) := by
  induction h with
  | addr hs _ => rw [rex_rooted_stmts] at hs; simp at hs; obtain ⟨rfl, -⟩ := hs; rfl
  | copy hs => rw [rex_rooted_stmts] at hs; simp at hs
  | @gep q p k o f hs _ _ ih =>
    rw [rex_rooted_stmts] at hs; simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
    simp at ih; cases ih; rfl
  | fi hs => rw [rex_rooted_stmts] at hs; simp at hs
  | load hs => rw [rex_rooted_stmts] at hs; simp at hs

/-- **Under the rooted rule, `p` and `q` do not alias.** -/
theorem rex_rooted_noalias : ¬ MayAlias (absProg (rootedRule rex rroot) rex) 0 1 := by
  rintro ⟨l, h0, h1⟩
  have := (rex_rooted_pts h0).symm.trans (rex_rooted_pts h1)
  simp at this

/-- **Nor in the reference**: the rooted rule is exact here. -/
theorem rex_ref_noalias : ¬ MayAliasB rex 0 1 := by
  rintro ⟨l, h0, h1⟩
  exact rex_rooted_noalias ⟨l, rooted_covers rroot_ok h0, rooted_covers rroot_ok h1⟩

/-! ## The rooted rule needs the spine in CFL

A rooted byte GEP gets the field index of its byte, counted from the object's start, as one GEP
label. Clang emits a member access in a nested struct as one GEP per level, whose labels have the
same sum but not the same sequence. Without the spine the grammars match labels as sequences
(`chain_gap`), so the rooted rule can lose an alias that the floor finds. -/

/-- `RespX`: `Resp` for every grammar, in a graph without variant GEPs, loads and stores: `Fo`
    and `Fobar` are unconstrained, and the symbols that need a variant GEP hold nowhere. -/
def RespX {N : Type} (path : N → List Nat) : Sym → N → N → Prop
  | .gep i, u, v => i ≠ 0 ∧ path v = path u ++ [i]
  | .gepbar i, u, v => i ≠ 0 ∧ path u = path v ++ [i]
  | .addr, u, v | .addrbar, u, v | .copy, u, v | .copybar, u, v => path u = path v
  | .F, u, v | .Fbar, u, v | .V, u, v => path u = path v
  | .Fo, _, _ | .Fobar, _, _ => True
  | .vgep, _, _ | .vgepbar, _, _ | .store, _, _ | .storebar, _, _ => False
  | .load, _, _ | .loadbar, _, _ | .Memflow, _, _ | .Memflowbar, _, _ | .gepbarpath, _, _ => False
  | .Ft, _, _ | .Ftbar, _, _ => False
  | .Ab1, _, _ | .Ab2, _, _ | .Ab3, _, _ | .Ab, _, _ => False
  | .Af1, _, _ | .Af2, _, _ | .Af3, _, _ | .Af, _, _ => False

/-- **Every derivation respects `RespX`**, in every grammar, when every edge does. -/
theorem D_respX {N : Type} {E : Sym → N → N → Prop} {ext : Ext} (path : N → List Nat)
    (hE : ∀ X u v, E X u v → RespX path X u v) {X : Sym} {u v : N} (h : D E ext X u v) :
    RespX path X u v := by
  induction h with
  | edge he => exact hE _ _ _ he
  | F_eps | Fbar_eps => simp only [RespX]
  | F_copy _ _ ih₁ ih₂ | F_FF _ _ ih₁ ih₂ | Fbar_copy _ _ ih₁ ih₂ | V_addr _ _ ih₁ ih₂ =>
    simp only [RespX] at *; exact ih₁.trans ih₂
  | V_flow _ _ _ ih₁ ih₂ ih₃ => simp only [RespX] at *; exact ih₁.trans (ih₂.trans ih₃)
  | V_gep _ _ _ ih₁ ih₂ ih₃ | V_gepF _ _ _ ih₁ ih₂ ih₃ | V_gepFbar _ _ _ ih₁ ih₂ ih₃ =>
    simp only [RespX] at *
    rw [ih₁.2, ih₃.2, ih₂]
  | Fo_addr | Fo_F | Fo_gep | Fobar_addr | Fobar_F | Fobar_gep => simp only [RespX]
  | _ => simp [RespX] at *

theorem resp_respX {N : Type} {path : N → List Nat} {X : Sym} {u v : N} (h : Resp path X u v)
    (h1 : X ≠ .vgep) (h2 : X ≠ .vgepbar) : RespX path X u v := by
  cases X <;> simp_all [Resp, RespX]

/-- `struct Out { int *x; struct In { int *a; int *b; } in; } o; p = &o;` with
    `m = &p->in; r = &m->b` (GEPs 1, then 1) and `q = p + 16` bytes: pointers `p = 0`, `m = 1`,
    `r = 2`, `q = 3`; fields are 8 bytes. -/
def rex2 : BProg (Fin 4) Unit where
  stmts := [.st (.addr 0 ()), .st (.gep 1 0 1), .st (.gep 2 1 1), .bgep 3 0 16]
  size := fun _ => 3
  fieldAt := fun _ f C => if f * 8 + C < 24 ∧ (f * 8 + C) % 8 = 0 then some ((f * 8 + C) / 8) else none
  fieldAt_lt := by
    intro o f C f' h
    by_cases hc : f * 8 + C < 24 ∧ (f * 8 + C) % 8 = 0
    · simp only [hc, and_self, if_true, Option.some.injEq] at h; omega
    · simp only [hc, if_false] at h; cases h

def rroot2 : Roots (Fin 4) Unit
  | 0 => some ((), 0)
  | _ => none

theorem rroot2_ok : RootOK rex2 rroot2 := by
  intro s hs
  simp only [rex2, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · intro o f₀ h; simp [rroot2] at h; exact ⟨rfl, h.symm⟩
  all_goals (intro o f₀ h; simp [rroot2] at h)

/-- Under the rooted rule, `rex2` is `chainEx`. -/
theorem rex2_rooted : absProg (rootedRule rex2 rroot2) rex2 = chainEx := by
  simp [absProg, abs1, rootedRule, rex2, rroot2, chainEx]

theorem rex2_alias : MayAliasB rex2 2 3 := by
  have h0 : PtsB rex2 0 ((), 0) := .addr (by simp [rex2]) (by simp [rex2])
  have h1 : PtsB rex2 1 ((), 1) := by simpa using PtsB.gep (k := 1) (by simp [rex2]) h0 (by simp [rex2])
  refine ⟨((), 2), ?_, ?_⟩
  · simpa using PtsB.gep (k := 1) (by simp [rex2]) h1 (by simp [rex2])
  · exact .bgep (C := 16) (by simp [rex2]) h0 (by simp [rex2])

/-- Under the floor, `q` is reached only through the variant GEP. -/
theorem rex2_floor_fifree {l : Unit × Nat} : ¬ FiFree (absProg floorRule rex2) 3 l := by
  intro h
  cases h with
  | addr hs => simp [absProg, abs1, floorRule, rex2] at hs
  | copy hs => simp [absProg, abs1, floorRule, rex2] at hs
  | gep hs => simp [absProg, abs1, floorRule, rex2] at hs

/-- **The floor finds `rex2`'s alias.** -/
theorem rex2_floor_finds :
    D (Edge (absProg floorRule rex2)) .rooted .V (.inl 2) (.inl 3) := by
  obtain ⟨l, h2, h3⟩ := rex2_alias
  have hn : NoLoad (absProg floorRule rex2) := by
    intro q p h; simp [absProg, abs1, floorRule, rex2] at h
  rcases floor_sound hn ⟨l, floor_covers h2, floor_covers h3⟩ with hd | ⟨l', _, hq⟩
  · exact hd
  · exact absurd hq rex2_floor_fifree

/-- **Without the spine, the rooted rule loses it**: in every grammar, with or without the
    first-field repair, `V` does not relate `r` and `q`. -/
theorem rooted_without_spine_loses (ext : Ext) :
    ¬ D (SvfField0.Zero (Edge (absProg (rootedRule rex2 rroot2) rex2))) ext .V (.inl 2) (.inl 3) := by
  rw [rex2_rooted]
  intro h
  have hE : ∀ X u v, SvfField0.Zero (Edge chainEx) X u v → RespX chainPath X u v := by
    intro X u v he
    refine resp_respX (SvfField0.zero_resp chainPath (by decide) X u v he) ?_ ?_
    · rintro rfl
      cases he with
      | edge he => cases he with | vgep hm => simp [chainEx] at hm
    · rintro rfl
      cases he with
      | edge he => cases he with | vgepbar hm => simp [chainEx] at hm
  have := D_respX chainPath hE h
  simp [RespX, chainPath] at this

/-- **With the spine, the rooted rule derives it.** -/
theorem rooted_with_spine :
    D (Edge (un (absProg (rootedRule rex2 rroot2) rex2))) .rooted .V (.inl (.inl 2)) (.inl (.inl 3)) :=
  rooted_cfl_sound rroot2_ok (by intro q p h; simp [rex2] at h) rex2_alias

/-! ## A root reached through a constant GEP -/

/-- `struct Out { int *x; struct In { int *a; int *b; } in; } o;` with `p = &o; m = &p->in;`
    `q = m + 8` bytes: pointers `p = 0`, `m = 1`, `q = 2`. The builder roots `m` at field 1. -/
def rex3 : BProg (Fin 3) Unit where
  stmts := [.st (.addr 0 ()), .st (.gep 1 0 1), .bgep 2 1 8]
  size := fun _ => 3
  fieldAt := fun _ f C => if f * 8 + C < 24 ∧ (f * 8 + C) % 8 = 0 then some ((f * 8 + C) / 8) else none
  fieldAt_lt := by
    intro o f C f' h
    by_cases hc : f * 8 + C < 24 ∧ (f * 8 + C) % 8 = 0
    · simp only [hc, and_self, if_true, Option.some.injEq] at h; omega
    · simp only [hc, if_false] at h; cases h

def rroot3 : Roots (Fin 3) Unit
  | 0 => some ((), 0)
  | 1 => some ((), 1)
  | 2 => none

theorem rroot3_ok : RootOK rex3 rroot3 := by
  intro s hs
  simp only [rex3, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · intro o f₀ h; simp [rroot3] at h; exact ⟨rfl, h.symm⟩
  · intro o f₀ h; simp [rroot3] at h; subst h; exact ⟨Nat.le_refl 1, rfl⟩
  · intro o f₀ h; simp [rroot3] at h

/-- **The byte GEP from the rooted `m` gets the label of the member it reaches**, `gep_1` from
    field 1, the same labels as Clang's `&o.in.b`: from a root at a field, the rule labels by the
    difference, as the prototype does. -/
theorem rex3_rooted_stmts :
    (absProg (rootedRule rex3 rroot3) rex3).stmts = [.addr 0 (), .gep 1 0 1, .gep 2 1 1] := by
  simp [absProg, abs1, rootedRule, rex3, rroot3]

end SvfRooted
