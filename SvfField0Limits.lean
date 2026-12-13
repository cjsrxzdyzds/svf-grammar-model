import SvfField0
import SvfRooted

/-!
# Limits of reading field 0 as a copy (2026-12-13)

`SvfField0` proves that the repair `copy -> gep_0; copybar -> gepbar_0` closes the gap of
SVF-tools/SVF#1987 and only adds derivations. This file states what that does not give, as theorems.

- `hm_not_general`: `field0_sound_loads` assumes `hm`, that the grammar relates every two
  pointers that reach one location without a variant GEP. `chainEx` refutes `hm`, so the theorem is
  conditional and nothing discharges its premise for all programs.
- `slots`, `slots_same_graph`, `slots_apart`, `slots_meet`, `forced`: SVF gives a GEP that
  moves by bytes or by an array index, and nothing else, field 0 (`dropRule`). In `slots 8`,
  `second = (char *)&s + 8` and the values loaded from `&s` and from `second` are addresses of
  different objects; in `slots 0` they are the same. Both programs have the same constraint graph, so
  an analysis that reads only that graph and finds the alias of `slots 0` also reports one in
  `slots 8`. Losing that NOALIAS is the price of the dropped offset, not of one grammar rule; keeping
  the offset (`SvfRooted.rootedRule`, `slots_rooted_apart`) avoids it.
- `walk_zero_lost`: master's PEG builder gives a variant GEP `gep_0` edges from every
  address its walk reaches, through loads too. The repair reads those as copies as well, and relates
  two pointers with disjoint, non-empty points-to sets. SVF-tools/SVF#1986 removes the walk.
- `peg_relates_apart`: PEG's `V` can relate two pointers with disjoint, non-empty points-to
  sets before the repair, so PEG and the reference do not differ only on values that are not
  addresses, as an earlier version of `SvfPegValue` said.

`walk_zero_lost`, `peg_relates_apart` and their lemmas come from an independent review of the
repair.

What this is not:
- `forced` is about analyses of the constraint graph as SVF builds it by default. It does not say
  that the loss is acceptable, and it does not cover a builder that keeps the offset.
- Two calls of one allocation function give the same situation, with one heap object per allocation
  site instead of a dropped offset. That case was checked on C programs in SVF, not modelled here.
-/

namespace SvfField0Limits

open SvfGrammar SvfPeg SvfField0 SvfRooted

/-! ## The premise `hm` is not true of every program -/

/-- **`field0_sound_loads`' premise fails on `chainEx`**: `&p->b` with `p = &a->in` (GEPs 1, then 1) and
    `&g.in.b` as one constant GEP (2) reach one field, and no rule relates them. -/
theorem hm_not_general :
    ¬ ∀ p q l, FiFreeL (zc chainEx) p l → FiFreeL (zc chainEx) q l →
      D (Edge (zc chainEx)) .rooted .V (.inl p) (.inl q) := by
  have same : zc chainEx = chainEx := rfl
  rw [same]
  intro hm
  have h0 : FiFreeL chainEx 0 ((), 0) := .addr (by decide) (by decide)
  have h1 : FiFreeL chainEx 1 ((), 1) := .gep (k := 1) (by decide) h0 (by decide)
  have h2 : FiFreeL chainEx 2 ((), 2) := .gep (k := 1) (by decide) h1 (by decide)
  have h3 : FiFreeL chainEx 3 ((), 2) := .gep (k := 2) (by decide) h0 (by decide)
  have hE : ∀ X u v, Edge chainEx X u v → RespX chainPath X u v := by
    intro X u v he
    refine resp_respX (edge_resp chainPath (by decide) X u v he) ?_ ?_
    · rintro rfl; cases he with | vgep hs => simp [chainEx] at hs
    · rintro rfl; cases he with | vgepbar hs => simp [chainEx] at hs
  have := D_respX chainPath hE (hm 2 3 ((), 2) h2 h3)
  simp [RespX, chainPath] at this

/-! ## Two programs with one constraint graph -/

/-- SVF's label for a GEP that moves by bytes or by an array index only: field 0, whatever the
    distance. -/
def dropRule {P O : Type} : P → P → Nat → Stmt P O := fun q p _ => .gep q p 0

/-- `struct S { int *x, *y; } s; int left, right;` with `0 = &s; 1 = (char *)&s + C; 2 = &left;
    3 = &right; *0 = 2; *1 = 3; 4 = *0; 5 = *1`. Objects: `s` (0, two fields of 8 bytes), `left` (1),
    `right` (2). -/
def slots (C : Nat) : BProg (Fin 6) (Fin 3) where
  stmts := [.st (.addr 0 0), .bgep 1 0 C, .st (.addr 2 1), .st (.addr 3 2), .st (.store 0 2),
    .st (.store 1 3), .st (.load 4 0), .st (.load 5 1)]
  size := fun o => if o = 0 then 2 else 1
  fieldAt := fun o f C =>
    if o = 0 ∧ f * 8 + C < 16 ∧ (f * 8 + C) % 8 = 0 then some ((f * 8 + C) / 8) else none
  fieldAt_lt := by
    intro o f C f' h
    by_cases hc : o = 0 ∧ f * 8 + C < 16 ∧ (f * 8 + C) % 8 = 0
    · simp only [hc, and_self, if_true, Option.some.injEq] at h; simp only [hc.1, if_true]; omega
    · simp only [hc, if_false] at h; cases h

/-- **Every distance gives the same constraint graph.** -/
theorem slots_same_graph (C C' : Nat) :
    absProg dropRule (slots C) = absProg dropRule (slots C') := rfl

/-- What each pointer of `slots 8` points to. -/
def slotsAt : Fin 6 → Fin 3 × Nat
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (2, 0) | 4 => (1, 0) | 5 => (2, 0)

theorem slots8_pts {p : Fin 6} {l : Fin 3 × Nat} (h : PtsB (slots 8) p l) : l = slotsAt p := by
  induction h with
  | addr hs _ =>
    simp [slots] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | copy hs _ _ | gep hs _ _ _ | fi hs _ _ _ => simp [slots] at hs
  | load hl _ hst _ _ ihp ihp' ihr =>
    simp [slots] at hl hst
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [slotsAt]
  | bgep hs _ hf ih =>
    simp [slots] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    simp only [slotsAt, Prod.mk.injEq] at ih
    obtain ⟨rfl, rfl⟩ := ih
    simp [slots] at hf
    simp [slotsAt, ← hf]
  | bgep_out hs _ hf _ ih =>
    simp [slots] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    simp only [slotsAt, Prod.mk.injEq] at ih
    obtain ⟨rfl, rfl⟩ := ih
    simp [slots] at hf

/-- **In `slots 8` the two slots and the two loaded values are disjoint.** -/
theorem slots_apart : ¬ MayAliasB (slots 8) 0 1 ∧ ¬ MayAliasB (slots 8) 4 5 := by
  constructor <;>
  · rintro ⟨l, h, h'⟩
    have := (slots8_pts h).symm.trans (slots8_pts h')
    simp [slotsAt] at this

/-- **In `slots 0` they coincide.** -/
theorem slots_meet : MayAliasB (slots 0) 0 1 ∧ MayAliasB (slots 0) 4 5 := by
  have h0 : PtsB (slots 0) 0 (0, 0) := .addr (by simp [slots]) (by simp [slots])
  have h1 : PtsB (slots 0) 1 (0, 0) := .bgep (C := 0) (f := 0) (by simp [slots]) h0 (by simp [slots])
  have h3 : PtsB (slots 0) 3 (2, 0) := .addr (by simp [slots]) (by simp [slots])
  have h4 : PtsB (slots 0) 4 (2, 0) :=
    .load (p := 0) (p' := 1) (r := 3) (by simp [slots]) h0 (by simp [slots]) h1 h3
  have h5 : PtsB (slots 0) 5 (2, 0) :=
    .load (p := 1) (p' := 1) (r := 3) (by simp [slots]) h1 (by simp [slots]) h1 h3
  exact ⟨⟨_, h0, h1⟩, ⟨_, h4, h5⟩⟩

/-- **The graph alone cannot keep the NOALIAS of `slots 8`**: an analysis `A` that reads only the
    constraint graph and reports the aliases of `slots 0` reports the same pairs in `slots 8`. -/
theorem forced (A : Prog (Fin 6) (Fin 3) → Fin 6 → Fin 6 → Prop)
    (sound : ∀ p q, MayAliasB (slots 0) p q → A (absProg dropRule (slots 0)) p q) :
    A (absProg dropRule (slots 8)) 0 1 ∧ A (absProg dropRule (slots 8)) 4 5 :=
  ⟨sound 0 1 slots_meet.1, sound 4 5 slots_meet.2⟩

/-- The builder knows that pointer 0 is the address of `s`. -/
def slotsRoot : Roots (Fin 6) (Fin 3)
  | 0 => some (0, 0)
  | _ => none

/-- **With the offset kept, the two programs have different graphs**: the rooted rule reads the step
    of `slots 8` as field 1 and that of `slots 0` as field 0. -/
theorem slots_rooted_apart :
    Stmt.gep 1 0 1 ∈ (absProg (rootedRule (slots 8) slotsRoot) (slots 8)).stmts ∧
      Stmt.gep 1 0 0 ∈ (absProg (rootedRule (slots 0) slotsRoot) (slots 0)).stmts := by
  constructor <;> simp [absProg, abs1, rootedRule, slots, slotsRoot]

/-! ## PEG's walk gives a variant GEP `gep_0` edges from the cells it loads from
 -/

/-- In `memEx` pointers 0, 1 and 2 point only to the cell, the others only to the pointee. -/
theorem memEx_tag {p : Nat} {l : Bool × Nat} (h : Pts memEx p l) : l.1 = decide (3 ≤ p) := by
  induction h with
  | addr hs _ => simp [memEx] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | copy hs _ ih => simp [memEx] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih
  | gep hs _ _ ih => simp [memEx] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs; exact ih
  | fi hs _ _ ih => simp [memEx] at hs; obtain ⟨rfl, rfl⟩ := hs; exact ih
  | load hs _ ht _ _ _ _ ih =>
    simp [memEx] at hs ht; obtain ⟨rfl, rfl⟩ := hs; obtain ⟨rfl, rfl⟩ := ht; exact ih

/-- The only edge into `5 = 4 + ?` is the walk's `gep_0` edge from `0`. -/
theorem memEx_into5 : ∀ X u, PEdge memEx X u (.cg (.inl 5)) → X = .gep 0 ∧ u = .cg (.inl 0) := by
  intro X u he
  cases he with
  | vgep hs hv ha hk =>
    simp [memEx] at hs ha
    subst_vars
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [memEx] at hk; simp [hk]
    · have := memEx_visit hv; simp at this
  | _ => first | (simp_all [memEx]; done) | (rename_i hd; cases hd)

theorem memEx_bar0 : ∀ u v, PEdge memEx (.gepbar 0) u v → u = .cg (.inl 5) := by
  intro u v he
  cases he with
  | gepbar hs => simp [memEx] at hs
  | vgepbar hs _ _ _ => simp [memEx] at hs; simp [hs.1]

/-- **The repair relates a cell's address and a pointer stored in the cell, moved by a variant
    GEP**: their points-to sets are non-empty and disjoint, and master's PEG keeps them apart. -/
theorem walk_zero_lost :
    Pts memEx 0 (false, 0) ∧ Pts memEx 5 (true, 1) ∧ ¬ MayAlias memEx 0 5 ∧
      ¬ DP (PEdge memEx) .V (.cg (.inl 0)) (.cg (.inl 5)) ∧
      DP (ZeroP (PEdge memEx)) .V (.cg (.inl 0)) (.cg (.inl 5)) := by
  have a : Pts memEx 0 (false, 0) := .addr (by decide) (by decide)
  have x : Pts memEx 3 (true, 0) := .addr (by decide) (by decide)
  have b : Pts memEx 4 (true, 0) :=
    .load (p := 2) (p' := 1) (by decide) (.copy (by decide) a) (by decide) (.copy (by decide) a) x
  have c : Pts memEx 5 (true, 1) := .fi (f := 0) (by decide) b (by decide)
  refine ⟨a, c, ?_, ?_, ?_⟩
  · rintro ⟨_, h, h'⟩
    have : false = true := (memEx_tag h).symm.trans (memEx_tag h')
    cases this
  · intro h
    rcases into_gep_only (fun _ _ _ he => he.terminal) memEx_into5 memEx_bar0 h rfl with h | ⟨h, _⟩ <;>
      simp at h
  · have one : Visit memEx (.inl 4) (.inl 2) 1 := .step .start (.load (by decide)) (by decide)
    have two : Visit memEx (.inl 4) (.inl 0) 2 := .step one (.copy (by decide)) (by decide)
    have e : PEdge memEx (.gep 0) (.cg (.inl 0)) (.cg (.inl 5)) :=
      .vgep (o := false) (by decide) two (by decide) (by decide)
    exact .V_flow .Fbar_eps .V_eps (.F_copy .F_eps (.edge (.copy e)))

/-! ## PEG can relate pointers to different objects before the repair -/

/-- `0 = &c; 1 = &o; *0 = 1; 2 = *0; 3 = 2 + ?; 4 = &0->f0`. -/
def cellEx : Prog Nat Bool where
  stmts := [.addr 0 false, .addr 1 true, .store 0 1, .load 2 0, .fi 3 2, .gep 4 0 0]
  size := fun b => if b then 2 else 1

theorem cellEx_tag {p : Nat} {l : Bool × Nat} (h : Pts cellEx p l) : l.1 = decide (0 < p ∧ p < 4) := by
  induction h with
  | addr hs _ => simp [cellEx] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | copy hs _ _ => simp [cellEx] at hs
  | gep hs _ _ ih => simp [cellEx] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs; exact ih
  | fi hs _ _ ih => simp [cellEx] at hs; obtain ⟨rfl, rfl⟩ := hs; exact ih
  | load hs _ ht _ _ _ _ ih =>
    simp [cellEx] at hs ht; obtain ⟨rfl, rfl⟩ := hs; obtain ⟨rfl, rfl⟩ := ht; exact ih

/-- **Master's PEG relates the cell's first field and a moved pointer loaded from the cell**, whose
    points-to sets are non-empty and disjoint. -/
theorem peg_relates_apart :
    Pts cellEx 4 (false, 0) ∧ Pts cellEx 3 (true, 1) ∧ ¬ MayAlias cellEx 4 3 ∧
      DP (PEdge cellEx) .V (.cg (.inl 4)) (.cg (.inl 3)) := by
  have c : Pts cellEx 0 (false, 0) := .addr (by decide) (by decide)
  have obj : Pts cellEx 1 (true, 0) := .addr (by decide) (by decide)
  have read : Pts cellEx 2 (true, 0) := .load (by decide) c (by decide) c obj
  refine ⟨.gep (k := 0) (by decide) c (by decide), .fi (f := 0) (by decide) read (by decide), ?_, ?_⟩
  · rintro ⟨_, h, h'⟩
    have : false = true := (cellEx_tag h).symm.trans (cellEx_tag h')
    cases this
  · have walk : Visit cellEx (.inl 2) (.inl 0) 1 := .step .start (.load (by decide)) (by decide)
    have e : PEdge cellEx (.gep 0) (.cg (.inl 0)) (.cg (.inl 3)) :=
      .vgep (o := false) (by decide) walk (by decide) (by decide)
    exact .V_gep (.edge (.gepbar (by decide))) .V_eps (.edge e)

end SvfField0Limits
