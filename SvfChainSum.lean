import SvfField0

/-!
# SVF's CFL alias analysis: chain sums by unit steps (2026-12-11)

SVF's CFL builders label a normal GEP with its constant flattened field index `k`, and the
grammars match labels one edge at a time (`gepbar_i V gep_i`). Where the pointer lands is the sum
of the labels along a chain, so two chains with the same sum and different labels reach the same
field without being related (`chain_gap`). `SvfField0.field0_floor_sound` shows that, without
loads and with the first-field repair and the floor rules, this is the only case left.

Two designs were considered for closing it:
- A builder change (tried in SVF, never proposed) adds one GEP edge from the root of a run
  of consecutive normal GEPs to its end, labelled with their sum. A run stops at any other edge,
  so a copy between two GEPs (a call argument, a phi) keeps the gap. `runsum_copy_gap`: even the
  closure that sums every pair of consecutive GEP edges, which adds more edges than that change,
  leaves the alias of `copyEx` underived.
- This file's design reads `gep q p k` as `k` unit GEPs along a spine of fresh nodes shared by
  every GEP from the same base `p`: spine node `j` of `p` holds `p + j`, unit GEP edges link
  node `j` to node `j + 1`, and `q` is a copy of node `k`. A GEP to field 0 becomes a copy of
  `p` itself, as the first-field repair reads it. Every label is then `1`, so a chain's labels
  are determined by their sum.

Results:
- `pts_un`: in the reference, the spine program `un g` gives each original pointer the
  locations it has in `g`; spine node `j` of `p` gets `p`'s locations moved by `j`.
- `unary_floor_sound`: without loads, with the floor rules, every alias of the reference is
  derived on the spine program's graph, with master's grammar and nothing else: no chain-sum case
  remains and the first-field repair is not needed. `unary_chain`: `chainEx`'s alias is derived.
- `unary_sound_loads`: with loads and stores, the same holds given master's matched-label
  aliases in the spine program (the premise `hm` of `floor_sound_loads`, for `un g`). The encoding leaves no
  obligation of its own.
- `runsum_copy_gap`: the run-sum form leaves `copyEx` underived; `unary_copy` derives it.

What this is not:
- PEG is not covered: the spine is a change to the graph, so the PEG builder would need it too;
  no statement here is about `PEGGrammar.txt`.
- Precision and cost are not modelled. The spine adds, per base pointer, as many nodes as its
  largest GEP label. That the reference is unchanged (`pts_un`) is what any precision statement
  would rest on, but CFL's precision relative to the reference is not proved.
- SVF bounds a field index by the object's field limit and collapses arrays; the reference's
  `size` bound is the only such limit here.
-/

namespace SvfChainSum

open SvfGrammar SvfField0

/-! ## The spine program -/

/-- Spine node `j` of base `p`; node `0` is `p` itself. -/
def sp {P : Type} (p : P) : Nat → P ⊕ (P × Nat)
  | 0 => .inl p
  | j + 1 => .inr (p, j + 1)

/-- One statement of `g` in the spine program: a GEP by `k` becomes `k` unit GEPs along `p`'s
    spine and a copy from node `k`; every other statement is kept. -/
def un1 {P O : Type} : Stmt P O → List (Stmt (P ⊕ (P × Nat)) O)
  | .addr p o => [.addr (.inl p) o]
  | .copy q p => [.copy (.inl q) (.inl p)]
  | .gep q p k => .copy (.inl q) (sp p k) :: (List.range k).map (fun j => .gep (sp p (j + 1)) (sp p j) 1)
  | .fi q p => [.fi (.inl q) (.inl p)]
  | .load q p => [.load (.inl q) (.inl p)]
  | .store p q => [.store (.inl p) (.inl q)]

/-- The spine program. -/
def un {P O : Type} (g : Prog P O) : Prog (P ⊕ (P × Nat)) O := ⟨g.stmts.flatMap un1, g.size⟩

theorem un_mem {P O : Type} {g : Prog P O} {s : Stmt (P ⊕ (P × Nat)) O} :
    s ∈ (un g).stmts ↔ ∃ a ∈ g.stmts, s ∈ un1 a := by
  simp [un, List.mem_flatMap]

theorem sp_succ_ne_inl {P : Type} {p q : P} {j : Nat} : sp p (j + 1) ≠ .inl q := by
  simp [sp]

/-- What a statement of the spine program came from. -/
theorem un_cases {P O : Type} {g : Prog P O} {s : Stmt (P ⊕ (P × Nat)) O}
    (h : s ∈ (un g).stmts) :
    (∃ p o, Stmt.addr p o ∈ g.stmts ∧ s = .addr (.inl p) o) ∨
    (∃ q p, Stmt.copy q p ∈ g.stmts ∧ s = .copy (.inl q) (.inl p)) ∨
    (∃ q p k, Stmt.gep q p k ∈ g.stmts ∧ s = .copy (.inl q) (sp p k)) ∨
    (∃ q p k j, Stmt.gep q p k ∈ g.stmts ∧ j < k ∧ s = .gep (sp p (j + 1)) (sp p j) 1) ∨
    (∃ q p, Stmt.fi q p ∈ g.stmts ∧ s = .fi (.inl q) (.inl p)) ∨
    (∃ q p, Stmt.load q p ∈ g.stmts ∧ s = .load (.inl q) (.inl p)) ∨
    (∃ p q, Stmt.store p q ∈ g.stmts ∧ s = .store (.inl p) (.inl q)) := by
  obtain ⟨a, ha, hs⟩ := un_mem.mp h
  cases a with
  | addr p o => simp [un1] at hs; exact .inl ⟨p, o, ha, hs⟩
  | copy q p => simp [un1] at hs; exact .inr (.inl ⟨q, p, ha, hs⟩)
  | gep q p k =>
    simp only [un1, List.mem_cons, List.mem_map, List.mem_range] at hs
    rcases hs with hs | ⟨j, hj, hs⟩
    · exact .inr (.inr (.inl ⟨q, p, k, ha, hs⟩))
    · exact .inr (.inr (.inr (.inl ⟨q, p, k, j, ha, hj, hs.symm⟩)))
  | fi q p => simp [un1] at hs; exact .inr (.inr (.inr (.inr (.inl ⟨q, p, ha, hs⟩))))
  | load q p => simp [un1] at hs; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨q, p, ha, hs⟩)))))
  | store p q => simp [un1] at hs; exact .inr (.inr (.inr (.inr (.inr (.inr ⟨p, q, ha, hs⟩)))))

theorem un_of_mem {P O : Type} {g : Prog P O} {a : Stmt P O} {s : Stmt (P ⊕ (P × Nat)) O}
    (ha : a ∈ g.stmts) (hs : s ∈ un1 a) : s ∈ (un g).stmts :=
  un_mem.mpr ⟨a, ha, hs⟩

/-! ## The reference is unchanged -/

/-- Spine nodes up to `k` of a GEP's base hold the base's locations moved by their index. -/
theorem pts_spine {P O : Type} {g : Prog P O} {q p : P} {k : Nat} {o : O} {f : Nat}
    (hs : Stmt.gep q p k ∈ g.stmts) (hp : Pts (un g) (.inl p) (o, f)) (hlt : f + k < g.size o) :
    ∀ j, j ≤ k → Pts (un g) (sp p j) (o, f + j) := by
  intro j
  induction j with
  | zero => intro _; simpa [sp] using hp
  | succ j ih =>
    intro hj
    have hm : Stmt.gep (sp p (j + 1)) (sp p j) 1 ∈ (un g).stmts :=
      un_of_mem hs (by simp only [un1, List.mem_cons, List.mem_map, List.mem_range]
                       exact .inr ⟨j, by omega, rfl⟩)
    have := Pts.gep hm (ih (by omega)) (show f + j + 1 < (un g).size o by simp [un]; omega)
    simpa [Nat.add_assoc] using this

/-- What a spine-program fact says about `g`. -/
def Back {P O : Type} (g : Prog P O) : P ⊕ (P × Nat) → O × Nat → Prop
  | .inl p, l => Pts g p l
  | .inr (p, j), (o, f') => ∃ f, Pts g p (o, f) ∧ f' = f + j

theorem back_sp {P O : Type} {g : Prog P O} {p : P} {j : Nat} {o : O} {f' : Nat} :
    Back g (sp p j) (o, f') ↔ ∃ f, Pts g p (o, f) ∧ f' = f + j := by
  cases j with
  | zero => simp [sp, Back]
  | succ j => simp [sp, Back]

/-- **In the reference the spine program is `g`**: original pointers keep their points-to sets. -/
theorem pts_un {P O : Type} {g : Prog P O} {p : P} {l : O × Nat} :
    Pts g p l ↔ Pts (un g) (.inl p) l := by
  constructor
  · intro h
    induction h with
    | addr hs hz => exact .addr (un_of_mem hs (by simp [un1])) hz
    | copy hs _ ih => exact .copy (un_of_mem hs (by simp [un1])) ih
    | @gep q p k o f hs _ hlt ih =>
      have hc : Stmt.copy (.inl q) (sp p k) ∈ (un g).stmts := un_of_mem hs (by simp [un1])
      exact .copy hc (pts_spine hs ih hlt k (Nat.le_refl k))
    | fi hs _ hlt ih => exact .fi (un_of_mem hs (by simp [un1])) ih hlt
    | load hl _ hst _ _ ihp ihp' ihr =>
      exact .load (un_of_mem hl (by simp [un1])) ihp (un_of_mem hst (by simp [un1])) ihp' ihr
  · intro h
    suffices H : ∀ x l, Pts (un g) x l → Back g x l from H _ _ h
    intro x l h
    induction h with
    | @addr x o hs hz =>
      rcases un_cases hs with ⟨p, o', hm, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
        ⟨_, _, _, _, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> cases he
      exact Pts.addr hm hz
    | @copy x y l hs hy ih =>
      rcases un_cases hs with ⟨_, _, _, he⟩ | ⟨q, p, hm, he⟩ | ⟨q, p, k, hm, he⟩ |
        ⟨_, _, _, _, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> cases he
      · exact Pts.copy hm ih
      · obtain ⟨o, f'⟩ := l
        obtain ⟨f, hf, rfl⟩ := back_sp.mp ih
        exact Pts.gep hm hf (by simpa [un] using pts_lt hy)
    | @gep x y k o f hs _ hlt ih =>
      rcases un_cases hs with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
        ⟨q, p, k', j, hm, hj, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> cases he
      obtain ⟨f₀, hf, rfl⟩ := back_sp.mp ih
      exact back_sp.mpr ⟨f₀, hf, by omega⟩
    | @fi x y o f f' hs _ hlt ih =>
      rcases un_cases hs with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
        ⟨_, _, _, _, _, _, he⟩ | ⟨q, p, hm, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> cases he
      exact Pts.fi hm ih (by simpa [un] using hlt)
    | load hl _ hst _ _ ihp ihp' ihr =>
      rcases un_cases hl with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
        ⟨_, _, _, _, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨q, p, hm, he⟩ | ⟨_, _, _, he⟩ <;> cases he
      rcases un_cases hst with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
        ⟨_, _, _, _, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨p', r, hm', he⟩ <;> cases he
      exact Pts.load hm ihp hm' ihp' ihr

/-! ## Without loads, nothing remains -/

theorem un_noload {P O : Type} {g : Prog P O} (hm : NoLoad g) : NoLoad (un g) := by
  intro q p h
  rcases un_cases h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
    ⟨_, _, _, _, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨q', p', hl, he⟩ | ⟨_, _, _, he⟩ <;> cases he
  exact hm q' p' hl

/-- Every GEP of the spine program has label `1`. -/
theorem un_gep_one {P O : Type} {g : Prog P O} {q p : P ⊕ (P × Nat)} {k : Nat}
    (h : Stmt.gep q p k ∈ (un g).stmts) : k = 1 := by
  rcases un_cases h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
    ⟨_, _, _, _, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> cases he
  rfl

theorem un_chain_ones {P O : Type} {g : Prog P O} {o : O} {x : P ⊕ (P × Nat)} {s : List Nat}
    (h : Chain (un g) o x s) : ∀ k ∈ s, k = 1 := by
  induction h with
  | addr _ => simp
  | copy _ _ ih => exact ih
  | gep hs _ ih =>
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact ih k hk
    · simp at hk; subst hk; exact un_gep_one hs

theorem ones_eq {s t : List Nat} (hs : ∀ k ∈ s, k = 1) (ht : ∀ k ∈ t, k = 1)
    (h : s.sum = t.sum) : s = t := by
  have es : s = List.replicate s.length 1 := List.eq_replicate_iff.mpr ⟨rfl, hs⟩
  have et : t = List.replicate t.length 1 := List.eq_replicate_iff.mpr ⟨rfl, ht⟩
  have hl : s.length = t.length := by
    rw [es, et] at h; simpa using h
  rw [es, et, hl]

/-- The spine program has no field-0 GEP, so the first-field repair adds nothing to its graph. -/
theorem un_zero_edge {P O : Type} {g : Prog P O} :
    ∀ X u v, Zero (Edge (un g)) X u v → Edge (un g) X u v := by
  intro X u v h
  cases h with
  | edge he => exact he
  | copy he => cases he with | gep hm => exact absurd (un_gep_one hm) (by decide)
  | copybar he => cases he with | gepbar hm => exact absurd (un_gep_one hm) (by decide)

/-- **Without loads, the spine program leaves no gap**: with the floor rules, every alias of the
    reference is derived on the spine program's graph with master's grammar; neither the chain
    sums nor the first-field gap remain. -/
theorem unary_floor_sound {P O : Type} {g : Prog P O} (hm : NoLoad g) {p q : P}
    (h : MayAlias g p q) : D (Edge (un g)) .rooted .V (.inl (.inl p)) (.inl (.inl q)) := by
  obtain ⟨l, hp, hq⟩ := h
  have h' : MayAlias (un g) (.inl p) (.inl q) := ⟨l, pts_un.mp hp, pts_un.mp hq⟩
  rcases field0_floor_sound (un_noload hm) h' with hd | ⟨o, s, t, hs, ht, hsum, hne⟩
  · exact D_graph_mono un_zero_edge hd
  · exact absurd (by rw [ones_eq (un_chain_ones hs) (un_chain_ones ht) hsum]) hne

/-- **With loads and stores, the spine program leaves no obligation of its own**: every alias of
    the reference is derived, given master's matched-label aliases in the spine program (the
    premise `hm` of `floor_sound_loads`, for `un g`). -/
theorem unary_sound_loads {P O : Type} {g : Prog P O}
    (hm : ∀ p q l, FiFreeL (un g) p l → FiFreeL (un g) q l →
      D (Edge (un g)) .rooted .V (.inl p) (.inl q))
    {p q : P} (h : MayAlias g p q) : D (Edge (un g)) .rooted .V (.inl (.inl p)) (.inl (.inl q)) := by
  obtain ⟨l, hp, hq⟩ := h
  exact floor_sound_loads hm ⟨l, pts_un.mp hp, pts_un.mp hq⟩

/-- `chainEx`'s alias (`chain_gap`) is derived on the spine program. -/
theorem unary_chain : D (Edge (un chainEx)) .rooted .V (.inl (.inl 2)) (.inl (.inl 3)) :=
  unary_floor_sound (by intro q p h; simp [chainEx] at h) (chain_gap).1

/-! ## The run-sum form: summing runs of GEPs leaves the copy case -/

/-- Every pair of consecutive GEP edges summed into one, closed under repetition: the run-sum
    builder change adds only some of these edges (runs of two or more normal GEPs through nodes with a single
    in-edge), so a non-derivation here is one under that change too. -/
inductive RunSum {N : Type} (E : Sym → N → N → Prop) : Sym → N → N → Prop where
  | edge {X u v} : E X u v → RunSum E X u v
  | run {i j u w v} : RunSum E (.gep i) u w → RunSum E (.gep j) w v → RunSum E (.gep (i + j)) u v
  | runbar {i j u w v} : RunSum E (.gepbar j) u w → RunSum E (.gepbar i) w v →
      RunSum E (.gepbar (i + j)) u v

theorem runsum_mono {N : Type} {E : Sym → N → N → Prop} {ext : Ext} {X : Sym} {u v : N}
    (h : D E ext X u v) : D (RunSum E) ext X u v :=
  D_graph_mono (fun _ _ _ he => .edge he) h

/-- `o` has three fields; `0 = &o; 1 = &0->f1; 2 = 1` (a call argument or a phi);
    `3 = &2->f1; 4 = &0->f2`. Pointers `3` and `4` both point to field 2. -/
def copyEx : Prog (Fin 5) Unit where
  stmts := [.addr 0 (), .gep 1 0 1, .copy 2 1, .gep 3 2 1, .gep 4 0 2]
  size := fun _ => 3

def copyPath : Fin 5 ⊕ Unit → List Nat
  | .inl 1 => [1]
  | .inl 2 => [1]
  | .inl 3 => [1, 1]
  | .inl 4 => [2]
  | _ => []

/-- No two GEP edges of `copyEx` are consecutive, so summing runs adds nothing. -/
theorem copyEx_runsum : ∀ X u v, RunSum (Edge copyEx) X u v → Edge copyEx X u v := by
  intro X u v h
  induction h with
  | edge he => exact he
  | run _ _ ih₁ ih₂ =>
    cases ih₁ with | gep h₁ => cases ih₂ with | gep h₂ =>
      simp [copyEx] at h₁ h₂; omega
  | runbar _ _ ih₁ ih₂ =>
    cases ih₁ with | gepbar h₁ => cases ih₂ with | gepbar h₂ =>
      simp [copyEx] at h₁ h₂; omega

/-- **The run-sum form leaves the copy case**: `copyEx` has the alias, and master's grammar with every
    run of GEP edges summed does not derive it. -/
theorem runsum_copy_gap :
    MayAlias copyEx 3 4 ∧ ¬ D (RunSum (Edge copyEx)) .none .V (.inl 3) (.inl 4) := by
  have ha : Pts copyEx 0 ((), 0) := Pts.addr (p := 0) (o := ()) (by decide) (by decide)
  have h1 : Pts copyEx 1 ((), 1) :=
    Pts.gep (q := 1) (p := 0) (k := 1) (o := ()) (f := 0) (by decide) ha (by decide)
  have h2 : Pts copyEx 2 ((), 1) := Pts.copy (q := 2) (p := 1) (by decide) h1
  refine ⟨⟨((), 2), ?_, ?_⟩, ?_⟩
  · exact Pts.gep (q := 3) (p := 2) (k := 1) (o := ()) (f := 1) (by decide) h2 (by decide)
  · exact Pts.gep (q := 4) (p := 0) (k := 2) (o := ()) (f := 0) (by decide) ha (by decide)
  · intro h
    have := V_same_path copyPath
      (fun X u v he => edge_resp copyPath (by decide) X u v (copyEx_runsum X u v he)) h
    simp [copyPath] at this

/-- `copyEx`'s alias is derived on the spine program. -/
theorem unary_copy : D (Edge (un copyEx)) .rooted .V (.inl (.inl 3)) (.inl (.inl 4)) :=
  unary_floor_sound (by intro q p h; simp [copyEx] at h) runsum_copy_gap.1

end SvfChainSum
