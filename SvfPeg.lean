import SvfGrammar

/-!
# SVF's PEG grammar and its variant-GEP walk (2026-12-10)

SVF's second CFL alias analysis reads `PEGGrammar.txt` over a graph built by
`AliasCFLGraphBuilder::buildBiPEGgraph` (SVF master `898fda36`, `svf/lib/CFL/CFLGraphBuilder.cpp`).
That builder adds no edge for a variant GEP. Instead `connectVGep(src, dst, 8)` walks backward from
the GEP's source over constraint in-edges of every kind, and at each visited node `n` with an
address in-edge from an object `o` it adds `gep_k` from `n` to the GEP's destination for every field
`k` of `o`. The walk starts at level 8, looks at a node's address edges while its level is
positive and recurses while the decremented level is positive, so it visits depths 0 to 7.

Results:
- `isolated`: for any graph, a node that no edge touches is related by any derivation only to
  itself. This holds for every production of the grammar.
- `into_gep_only`: if every edge into a node `t` is one `gep_i` edge from `s`, and every `gepbar_i`
  edge starts at `t`, then every derivation ending at `t` starts at `t` or is that edge. So `V`
  relates `t` to nothing else.
- `peg_walk8_unsound`: a pointer copied eight times from `&o` and then moved by a variable offset
  aliases `&o->f1` in the reference, but no PEG edge touches it, so the PEG grammar derives no
  alias for it. The bound of the walk makes PEG unsound.
- `peg_walk7_alias`: with seven copies the walk reaches `&o` and PEG derives the alias. The
  boundary is between seven and eight constraint edges.
- `peg_load_unsound`: when `&o` is stored through one copy of a cell's address and loaded back
  through another, PEG derives no alias between the offset pointer and `&o->f1`, two constraint
  edges from the load. The walk follows the load to its own pointer and on to the cell's address,
  never to the store's pointer, so it adds `gep_0` edges from the cell's address only.
- `peg_load_alias`: when the store and the load go through the same pointer, the walk follows the
  store's in-edge to `&o` and PEG derives the alias.

The builder (`PEdge`) is modelled with loads and stores: a store `*p = r` adds a copy edge from `r`
into the node for `*p`, a load `q = *p` one from that node into `q`. The node for `*p` is the object
whose address `p` takes, or else a fresh dummy node per store or load with an address edge to `p`.

What this is not:
- SVF skips stores whose value is the null pointer; the model has no null pointer.
- When a pointer has several address in-edges, SVF's store and load each take one of them; the
  model takes all of them, so it has at least SVF's edges there. The examples have at most one.
- SVF's normalizer is assumed to read `( copy M ? ) *` as the Kleene closure written below.
- How many constraint edges a C program produces between `&o` and a variant GEP (for example,
  one copy per call for a pointer passed as an argument) is SVF's front end; it is not
  modelled here. Measured on SVF master `898fda36` (README, "The PEG walk in SVF"): one copy
  edge per call level for a pointer argument at `-O0` without `optnone` after `mem2reg`, and
  three with `optnone` kept.
-/

namespace SvfPeg

open SvfGrammar

/-- The symbols of `PEGGrammar.txt`: terminals with their reverses, and nonterminals. -/
inductive PSym where
  | addr | addrbar | copy | copybar | gep (i : Nat) | gepbar (i : Nat)
  | F | Fbar | V | M | ArrayPath | Memcpy
  deriving DecidableEq

/-- The derivations of `PEGGrammar.txt` over a graph `E`, one constructor per alternative. An
    attribute `_i` that occurs twice in a production takes one value. -/
inductive DP {N : Type} (E : PSym → N → N → Prop) : PSym → N → N → Prop where
  | edge {X u v} : E X u v → DP E X u v
  -- F -> ( copy M ? ) *
  | F_eps {u} : DP E .F u u
  | F_copy {u w v} : DP E .F u w → DP E .copy w v → DP E .F u v
  | F_copyM {u w x v} : DP E .F u w → DP E .copy w x → DP E .M x v → DP E .F u v
  -- Fbar -> ( M ? copybar ) *
  | Fbar_eps {u} : DP E .Fbar u u
  | Fbar_copy {u w v} : DP E .Fbar u w → DP E .copybar w v → DP E .Fbar u v
  | Fbar_Mcopy {u w x v} : DP E .Fbar u w → DP E .M w x → DP E .copybar x v → DP E .Fbar u v
  -- M -> addr V addrbar
  | M_addr {u w x v} : DP E .addr u w → DP E .V w x → DP E .addrbar x v → DP E .M u v
  -- V -> Fbar V F | gepbar_i V gep_i | M | epsilon | gepbar_i Memcpy gep_i
  --    | gep_i Memcpy gepbar_i | ArrayPath V gep_0
  | V_flow {u w x v} : DP E .Fbar u w → DP E .V w x → DP E .F x v → DP E .V u v
  | V_gep {i u w x v} : DP E (.gepbar i) u w → DP E .V w x → DP E (.gep i) x v → DP E .V u v
  | V_M {u v} : DP E .M u v → DP E .V u v
  | V_eps {u} : DP E .V u u
  | V_memcpy {i u w x v} : DP E (.gepbar i) u w → DP E .Memcpy w x → DP E (.gep i) x v →
      DP E .V u v
  | V_memcpybar {i u w x v} : DP E (.gep i) u w → DP E .Memcpy w x → DP E (.gepbar i) x v →
      DP E .V u v
  | V_array {u w x v} : DP E .ArrayPath u w → DP E .V w x → DP E (.gep 0) x v → DP E .V u v
  -- ArrayPath -> gepbar_0 gepbar_0 | ArrayPath gepbar_0
  | AP_two {u w v} : DP E (.gepbar 0) u w → DP E (.gepbar 0) w v → DP E .ArrayPath u v
  | AP_more {u w v} : DP E .ArrayPath u w → DP E (.gepbar 0) w v → DP E .ArrayPath u v
  -- Memcpy -> addrbar V addr | gep_i Memcpy gepbar_i | F Memcpy Fbar
  | MC_addr {u w x v} : DP E .addrbar u w → DP E .V w x → DP E .addr x v → DP E .Memcpy u v
  | MC_gep {i u w x v} : DP E (.gep i) u w → DP E .Memcpy w x → DP E (.gepbar i) x v →
      DP E .Memcpy u v
  | MC_F {u w x v} : DP E .F u w → DP E .Memcpy w x → DP E .Fbar x v → DP E .Memcpy u v

/-- **A node that no edge touches is related by a derivation only to itself.** Every production
    is a sequence of symbols, so a derivation from such a node never leaves it. -/
theorem isolated {N : Type} {E : PSym → N → N → Prop} {n : N}
    (hn : ∀ X u v, E X u v → u ≠ n ∧ v ≠ n) {X : PSym} {u v : N} (h : DP E X u v) :
    u = n → v = n := by
  induction h with
  | edge he => exact fun hu => absurd hu (hn _ _ _ he).1
  | F_eps | Fbar_eps | V_eps => exact id
  | F_copy _ _ ih₁ ih₂ | Fbar_copy _ _ ih₁ ih₂ | AP_two _ _ ih₁ ih₂ | AP_more _ _ ih₁ ih₂ =>
    exact fun hu => ih₂ (ih₁ hu)
  | V_M _ ih => exact ih
  | F_copyM _ _ _ ih₁ ih₂ ih₃ | Fbar_Mcopy _ _ _ ih₁ ih₂ ih₃ | M_addr _ _ _ ih₁ ih₂ ih₃
  | V_flow _ _ _ ih₁ ih₂ ih₃ | V_gep _ _ _ ih₁ ih₂ ih₃ | V_memcpy _ _ _ ih₁ ih₂ ih₃
  | V_memcpybar _ _ _ ih₁ ih₂ ih₃ | V_array _ _ _ ih₁ ih₂ ih₃ | MC_addr _ _ _ ih₁ ih₂ ih₃
  | MC_gep _ _ _ ih₁ ih₂ ih₃ | MC_F _ _ _ ih₁ ih₂ ih₃ =>
    exact fun hu => ih₃ (ih₂ (ih₁ hu))

/-- The terminals of `PEGGrammar.txt`: the labels of graph edges. -/
def PSym.Terminal : PSym → Prop
  | .addr | .addrbar | .copy | .copybar | .gep _ | .gepbar _ => True
  | _ => False

/-- A derivation of a terminal is an edge: no production has a terminal head. -/
theorem DP.edge_of {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N} (h : DP E X u v)
    (hX : X.Terminal) : E X u v := by
  cases h <;> first | assumption | simp [PSym.Terminal] at hX

/-- Every `ArrayPath` starts with a `gepbar_0` edge. -/
theorem arrayPath_head {N : Type} {E : PSym → N → N → Prop}
    (hE : ∀ X u v, E X u v → X.Terminal) {X : PSym} {u v : N} (h : DP E X u v) :
    X = .ArrayPath → ∃ w, E (.gepbar 0) u w := by
  induction h with
  | edge he => intro hX; subst hX; exact absurd (hE _ _ _ he) (by simp [PSym.Terminal])
  | AP_two h₁ _ _ _ => exact fun _ => ⟨_, h₁.edge_of trivial⟩
  | AP_more _ _ ih _ => exact fun _ => ih rfl
  | _ => intro hX; cases hX

private theorem only_left {N : Type} {t s a : N} {Y : PSym} {i : Nat}
    (h : a = t ∨ (Y = .gep i ∧ a = s)) (hY : ∀ j, Y ≠ .gep j) : a = t :=
  h.elim id fun ⟨hy, _⟩ => absurd hy (hY i)

/-- **A node whose only in-edge is one `gep_i` edge is reached only from itself.** If every edge
    into `t` is a `gep_i` edge from `s`, and every `gepbar_i` edge starts at `t`, then a derivation
    of any symbol that ends at `t` starts at `t` or is that edge. In particular `V` relates no
    other node to `t`. -/
theorem into_gep_only {N : Type} {E : PSym → N → N → Prop} {t s : N} {i : Nat}
    (hE : ∀ X u v, E X u v → X.Terminal)
    (hin : ∀ X u, E X u t → X = .gep i ∧ u = s)
    (hbar : ∀ u w, E (.gepbar i) u w → u = t)
    {X : PSym} {u v : N} (h : DP E X u v) : v = t → u = t ∨ (X = .gep i ∧ u = s) := by
  induction h with
  | edge he => intro hv; subst hv; exact .inr (hin _ _ he)
  | F_eps | Fbar_eps | V_eps => exact Or.inl
  | F_copy _ _ ih₁ ih₂ | Fbar_copy _ _ ih₁ ih₂ =>
    exact fun hv => .inl (only_left (ih₁ (only_left (ih₂ hv) (by intro _ h; cases h)))
      (by intro _ h; cases h))
  | F_copyM _ _ _ ih₁ ih₂ ih₃ | Fbar_Mcopy _ _ _ ih₁ ih₂ ih₃ | M_addr _ _ _ ih₁ ih₂ ih₃
  | V_flow _ _ _ ih₁ ih₂ ih₃ | MC_addr _ _ _ ih₁ ih₂ ih₃ | MC_F _ _ _ ih₁ ih₂ ih₃ =>
    exact fun hv => .inl (only_left (ih₁ (only_left (ih₂ (only_left (ih₃ hv)
      (by intro _ h; cases h))) (by intro _ h; cases h))) (by intro _ h; cases h))
  | V_M _ ih => exact fun hv => .inl (only_left (ih hv) (by intro _ h; cases h))
  | V_gep h₁ _ h₃ _ _ _ | V_memcpy h₁ _ h₃ _ _ _ =>
    intro hv; subst hv
    obtain ⟨hj, rfl⟩ := hin _ _ (h₃.edge_of trivial)
    cases hj
    exact .inl (hbar _ _ (h₁.edge_of trivial))
  | V_memcpybar _ _ h₃ _ _ _ | MC_gep _ _ h₃ _ _ _ | AP_two _ h₃ _ _ | AP_more _ h₃ _ _ =>
    intro hv; subst hv
    obtain ⟨hj, _⟩ := hin _ _ (h₃.edge_of trivial)
    cases hj
  | V_array h₁ _ h₃ _ _ _ =>
    intro hv; subst hv
    obtain ⟨hj, rfl⟩ := hin _ _ (h₃.edge_of trivial)
    cases hj
    obtain ⟨_, hw⟩ := arrayPath_head hE h₁ rfl
    exact .inl (hbar _ _ hw)

/-- The edges of SVF's constraint graph, from source to destination: address (object to
    pointer), copy, normal and variant GEP (base to result), load (`q = *p`: `p` to `q`) and
    store (`*p = r`: `r` to `p`). -/
inductive CEdge {P O : Type} (g : Prog P O) : P ⊕ O → P ⊕ O → Prop where
  | addr {p o} : Stmt.addr p o ∈ g.stmts → CEdge g (.inr o) (.inl p)
  | copy {q p} : Stmt.copy q p ∈ g.stmts → CEdge g (.inl p) (.inl q)
  | gep {q p k} : Stmt.gep q p k ∈ g.stmts → CEdge g (.inl p) (.inl q)
  | fi {q p} : Stmt.fi q p ∈ g.stmts → CEdge g (.inl p) (.inl q)
  | load {q p} : Stmt.load q p ∈ g.stmts → CEdge g (.inl p) (.inl q)
  | store {p r} : Stmt.store p r ∈ g.stmts → CEdge g (.inl r) (.inl p)

/-- `connectVGep`'s walk from `s`: `Visit g s n d` when `n` is visited at depth `d`, over
    in-edges of every kind, at depths 0 to 7. -/
inductive Visit {P O : Type} (g : Prog P O) (s : P ⊕ O) : P ⊕ O → Nat → Prop where
  | start : Visit g s s 0
  | step {n m d} : Visit g s n d → CEdge g m n → d + 1 ≤ 7 → Visit g s m (d + 1)

/-- The nodes of the PEG: those of the constraint graph, and the dereference nodes that
    `buildBiPEGgraph` adds (`pag->addDummyValNode()`) for a store `*p = r` or a load `q = *p` whose
    pointer `p` has no address in-edge, one for each such store or load. -/
inductive PNode (P O : Type) where
  | cg (n : P ⊕ O)
  | derefStore (p r : P)
  | derefLoad (q p : P)

/-- The node that stands for `*p` at a store or a load whose own dummy node would be `dummy`: an
    object whose address `p` takes, or else the dummy. -/
inductive Deref {P O : Type} (g : Prog P O) (p : P) (dummy : PNode P O) : PNode P O → Prop where
  | obj {o} : Stmt.addr p o ∈ g.stmts → Deref g p dummy (.cg (.inr o))
  | fresh : (∀ o, Stmt.addr p o ∉ g.stmts) → Deref g p dummy dummy

/-- The edges `buildBiPEGgraph` adds, each with its reverse: address, copy and normal GEP edges
    under their labels; for a variant GEP `q = p + ?` the `gep_k` edges of `connectVGep` from every
    visited node with an address in-edge to `q`; for a store `*p = r` a copy edge from `r` into
    the node for `*p`, and for a load `q = *p` one from that node into `q`, with the address edge
    from a dummy node to `p` when there is one. -/
inductive PEdge {P O : Type} (g : Prog P O) : PSym → PNode P O → PNode P O → Prop where
  | addr {p o} : Stmt.addr p o ∈ g.stmts → PEdge g .addr (.cg (.inr o)) (.cg (.inl p))
  | addrbar {p o} : Stmt.addr p o ∈ g.stmts → PEdge g .addrbar (.cg (.inl p)) (.cg (.inr o))
  | copy {q p} : Stmt.copy q p ∈ g.stmts → PEdge g .copy (.cg (.inl p)) (.cg (.inl q))
  | copybar {q p} : Stmt.copy q p ∈ g.stmts → PEdge g .copybar (.cg (.inl q)) (.cg (.inl p))
  | gep {q p k} : Stmt.gep q p k ∈ g.stmts → PEdge g (.gep k) (.cg (.inl p)) (.cg (.inl q))
  | gepbar {q p k} : Stmt.gep q p k ∈ g.stmts → PEdge g (.gepbar k) (.cg (.inl q)) (.cg (.inl p))
  | vgep {q p n o d k} : Stmt.fi q p ∈ g.stmts → Visit g (.inl p) (.inl n) d →
      Stmt.addr n o ∈ g.stmts → k < g.size o → PEdge g (.gep k) (.cg (.inl n)) (.cg (.inl q))
  | vgepbar {q p n o d k} : Stmt.fi q p ∈ g.stmts → Visit g (.inl p) (.inl n) d →
      Stmt.addr n o ∈ g.stmts → k < g.size o → PEdge g (.gepbar k) (.cg (.inl q)) (.cg (.inl n))
  | store {p r d} : Stmt.store p r ∈ g.stmts → Deref g p (.derefStore p r) d →
      PEdge g .copy (.cg (.inl r)) d
  | storebar {p r d} : Stmt.store p r ∈ g.stmts → Deref g p (.derefStore p r) d →
      PEdge g .copybar d (.cg (.inl r))
  | load {q p d} : Stmt.load q p ∈ g.stmts → Deref g p (.derefLoad q p) d →
      PEdge g .copy d (.cg (.inl q))
  | loadbar {q p d} : Stmt.load q p ∈ g.stmts → Deref g p (.derefLoad q p) d →
      PEdge g .copybar (.cg (.inl q)) d
  | storeDummy {p r} : Stmt.store p r ∈ g.stmts → (∀ o, Stmt.addr p o ∉ g.stmts) →
      PEdge g .addr (.derefStore p r) (.cg (.inl p))
  | storeDummybar {p r} : Stmt.store p r ∈ g.stmts → (∀ o, Stmt.addr p o ∉ g.stmts) →
      PEdge g .addrbar (.cg (.inl p)) (.derefStore p r)
  | loadDummy {q p} : Stmt.load q p ∈ g.stmts → (∀ o, Stmt.addr p o ∉ g.stmts) →
      PEdge g .addr (.derefLoad q p) (.cg (.inl p))
  | loadDummybar {q p} : Stmt.load q p ∈ g.stmts → (∀ o, Stmt.addr p o ∉ g.stmts) →
      PEdge g .addrbar (.cg (.inl p)) (.derefLoad q p)

/-- The builder's edges carry terminal labels. -/
theorem PEdge.terminal {P O : Type} {g : Prog P O} {X : PSym} {u v : PNode P O}
    (h : PEdge g X u v) : X.Terminal := by
  cases h <;> exact True.intro

/-! ## The bound of the walk

`walk8Ex`: `0 = &o; 1 = 0; ...; 8 = 7; 9 = 8 + ?; 10 = &0->f1`, with `o` a two-field struct.
`walk7Ex` is the same with seven copies: `8` is replaced by `7` as the base of the variant GEP. -/

/-- Eight copies between `&o` and the variant GEP. -/
def walk8Ex : Prog Nat Unit where
  stmts := [.addr 0 (), .copy 1 0, .copy 2 1, .copy 3 2, .copy 4 3, .copy 5 4, .copy 6 5,
    .copy 7 6, .copy 8 7, .fi 9 8, .gep 10 0 1]
  size := fun _ => 2

/-- Seven copies between `&o` and the variant GEP. -/
def walk7Ex : Prog Nat Unit where
  stmts := [.addr 0 (), .copy 1 0, .copy 2 1, .copy 3 2, .copy 4 3, .copy 5 4, .copy 6 5,
    .copy 7 6, .fi 9 7, .gep 10 0 1]
  size := fun _ => 2

/-- In `walk8Ex` the walk from `8` visits `8 - d` at depth `d`, so it never reaches `0`. -/
theorem walk8_visit {n : Nat ⊕ Unit} {d : Nat} (h : Visit walk8Ex (.inl 8) n d) :
    n = .inl (8 - d) ∧ d ≤ 7 := by
  induction h with
  | start => exact ⟨rfl, by omega⟩
  | step _ he hd ih =>
    obtain ⟨rfl, _⟩ := ih
    cases he with
    | addr hs => simp [walk8Ex] at hs; omega
    | copy hs =>
      simp [walk8Ex] at hs
      refine ⟨?_, by omega⟩
      rcases hs with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ |
        ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> (congr 1; omega)
    | gep hs => simp [walk8Ex] at hs; omega
    | fi hs => simp [walk8Ex] at hs; omega
    | load hs => simp [walk8Ex] at hs
    | store hs => simp [walk8Ex] at hs

/-- No PEG edge of `walk8Ex` touches the result of the variant GEP. -/
theorem walk8_untouched :
    ∀ X u v, PEdge walk8Ex X u v → u ≠ .cg (.inl 9) ∧ v ≠ .cg (.inl 9) := by
  intro X u v h
  cases h with
  | addr hs | addrbar hs => simp [walk8Ex] at hs; simp_all
  | copy hs | copybar hs => simp [walk8Ex] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | gep hs | gepbar hs => simp [walk8Ex] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs; simp
  | vgep hs hv ha _ | vgepbar hs hv ha _ =>
    simp [walk8Ex] at hs ha
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨h₁, h₂⟩ := walk8_visit hv
    cases h₁
    omega
  | store hs _ | storebar hs _ | load hs _ | loadbar hs _ | storeDummy hs _ | storeDummybar hs _
  | loadDummy hs _ | loadDummybar hs _ => simp [walk8Ex] at hs

/-- **The walk's bound makes PEG unsound**: in `walk8Ex`, 9 and 10 may alias in the reference,
    but the PEG grammar over `buildBiPEGgraph`'s edges derives no alias between them. -/
theorem peg_walk8_unsound :
    MayAlias walk8Ex 9 10 ∧ ¬ DP (PEdge walk8Ex) .V (.cg (.inl 9)) (.cg (.inl 10)) := by
  refine ⟨?_, fun h => ?_⟩
  · have h0 : Pts walk8Ex 0 ((), 0) := .addr (by decide) (by decide)
    have h1 : Pts walk8Ex 1 ((), 0) := .copy (by decide) h0
    have h2 : Pts walk8Ex 2 ((), 0) := .copy (by decide) h1
    have h3 : Pts walk8Ex 3 ((), 0) := .copy (by decide) h2
    have h4 : Pts walk8Ex 4 ((), 0) := .copy (by decide) h3
    have h5 : Pts walk8Ex 5 ((), 0) := .copy (by decide) h4
    have h6 : Pts walk8Ex 6 ((), 0) := .copy (by decide) h5
    have h7 : Pts walk8Ex 7 ((), 0) := .copy (by decide) h6
    have h8 : Pts walk8Ex 8 ((), 0) := .copy (by decide) h7
    have h9 : Pts walk8Ex 9 ((), 1) := .fi (f := 0) (by decide) h8 (by decide)
    have h10 : Pts walk8Ex 10 ((), 1) := .gep (k := 1) (by decide) h0 (by decide)
    exact ⟨_, h9, h10⟩
  · have := isolated walk8_untouched h rfl
    simp at this

/-- **Within the bound the walk finds the object**: in `walk7Ex`, PEG derives the alias of 9 and
    10 through the `gep_1` edge that `connectVGep` adds from `0`. -/
theorem peg_walk7_alias : DP (PEdge walk7Ex) .V (.cg (.inl 9)) (.cg (.inl 10)) := by
  have v0 : Visit walk7Ex (.inl 7) (.inl 7) 0 := .start
  have v1 : Visit walk7Ex (.inl 7) (.inl 6) 1 := .step v0 (.copy (q := 7) (by decide)) (by decide)
  have v2 : Visit walk7Ex (.inl 7) (.inl 5) 2 := .step v1 (.copy (q := 6) (by decide)) (by decide)
  have v3 : Visit walk7Ex (.inl 7) (.inl 4) 3 := .step v2 (.copy (q := 5) (by decide)) (by decide)
  have v4 : Visit walk7Ex (.inl 7) (.inl 3) 4 := .step v3 (.copy (q := 4) (by decide)) (by decide)
  have v5 : Visit walk7Ex (.inl 7) (.inl 2) 5 := .step v4 (.copy (q := 3) (by decide)) (by decide)
  have v6 : Visit walk7Ex (.inl 7) (.inl 1) 6 := .step v5 (.copy (q := 2) (by decide)) (by decide)
  have v : Visit walk7Ex (.inl 7) (.inl 0) 7 := .step v6 (.copy (q := 1) (by decide)) (by decide)
  exact .V_gep (i := 1) (.edge (.vgepbar (q := 9) (p := 7) (o := ()) (by decide) v (by decide)
    (by decide))) .V_eps (.edge (.gep (q := 10) (by decide)))

/-! ## Loads and stores

`memEx`: `0 = &c; 1 = 0; 2 = 0; 3 = &o; *1 = 3; 4 = *2; 5 = 4 + ?; 6 = &3->f1`, with `c` a
one-field cell (`false`) and `o` a two-field struct (`true`). `&o` is stored through `1` and loaded
back through `2`, two copies of `&c`. `sameEx` stores and loads through `0 = &c` itself. -/

/-- A pointer stored through one copy of a cell's address and loaded through another. -/
def memEx : Prog Nat Bool where
  stmts := [.addr 0 false, .copy 1 0, .copy 2 0, .addr 3 true, .store 1 3, .load 4 2, .fi 5 4,
    .gep 6 3 1]
  size := fun b => if b then 2 else 1

/-- A pointer stored and loaded through the same pointer. -/
def sameEx : Prog Nat Bool where
  stmts := [.addr 0 false, .addr 3 true, .store 0 3, .load 4 0, .fi 5 4, .gep 6 3 1]
  size := fun b => if b then 2 else 1

/-- In `memEx` the walk from the load's result `4` visits only `4`, the load's pointer `2`, the
    cell's address `0` and the cell. -/
theorem memEx_visit {m : Nat ⊕ Bool} {d : Nat} (h : Visit memEx (.inl 4) m d) :
    m = .inl 4 ∨ m = .inl 2 ∨ m = .inl 0 ∨ m = .inr false := by
  induction h with
  | start => simp
  | step _ he _ ih =>
    cases he with
    | addr hs => simp [memEx] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    | copy hs => simp [memEx] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    | gep hs => simp [memEx] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs; simp_all
    | fi hs => simp [memEx] at hs; obtain ⟨rfl, rfl⟩ := hs; simp_all
    | load hs => simp [memEx] at hs; obtain ⟨rfl, rfl⟩ := hs; simp
    | store hs => simp [memEx] at hs; obtain ⟨rfl, rfl⟩ := hs; simp_all

/-- In `memEx` the only edge into `6 = &3->f1` is its `gep_1` edge from `3`. -/
theorem memEx_into : ∀ X u, PEdge memEx X u (.cg (.inl 6)) → X = .gep 1 ∧ u = .cg (.inl 3) := by
  intro X u h
  cases h
  all_goals first
    | (simp_all [memEx]; done)
    | (rename_i hd; cases hd)

/-- In `memEx` the only `gepbar_1` edge starts at `6`: the walk adds `gep_k` edges only from the
    cell's address, and the cell has one field. -/
theorem memEx_bar : ∀ u w, PEdge memEx (.gepbar 1) u w → u = .cg (.inl 6) := by
  intro u w h
  cases h with
  | gepbar hs => simp [memEx] at hs; obtain ⟨rfl, rfl⟩ := hs; rfl
  | vgepbar hs hv ha hk =>
    simp [memEx] at hs ha; obtain ⟨rfl, rfl⟩ := hs
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [memEx] at hk
    · have := memEx_visit hv; simp at this

/-- **PEG misses a pointer that passes through memory**: in `memEx`, 5 and 6 may alias in the
    reference, but the PEG grammar over `buildBiPEGgraph`'s edges derives no alias between them,
    although the load is two constraint edges from the variant GEP, well within the walk's bound. -/
theorem peg_load_unsound :
    MayAlias memEx 5 6 ∧ ¬ DP (PEdge memEx) .V (.cg (.inl 5)) (.cg (.inl 6)) := by
  refine ⟨?_, fun h => ?_⟩
  · have h0 : Pts memEx 0 (false, 0) := .addr (by decide) (by decide)
    have h1 : Pts memEx 1 (false, 0) := .copy (by decide) h0
    have h2 : Pts memEx 2 (false, 0) := .copy (by decide) h0
    have h3 : Pts memEx 3 (true, 0) := .addr (by decide) (by decide)
    have h4 : Pts memEx 4 (true, 0) := .load (by decide) h2 (by decide) h1 h3
    have h5 : Pts memEx 5 (true, 1) := .fi (f := 0) (by decide) h4 (by decide)
    have h6 : Pts memEx 6 (true, 1) := .gep (k := 1) (by decide) h3 (by decide)
    exact ⟨_, h5, h6⟩
  · rcases into_gep_only (fun _ _ _ he => he.terminal) memEx_into memEx_bar h rfl with h | ⟨h, _⟩
      <;> simp at h

/-- **Through the same pointer the walk finds the object**: in `sameEx` the walk follows the load
    to `0` and the store's in-edge to `3 = &o`, and PEG derives the alias of 5 and 6. -/
theorem peg_load_alias :
    MayAlias sameEx 5 6 ∧ DP (PEdge sameEx) .V (.cg (.inl 5)) (.cg (.inl 6)) := by
  refine ⟨?_, ?_⟩
  · have h0 : Pts sameEx 0 (false, 0) := .addr (by decide) (by decide)
    have h3 : Pts sameEx 3 (true, 0) := .addr (by decide) (by decide)
    have h4 : Pts sameEx 4 (true, 0) := .load (by decide) h0 (by decide) h0 h3
    have h5 : Pts sameEx 5 (true, 1) := .fi (f := 0) (by decide) h4 (by decide)
    have h6 : Pts sameEx 6 (true, 1) := .gep (k := 1) (by decide) h3 (by decide)
    exact ⟨_, h5, h6⟩
  · have v1 : Visit sameEx (.inl 4) (.inl 0) 1 :=
      .step .start (.load (q := 4) (by decide)) (by decide)
    have v2 : Visit sameEx (.inl 4) (.inl 3) 2 :=
      .step v1 (.store (p := 0) (r := 3) (by decide)) (by decide)
    exact .V_gep (i := 1)
      (.edge (.vgepbar (q := 5) (p := 4) (o := true) (by decide) v2 (by decide) (by decide)))
      .V_eps (.edge (.gep (q := 6) (by decide)))

end SvfPeg
