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
- Phase E, at the end of the file: with a `vgep` edge instead of the walk and the rooted rules of
  `SvfGrammar` over PEG's own `F` (`DV`, `PEdgeV`), `pegv_sound` derives every alias of the
  reference given PEG's own matched-label aliases; `walk8_rooted` and `memEx_rooted` derive the
  two aliases above, and `memEx_matched` shows the premise satisfiable with memory.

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
  -- phase E: the variant GEP terminal and the rooted rules' nonterminals
  | vgep | vgepbar | Fo | Fobar | Ft | Ftbar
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
  | .addr | .addrbar | .copy | .copybar | .gep _ | .gepbar _ | .vgep | .vgepbar => True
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

/-! ## Variant GEPs as grammar rules (phase E)

A replacement for the walk. The builder adds a `vgep` edge and its reverse for each variant GEP,
as `buildBigraph` does for the PAG grammar (`PEdgeV`), and the PEG grammar gets the rooted rules of
`SvfGrammar` over PEG's own `F` (`DV`):
```
V     -> ... | Ftbar Fo | Fobar Ft;
Fo    -> addr | Fo F | Fo gep_i | Fo vgep;
Fobar -> addrbar | Fbar Fobar | gepbar_i Fobar | vgepbar Fobar;
Ft    -> Fo vgep | Ft F | Ft gep_i;
Ftbar -> vgepbar Fobar | Fbar Ftbar | gepbar_i Ftbar;
```
`Fo` is the flow from an object with field labels erased and `Ft` such a flow through a variant
GEP. The PEG grammar has no `copy -> vgep`, so `Fo` passes variant GEPs itself. PEG's `F` already
passes through memory (`copy M copy`, with `M -> addr V addrbar` over the dereference nodes), so
the rules follow a pointer through stores and loads, which the walk cannot.

Results:
- `DP.toDV`: the rules only add derivations.
- `pegv_sound`: given that PEG's own rules derive the aliases of value flows without a variant GEP
  (`hm`, as in `SvfGrammar.floor_sound_loads`), the extended grammar derives every alias of the
  reference, loads and stores included. The rules leave no obligation of their own.
- `walk8_rooted`, `memEx_rooted`: the two programs PEG's walk misses are derived.

Not covered: precision (the rules relate a pointer through a variant GEP to every pointer derived
from the same object, as Andersen's analysis does), cost, and the premise `hm`, which is PEG's own
matched-label reasoning. -/

/-- The derivations of `PEGGrammar.txt` with the rooted rules: every production of `DP` and the
    rules above. -/
inductive DV {N : Type} (E : PSym → N → N → Prop) : PSym → N → N → Prop where
  | edge {X u v} : E X u v → DV E X u v
  | F_eps {u} : DV E .F u u
  | F_copy {u w v} : DV E .F u w → DV E .copy w v → DV E .F u v
  | F_copyM {u w x v} : DV E .F u w → DV E .copy w x → DV E .M x v → DV E .F u v
  | Fbar_eps {u} : DV E .Fbar u u
  | Fbar_copy {u w v} : DV E .Fbar u w → DV E .copybar w v → DV E .Fbar u v
  | Fbar_Mcopy {u w x v} : DV E .Fbar u w → DV E .M w x → DV E .copybar x v → DV E .Fbar u v
  | M_addr {u w x v} : DV E .addr u w → DV E .V w x → DV E .addrbar x v → DV E .M u v
  | V_flow {u w x v} : DV E .Fbar u w → DV E .V w x → DV E .F x v → DV E .V u v
  | V_gep {i u w x v} : DV E (.gepbar i) u w → DV E .V w x → DV E (.gep i) x v → DV E .V u v
  | V_M {u v} : DV E .M u v → DV E .V u v
  | V_eps {u} : DV E .V u u
  | V_memcpy {i u w x v} : DV E (.gepbar i) u w → DV E .Memcpy w x → DV E (.gep i) x v →
      DV E .V u v
  | V_memcpybar {i u w x v} : DV E (.gep i) u w → DV E .Memcpy w x → DV E (.gepbar i) x v →
      DV E .V u v
  | V_array {u w x v} : DV E .ArrayPath u w → DV E .V w x → DV E (.gep 0) x v → DV E .V u v
  | AP_two {u w v} : DV E (.gepbar 0) u w → DV E (.gepbar 0) w v → DV E .ArrayPath u v
  | AP_more {u w v} : DV E .ArrayPath u w → DV E (.gepbar 0) w v → DV E .ArrayPath u v
  | MC_addr {u w x v} : DV E .addrbar u w → DV E .V w x → DV E .addr x v → DV E .Memcpy u v
  | MC_gep {i u w x v} : DV E (.gep i) u w → DV E .Memcpy w x → DV E (.gepbar i) x v →
      DV E .Memcpy u v
  | MC_F {u w x v} : DV E .F u w → DV E .Memcpy w x → DV E .Fbar x v → DV E .Memcpy u v
  -- Fo -> addr | Fo F | Fo gep_i | Fo vgep
  | Fo_addr {u v} : DV E .addr u v → DV E .Fo u v
  | Fo_F {u w v} : DV E .Fo u w → DV E .F w v → DV E .Fo u v
  | Fo_gep {i u w v} : DV E .Fo u w → DV E (.gep i) w v → DV E .Fo u v
  | Fo_vgep {u w v} : DV E .Fo u w → DV E .vgep w v → DV E .Fo u v
  -- Fobar -> addrbar | Fbar Fobar | gepbar_i Fobar | vgepbar Fobar
  | Fobar_addr {u v} : DV E .addrbar u v → DV E .Fobar u v
  | Fobar_F {u w v} : DV E .Fbar u w → DV E .Fobar w v → DV E .Fobar u v
  | Fobar_gep {i u w v} : DV E (.gepbar i) u w → DV E .Fobar w v → DV E .Fobar u v
  | Fobar_vgep {u w v} : DV E .vgepbar u w → DV E .Fobar w v → DV E .Fobar u v
  -- Ft -> Fo vgep | Ft F | Ft gep_i
  | Ft_vgep {u w v} : DV E .Fo u w → DV E .vgep w v → DV E .Ft u v
  | Ft_F {u w v} : DV E .Ft u w → DV E .F w v → DV E .Ft u v
  | Ft_gep {i u w v} : DV E .Ft u w → DV E (.gep i) w v → DV E .Ft u v
  -- Ftbar -> vgepbar Fobar | Fbar Ftbar | gepbar_i Ftbar
  | Ftbar_vgep {u w v} : DV E .vgepbar u w → DV E .Fobar w v → DV E .Ftbar u v
  | Ftbar_F {u w v} : DV E .Fbar u w → DV E .Ftbar w v → DV E .Ftbar u v
  | Ftbar_gep {i u w v} : DV E (.gepbar i) u w → DV E .Ftbar w v → DV E .Ftbar u v
  -- V -> Ftbar Fo | Fobar Ft
  | V_Ft {u w v} : DV E .Ftbar u w → DV E .Fo w v → DV E .V u v
  | V_Fo {u w v} : DV E .Fobar u w → DV E .Ft w v → DV E .V u v

/-- **The rules only add derivations**: over any graph, whatever `PEGGrammar.txt` derives, the
    extended grammar derives. -/
theorem DP.toDV {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N} (h : DP E X u v) :
    DV E X u v := by
  induction h with
  | edge he => exact .edge he
  | F_eps => exact .F_eps
  | F_copy _ _ ih₁ ih₂ => exact .F_copy ih₁ ih₂
  | F_copyM _ _ _ ih₁ ih₂ ih₃ => exact .F_copyM ih₁ ih₂ ih₃
  | Fbar_eps => exact .Fbar_eps
  | Fbar_copy _ _ ih₁ ih₂ => exact .Fbar_copy ih₁ ih₂
  | Fbar_Mcopy _ _ _ ih₁ ih₂ ih₃ => exact .Fbar_Mcopy ih₁ ih₂ ih₃
  | M_addr _ _ _ ih₁ ih₂ ih₃ => exact .M_addr ih₁ ih₂ ih₃
  | V_flow _ _ _ ih₁ ih₂ ih₃ => exact .V_flow ih₁ ih₂ ih₃
  | V_gep _ _ _ ih₁ ih₂ ih₃ => exact .V_gep ih₁ ih₂ ih₃
  | V_M _ ih => exact .V_M ih
  | V_eps => exact .V_eps
  | V_memcpy _ _ _ ih₁ ih₂ ih₃ => exact .V_memcpy ih₁ ih₂ ih₃
  | V_memcpybar _ _ _ ih₁ ih₂ ih₃ => exact .V_memcpybar ih₁ ih₂ ih₃
  | V_array _ _ _ ih₁ ih₂ ih₃ => exact .V_array ih₁ ih₂ ih₃
  | AP_two _ _ ih₁ ih₂ => exact .AP_two ih₁ ih₂
  | AP_more _ _ ih₁ ih₂ => exact .AP_more ih₁ ih₂
  | MC_addr _ _ _ ih₁ ih₂ ih₃ => exact .MC_addr ih₁ ih₂ ih₃
  | MC_gep _ _ _ ih₁ ih₂ ih₃ => exact .MC_gep ih₁ ih₂ ih₃
  | MC_F _ _ _ ih₁ ih₂ ih₃ => exact .MC_F ih₁ ih₂ ih₃

/-- The edges of the builder without the walk: `buildBiPEGgraph`'s edges for addresses, copies,
    normal GEPs, stores and loads, as in `PEdge`, and for a variant GEP `q = p + ?` one `vgep` edge
    from `p` to `q` with its reverse. -/
inductive PEdgeV {P O : Type} (g : Prog P O) : PSym → PNode P O → PNode P O → Prop where
  | addr {p o} : Stmt.addr p o ∈ g.stmts → PEdgeV g .addr (.cg (.inr o)) (.cg (.inl p))
  | addrbar {p o} : Stmt.addr p o ∈ g.stmts → PEdgeV g .addrbar (.cg (.inl p)) (.cg (.inr o))
  | copy {q p} : Stmt.copy q p ∈ g.stmts → PEdgeV g .copy (.cg (.inl p)) (.cg (.inl q))
  | copybar {q p} : Stmt.copy q p ∈ g.stmts → PEdgeV g .copybar (.cg (.inl q)) (.cg (.inl p))
  | gep {q p k} : Stmt.gep q p k ∈ g.stmts → PEdgeV g (.gep k) (.cg (.inl p)) (.cg (.inl q))
  | gepbar {q p k} : Stmt.gep q p k ∈ g.stmts → PEdgeV g (.gepbar k) (.cg (.inl q)) (.cg (.inl p))
  | vgep {q p} : Stmt.fi q p ∈ g.stmts → PEdgeV g .vgep (.cg (.inl p)) (.cg (.inl q))
  | vgepbar {q p} : Stmt.fi q p ∈ g.stmts → PEdgeV g .vgepbar (.cg (.inl q)) (.cg (.inl p))
  | store {p r d} : Stmt.store p r ∈ g.stmts → Deref g p (.derefStore p r) d →
      PEdgeV g .copy (.cg (.inl r)) d
  | storebar {p r d} : Stmt.store p r ∈ g.stmts → Deref g p (.derefStore p r) d →
      PEdgeV g .copybar d (.cg (.inl r))
  | load {q p d} : Stmt.load q p ∈ g.stmts → Deref g p (.derefLoad q p) d →
      PEdgeV g .copy d (.cg (.inl q))
  | loadbar {q p d} : Stmt.load q p ∈ g.stmts → Deref g p (.derefLoad q p) d →
      PEdgeV g .copybar (.cg (.inl q)) d
  | storeDummy {p r} : Stmt.store p r ∈ g.stmts → (∀ o, Stmt.addr p o ∉ g.stmts) →
      PEdgeV g .addr (.derefStore p r) (.cg (.inl p))
  | storeDummybar {p r} : Stmt.store p r ∈ g.stmts → (∀ o, Stmt.addr p o ∉ g.stmts) →
      PEdgeV g .addrbar (.cg (.inl p)) (.derefStore p r)
  | loadDummy {q p} : Stmt.load q p ∈ g.stmts → (∀ o, Stmt.addr p o ∉ g.stmts) →
      PEdgeV g .addr (.derefLoad q p) (.cg (.inl p))
  | loadDummybar {q p} : Stmt.load q p ∈ g.stmts → (∀ o, Stmt.addr p o ∉ g.stmts) →
      PEdgeV g .addrbar (.cg (.inl p)) (.derefLoad q p)

/-- A store `*p = r` has a node for `*p` with a copy edge from `r` and an address edge to `p`,
    both ways. -/
theorem store_deref {P O : Type} {g : Prog P O} {p r : P} (hs : Stmt.store p r ∈ g.stmts) :
    ∃ d, PEdgeV g .copy (.cg (.inl r)) d ∧ PEdgeV g .copybar d (.cg (.inl r)) ∧
      PEdgeV g .addr d (.cg (.inl p)) ∧ PEdgeV g .addrbar (.cg (.inl p)) d := by
  by_cases h : ∃ o, Stmt.addr p o ∈ g.stmts
  · obtain ⟨o, ho⟩ := h
    exact ⟨_, .store hs (.obj ho), .storebar hs (.obj ho), .addr ho, .addrbar ho⟩
  · have hn : ∀ o, Stmt.addr p o ∉ g.stmts := fun o ho => h ⟨o, ho⟩
    exact ⟨_, .store hs (.fresh hn), .storebar hs (.fresh hn), .storeDummy hs hn,
      .storeDummybar hs hn⟩

/-- A load `q = *p` has a node for `*p` with a copy edge to `q` and an address edge to `p`, both
    ways. -/
theorem load_deref {P O : Type} {g : Prog P O} {q p : P} (hl : Stmt.load q p ∈ g.stmts) :
    ∃ d, PEdgeV g .copy d (.cg (.inl q)) ∧ PEdgeV g .copybar (.cg (.inl q)) d ∧
      PEdgeV g .addr d (.cg (.inl p)) ∧ PEdgeV g .addrbar (.cg (.inl p)) d := by
  by_cases h : ∃ o, Stmt.addr p o ∈ g.stmts
  · obtain ⟨o, ho⟩ := h
    exact ⟨_, .load hl (.obj ho), .loadbar hl (.obj ho), .addr ho, .addrbar ho⟩
  · have hn : ∀ o, Stmt.addr p o ∉ g.stmts := fun o ho => h ⟨o, ho⟩
    exact ⟨_, .load hl (.fresh hn), .loadbar hl (.fresh hn), .loadDummy hl hn,
      .loadDummybar hl hn⟩

/-- PEG's own matched-label aliases: `V` for every two pointers with value flows into one location
    without a variant GEP. The premise of `pegv_sound`. -/
def PegMatched {P O : Type} (g : Prog P O) : Prop :=
  ∀ p q l, FiFreeL g p l → FiFreeL g q l → DV (PEdgeV g) .V (.cg (.inl p)) (.cg (.inl q))

/-- What the extended grammar derives for one points-to fact, as `SvfGrammar.Reach`. -/
def ReachV {P O : Type} (g : Prog P O) (p : P) (l : O × Nat) : Prop :=
  DV (PEdgeV g) .Fo (.cg (.inr l.1)) (.cg (.inl p)) ∧
    DV (PEdgeV g) .Fobar (.cg (.inl p)) (.cg (.inr l.1)) ∧
    (FiFreeL g p l ∨ (DV (PEdgeV g) .Ft (.cg (.inr l.1)) (.cg (.inl p)) ∧
      DV (PEdgeV g) .Ftbar (.cg (.inl p)) (.cg (.inr l.1))))

/-- Two facts in one location give the alias. -/
theorem reachV_alias {P O : Type} {g : Prog P O} (hm : PegMatched g) {p q : P} {l : O × Nat}
    (hp : ReachV g p l) (hq : ReachV g q l) : DV (PEdgeV g) .V (.cg (.inl p)) (.cg (.inl q)) := by
  obtain ⟨_, hpob, hps⟩ := hp
  obtain ⟨hqo, _, hqs⟩ := hq
  rcases hps with hpf | ⟨_, hptb⟩
  · rcases hqs with hqf | ⟨hqt, _⟩
    · exact hm p q l hpf hqf
    · exact .V_Fo hpob hqt
  · exact .V_Ft hptb hqo

/-- Every points-to fact is reached. At a load, the flow goes from the stored value into the
    store's node for `*p'`, through `M` to the load's node for `*p`, and out to the loaded
    pointer; `M` needs the alias of `p'` and `p`, which the induction provides. -/
theorem pts_reachV {P O : Type} {g : Prog P O} (hm : PegMatched g) {p : P} {l : O × Nat}
    (h : Pts g p l) : ReachV g p l := by
  induction h with
  | addr hs hz =>
    exact ⟨.Fo_addr (.edge (.addr hs)), .Fobar_addr (.edge (.addrbar hs)), .inl (.addr hs hz)⟩
  | copy hs _ ih =>
    obtain ⟨ho, hob, hsp⟩ := ih
    have hf : DV (PEdgeV g) .F _ _ := .F_copy .F_eps (.edge (.copy hs))
    have hb : DV (PEdgeV g) .Fbar _ _ := .Fbar_copy .Fbar_eps (.edge (.copybar hs))
    exact ⟨.Fo_F ho hf, .Fobar_F hb hob,
      hsp.imp (FiFreeL.copy hs) fun ⟨ht, htb⟩ => ⟨.Ft_F ht hf, .Ftbar_F hb htb⟩⟩
  | gep hs _ hz ih =>
    obtain ⟨ho, hob, hsp⟩ := ih
    exact ⟨.Fo_gep ho (.edge (.gep hs)), .Fobar_gep (.edge (.gepbar hs)) hob,
      hsp.imp (fun hf => FiFreeL.gep hs hf hz) fun ⟨ht, htb⟩ =>
        ⟨.Ft_gep ht (.edge (.gep hs)), .Ftbar_gep (.edge (.gepbar hs)) htb⟩⟩
  | fi hs _ _ ih =>
    obtain ⟨ho, hob, _⟩ := ih
    exact ⟨.Fo_vgep ho (.edge (.vgep hs)), .Fobar_vgep (.edge (.vgepbar hs)) hob,
      .inr ⟨.Ft_vgep ho (.edge (.vgep hs)), .Ftbar_vgep (.edge (.vgepbar hs)) hob⟩⟩
  | load hl hp hst hp' _ ihp ihp' ihr =>
    have hv := reachV_alias hm ihp' ihp
    have hvb := reachV_alias hm ihp ihp'
    obtain ⟨ds, hcs, hcsb, has, hasb⟩ := store_deref hst
    obtain ⟨dl, hcl, hclb, hal, halb⟩ := load_deref hl
    have hf : DV (PEdgeV g) .F _ _ :=
      .F_copy (.F_copyM .F_eps (.edge hcs) (.M_addr (.edge has) hv (.edge halb))) (.edge hcl)
    have hb : DV (PEdgeV g) .Fbar _ _ :=
      .Fbar_Mcopy (.Fbar_copy .Fbar_eps (.edge hclb)) (.M_addr (.edge hal) hvb (.edge hasb))
        (.edge hcsb)
    obtain ⟨ho, hob, hsp⟩ := ihr
    exact ⟨.Fo_F ho hf, .Fobar_F hb hob,
      hsp.imp (FiFreeL.load hl hp hst hp') fun ⟨ht, htb⟩ => ⟨.Ft_F ht hf, .Ftbar_F hb htb⟩⟩

/-- **Without the walk, the rooted rules make PEG sound for variant GEPs**: given PEG's own
    matched-label aliases (`hm`), the extended grammar over the builder's edges with `vgep` edges
    derives every alias of the reference, through memory and at any distance. -/
theorem pegv_sound {P O : Type} {g : Prog P O} (hm : PegMatched g) {p q : P}
    (h : MayAlias g p q) : DV (PEdgeV g) .V (.cg (.inl p)) (.cg (.inl q)) := by
  obtain ⟨l, hp, hq⟩ := h
  exact reachV_alias hm (pts_reachV hm hp) (pts_reachV hm hq)

/-- **The bound is gone**: in `walk8Ex` the extended grammar derives the alias of 9 and 10, eight
    copies from `&o`. -/
theorem walk8_rooted : DV (PEdgeV walk8Ex) .V (.cg (.inl 9)) (.cg (.inl 10)) := by
  have b0 : DV (PEdgeV walk8Ex) .Fobar (.cg (.inl 0)) (.cg (.inr ())) :=
    .Fobar_addr (.edge (.addrbar (by decide)))
  have step : ∀ n, Stmt.copy (n + 1) n ∈ walk8Ex.stmts →
      DV (PEdgeV walk8Ex) .Fobar (.cg (.inl n)) (.cg (.inr ())) →
      DV (PEdgeV walk8Ex) .Fobar (.cg (.inl (n + 1))) (.cg (.inr ())) :=
    fun _ hs hb => .Fobar_F (.Fbar_copy .Fbar_eps (.edge (.copybar hs))) hb
  have b8 := step 7 (by decide) (step 6 (by decide) (step 5 (by decide) (step 4 (by decide)
    (step 3 (by decide) (step 2 (by decide) (step 1 (by decide) (step 0 (by decide) b0)))))))
  have o10 : DV (PEdgeV walk8Ex) .Fo (.cg (.inr ())) (.cg (.inl 10)) :=
    .Fo_gep (i := 1) (.Fo_addr (.edge (.addr (p := 0) (by decide))))
      (.edge (.gep (q := 10) (p := 0) (by decide)))
  exact .V_Ft (.Ftbar_vgep (.edge (.vgepbar (q := 9) (p := 8) (by decide))) b8) o10

/-- **Memory is followed**: in `memEx` the extended grammar derives the alias of 5 and 6, where
    `&o` is stored through one copy of `&c` and loaded through another. -/
theorem memEx_rooted : DV (PEdgeV memEx) .V (.cg (.inl 5)) (.cg (.inl 6)) := by
  have n1 : ∀ o, Stmt.addr 1 o ∉ memEx.stmts := by intro o; cases o <;> decide
  have n2 : ∀ o, Stmt.addr 2 o ∉ memEx.stmts := by intro o; cases o <;> decide
  have hs : Stmt.store 1 3 ∈ memEx.stmts := by decide
  have hl : Stmt.load 4 2 ∈ memEx.stmts := by decide
  have v12 : DV (PEdgeV memEx) .V (.cg (.inl 1)) (.cg (.inl 2)) :=
    .V_flow (.Fbar_copy .Fbar_eps (.edge (.copybar (q := 1) (p := 0) (by decide)))) .V_eps
      (.F_copy .F_eps (.edge (.copy (q := 2) (p := 0) (by decide))))
  have v21 : DV (PEdgeV memEx) .V (.cg (.inl 2)) (.cg (.inl 1)) :=
    .V_flow (.Fbar_copy .Fbar_eps (.edge (.copybar (q := 2) (p := 0) (by decide)))) .V_eps
      (.F_copy .F_eps (.edge (.copy (q := 1) (p := 0) (by decide))))
  have o3 : DV (PEdgeV memEx) .Fo (.cg (.inr true)) (.cg (.inl 3)) :=
    .Fo_addr (.edge (.addr (by decide)))
  have b3 : DV (PEdgeV memEx) .Fobar (.cg (.inl 3)) (.cg (.inr true)) :=
    .Fobar_addr (.edge (.addrbar (by decide)))
  have f43 : DV (PEdgeV memEx) .Fbar (.cg (.inl 4)) (.cg (.inl 3)) :=
    .Fbar_Mcopy (.Fbar_copy .Fbar_eps (.edge (.loadbar hl (.fresh n2))))
      (.M_addr (.edge (.loadDummy hl n2)) v21 (.edge (.storeDummybar hs n1)))
      (.edge (.storebar hs (.fresh n1)))
  exact .V_Ft (.Ftbar_vgep (.edge (.vgepbar (q := 5) (p := 4) (by decide))) (.Fobar_F f43 b3))
    (.Fo_gep (i := 1) o3 (.edge (.gep (by decide))))


/-- The value flows of `memEx` without a variant GEP: `&c` and its two copies, `&o` and the
    pointer loaded back, and `&o->f1`. -/
theorem memEx_fifree {p : Nat} {l : Bool × Nat} (h : FiFreeL memEx p l) :
    (l = (false, 0) ∧ (p = 0 ∨ p = 1 ∨ p = 2)) ∨ (l = (true, 0) ∧ (p = 3 ∨ p = 4)) ∨
      (l = (true, 1) ∧ p = 6) := by
  induction h with
  | addr hs _ => simp [memEx] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | copy hs _ ih =>
    simp [memEx] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ih with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
  | gep hs _ _ ih =>
    simp [memEx] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    rcases ih with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · simp at h
    · cases h; simp
    · simp at h
  | load hl _ hst _ _ ih =>
    simp [memEx] at hl hst
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨rfl, rfl⟩ := hst
    rcases ih with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
    · simp at h
    · simp
    · simp at h

/-- **The premise of `pegv_sound` is satisfiable with memory**: PEG's own rules derive the
    matched-label aliases of `memEx`, including `&o` with the pointer loaded back. -/
theorem memEx_matched : PegMatched memEx := by
  have n1 : ∀ o, Stmt.addr 1 o ∉ memEx.stmts := by intro o; cases o <;> decide
  have n2 : ∀ o, Stmt.addr 2 o ∉ memEx.stmts := by intro o; cases o <;> decide
  have hs : Stmt.store 1 3 ∈ memEx.stmts := by decide
  have hl : Stmt.load 4 2 ∈ memEx.stmts := by decide
  have fb : ∀ a, a = 0 ∨ a = 1 ∨ a = 2 → DV (PEdgeV memEx) .Fbar (.cg (.inl a)) (.cg (.inl 0)) := by
    rintro a (rfl | rfl | rfl)
    · exact .Fbar_eps
    · exact .Fbar_copy .Fbar_eps (.edge (.copybar (q := 1) (by decide)))
    · exact .Fbar_copy .Fbar_eps (.edge (.copybar (q := 2) (by decide)))
  have ff : ∀ b, b = 0 ∨ b = 1 ∨ b = 2 → DV (PEdgeV memEx) .F (.cg (.inl 0)) (.cg (.inl b)) := by
    rintro b (rfl | rfl | rfl)
    · exact .F_eps
    · exact .F_copy .F_eps (.edge (.copy (q := 1) (by decide)))
    · exact .F_copy .F_eps (.edge (.copy (q := 2) (by decide)))
  have vc : ∀ a b, (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) →
      DV (PEdgeV memEx) .V (.cg (.inl a)) (.cg (.inl b)) :=
    fun a b ha hb => .V_flow (fb a ha) .V_eps (ff b hb)
  have gb : ∀ a, a = 3 ∨ a = 4 → DV (PEdgeV memEx) .Fbar (.cg (.inl a)) (.cg (.inl 3)) := by
    rintro a (rfl | rfl)
    · exact .Fbar_eps
    · exact .Fbar_Mcopy (.Fbar_copy .Fbar_eps (.edge (.loadbar hl (.fresh n2))))
        (.M_addr (.edge (.loadDummy hl n2)) (vc 2 1 (by simp) (by simp))
          (.edge (.storeDummybar hs n1)))
        (.edge (.storebar hs (.fresh n1)))
  have gf : ∀ b, b = 3 ∨ b = 4 → DV (PEdgeV memEx) .F (.cg (.inl 3)) (.cg (.inl b)) := by
    rintro b (rfl | rfl)
    · exact .F_eps
    · exact .F_copy (.F_copyM .F_eps (.edge (.store hs (.fresh n1)))
        (.M_addr (.edge (.storeDummy hs n1)) (vc 1 2 (by simp) (by simp))
          (.edge (.loadDummybar hl n2))))
        (.edge (.load hl (.fresh n2)))
  intro p q l hp hq
  rcases memEx_fifree hp with ⟨rfl, hp'⟩ | ⟨rfl, hp'⟩ | ⟨rfl, rfl⟩ <;>
    rcases memEx_fifree hq with ⟨h, hq'⟩ | ⟨h, hq'⟩ | ⟨h, rfl⟩ <;>
    first
      | (simp at h; done)
      | exact vc p q hp' hq'
      | exact .V_flow (gb p hp') .V_eps (gf q hq')
      | exact .V_eps

/-- `memEx`'s alias follows from `pegv_sound` with the premise discharged. -/
theorem memEx_sound : DV (PEdgeV memEx) .V (.cg (.inl 5)) (.cg (.inl 6)) := by
  have h0 : Pts memEx 0 (false, 0) := .addr (by decide) (by decide)
  have h1 : Pts memEx 1 (false, 0) := .copy (by decide) h0
  have h2 : Pts memEx 2 (false, 0) := .copy (by decide) h0
  have h3 : Pts memEx 3 (true, 0) := .addr (by decide) (by decide)
  have h4 : Pts memEx 4 (true, 0) := .load (by decide) h2 (by decide) h1 h3
  have h5 : Pts memEx 5 (true, 1) := .fi (f := 0) (by decide) h4 (by decide)
  have h6 : Pts memEx 6 (true, 1) := .gep (k := 1) (by decide) h3 (by decide)
  exact pegv_sound memEx_matched ⟨_, h5, h6⟩

end SvfPeg
