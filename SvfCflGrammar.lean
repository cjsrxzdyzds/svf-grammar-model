/-
# SVF's CFL alias analysis: what the PAG grammar derives (2026-12-09)

SVF's CFL alias analysis (`cfl -grammar=PAGGrammar.txt`, with `-pocr-alias` and `-pocr-hybrid`
the same grammar under other solvers) answers `alias(p, q)` with `MayAlias` exactly when it
derives the start symbol `V` between the two nodes (`CFLAlias::alias`). This file states what
that grammar can derive, against a reference: field-sensitive inclusion-based points-to over
flattened field indices, which is what SVF's own Andersen analysis computes. The question it
serves comes from SVF-tools/SVF#1980 and #1978 (byte-offset GEPs): which CFL encoding of a GEP
whose field is not known (the "floor", field-insensitive) is sound.

What is modelled:
- `Stmt`, `Pts`, `MayAlias`: the reference. A field-insensitive statement `fi` lets its result
  point to every field of each object its base points to. That a defined access through such a
  pointer lies in some field of the same object is assumed here, not proved.
- `Edge`: the labelled graph that `AliasCFLGraphBuilder::buildBigraph` builds from the
  constraint graph, one edge per constraint edge and its reverse (`bar`) edge. A variant GEP,
  which is what the floor makes of a byte-offset GEP, is a `vgep` edge.
- `D`: the derivations of master's `svf/include/CFL/grammar/PAGGrammar.txt` (SVF-tools/SVF
  `898fda36`), production by production as written. Two readings are assumed, not modelled:
  SVF's normalizer (`CFGNormalizer`: alternatives, binarization) keeps the language, and an
  attributed production `X_i` is instantiated for every label. SVF instantiates it only for the
  labels registered while the graph is built, so `D` derives at least what SVF derives: a
  non-derivation here is one in SVF too, while a derivation here need not be.

Results:
- `V_same_path`: in a graph without loads, stores and field-0 GEPs, `V` relates only nodes with
  the same path of field labels. Field labels are matched pair by pair, never added.
- `vgep_floor_unsound`: with master's grammar, a variant GEP is a copy (`copy -> vgep`), so a
  pointer moved by it into field 1 does not alias a pointer to field 1. Making byte-offset GEPs
  variant is therefore not a sound floor for CFL with the PAG grammar as it is; it is also why
  upstream CFL misses aliases through variable offsets into structs.
- `chain_gap`: a field reached by two GEPs (`gep_1` then `gep_1`) and the same field reached by
  one (`gep_2`) do not alias, although they are the same flattened field. This is master's own
  input (no byte offset): the gap the chain sums proposed in #1978 narrow.

With `floor = true`, `D` adds rules for the variant GEP (the floor rules): `Fo`, the flow from an
object to a pointer with field labels erased; `Ft`, such a flow through a variant GEP; and
`V -> Ftbar Fo | Fobar Ft`.
- `D_mono`: the rules only add derivations; nothing master's grammar derives is lost.
- `floor_sound`: in a program without loads, every alias of the reference is derived by the
  extended grammar, or both pointers reach the same field without a variant GEP. The second case
  is master's own (matched labels, with `chain_gap`); the floor adds nothing to it.
- `floor_fixed`: the extended grammar derives the alias `vgep_floor_unsound` shows missing.

What this is not: a soundness or completeness theorem for the grammar. Loads (and so the memory
flows `F store V load` and `Memflow`, through which `Fo` also passes in SVF), the PEG grammar
(`PEGGrammar.txt`, with its own builder `buildBiPEGgraph`) and the POCR solvers' equivalence with
the plain solver are not covered. Nor is precision: `Fo` erases labels and ignores object sizes,
so the extended grammar may relate pointers the reference keeps apart; by construction, each use
of the new `V` rules relates two pointers with erased flows from a common object, one of them
through a variant GEP. Nor is cost: SVF's solvers would derive `Fo` for every object, whether or
not a variant GEP is reached from it.
-/

namespace SvfCflGrammar

/-! ## The reference: field-sensitive inclusion-based points-to -/

/-- A constraint over pointer variables `P` and objects `O`; fields are flattened indices. -/
inductive Stmt (P O : Type) where
  /-- `p = &o` -/
  | addr (p : P) (o : O)
  /-- `q = p` -/
  | copy (q p : P)
  /-- `q = &p->field k`: field `k` further on, in flattened indices -/
  | gep (q p : P) (k : Nat)
  /-- `q = p + an unknown offset` inside the same object: every field (the floor) -/
  | fi (q p : P)
  /-- `q = *p` -/
  | load (q p : P)
  /-- `*p = q` -/
  | store (p q : P)
  deriving DecidableEq

/-- A program: its constraints, and the number of flattened fields of each object. -/
structure Prog (P O : Type) where
  stmts : List (Stmt P O)
  size : O → Nat

/-- The least solution: `Pts g p (o, f)` when `p` may point to field `f` of `o`. A load reads what
    any store wrote through a pointer to the same location. -/
inductive Pts {P O : Type} (g : Prog P O) : P → O × Nat → Prop where
  | addr {p o} : Stmt.addr p o ∈ g.stmts → 0 < g.size o → Pts g p (o, 0)
  | copy {q p l} : Stmt.copy q p ∈ g.stmts → Pts g p l → Pts g q l
  | gep {q p k o f} : Stmt.gep q p k ∈ g.stmts → Pts g p (o, f) → f + k < g.size o →
      Pts g q (o, f + k)
  | fi {q p o f f'} : Stmt.fi q p ∈ g.stmts → Pts g p (o, f) → f' < g.size o → Pts g q (o, f')
  | load {q p p' r l l'} : Stmt.load q p ∈ g.stmts → Pts g p l → Stmt.store p' r ∈ g.stmts →
      Pts g p' l → Pts g r l' → Pts g q l'

/-- Two pointers may alias when they may point to the same field of the same object. -/
def MayAlias {P O : Type} (g : Prog P O) (p q : P) : Prop :=
  ∃ l, Pts g p l ∧ Pts g q l

/-! ## The CFL graph and the PAG grammar -/

/-- The symbols of `PAGGrammar.txt`: terminals (edge kinds and their reverses, GEPs with their
    field label) and nonterminals. -/
inductive Sym where
  | addr | addrbar | copy | copybar | store | storebar | load | loadbar
  | gep (i : Nat) | gepbar (i : Nat) | vgep | vgepbar
  | F | Fbar | V | Memflow | Memflowbar | gepbarpath
  /-- The floor rules: object-rooted flows with field labels erased (`Fo`), and those that
      pass a variant GEP (`Ft`), with their reverses. -/
  | Fo | Fobar | Ft | Ftbar
  deriving DecidableEq

/-- The edges `buildBigraph` adds: nodes are pointers (`.inl`) and objects (`.inr`). An address
    edge runs from the object to the pointer, a store edge from the stored value to the pointer
    (`*p = q`: `q -> p`), a load edge from the pointer to the loaded value; each has its reverse. -/
inductive Edge {P O : Type} (g : Prog P O) : Sym → P ⊕ O → P ⊕ O → Prop where
  | addr {p o} : Stmt.addr p o ∈ g.stmts → Edge g .addr (.inr o) (.inl p)
  | addrbar {p o} : Stmt.addr p o ∈ g.stmts → Edge g .addrbar (.inl p) (.inr o)
  | copy {q p} : Stmt.copy q p ∈ g.stmts → Edge g .copy (.inl p) (.inl q)
  | copybar {q p} : Stmt.copy q p ∈ g.stmts → Edge g .copybar (.inl q) (.inl p)
  | gep {q p k} : Stmt.gep q p k ∈ g.stmts → Edge g (.gep k) (.inl p) (.inl q)
  | gepbar {q p k} : Stmt.gep q p k ∈ g.stmts → Edge g (.gepbar k) (.inl q) (.inl p)
  | vgep {q p} : Stmt.fi q p ∈ g.stmts → Edge g .vgep (.inl p) (.inl q)
  | vgepbar {q p} : Stmt.fi q p ∈ g.stmts → Edge g .vgepbar (.inl q) (.inl p)
  | load {q p} : Stmt.load q p ∈ g.stmts → Edge g .load (.inl p) (.inl q)
  | loadbar {q p} : Stmt.load q p ∈ g.stmts → Edge g .loadbar (.inl q) (.inl p)
  | store {p q} : Stmt.store p q ∈ g.stmts → Edge g .store (.inl q) (.inl p)
  | storebar {p q} : Stmt.store p q ∈ g.stmts → Edge g .storebar (.inl p) (.inl q)

/-- The derivations of `PAGGrammar.txt` over a graph `E`, one constructor per alternative, in the
    file's order. `_i` ranges over every label (see the header). With `floor = false` this is
    master's grammar; `floor = true` adds the floor rules (the last constructors), which
    take `hx : floor = true`. -/
inductive D {N : Type} (E : Sym → N → N → Prop) (floor : Bool) : Sym → N → N → Prop where
  | edge {X u v} : E X u v → D E floor X u v
  -- F -> epsilon | F copy | addr Memflow | F store V load | store Memflow load | F F
  | F_eps {u} : D E floor .F u u
  | F_copy {u w v} : D E floor .F u w → D E floor .copy w v → D E floor .F u v
  | F_addr {u w v} : D E floor .addr u w → D E floor .Memflow w v → D E floor .F u v
  | F_store {u w₁ w₂ w₃ v} : D E floor .F u w₁ → D E floor .store w₁ w₂ → D E floor .V w₂ w₃ → D E floor .load w₃ v →
      D E floor .F u v
  | F_mem {u w₁ w₂ v} : D E floor .store u w₁ → D E floor .Memflow w₁ w₂ → D E floor .load w₂ v → D E floor .F u v
  | F_FF {u w v} : D E floor .F u w → D E floor .F w v → D E floor .F u v
  -- Fbar -> epsilon | copybar Fbar | Memflowbar addrbar | loadbar V storebar Fbar
  --       | loadbar Memflowbar storebar
  | Fbar_eps {u} : D E floor .Fbar u u
  | Fbar_copy {u w v} : D E floor .copybar u w → D E floor .Fbar w v → D E floor .Fbar u v
  | Fbar_addr {u w v} : D E floor .Memflowbar u w → D E floor .addrbar w v → D E floor .Fbar u v
  | Fbar_load {u w₁ w₂ w₃ v} : D E floor .loadbar u w₁ → D E floor .V w₁ w₂ → D E floor .storebar w₂ w₃ →
      D E floor .Fbar w₃ v → D E floor .Fbar u v
  | Fbar_mem {u w₁ w₂ v} : D E floor .loadbar u w₁ → D E floor .Memflowbar w₁ w₂ → D E floor .storebar w₂ v →
      D E floor .Fbar u v
  -- V -> Fbar V F | addrbar addr | gepbar_i V gep_i | gepbarpath V gep_0 | gepbar_i F gep_i
  --    | gepbar_i Fbar gep_i
  | V_flow {u w₁ w₂ v} : D E floor .Fbar u w₁ → D E floor .V w₁ w₂ → D E floor .F w₂ v → D E floor .V u v
  | V_addr {u w v} : D E floor .addrbar u w → D E floor .addr w v → D E floor .V u v
  | V_gep {i u w₁ w₂ v} : D E floor (.gepbar i) u w₁ → D E floor .V w₁ w₂ → D E floor (.gep i) w₂ v → D E floor .V u v
  | V_path {u w₁ w₂ v} : D E floor .gepbarpath u w₁ → D E floor .V w₁ w₂ → D E floor (.gep 0) w₂ v → D E floor .V u v
  | V_gepF {i u w₁ w₂ v} : D E floor (.gepbar i) u w₁ → D E floor .F w₁ w₂ → D E floor (.gep i) w₂ v → D E floor .V u v
  | V_gepFbar {i u w₁ w₂ v} : D E floor (.gepbar i) u w₁ → D E floor .Fbar w₁ w₂ → D E floor (.gep i) w₂ v →
      D E floor .V u v
  -- copy -> vgep; copybar -> vgepbar
  | copy_vgep {u v} : D E floor .vgep u v → D E floor .copy u v
  | copybar_vgep {u v} : D E floor .vgepbar u v → D E floor .copybar u v
  -- gep_1 -> gep_0 F vgep | gep_0 F gep_1
  | gep1_vgep {u w₁ w₂ v} : D E floor (.gep 0) u w₁ → D E floor .F w₁ w₂ → D E floor .vgep w₂ v → D E floor (.gep 1) u v
  | gep1_gep {u w₁ w₂ v} : D E floor (.gep 0) u w₁ → D E floor .F w₁ w₂ → D E floor (.gep 1) w₂ v →
      D E floor (.gep 1) u v
  -- gepbar_1 -> gepbar_1 Fbar gepbar_0 | vgepbar Fbar gepbar_0
  | gepbar1_gep {u w₁ w₂ v} : D E floor (.gepbar 1) u w₁ → D E floor .Fbar w₁ w₂ → D E floor (.gepbar 0) w₂ v →
      D E floor (.gepbar 1) u v
  | gepbar1_vgep {u w₁ w₂ v} : D E floor .vgepbar u w₁ → D E floor .Fbar w₁ w₂ → D E floor (.gepbar 0) w₂ v →
      D E floor (.gepbar 1) u v
  -- gepbarpath -> gepbar_0 gepbar_0 | gepbarpath gepbar_0
  | path_two {u w v} : D E floor (.gepbar 0) u w → D E floor (.gepbar 0) w v → D E floor .gepbarpath u v
  | path_more {u w v} : D E floor .gepbarpath u w → D E floor (.gepbar 0) w v → D E floor .gepbarpath u v
  -- Memflow -> load store | Fbar Memflow | F Memflow Fbar | gep_i Memflow gepbar_i
  --          | gepbar_i Memflow gep_i
  | M_ls {u w v} : D E floor .load u w → D E floor .store w v → D E floor .Memflow u v
  | M_Fbar {u w v} : D E floor .Fbar u w → D E floor .Memflow w v → D E floor .Memflow u v
  | M_F {u w₁ w₂ v} : D E floor .F u w₁ → D E floor .Memflow w₁ w₂ → D E floor .Fbar w₂ v → D E floor .Memflow u v
  | M_gep {i u w₁ w₂ v} : D E floor (.gep i) u w₁ → D E floor .Memflow w₁ w₂ → D E floor (.gepbar i) w₂ v →
      D E floor .Memflow u v
  | M_gepbar {i u w₁ w₂ v} : D E floor (.gepbar i) u w₁ → D E floor .Memflow w₁ w₂ → D E floor (.gep i) w₂ v →
      D E floor .Memflow u v
  -- Memflowbar -> storebar loadbar | Memflowbar F | F Memflowbar Fbar
  --             | gep_i Memflowbar gepbar_i | gepbar_i Memflowbar gep_i
  | Mb_sl {u w v} : D E floor .storebar u w → D E floor .loadbar w v → D E floor .Memflowbar u v
  | Mb_F {u w v} : D E floor .Memflowbar u w → D E floor .F w v → D E floor .Memflowbar u v
  | Mb_FF {u w₁ w₂ v} : D E floor .F u w₁ → D E floor .Memflowbar w₁ w₂ → D E floor .Fbar w₂ v →
      D E floor .Memflowbar u v
  | Mb_gep {i u w₁ w₂ v} : D E floor (.gep i) u w₁ → D E floor .Memflowbar w₁ w₂ → D E floor (.gepbar i) w₂ v →
      D E floor .Memflowbar u v
  | Mb_gepbar {i u w₁ w₂ v} : D E floor (.gepbar i) u w₁ → D E floor .Memflowbar w₁ w₂ →
      D E floor (.gep i) w₂ v → D E floor .Memflowbar u v
  -- The floor rules (not in master's grammar):
  -- Fo -> addr | Fo F | Fo gep_i;  Fobar -> addrbar | Fbar Fobar | gepbar_i Fobar
  -- Ft -> Fo vgep | Ft F | Ft gep_i;  Ftbar -> vgepbar Fobar | Fbar Ftbar | gepbar_i Ftbar
  -- V -> Ftbar Fo | Fobar Ft
  | Fo_addr {u v} (hx : floor = true) : D E floor .addr u v → D E floor .Fo u v
  | Fo_F {u w v} (hx : floor = true) : D E floor .Fo u w → D E floor .F w v → D E floor .Fo u v
  | Fo_gep {i u w v} (hx : floor = true) : D E floor .Fo u w → D E floor (.gep i) w v →
      D E floor .Fo u v
  | Fobar_addr {u v} (hx : floor = true) : D E floor .addrbar u v → D E floor .Fobar u v
  | Fobar_F {u w v} (hx : floor = true) : D E floor .Fbar u w → D E floor .Fobar w v →
      D E floor .Fobar u v
  | Fobar_gep {i u w v} (hx : floor = true) : D E floor (.gepbar i) u w → D E floor .Fobar w v →
      D E floor .Fobar u v
  | Ft_vgep {u w v} (hx : floor = true) : D E floor .Fo u w → D E floor .vgep w v →
      D E floor .Ft u v
  | Ft_F {u w v} (hx : floor = true) : D E floor .Ft u w → D E floor .F w v → D E floor .Ft u v
  | Ft_gep {i u w v} (hx : floor = true) : D E floor .Ft u w → D E floor (.gep i) w v →
      D E floor .Ft u v
  | Ftbar_vgep {u w v} (hx : floor = true) : D E floor .vgepbar u w → D E floor .Fobar w v →
      D E floor .Ftbar u v
  | Ftbar_F {u w v} (hx : floor = true) : D E floor .Fbar u w → D E floor .Ftbar w v →
      D E floor .Ftbar u v
  | Ftbar_gep {i u w v} (hx : floor = true) : D E floor (.gepbar i) u w → D E floor .Ftbar w v →
      D E floor .Ftbar u v
  | V_Ft {u w v} (hx : floor = true) : D E floor .Ftbar u w → D E floor .Fo w v →
      D E floor .V u v
  | V_Fo {u w v} (hx : floor = true) : D E floor .Fobar u w → D E floor .Ft w v →
      D E floor .V u v

/-! ## Field labels are matched, not added -/

/-- What an edge of each kind says about the field paths of its ends, in a graph without loads,
    stores and field-0 GEPs: a GEP appends its label, every other edge keeps the path. The
    excluded kinds, and the nonterminals that only they produce, hold nowhere. -/
def Resp {N : Type} (path : N → List Nat) : Sym → N → N → Prop
  | .store, _, _ | .storebar, _, _ | .load, _, _ | .loadbar, _, _ => False
  | .Memflow, _, _ | .Memflowbar, _, _ | .gepbarpath, _, _ => False
  | .Fo, _, _ | .Fobar, _, _ | .Ft, _, _ | .Ftbar, _, _ => False
  | .gep i, u, v => i ≠ 0 ∧ path v = path u ++ [i]
  | .gepbar i, u, v => i ≠ 0 ∧ path u = path v ++ [i]
  | .addr, u, v | .addrbar, u, v | .copy, u, v | .copybar, u, v => path u = path v
  | .vgep, u, v | .vgepbar, u, v | .F, u, v | .Fbar, u, v | .V, u, v => path u = path v

/-- **Every derivation keeps the field paths** when every edge does. -/
theorem D_resp {N : Type} {E : Sym → N → N → Prop} (path : N → List Nat)
    (hE : ∀ X u v, E X u v → Resp path X u v) {X : Sym} {u v : N} (h : D E false X u v) :
    Resp path X u v := by
  induction h with
  | edge he => exact hE _ _ _ he
  | F_eps | Fbar_eps => simp only [Resp]
  | F_copy _ _ ih₁ ih₂ | F_FF _ _ ih₁ ih₂ | Fbar_copy _ _ ih₁ ih₂ =>
    simp only [Resp] at *; exact ih₁.trans ih₂
  | V_flow _ _ _ ih₁ ih₂ ih₃ =>
    simp only [Resp] at *; exact ih₁.trans (ih₂.trans ih₃)
  | V_addr _ _ ih₁ ih₂ => simp only [Resp] at *; exact ih₁.trans ih₂
  | V_gep _ _ _ ih₁ ih₂ ih₃ | V_gepF _ _ _ ih₁ ih₂ ih₃ | V_gepFbar _ _ _ ih₁ ih₂ ih₃ =>
    simp only [Resp] at *
    rw [ih₁.2, ih₃.2, ih₂]
  | copy_vgep _ ih | copybar_vgep _ ih => simp only [Resp] at *; exact ih
  | F_addr _ _ _ ih | M_Fbar _ _ _ ih | Mb_F _ _ ih _ | Fbar_addr _ _ ih _ =>
    simp only [Resp] at ih
  | F_store _ _ _ _ _ ih | F_mem _ _ _ ih _ _ | Fbar_load _ _ _ _ ih _ _ _ | Fbar_mem _ _ _ ih _ _
  | V_path _ _ _ ih _ _ | M_ls _ _ ih _ | M_F _ _ _ _ ih _ | M_gep _ _ _ _ ih _
  | M_gepbar _ _ _ _ ih _ | Mb_sl _ _ ih _ | Mb_FF _ _ _ _ ih _ | Mb_gep _ _ _ _ ih _
  | Mb_gepbar _ _ _ _ ih _ | path_more _ _ ih _ =>
    simp only [Resp] at ih
  | path_two _ _ ih _ | gep1_vgep _ _ _ ih _ _ | gep1_gep _ _ _ ih _ _
  | gepbar1_gep _ _ _ _ _ ih | gepbar1_vgep _ _ _ _ _ ih =>
    simp only [Resp] at ih; exact absurd rfl ih.1
  | Fo_addr hx | Fo_F hx | Fo_gep hx | Fobar_addr hx | Fobar_F hx | Fobar_gep hx | Ft_vgep hx
  | Ft_F hx | Ft_gep hx | Ftbar_vgep hx | Ftbar_F hx | Ftbar_gep hx | V_Ft hx | V_Fo hx =>
    cases hx

/-- **`V` relates only nodes with the same field path** in a graph without loads, stores and
    field-0 GEPs: `gepbar_i V gep_i` matches labels pair by pair, and no production adds two
    labels into one. -/
theorem V_same_path {N : Type} {E : Sym → N → N → Prop} (path : N → List Nat)
    (hE : ∀ X u v, E X u v → Resp path X u v) {u v : N} (h : D E false .V u v) :
    path u = path v :=
  D_resp path hE h

/-- What each statement's edges must satisfy for `Resp`: no loads or stores, GEPs with a
    non-zero label that append it, and every other statement keeping the path. -/
def StmtResp {P O : Type} (path : P ⊕ O → List Nat) : Stmt P O → Prop
  | .addr p o => path (.inl p) = path (.inr o)
  | .copy q p | .fi q p => path (.inl q) = path (.inl p)
  | .gep q p k => k ≠ 0 ∧ path (.inl q) = path (.inl p) ++ [k]
  | .load _ _ | .store _ _ => False

instance {P O : Type} (path : P ⊕ O → List Nat) (s : Stmt P O) :
    Decidable (StmtResp path s) := by
  cases s <;> simp only [StmtResp] <;> infer_instance

/-- The edges of a program respect a labelling when each statement does. -/
theorem edge_resp {P O : Type} {g : Prog P O} (path : P ⊕ O → List Nat)
    (hs : ∀ s ∈ g.stmts, StmtResp path s) : ∀ X u v, Edge g X u v → Resp path X u v := by
  intro X u v h
  cases h with
  | addr hm | addrbar hm =>
    have := hs _ hm; simp only [StmtResp] at this; simp only [Resp]; first | exact this | exact this.symm
  | copy hm | copybar hm | vgep hm | vgepbar hm =>
    have := hs _ hm; simp only [StmtResp] at this; simp only [Resp]; first | exact this.symm | exact this
  | gep hm | gepbar hm =>
    have := hs _ hm; simp only [StmtResp] at this; simp only [Resp]; exact this
  | load hm | loadbar hm | store hm | storebar hm =>
    have := hs _ hm; simp only [StmtResp] at this

/-! ## The floor as a variant GEP: unsound in CFL -/

/-- `struct S { int *x; int *y; } s; a = &s; q = (char *)a + 8; r = &a->y;` with the byte GEP
    at the floor (`fi`): pointers `a = 0`, `q = 1`, `r = 2`; `s` has two fields. -/
def floorEx : Prog (Fin 3) Unit where
  stmts := [.addr 0 (), .fi 1 0, .gep 2 0 1]
  size := fun _ => 2

/-- The field paths of `floorEx`: `r` is field 1 of `a`; `q`, a copy for the grammar, is not. -/
def floorPath : Fin 3 ⊕ Unit → List Nat
  | .inl 2 => [1]
  | _ => []

/-- **A variant GEP is not a sound floor for CFL with master's PAG grammar.** The reference has
    `q` and `r` both point to field 1 of `s`; the grammar reads the variant GEP as a copy
    (`copy -> vgep`), keeps `q` at field 0, and does not derive `V q r`. -/
theorem vgep_floor_unsound :
    MayAlias floorEx 1 2 ∧ ¬ D (Edge floorEx) false .V (.inl 1) (.inl 2) := by
  have ha : Pts floorEx 0 ((), 0) := Pts.addr (p := 0) (o := ()) (by decide) (by decide)
  refine ⟨⟨((), 1), ?_, ?_⟩, ?_⟩
  · exact Pts.fi (q := 1) (p := 0) (o := ()) (f := 0) (f' := 1) (by decide) ha (by decide)
  · exact Pts.gep (q := 2) (p := 0) (k := 1) (o := ()) (f := 0) (by decide) ha (by decide)
  · intro h
    have := V_same_path floorPath (edge_resp floorPath (by decide)) h
    simp [floorPath] at this

/-! ## Chains of GEPs on master's own input -/

/-- `struct In { int *a; int *b; }; struct Out { int *x; struct In in; } g;` with flattened
    fields `x = 0`, `in.a = 1`, `in.b = 2`: `a = &g`, `p = &a->in` (`gep_1`), `r = &p->b`
    (`gep_1`), and `s = &g.in.b` as one constant GEP (`gep_2`, as Clang emits it for a global).
    Pointers `a = 0`, `p = 1`, `r = 2`, `s = 3`. -/
def chainEx : Prog (Fin 4) Unit where
  stmts := [.addr 0 (), .gep 1 0 1, .gep 2 1 1, .gep 3 0 2]
  size := fun _ => 3

def chainPath : Fin 4 ⊕ Unit → List Nat
  | .inl 1 => [1]
  | .inl 2 => [1, 1]
  | .inl 3 => [2]
  | _ => []

/-- **Two GEPs to a field do not meet one GEP to the same field.** In the reference `r` and `s`
    both point to field 2 of `g`; the grammar matches `gepbar_1 gepbar_1` against `gep_2` label
    by label and does not derive `V r s`. -/
theorem chain_gap :
    MayAlias chainEx 2 3 ∧ ¬ D (Edge chainEx) false .V (.inl 2) (.inl 3) := by
  have ha : Pts chainEx 0 ((), 0) := Pts.addr (p := 0) (o := ()) (by decide) (by decide)
  have hp : Pts chainEx 1 ((), 1) :=
    Pts.gep (q := 1) (p := 0) (k := 1) (o := ()) (f := 0) (by decide) ha (by decide)
  refine ⟨⟨((), 2), ?_, ?_⟩, ?_⟩
  · exact Pts.gep (q := 2) (p := 1) (k := 1) (o := ()) (f := 1) (by decide) hp (by decide)
  · exact Pts.gep (q := 3) (p := 0) (k := 2) (o := ()) (f := 0) (by decide) ha (by decide)
  · intro h
    have := V_same_path chainPath (edge_resp chainPath (by decide)) h
    simp [chainPath] at this

/-! ## The floor rules: a sound reading of the variant GEP

`Fo` is the flow from an object to a pointer with field labels erased; `Ft` is such a flow that
passes a variant GEP, after which the pointer may point to any field of the object. The rule
`V -> Ftbar Fo | Fobar Ft` makes every pointer derived from the object alias every pointer reached
through a variant GEP from it: the object becomes field-insensitive for CFL, as the floor makes it
for Andersen's analysis. -/

/-- **The floor rules only add derivations**: every alias master's grammar derives, the extended
    grammar derives too. -/
theorem D_mono {N : Type} {E : Sym → N → N → Prop} {X : Sym} {u v : N} (h : D E false X u v) :
    D E true X u v := by
  induction h with
  | edge he => exact .edge he
  | F_eps => exact .F_eps
  | F_copy _ _ ih₁ ih₂ => exact .F_copy ih₁ ih₂
  | F_addr _ _ ih₁ ih₂ => exact .F_addr ih₁ ih₂
  | F_store _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .F_store ih₁ ih₂ ih₃ ih₄
  | F_mem _ _ _ ih₁ ih₂ ih₃ => exact .F_mem ih₁ ih₂ ih₃
  | F_FF _ _ ih₁ ih₂ => exact .F_FF ih₁ ih₂
  | Fbar_eps => exact .Fbar_eps
  | Fbar_copy _ _ ih₁ ih₂ => exact .Fbar_copy ih₁ ih₂
  | Fbar_addr _ _ ih₁ ih₂ => exact .Fbar_addr ih₁ ih₂
  | Fbar_load _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .Fbar_load ih₁ ih₂ ih₃ ih₄
  | Fbar_mem _ _ _ ih₁ ih₂ ih₃ => exact .Fbar_mem ih₁ ih₂ ih₃
  | V_flow _ _ _ ih₁ ih₂ ih₃ => exact .V_flow ih₁ ih₂ ih₃
  | V_addr _ _ ih₁ ih₂ => exact .V_addr ih₁ ih₂
  | V_gep _ _ _ ih₁ ih₂ ih₃ => exact .V_gep ih₁ ih₂ ih₃
  | V_path _ _ _ ih₁ ih₂ ih₃ => exact .V_path ih₁ ih₂ ih₃
  | V_gepF _ _ _ ih₁ ih₂ ih₃ => exact .V_gepF ih₁ ih₂ ih₃
  | V_gepFbar _ _ _ ih₁ ih₂ ih₃ => exact .V_gepFbar ih₁ ih₂ ih₃
  | copy_vgep _ ih => exact .copy_vgep ih
  | copybar_vgep _ ih => exact .copybar_vgep ih
  | gep1_vgep _ _ _ ih₁ ih₂ ih₃ => exact .gep1_vgep ih₁ ih₂ ih₃
  | gep1_gep _ _ _ ih₁ ih₂ ih₃ => exact .gep1_gep ih₁ ih₂ ih₃
  | gepbar1_gep _ _ _ ih₁ ih₂ ih₃ => exact .gepbar1_gep ih₁ ih₂ ih₃
  | gepbar1_vgep _ _ _ ih₁ ih₂ ih₃ => exact .gepbar1_vgep ih₁ ih₂ ih₃
  | path_two _ _ ih₁ ih₂ => exact .path_two ih₁ ih₂
  | path_more _ _ ih₁ ih₂ => exact .path_more ih₁ ih₂
  | M_ls _ _ ih₁ ih₂ => exact .M_ls ih₁ ih₂
  | M_Fbar _ _ ih₁ ih₂ => exact .M_Fbar ih₁ ih₂
  | M_F _ _ _ ih₁ ih₂ ih₃ => exact .M_F ih₁ ih₂ ih₃
  | M_gep _ _ _ ih₁ ih₂ ih₃ => exact .M_gep ih₁ ih₂ ih₃
  | M_gepbar _ _ _ ih₁ ih₂ ih₃ => exact .M_gepbar ih₁ ih₂ ih₃
  | Mb_sl _ _ ih₁ ih₂ => exact .Mb_sl ih₁ ih₂
  | Mb_F _ _ ih₁ ih₂ => exact .Mb_F ih₁ ih₂
  | Mb_FF _ _ _ ih₁ ih₂ ih₃ => exact .Mb_FF ih₁ ih₂ ih₃
  | Mb_gep _ _ _ ih₁ ih₂ ih₃ => exact .Mb_gep ih₁ ih₂ ih₃
  | Mb_gepbar _ _ _ ih₁ ih₂ ih₃ => exact .Mb_gepbar ih₁ ih₂ ih₃
  | Fo_addr hx | Fo_F hx | Fo_gep hx | Fobar_addr hx | Fobar_F hx | Fobar_gep hx | Ft_vgep hx
  | Ft_F hx | Ft_gep hx | Ftbar_vgep hx | Ftbar_F hx | Ftbar_gep hx | V_Ft hx | V_Fo hx =>
    cases hx

/-- A program without loads; stores may occur (they do not change `Pts` without loads). -/
def NoLoad {P O : Type} (g : Prog P O) : Prop := ∀ q p, Stmt.load q p ∉ g.stmts

/-- The points-to facts derived without a field-insensitive statement: the part of `Pts` that
    master's grammar is meant to handle with matched field labels. -/
inductive FiFree {P O : Type} (g : Prog P O) : P → O × Nat → Prop where
  | addr {p o} : Stmt.addr p o ∈ g.stmts → 0 < g.size o → FiFree g p (o, 0)
  | copy {q p l} : Stmt.copy q p ∈ g.stmts → FiFree g p l → FiFree g q l
  | gep {q p k o f} : Stmt.gep q p k ∈ g.stmts → FiFree g p (o, f) → f + k < g.size o →
      FiFree g q (o, f + k)

/-- Every points-to fact has an erased flow from its object. -/
theorem pts_fo {P O : Type} {g : Prog P O} (hm : NoLoad g) {p : P} {l : O × Nat}
    (h : Pts g p l) : D (Edge g) true .Fo (.inr l.1) (.inl p) := by
  induction h with
  | addr hs => exact .Fo_addr rfl (.edge (.addr hs))
  | copy hs _ ih => exact .Fo_F rfl ih (.F_copy .F_eps (.edge (.copy hs)))
  | gep hs _ _ ih => exact .Fo_gep rfl ih (.edge (.gep hs))
  | fi hs _ _ ih => exact .Fo_F rfl ih (.F_copy .F_eps (.copy_vgep (.edge (.vgep hs))))
  | load hs => exact absurd hs (hm _ _)

/-- The same flow, reversed. -/
theorem pts_fobar {P O : Type} {g : Prog P O} (hm : NoLoad g) {p : P} {l : O × Nat}
    (h : Pts g p l) : D (Edge g) true .Fobar (.inl p) (.inr l.1) := by
  induction h with
  | addr hs => exact .Fobar_addr rfl (.edge (.addrbar hs))
  | copy hs _ ih => exact .Fobar_F rfl (.Fbar_copy (.edge (.copybar hs)) .Fbar_eps) ih
  | gep hs _ _ ih => exact .Fobar_gep rfl (.edge (.gepbar hs)) ih
  | fi hs _ _ ih =>
    exact .Fobar_F rfl (.Fbar_copy (.copybar_vgep (.edge (.vgepbar hs))) .Fbar_eps) ih
  | load hs => exact absurd hs (hm _ _)

/-- Every points-to fact is derived without a field-insensitive statement, or its object reaches
    the pointer through a variant GEP (`Ft`, and `Ftbar` back). -/
theorem pts_split {P O : Type} {g : Prog P O} (hm : NoLoad g) {p : P} {l : O × Nat}
    (h : Pts g p l) :
    FiFree g p l ∨
      (D (Edge g) true .Ft (.inr l.1) (.inl p) ∧ D (Edge g) true .Ftbar (.inl p) (.inr l.1)) := by
  induction h with
  | addr hs hz => exact .inl (.addr hs hz)
  | copy hs _ ih =>
    exact ih.imp (FiFree.copy hs) fun ⟨ht, hb⟩ =>
      ⟨.Ft_F rfl ht (.F_copy .F_eps (.edge (.copy hs))),
        .Ftbar_F rfl (.Fbar_copy (.edge (.copybar hs)) .Fbar_eps) hb⟩
  | gep hs _ hz ih =>
    exact ih.imp (fun hf => FiFree.gep hs hf hz) fun ⟨ht, hb⟩ =>
      ⟨.Ft_gep rfl ht (.edge (.gep hs)), .Ftbar_gep rfl (.edge (.gepbar hs)) hb⟩
  | fi hs hp _ _ =>
    have ho := pts_fo hm hp
    have hb := pts_fobar hm hp
    exact .inr ⟨.Ft_vgep rfl ho (.edge (.vgep hs)), .Ftbar_vgep rfl (.edge (.vgepbar hs)) hb⟩
  | load hs => exact absurd hs (hm _ _)

/-- **The floor rules derive every alias that needs a field-insensitive statement**, in a
    program without loads: an alias of the reference is derived by the extended grammar, or both
    pointers reach the same field without a variant GEP. The second case is master's own (matched
    field labels, with the gap `chain_gap`); the floor adds no new case to
    it. -/
theorem floor_sound {P O : Type} {g : Prog P O} (hm : NoLoad g) {p q : P}
    (h : MayAlias g p q) :
    D (Edge g) true .V (.inl p) (.inl q) ∨ ∃ l, FiFree g p l ∧ FiFree g q l := by
  obtain ⟨l, hp, hq⟩ := h
  rcases pts_split hm hp with hp' | ⟨_, hpb⟩
  · rcases pts_split hm hq with hq' | ⟨hqt, _⟩
    · exact .inr ⟨l, hp', hq'⟩
    · exact .inl (.V_Fo rfl (pts_fobar hm hp) hqt)
  · exact .inl (.V_Ft rfl hpb (pts_fo hm hq))

/-- **The extended grammar derives the alias that `vgep_floor_unsound` shows master missing.** -/
theorem floor_fixed : D (Edge floorEx) true .V (.inl 1) (.inl 2) :=
  .V_Ft rfl
    (.Ftbar_vgep rfl (.edge (.vgepbar (q := 1) (p := 0) (by decide)))
      (.Fobar_addr rfl (.edge (.addrbar (p := 0) (o := ()) (by decide)))))
    (.Fo_gep rfl (.Fo_addr rfl (.edge (.addr (p := 0) (o := ()) (by decide))))
      (.edge (.gep (q := 2) (p := 0) (k := 1) (by decide))))

end SvfCflGrammar
