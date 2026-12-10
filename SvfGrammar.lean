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

The floor rules (`D E .rooted`) add rules for the variant GEP: `Fo`, the flow from an object to a
pointer with field labels erased; `Ft`, such a flow through a variant GEP; and
`V -> Ftbar Fo | Fobar Ft`.
- `D_mono`: the rules only add derivations; nothing master's grammar derives is lost.
- `floor_sound`: in a program without loads, every alias of the reference is derived by the
  extended grammar, or both pointers reach the same field without a variant GEP. The second case
  is master's own (matched labels, with `chain_gap`); the floor adds nothing to it.
- `floor_fixed`: the extended grammar derives the alias `vgep_floor_unsound` shows missing.
- `anchored_iff`: the same rules written with nonterminals anchored at the variant GEP edges
  (`D E .anchored`, so that SVF need not derive `Fo` for every object) derive exactly the same
  `V`; `floor_sound_anchored` and `D_mono_anchored` follow.
- `floor_sound_loads`: with loads and stores, the extended grammar derives every alias of the
  reference, given that master's rules derive the aliases of value flows without a variant GEP
  (the premise `hm`; `chain_gap` shows master does not always). So the floor rules leave no
  obligation of their own. `loadEx_hm` and `loadEx_alias` show the premise satisfiable and the
  conclusion used through memory and a variant GEP; `floor_sound_loads_anchored` follows.

What this is not: a soundness or completeness theorem for the grammar. With loads, soundness is
relative to master's matched-label reasoning (`hm`), which is not proved and is known incomplete;
the proof uses only `F store V load` and `loadbar V storebar Fbar`, not `Memflow`. The PEG grammar
(`PEGGrammar.txt`, with its own builder `buildBiPEGgraph`) and the POCR solvers' equivalence with
the plain solver are not covered. Nor is precision: `Fo` erases labels and ignores object sizes,
so the extended grammar may relate pointers the reference keeps apart; by construction, each use
of the new `V` rules relates two pointers with erased flows from a common object, one of them
through a variant GEP. Nor is cost: SVF's solvers would
derive `Fo` for every object, whether or not a variant GEP is reached from it.
-/

namespace SvfGrammar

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
  /-- The same rules anchored at the variant GEP edges (`Ext.anchored`): the flows of `Ftbar Fo`
      (`Ab1` to `Ab`) and of `Fobar Ft` (`Af1` to `Af`), each derivation containing its vgep edge. -/
  | Ab1 | Ab2 | Ab3 | Ab | Af1 | Af2 | Af3 | Af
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

/-- Which grammar: master's (`none`), master's with the floor rules rooted at objects
    (`rooted`), or master's with the same rules anchored at the variant GEP edges (`anchored`). -/
inductive Ext where
  | none | rooted | anchored
  deriving DecidableEq

/-- The derivations of `PAGGrammar.txt` over a graph `E`, one constructor per alternative, in the
    file's order. `_i` ranges over every label (see the header). With `Ext.none` this is master's
    grammar; the floor rules take `hx : ext = .rooted`, their anchored form `hx : ext = .anchored`
    (the last constructors). -/
inductive D {N : Type} (E : Sym → N → N → Prop) (ext : Ext) : Sym → N → N → Prop where
  | edge {X u v} : E X u v → D E ext X u v
  -- F -> epsilon | F copy | addr Memflow | F store V load | store Memflow load | F F
  | F_eps {u} : D E ext .F u u
  | F_copy {u w v} : D E ext .F u w → D E ext .copy w v → D E ext .F u v
  | F_addr {u w v} : D E ext .addr u w → D E ext .Memflow w v → D E ext .F u v
  | F_store {u w₁ w₂ w₃ v} : D E ext .F u w₁ → D E ext .store w₁ w₂ → D E ext .V w₂ w₃ → D E ext .load w₃ v →
      D E ext .F u v
  | F_mem {u w₁ w₂ v} : D E ext .store u w₁ → D E ext .Memflow w₁ w₂ → D E ext .load w₂ v → D E ext .F u v
  | F_FF {u w v} : D E ext .F u w → D E ext .F w v → D E ext .F u v
  -- Fbar -> epsilon | copybar Fbar | Memflowbar addrbar | loadbar V storebar Fbar
  --       | loadbar Memflowbar storebar
  | Fbar_eps {u} : D E ext .Fbar u u
  | Fbar_copy {u w v} : D E ext .copybar u w → D E ext .Fbar w v → D E ext .Fbar u v
  | Fbar_addr {u w v} : D E ext .Memflowbar u w → D E ext .addrbar w v → D E ext .Fbar u v
  | Fbar_load {u w₁ w₂ w₃ v} : D E ext .loadbar u w₁ → D E ext .V w₁ w₂ → D E ext .storebar w₂ w₃ →
      D E ext .Fbar w₃ v → D E ext .Fbar u v
  | Fbar_mem {u w₁ w₂ v} : D E ext .loadbar u w₁ → D E ext .Memflowbar w₁ w₂ → D E ext .storebar w₂ v →
      D E ext .Fbar u v
  -- V -> Fbar V F | addrbar addr | gepbar_i V gep_i | gepbarpath V gep_0 | gepbar_i F gep_i
  --    | gepbar_i Fbar gep_i
  | V_flow {u w₁ w₂ v} : D E ext .Fbar u w₁ → D E ext .V w₁ w₂ → D E ext .F w₂ v → D E ext .V u v
  | V_addr {u w v} : D E ext .addrbar u w → D E ext .addr w v → D E ext .V u v
  | V_gep {i u w₁ w₂ v} : D E ext (.gepbar i) u w₁ → D E ext .V w₁ w₂ → D E ext (.gep i) w₂ v → D E ext .V u v
  | V_path {u w₁ w₂ v} : D E ext .gepbarpath u w₁ → D E ext .V w₁ w₂ → D E ext (.gep 0) w₂ v → D E ext .V u v
  | V_gepF {i u w₁ w₂ v} : D E ext (.gepbar i) u w₁ → D E ext .F w₁ w₂ → D E ext (.gep i) w₂ v → D E ext .V u v
  | V_gepFbar {i u w₁ w₂ v} : D E ext (.gepbar i) u w₁ → D E ext .Fbar w₁ w₂ → D E ext (.gep i) w₂ v →
      D E ext .V u v
  -- copy -> vgep; copybar -> vgepbar
  | copy_vgep {u v} : D E ext .vgep u v → D E ext .copy u v
  | copybar_vgep {u v} : D E ext .vgepbar u v → D E ext .copybar u v
  -- gep_1 -> gep_0 F vgep | gep_0 F gep_1
  | gep1_vgep {u w₁ w₂ v} : D E ext (.gep 0) u w₁ → D E ext .F w₁ w₂ → D E ext .vgep w₂ v → D E ext (.gep 1) u v
  | gep1_gep {u w₁ w₂ v} : D E ext (.gep 0) u w₁ → D E ext .F w₁ w₂ → D E ext (.gep 1) w₂ v →
      D E ext (.gep 1) u v
  -- gepbar_1 -> gepbar_1 Fbar gepbar_0 | vgepbar Fbar gepbar_0
  | gepbar1_gep {u w₁ w₂ v} : D E ext (.gepbar 1) u w₁ → D E ext .Fbar w₁ w₂ → D E ext (.gepbar 0) w₂ v →
      D E ext (.gepbar 1) u v
  | gepbar1_vgep {u w₁ w₂ v} : D E ext .vgepbar u w₁ → D E ext .Fbar w₁ w₂ → D E ext (.gepbar 0) w₂ v →
      D E ext (.gepbar 1) u v
  -- gepbarpath -> gepbar_0 gepbar_0 | gepbarpath gepbar_0
  | path_two {u w v} : D E ext (.gepbar 0) u w → D E ext (.gepbar 0) w v → D E ext .gepbarpath u v
  | path_more {u w v} : D E ext .gepbarpath u w → D E ext (.gepbar 0) w v → D E ext .gepbarpath u v
  -- Memflow -> load store | Fbar Memflow | F Memflow Fbar | gep_i Memflow gepbar_i
  --          | gepbar_i Memflow gep_i
  | M_ls {u w v} : D E ext .load u w → D E ext .store w v → D E ext .Memflow u v
  | M_Fbar {u w v} : D E ext .Fbar u w → D E ext .Memflow w v → D E ext .Memflow u v
  | M_F {u w₁ w₂ v} : D E ext .F u w₁ → D E ext .Memflow w₁ w₂ → D E ext .Fbar w₂ v → D E ext .Memflow u v
  | M_gep {i u w₁ w₂ v} : D E ext (.gep i) u w₁ → D E ext .Memflow w₁ w₂ → D E ext (.gepbar i) w₂ v →
      D E ext .Memflow u v
  | M_gepbar {i u w₁ w₂ v} : D E ext (.gepbar i) u w₁ → D E ext .Memflow w₁ w₂ → D E ext (.gep i) w₂ v →
      D E ext .Memflow u v
  -- Memflowbar -> storebar loadbar | Memflowbar F | F Memflowbar Fbar
  --             | gep_i Memflowbar gepbar_i | gepbar_i Memflowbar gep_i
  | Mb_sl {u w v} : D E ext .storebar u w → D E ext .loadbar w v → D E ext .Memflowbar u v
  | Mb_F {u w v} : D E ext .Memflowbar u w → D E ext .F w v → D E ext .Memflowbar u v
  | Mb_FF {u w₁ w₂ v} : D E ext .F u w₁ → D E ext .Memflowbar w₁ w₂ → D E ext .Fbar w₂ v →
      D E ext .Memflowbar u v
  | Mb_gep {i u w₁ w₂ v} : D E ext (.gep i) u w₁ → D E ext .Memflowbar w₁ w₂ → D E ext (.gepbar i) w₂ v →
      D E ext .Memflowbar u v
  | Mb_gepbar {i u w₁ w₂ v} : D E ext (.gepbar i) u w₁ → D E ext .Memflowbar w₁ w₂ →
      D E ext (.gep i) w₂ v → D E ext .Memflowbar u v
  -- The floor rules (not in master's grammar):
  -- Fo -> addr | Fo F | Fo gep_i;  Fobar -> addrbar | Fbar Fobar | gepbar_i Fobar
  -- Ft -> Fo vgep | Ft F | Ft gep_i;  Ftbar -> vgepbar Fobar | Fbar Ftbar | gepbar_i Ftbar
  -- V -> Ftbar Fo | Fobar Ft
  | Fo_addr {u v} (hx : ext = .rooted) : D E ext .addr u v → D E ext .Fo u v
  | Fo_F {u w v} (hx : ext = .rooted) : D E ext .Fo u w → D E ext .F w v → D E ext .Fo u v
  | Fo_gep {i u w v} (hx : ext = .rooted) : D E ext .Fo u w → D E ext (.gep i) w v →
      D E ext .Fo u v
  | Fobar_addr {u v} (hx : ext = .rooted) : D E ext .addrbar u v → D E ext .Fobar u v
  | Fobar_F {u w v} (hx : ext = .rooted) : D E ext .Fbar u w → D E ext .Fobar w v →
      D E ext .Fobar u v
  | Fobar_gep {i u w v} (hx : ext = .rooted) : D E ext (.gepbar i) u w → D E ext .Fobar w v →
      D E ext .Fobar u v
  | Ft_vgep {u w v} (hx : ext = .rooted) : D E ext .Fo u w → D E ext .vgep w v →
      D E ext .Ft u v
  | Ft_F {u w v} (hx : ext = .rooted) : D E ext .Ft u w → D E ext .F w v → D E ext .Ft u v
  | Ft_gep {i u w v} (hx : ext = .rooted) : D E ext .Ft u w → D E ext (.gep i) w v →
      D E ext .Ft u v
  | Ftbar_vgep {u w v} (hx : ext = .rooted) : D E ext .vgepbar u w → D E ext .Fobar w v →
      D E ext .Ftbar u v
  | Ftbar_F {u w v} (hx : ext = .rooted) : D E ext .Fbar u w → D E ext .Ftbar w v →
      D E ext .Ftbar u v
  | Ftbar_gep {i u w v} (hx : ext = .rooted) : D E ext (.gepbar i) u w → D E ext .Ftbar w v →
      D E ext .Ftbar u v
  | V_Ft {u w v} (hx : ext = .rooted) : D E ext .Ftbar u w → D E ext .Fo w v →
      D E ext .V u v
  | V_Fo {u w v} (hx : ext = .rooted) : D E ext .Fobar u w → D E ext .Ft w v →
      D E ext .V u v
  -- The floor rules anchored at variant GEP edges (not in master's grammar):
  -- Ab1 -> vgepbar | Ab1 Fbar | Ab1 gepbar_i;  Ab2 -> Ab1 addrbar
  -- Ab3 -> Ab2 addr | Ab3 F | Ab3 gep_i;  Ab -> Ab3 | Fbar Ab | gepbar_i Ab
  -- Af1 -> vgep | F Af1 | gep_i Af1;  Af2 -> addr Af1
  -- Af3 -> addrbar Af2 | Fbar Af3 | gepbar_i Af3;  Af -> Af3 | Af F | Af gep_i
  -- V -> Ab | Af
  | Ab1_vgep {u v} (hx : ext = .anchored) : D E ext .vgepbar u v → D E ext .Ab1 u v
  | Ab1_F {u w v} (hx : ext = .anchored) : D E ext .Ab1 u w → D E ext .Fbar w v → D E ext .Ab1 u v
  | Ab1_gep {i u w v} (hx : ext = .anchored) : D E ext .Ab1 u w → D E ext (.gepbar i) w v →
      D E ext .Ab1 u v
  | Ab2_addr {u w v} (hx : ext = .anchored) : D E ext .Ab1 u w → D E ext .addrbar w v →
      D E ext .Ab2 u v
  | Ab3_addr {u w v} (hx : ext = .anchored) : D E ext .Ab2 u w → D E ext .addr w v →
      D E ext .Ab3 u v
  | Ab3_F {u w v} (hx : ext = .anchored) : D E ext .Ab3 u w → D E ext .F w v → D E ext .Ab3 u v
  | Ab3_gep {i u w v} (hx : ext = .anchored) : D E ext .Ab3 u w → D E ext (.gep i) w v →
      D E ext .Ab3 u v
  | Ab_base {u v} (hx : ext = .anchored) : D E ext .Ab3 u v → D E ext .Ab u v
  | Ab_F {u w v} (hx : ext = .anchored) : D E ext .Fbar u w → D E ext .Ab w v → D E ext .Ab u v
  | Ab_gep {i u w v} (hx : ext = .anchored) : D E ext (.gepbar i) u w → D E ext .Ab w v →
      D E ext .Ab u v
  | Af1_vgep {u v} (hx : ext = .anchored) : D E ext .vgep u v → D E ext .Af1 u v
  | Af1_F {u w v} (hx : ext = .anchored) : D E ext .F u w → D E ext .Af1 w v → D E ext .Af1 u v
  | Af1_gep {i u w v} (hx : ext = .anchored) : D E ext (.gep i) u w → D E ext .Af1 w v →
      D E ext .Af1 u v
  | Af2_addr {u w v} (hx : ext = .anchored) : D E ext .addr u w → D E ext .Af1 w v →
      D E ext .Af2 u v
  | Af3_addr {u w v} (hx : ext = .anchored) : D E ext .addrbar u w → D E ext .Af2 w v →
      D E ext .Af3 u v
  | Af3_F {u w v} (hx : ext = .anchored) : D E ext .Fbar u w → D E ext .Af3 w v → D E ext .Af3 u v
  | Af3_gep {i u w v} (hx : ext = .anchored) : D E ext (.gepbar i) u w → D E ext .Af3 w v →
      D E ext .Af3 u v
  | Af_base {u v} (hx : ext = .anchored) : D E ext .Af3 u v → D E ext .Af u v
  | Af_F {u w v} (hx : ext = .anchored) : D E ext .Af u w → D E ext .F w v → D E ext .Af u v
  | Af_gep {i u w v} (hx : ext = .anchored) : D E ext .Af u w → D E ext (.gep i) w v →
      D E ext .Af u v
  | V_Ab {u v} (hx : ext = .anchored) : D E ext .Ab u v → D E ext .V u v
  | V_Af {u v} (hx : ext = .anchored) : D E ext .Af u v → D E ext .V u v

/-! ## Field labels are matched, not added -/

/-- What an edge of each kind says about the field paths of its ends, in a graph without loads,
    stores and field-0 GEPs: a GEP appends its label, every other edge keeps the path. The
    excluded kinds, and the nonterminals that only they produce, hold nowhere. -/
def Resp {N : Type} (path : N → List Nat) : Sym → N → N → Prop
  | .store, _, _ | .storebar, _, _ | .load, _, _ | .loadbar, _, _ => False
  | .Memflow, _, _ | .Memflowbar, _, _ | .gepbarpath, _, _ => False
  | .Fo, _, _ | .Fobar, _, _ | .Ft, _, _ | .Ftbar, _, _ => False
  | .Ab1, _, _ | .Ab2, _, _ | .Ab3, _, _ | .Ab, _, _ => False
  | .Af1, _, _ | .Af2, _, _ | .Af3, _, _ | .Af, _, _ => False
  | .gep i, u, v => i ≠ 0 ∧ path v = path u ++ [i]
  | .gepbar i, u, v => i ≠ 0 ∧ path u = path v ++ [i]
  | .addr, u, v | .addrbar, u, v | .copy, u, v | .copybar, u, v => path u = path v
  | .vgep, u, v | .vgepbar, u, v | .F, u, v | .Fbar, u, v | .V, u, v => path u = path v

/-- **Every derivation keeps the field paths** when every edge does. -/
theorem D_resp {N : Type} {E : Sym → N → N → Prop} (path : N → List Nat)
    (hE : ∀ X u v, E X u v → Resp path X u v) {X : Sym} {u v : N} (h : D E .none X u v) :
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
  | Ab1_vgep hx | Ab1_F hx | Ab1_gep hx | Ab2_addr hx | Ab3_addr hx | Ab3_F hx | Ab3_gep hx
  | Ab_base hx | Ab_F hx | Ab_gep hx | Af1_vgep hx | Af1_F hx | Af1_gep hx | Af2_addr hx
  | Af3_addr hx | Af3_F hx | Af3_gep hx | Af_base hx | Af_F hx | Af_gep hx | V_Ab hx | V_Af hx =>
    cases hx

/-- **`V` relates only nodes with the same field path** in a graph without loads, stores and
    field-0 GEPs: `gepbar_i V gep_i` matches labels pair by pair, and no production adds two
    labels into one. -/
theorem V_same_path {N : Type} {E : Sym → N → N → Prop} (path : N → List Nat)
    (hE : ∀ X u v, E X u v → Resp path X u v) {u v : N} (h : D E .none .V u v) :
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
    MayAlias floorEx 1 2 ∧ ¬ D (Edge floorEx) .none .V (.inl 1) (.inl 2) := by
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
    MayAlias chainEx 2 3 ∧ ¬ D (Edge chainEx) .none .V (.inl 2) (.inl 3) := by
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
theorem D_mono {N : Type} {E : Sym → N → N → Prop} {X : Sym} {u v : N} (h : D E .none X u v) :
    D E .rooted X u v := by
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
  | Ab1_vgep hx | Ab1_F hx | Ab1_gep hx | Ab2_addr hx | Ab3_addr hx | Ab3_F hx | Ab3_gep hx
  | Ab_base hx | Ab_F hx | Ab_gep hx | Af1_vgep hx | Af1_F hx | Af1_gep hx | Af2_addr hx
  | Af3_addr hx | Af3_F hx | Af3_gep hx | Af_base hx | Af_F hx | Af_gep hx | V_Ab hx | V_Af hx =>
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
    (h : Pts g p l) : D (Edge g) .rooted .Fo (.inr l.1) (.inl p) := by
  induction h with
  | addr hs => exact .Fo_addr rfl (.edge (.addr hs))
  | copy hs _ ih => exact .Fo_F rfl ih (.F_copy .F_eps (.edge (.copy hs)))
  | gep hs _ _ ih => exact .Fo_gep rfl ih (.edge (.gep hs))
  | fi hs _ _ ih => exact .Fo_F rfl ih (.F_copy .F_eps (.copy_vgep (.edge (.vgep hs))))
  | load hs => exact absurd hs (hm _ _)

/-- The same flow, reversed. -/
theorem pts_fobar {P O : Type} {g : Prog P O} (hm : NoLoad g) {p : P} {l : O × Nat}
    (h : Pts g p l) : D (Edge g) .rooted .Fobar (.inl p) (.inr l.1) := by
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
      (D (Edge g) .rooted .Ft (.inr l.1) (.inl p) ∧ D (Edge g) .rooted .Ftbar (.inl p) (.inr l.1)) := by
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
    D (Edge g) .rooted .V (.inl p) (.inl q) ∨ ∃ l, FiFree g p l ∧ FiFree g q l := by
  obtain ⟨l, hp, hq⟩ := h
  rcases pts_split hm hp with hp' | ⟨_, hpb⟩
  · rcases pts_split hm hq with hq' | ⟨hqt, _⟩
    · exact .inr ⟨l, hp', hq'⟩
    · exact .inl (.V_Fo rfl (pts_fobar hm hp) hqt)
  · exact .inl (.V_Ft rfl hpb (pts_fo hm hq))

/-- **The extended grammar derives the alias that `vgep_floor_unsound` shows master missing.** -/
theorem floor_fixed : D (Edge floorEx) .rooted .V (.inl 1) (.inl 2) :=
  .V_Ft rfl
    (.Ftbar_vgep rfl (.edge (.vgepbar (q := 1) (p := 0) (by decide)))
      (.Fobar_addr rfl (.edge (.addrbar (p := 0) (o := ()) (by decide)))))
    (.Fo_gep rfl (.Fo_addr rfl (.edge (.addr (p := 0) (o := ()) (by decide))))
      (.edge (.gep (q := 2) (p := 0) (k := 1) (by decide))))

/-! ## The floor rules anchored at the variant GEP edges

The rooted rules derive `Fo` from every object, whether or not a variant GEP is reached from it,
and that is what costs CFL time in SVF. `Ext.anchored` writes the same two alias paths,
`Ftbar Fo` and `Fobar Ft`, with nonterminals whose every derivation contains a variant GEP edge
(see `AnchoredMeaning`), so a bottom-up solver derives them only around variant GEPs. Cost is
not modelled here; measured in SVF, the anchored form derives the same `V` edges and is not
cheaper (1.1 to 1.9 times the rooted rules' CFL time where variant GEPs occur):
```
Ab1 -> vgepbar | Ab1 Fbar | Ab1 gepbar_i      Af1 -> vgep | F Af1 | gep_i Af1
Ab2 -> Ab1 addrbar                            Af2 -> addr Af1
Ab3 -> Ab2 addr | Ab3 F | Ab3 gep_i           Af3 -> addrbar Af2 | Fbar Af3 | gepbar_i Af3
Ab  -> Ab3 | Fbar Ab | gepbar_i Ab            Af  -> Af3 | Af F | Af gep_i
V   -> Ab | Af
```
`anchored_iff`: on any graph whose edges are terminals, the two grammars derive the same `V`
(and the same master nonterminals), so `floor_sound` holds for the anchored rules as well. -/

/-- The terminal symbols, the only labels `buildBigraph` puts on edges. -/
def Terminal : Sym → Prop
  | .addr | .addrbar | .copy | .copybar | .store | .storebar | .load | .loadbar => True
  | .gep _ | .gepbar _ | .vgep | .vgepbar => True
  | _ => False

theorem edge_terminal {P O : Type} (g : Prog P O) :
    ∀ X u v, Edge g X u v → Terminal X := by
  intro X u v h; cases h <;> trivial

/-- Reflexive-transitive closure, extended at the end. -/
inductive Star {N : Type} (R : N → N → Prop) : N → N → Prop where
  | refl {a} : Star R a a
  | tail {a b c} : Star R a b → R b c → Star R a c

theorem Star.head {N : Type} {R : N → N → Prop} {a b c : N} (hr : R a b) (h : Star R b c) :
    Star R a c := by
  induction h with
  | refl => exact .tail .refl hr
  | tail _ hr' ih => exact .tail ih hr'

/-- Build a left-recursive nonterminal along a chain. -/
theorem Star.build_tail {N : Type} {R : N → N → Prop} {P : N → N → Prop} {a b c : N}
    (h0 : P a b) (step : ∀ {x y z}, P x y → R y z → P x z) (h : Star R b c) : P a c := by
  induction h with
  | refl => exact h0
  | tail _ hr ih => exact step ih hr

/-- Build a right-recursive nonterminal along a chain. -/
theorem Star.build_head {N : Type} {R : N → N → Prop} {Q : N → N → Prop} {a b : N}
    (step : ∀ {x y z}, R x y → Q y z → Q x z) (h : Star R a b) : ∀ {c}, Q b c → Q a c := by
  induction h with
  | refl => exact id
  | tail _ hr ih => exact fun hq => ih (step hr hq)

/-- One step of a label-erased flow forward (`F` or any `gep_i`) and backward. -/
def Step {N : Type} (E : Sym → N → N → Prop) (e : Ext) (a b : N) : Prop :=
  D E e .F a b ∨ ∃ i, D E e (.gep i) a b
def StepBar {N : Type} (E : Sym → N → N → Prop) (e : Ext) (a b : N) : Prop :=
  D E e .Fbar a b ∨ ∃ i, D E e (.gepbar i) a b

/-- What a rooted derivation of each symbol means in the anchored grammar. -/
def RootedMeaning {N : Type} (E : Sym → N → N → Prop) : Sym → N → N → Prop
  | .Fo, u, v => ∃ w, D E .anchored .addr u w ∧ Star (Step E .anchored) w v
  | .Fobar, u, v => ∃ w, Star (StepBar E .anchored) u w ∧ D E .anchored .addrbar w v
  | .Ft, u, v => ∃ x y, (∃ w, D E .anchored .addr u w ∧ Star (Step E .anchored) w x) ∧
      D E .anchored .vgep x y ∧ Star (Step E .anchored) y v
  | .Ftbar, u, v => ∃ y x, Star (StepBar E .anchored) u y ∧ D E .anchored .vgepbar y x ∧
      ∃ w, Star (StepBar E .anchored) x w ∧ D E .anchored .addrbar w v
  | X, u, v => D E .anchored X u v

/-- What an anchored derivation of each symbol means in the rooted grammar. -/
def AnchoredMeaning {N : Type} (E : Sym → N → N → Prop) : Sym → N → N → Prop
  | .Ab1, u, v => ∃ x, D E .rooted .vgepbar u x ∧ Star (StepBar E .rooted) x v
  | .Ab2, u, v => D E .rooted .Ftbar u v
  | .Ab3, u, v | .Ab, u, v => ∃ o, D E .rooted .Ftbar u o ∧ D E .rooted .Fo o v
  | .Af1, u, v => ∃ x, Star (Step E .rooted) u x ∧ D E .rooted .vgep x v
  | .Af2, u, v => D E .rooted .Ft u v
  | .Af3, u, v | .Af, u, v => ∃ o, D E .rooted .Fobar u o ∧ D E .rooted .Ft o v
  | X, u, v => D E .rooted X u v

theorem rooted_to_anchored {N : Type} {E : Sym → N → N → Prop}
    (hE : ∀ X u v, E X u v → Terminal X) {X : Sym} {u v : N} (h : D E .rooted X u v) :
    RootedMeaning E X u v := by
  induction h with
  | @edge Y _ _ he =>
    have ht := hE _ _ _ he
    cases Y <;> (try simp only [Terminal] at ht) <;> exact D.edge he
  | F_eps => exact D.F_eps
  | F_copy _ _ ih₁ ih₂ => exact D.F_copy ih₁ ih₂
  | F_addr _ _ ih₁ ih₂ => exact D.F_addr ih₁ ih₂
  | F_store _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact D.F_store ih₁ ih₂ ih₃ ih₄
  | F_mem _ _ _ ih₁ ih₂ ih₃ => exact D.F_mem ih₁ ih₂ ih₃
  | F_FF _ _ ih₁ ih₂ => exact D.F_FF ih₁ ih₂
  | Fbar_eps => exact D.Fbar_eps
  | Fbar_copy _ _ ih₁ ih₂ => exact D.Fbar_copy ih₁ ih₂
  | Fbar_addr _ _ ih₁ ih₂ => exact D.Fbar_addr ih₁ ih₂
  | Fbar_load _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact D.Fbar_load ih₁ ih₂ ih₃ ih₄
  | Fbar_mem _ _ _ ih₁ ih₂ ih₃ => exact D.Fbar_mem ih₁ ih₂ ih₃
  | V_flow _ _ _ ih₁ ih₂ ih₃ => exact D.V_flow ih₁ ih₂ ih₃
  | V_addr _ _ ih₁ ih₂ => exact D.V_addr ih₁ ih₂
  | V_gep _ _ _ ih₁ ih₂ ih₃ => exact D.V_gep ih₁ ih₂ ih₃
  | V_path _ _ _ ih₁ ih₂ ih₃ => exact D.V_path ih₁ ih₂ ih₃
  | V_gepF _ _ _ ih₁ ih₂ ih₃ => exact D.V_gepF ih₁ ih₂ ih₃
  | V_gepFbar _ _ _ ih₁ ih₂ ih₃ => exact D.V_gepFbar ih₁ ih₂ ih₃
  | copy_vgep _ ih => exact D.copy_vgep ih
  | copybar_vgep _ ih => exact D.copybar_vgep ih
  | gep1_vgep _ _ _ ih₁ ih₂ ih₃ => exact D.gep1_vgep ih₁ ih₂ ih₃
  | gep1_gep _ _ _ ih₁ ih₂ ih₃ => exact D.gep1_gep ih₁ ih₂ ih₃
  | gepbar1_gep _ _ _ ih₁ ih₂ ih₃ => exact D.gepbar1_gep ih₁ ih₂ ih₃
  | gepbar1_vgep _ _ _ ih₁ ih₂ ih₃ => exact D.gepbar1_vgep ih₁ ih₂ ih₃
  | path_two _ _ ih₁ ih₂ => exact D.path_two ih₁ ih₂
  | path_more _ _ ih₁ ih₂ => exact D.path_more ih₁ ih₂
  | M_ls _ _ ih₁ ih₂ => exact D.M_ls ih₁ ih₂
  | M_Fbar _ _ ih₁ ih₂ => exact D.M_Fbar ih₁ ih₂
  | M_F _ _ _ ih₁ ih₂ ih₃ => exact D.M_F ih₁ ih₂ ih₃
  | M_gep _ _ _ ih₁ ih₂ ih₃ => exact D.M_gep ih₁ ih₂ ih₃
  | M_gepbar _ _ _ ih₁ ih₂ ih₃ => exact D.M_gepbar ih₁ ih₂ ih₃
  | Mb_sl _ _ ih₁ ih₂ => exact D.Mb_sl ih₁ ih₂
  | Mb_F _ _ ih₁ ih₂ => exact D.Mb_F ih₁ ih₂
  | Mb_FF _ _ _ ih₁ ih₂ ih₃ => exact D.Mb_FF ih₁ ih₂ ih₃
  | Mb_gep _ _ _ ih₁ ih₂ ih₃ => exact D.Mb_gep ih₁ ih₂ ih₃
  | Mb_gepbar _ _ _ ih₁ ih₂ ih₃ => exact D.Mb_gepbar ih₁ ih₂ ih₃
  | Fo_addr _ _ ih => exact ⟨_, ih, .refl⟩
  | Fo_F _ _ _ ih₁ ih₂ =>
    obtain ⟨w, ha, hs⟩ := ih₁; exact ⟨w, ha, hs.tail (.inl ih₂)⟩
  | Fo_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨w, ha, hs⟩ := ih₁; exact ⟨w, ha, hs.tail (.inr ⟨_, ih₂⟩)⟩
  | Fobar_addr _ _ ih => exact ⟨_, .refl, ih⟩
  | Fobar_F _ _ _ ih₁ ih₂ =>
    obtain ⟨w, hs, ha⟩ := ih₂; exact ⟨w, Star.head (.inl ih₁) hs, ha⟩
  | Fobar_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨w, hs, ha⟩ := ih₂; exact ⟨w, Star.head (.inr ⟨_, ih₁⟩) hs, ha⟩
  | Ft_vgep _ _ _ ih₁ ih₂ => exact ⟨_, _, ih₁, ih₂, .refl⟩
  | Ft_F _ _ _ ih₁ ih₂ =>
    obtain ⟨x, y, h₁, h₂, hs⟩ := ih₁; exact ⟨x, y, h₁, h₂, hs.tail (.inl ih₂)⟩
  | Ft_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨x, y, h₁, h₂, hs⟩ := ih₁; exact ⟨x, y, h₁, h₂, hs.tail (.inr ⟨_, ih₂⟩)⟩
  | Ftbar_vgep _ _ _ ih₁ ih₂ => exact ⟨_, _, .refl, ih₁, ih₂⟩
  | Ftbar_F _ _ _ ih₁ ih₂ =>
    obtain ⟨y, x, hs, h₁, h₂⟩ := ih₂; exact ⟨y, x, Star.head (.inl ih₁) hs, h₁, h₂⟩
  | Ftbar_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨y, x, hs, h₁, h₂⟩ := ih₂; exact ⟨y, x, Star.head (.inr ⟨_, ih₁⟩) hs, h₁, h₂⟩
  | @V_Ft p o q _ _ _ ih₁ ih₂ =>
    obtain ⟨y, x, hs₁, hvb, w, hs₂, hab⟩ := ih₁
    obtain ⟨a, ha, hs₃⟩ := ih₂
    have h₁ : D E .anchored .Ab1 y w :=
      Star.build_tail (R := StepBar E .anchored) (P := D E .anchored .Ab1) (D.Ab1_vgep rfl hvb)
        (fun hp hr => hr.elim (D.Ab1_F rfl hp) fun ⟨_, hg⟩ => D.Ab1_gep rfl hp hg) hs₂
    have h₃ : D E .anchored .Ab3 y q :=
      Star.build_tail (R := Step E .anchored) (P := D E .anchored .Ab3) (D.Ab3_addr rfl (D.Ab2_addr rfl h₁ hab) ha)
        (fun hp hr => hr.elim (D.Ab3_F rfl hp) fun ⟨_, hg⟩ => D.Ab3_gep rfl hp hg) hs₃
    have h₄ : D E .anchored .Ab p q :=
      Star.build_head (R := StepBar E .anchored) (Q := D E .anchored .Ab)
        (fun hr hq => hr.elim (fun hf => D.Ab_F rfl hf hq) fun ⟨_, hg⟩ => D.Ab_gep rfl hg hq)
        hs₁ (D.Ab_base rfl h₃)
    exact D.V_Ab rfl h₄
  | @V_Fo p o q _ _ _ ih₁ ih₂ =>
    obtain ⟨w, hs₁, hab⟩ := ih₁
    obtain ⟨x, y, ⟨a, ha, hs₂⟩, hv, hs₃⟩ := ih₂
    have h₁ : D E .anchored .Af1 a y :=
      Star.build_head (R := Step E .anchored) (Q := D E .anchored .Af1)
        (fun hr hq => hr.elim (fun hf => D.Af1_F rfl hf hq) fun ⟨_, hg⟩ => D.Af1_gep rfl hg hq)
        hs₂ (D.Af1_vgep rfl hv)
    have h₃ : D E .anchored .Af3 p y :=
      Star.build_head (R := StepBar E .anchored) (Q := D E .anchored .Af3)
        (fun hr hq => hr.elim (fun hf => D.Af3_F rfl hf hq) fun ⟨_, hg⟩ => D.Af3_gep rfl hg hq)
        hs₁ (D.Af3_addr rfl hab (D.Af2_addr rfl ha h₁))
    have h₄ : D E .anchored .Af p q :=
      Star.build_tail (R := Step E .anchored) (P := D E .anchored .Af) (D.Af_base rfl h₃)
        (fun hp hr => hr.elim (D.Af_F rfl hp) fun ⟨_, hg⟩ => D.Af_gep rfl hp hg) hs₃
    exact D.V_Af rfl h₄
  | Ab1_vgep hx | Ab1_F hx | Ab1_gep hx | Ab2_addr hx | Ab3_addr hx | Ab3_F hx | Ab3_gep hx
  | Ab_base hx | Ab_F hx | Ab_gep hx | Af1_vgep hx | Af1_F hx | Af1_gep hx | Af2_addr hx
  | Af3_addr hx | Af3_F hx | Af3_gep hx | Af_base hx | Af_F hx | Af_gep hx | V_Ab hx | V_Af hx =>
    cases hx

theorem anchored_to_rooted {N : Type} {E : Sym → N → N → Prop}
    (hE : ∀ X u v, E X u v → Terminal X) {X : Sym} {u v : N} (h : D E .anchored X u v) :
    AnchoredMeaning E X u v := by
  induction h with
  | @edge Y _ _ he =>
    have ht := hE _ _ _ he
    cases Y <;> (try simp only [Terminal] at ht) <;> exact D.edge he
  | F_eps => exact D.F_eps
  | F_copy _ _ ih₁ ih₂ => exact D.F_copy ih₁ ih₂
  | F_addr _ _ ih₁ ih₂ => exact D.F_addr ih₁ ih₂
  | F_store _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact D.F_store ih₁ ih₂ ih₃ ih₄
  | F_mem _ _ _ ih₁ ih₂ ih₃ => exact D.F_mem ih₁ ih₂ ih₃
  | F_FF _ _ ih₁ ih₂ => exact D.F_FF ih₁ ih₂
  | Fbar_eps => exact D.Fbar_eps
  | Fbar_copy _ _ ih₁ ih₂ => exact D.Fbar_copy ih₁ ih₂
  | Fbar_addr _ _ ih₁ ih₂ => exact D.Fbar_addr ih₁ ih₂
  | Fbar_load _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact D.Fbar_load ih₁ ih₂ ih₃ ih₄
  | Fbar_mem _ _ _ ih₁ ih₂ ih₃ => exact D.Fbar_mem ih₁ ih₂ ih₃
  | V_flow _ _ _ ih₁ ih₂ ih₃ => exact D.V_flow ih₁ ih₂ ih₃
  | V_addr _ _ ih₁ ih₂ => exact D.V_addr ih₁ ih₂
  | V_gep _ _ _ ih₁ ih₂ ih₃ => exact D.V_gep ih₁ ih₂ ih₃
  | V_path _ _ _ ih₁ ih₂ ih₃ => exact D.V_path ih₁ ih₂ ih₃
  | V_gepF _ _ _ ih₁ ih₂ ih₃ => exact D.V_gepF ih₁ ih₂ ih₃
  | V_gepFbar _ _ _ ih₁ ih₂ ih₃ => exact D.V_gepFbar ih₁ ih₂ ih₃
  | copy_vgep _ ih => exact D.copy_vgep ih
  | copybar_vgep _ ih => exact D.copybar_vgep ih
  | gep1_vgep _ _ _ ih₁ ih₂ ih₃ => exact D.gep1_vgep ih₁ ih₂ ih₃
  | gep1_gep _ _ _ ih₁ ih₂ ih₃ => exact D.gep1_gep ih₁ ih₂ ih₃
  | gepbar1_gep _ _ _ ih₁ ih₂ ih₃ => exact D.gepbar1_gep ih₁ ih₂ ih₃
  | gepbar1_vgep _ _ _ ih₁ ih₂ ih₃ => exact D.gepbar1_vgep ih₁ ih₂ ih₃
  | path_two _ _ ih₁ ih₂ => exact D.path_two ih₁ ih₂
  | path_more _ _ ih₁ ih₂ => exact D.path_more ih₁ ih₂
  | M_ls _ _ ih₁ ih₂ => exact D.M_ls ih₁ ih₂
  | M_Fbar _ _ ih₁ ih₂ => exact D.M_Fbar ih₁ ih₂
  | M_F _ _ _ ih₁ ih₂ ih₃ => exact D.M_F ih₁ ih₂ ih₃
  | M_gep _ _ _ ih₁ ih₂ ih₃ => exact D.M_gep ih₁ ih₂ ih₃
  | M_gepbar _ _ _ ih₁ ih₂ ih₃ => exact D.M_gepbar ih₁ ih₂ ih₃
  | Mb_sl _ _ ih₁ ih₂ => exact D.Mb_sl ih₁ ih₂
  | Mb_F _ _ ih₁ ih₂ => exact D.Mb_F ih₁ ih₂
  | Mb_FF _ _ _ ih₁ ih₂ ih₃ => exact D.Mb_FF ih₁ ih₂ ih₃
  | Mb_gep _ _ _ ih₁ ih₂ ih₃ => exact D.Mb_gep ih₁ ih₂ ih₃
  | Mb_gepbar _ _ _ ih₁ ih₂ ih₃ => exact D.Mb_gepbar ih₁ ih₂ ih₃
  | Fo_addr hx | Fo_F hx | Fo_gep hx | Fobar_addr hx | Fobar_F hx | Fobar_gep hx | Ft_vgep hx
  | Ft_F hx | Ft_gep hx | Ftbar_vgep hx | Ftbar_F hx | Ftbar_gep hx | V_Ft hx | V_Fo hx =>
    cases hx
  | Ab1_vgep _ _ ih => exact ⟨_, ih, .refl⟩
  | Ab1_F _ _ _ ih₁ ih₂ =>
    obtain ⟨x, h, hs⟩ := ih₁; exact ⟨x, h, hs.tail (.inl ih₂)⟩
  | Ab1_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨x, h, hs⟩ := ih₁; exact ⟨x, h, hs.tail (.inr ⟨_, ih₂⟩)⟩
  | Ab2_addr _ _ _ ih₁ ih₂ =>
    obtain ⟨x, hv, hs⟩ := ih₁
    exact D.Ftbar_vgep rfl hv
      (Star.build_head (R := StepBar E .rooted) (Q := D E .rooted .Fobar)
        (fun hr hq => hr.elim (fun hf => D.Fobar_F rfl hf hq) fun ⟨_, hg⟩ => D.Fobar_gep rfl hg hq)
        hs (D.Fobar_addr rfl ih₂))
  | Ab3_addr _ _ _ ih₁ ih₂ => exact ⟨_, ih₁, D.Fo_addr rfl ih₂⟩
  | Ab3_F _ _ _ ih₁ ih₂ =>
    obtain ⟨o, h₁, h₂⟩ := ih₁; exact ⟨o, h₁, D.Fo_F rfl h₂ ih₂⟩
  | Ab3_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨o, h₁, h₂⟩ := ih₁; exact ⟨o, h₁, D.Fo_gep rfl h₂ ih₂⟩
  | Ab_base _ _ ih => exact ih
  | Ab_F _ _ _ ih₁ ih₂ =>
    obtain ⟨o, h₁, h₂⟩ := ih₂; exact ⟨o, D.Ftbar_F rfl ih₁ h₁, h₂⟩
  | Ab_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨o, h₁, h₂⟩ := ih₂; exact ⟨o, D.Ftbar_gep rfl ih₁ h₁, h₂⟩
  | Af1_vgep _ _ ih => exact ⟨_, .refl, ih⟩
  | Af1_F _ _ _ ih₁ ih₂ =>
    obtain ⟨x, hs, hv⟩ := ih₂; exact ⟨x, Star.head (.inl ih₁) hs, hv⟩
  | Af1_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨x, hs, hv⟩ := ih₂; exact ⟨x, Star.head (.inr ⟨_, ih₁⟩) hs, hv⟩
  | Af2_addr _ _ _ ih₁ ih₂ =>
    obtain ⟨x, hs, hv⟩ := ih₂
    exact D.Ft_vgep rfl
      (Star.build_tail (R := Step E .rooted) (P := D E .rooted .Fo) (D.Fo_addr rfl ih₁)
        (fun hp hr => hr.elim (D.Fo_F rfl hp) fun ⟨_, hg⟩ => D.Fo_gep rfl hp hg) hs) hv
  | Af3_addr _ _ _ ih₁ ih₂ => exact ⟨_, D.Fobar_addr rfl ih₁, ih₂⟩
  | Af3_F _ _ _ ih₁ ih₂ =>
    obtain ⟨o, h₁, h₂⟩ := ih₂; exact ⟨o, D.Fobar_F rfl ih₁ h₁, h₂⟩
  | Af3_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨o, h₁, h₂⟩ := ih₂; exact ⟨o, D.Fobar_gep rfl ih₁ h₁, h₂⟩
  | Af_base _ _ ih => exact ih
  | Af_F _ _ _ ih₁ ih₂ =>
    obtain ⟨o, h₁, h₂⟩ := ih₁; exact ⟨o, h₁, D.Ft_F rfl h₂ ih₂⟩
  | Af_gep _ _ _ ih₁ ih₂ =>
    obtain ⟨o, h₁, h₂⟩ := ih₁; exact ⟨o, h₁, D.Ft_gep rfl h₂ ih₂⟩
  | V_Ab _ _ ih => obtain ⟨o, h₁, h₂⟩ := ih; exact D.V_Ft rfl h₁ h₂
  | V_Af _ _ ih => obtain ⟨o, h₁, h₂⟩ := ih; exact D.V_Fo rfl h₁ h₂

/-- **The anchored rules derive exactly the aliases of the rooted rules**, on any graph whose
    edges carry terminal labels (as `buildBigraph`'s do). -/
theorem anchored_iff {N : Type} {E : Sym → N → N → Prop} (hE : ∀ X u v, E X u v → Terminal X)
    {u v : N} : D E .rooted .V u v ↔ D E .anchored .V u v :=
  ⟨rooted_to_anchored hE, anchored_to_rooted hE⟩

/-- `floor_sound` for the anchored rules. -/
theorem floor_sound_anchored {P O : Type} {g : Prog P O} (hm : NoLoad g) {p q : P}
    (h : MayAlias g p q) :
    D (Edge g) .anchored .V (.inl p) (.inl q) ∨ ∃ l, FiFree g p l ∧ FiFree g q l :=
  (floor_sound hm h).imp (anchored_iff (edge_terminal g)).mp id

/-- The anchored rules, too, only add to master's grammar. -/
theorem D_mono_anchored {N : Type} {E : Sym → N → N → Prop}
    (hE : ∀ X u v, E X u v → Terminal X) {u v : N} (h : D E .none .V u v) : D E .anchored .V u v :=
  (anchored_iff hE).mp (D_mono h)

/-! ## Loads: the floor rules reduce soundness to master's matched labels

With loads, a points-to fact can flow through memory: `q = *p` reads what `*p' = r` stored when
`p` and `p'` may point to the same location. The grammar follows that flow only if it derives the
side alias `V p' p`, so a missing alias anywhere can cut a flow elsewhere, and `floor_sound`'s
disjunction does not localize. The statement here is conditional instead. `FiFreeL` is the part of
`Pts` whose value flow has no field-insensitive step (the side aliases at loads may use any). If
master's grammar derives `V` for every two pointers with such facts in one location (`hm`), then
the extended grammar derives every alias of the reference, loads and stores included. So the
floor rules leave no obligation of their own; what remains is master's matched-label reasoning,
which `chain_gap` shows incomplete (the chain sums proposed in #1978 narrow it). -/

/-- The points-to facts whose value flow has no field-insensitive statement. At a load the two
    pointers that meet in memory may have any points-to fact. -/
inductive FiFreeL {P O : Type} (g : Prog P O) : P → O × Nat → Prop where
  | addr {p o} : Stmt.addr p o ∈ g.stmts → 0 < g.size o → FiFreeL g p (o, 0)
  | copy {q p l} : Stmt.copy q p ∈ g.stmts → FiFreeL g p l → FiFreeL g q l
  | gep {q p k o f} : Stmt.gep q p k ∈ g.stmts → FiFreeL g p (o, f) → f + k < g.size o →
      FiFreeL g q (o, f + k)
  | load {q p p' r l l'} : Stmt.load q p ∈ g.stmts → Pts g p l → Stmt.store p' r ∈ g.stmts →
      Pts g p' l → FiFreeL g r l' → FiFreeL g q l'

/-- What the extended grammar derives for one points-to fact: the erased flow from its object
    both ways, and either a value flow without a variant GEP or a flow through one, both ways. -/
def Reach {P O : Type} (g : Prog P O) (p : P) (l : O × Nat) : Prop :=
  D (Edge g) .rooted .Fo (.inr l.1) (.inl p) ∧ D (Edge g) .rooted .Fobar (.inl p) (.inr l.1) ∧
    (FiFreeL g p l ∨
      (D (Edge g) .rooted .Ft (.inr l.1) (.inl p) ∧ D (Edge g) .rooted .Ftbar (.inl p) (.inr l.1)))

/-- Two facts in one location give the alias, through the floor rules when either passes a
    variant GEP, and through master's rules (`hm`) otherwise. -/
theorem reach_alias {P O : Type} {g : Prog P O}
    (hm : ∀ p q l, FiFreeL g p l → FiFreeL g q l → D (Edge g) .rooted .V (.inl p) (.inl q))
    {p q : P} {l : O × Nat} (hp : Reach g p l) (hq : Reach g q l) :
    D (Edge g) .rooted .V (.inl p) (.inl q) := by
  obtain ⟨_, hpob, hps⟩ := hp
  obtain ⟨hqo, _, hqs⟩ := hq
  rcases hps with hpf | ⟨_, hptb⟩
  · rcases hqs with hqf | ⟨hqt, _⟩
    · exact hm p q l hpf hqf
    · exact .V_Fo rfl hpob hqt
  · exact .V_Ft rfl hptb hqo

/-- Every points-to fact is reached, given master's matched-label aliases. -/
theorem pts_reach {P O : Type} {g : Prog P O}
    (hm : ∀ p q l, FiFreeL g p l → FiFreeL g q l → D (Edge g) .rooted .V (.inl p) (.inl q))
    {p : P} {l : O × Nat} (h : Pts g p l) : Reach g p l := by
  induction h with
  | addr hs hz =>
    exact ⟨.Fo_addr rfl (.edge (.addr hs)), .Fobar_addr rfl (.edge (.addrbar hs)),
      .inl (.addr hs hz)⟩
  | copy hs _ ih =>
    obtain ⟨ho, hob, hsp⟩ := ih
    have hf : D (Edge g) .rooted .F _ _ := .F_copy .F_eps (.edge (.copy hs))
    have hb : D (Edge g) .rooted .Fbar _ _ := .Fbar_copy (.edge (.copybar hs)) .Fbar_eps
    exact ⟨.Fo_F rfl ho hf, .Fobar_F rfl hb hob,
      hsp.imp (FiFreeL.copy hs) fun ⟨ht, htb⟩ => ⟨.Ft_F rfl ht hf, .Ftbar_F rfl hb htb⟩⟩
  | gep hs _ hz ih =>
    obtain ⟨ho, hob, hsp⟩ := ih
    exact ⟨.Fo_gep rfl ho (.edge (.gep hs)), .Fobar_gep rfl (.edge (.gepbar hs)) hob,
      hsp.imp (fun hf => FiFreeL.gep hs hf hz) fun ⟨ht, htb⟩ =>
        ⟨.Ft_gep rfl ht (.edge (.gep hs)), .Ftbar_gep rfl (.edge (.gepbar hs)) htb⟩⟩
  | fi hs _ _ ih =>
    obtain ⟨ho, hob, _⟩ := ih
    have hf : D (Edge g) .rooted .F _ _ := .F_copy .F_eps (.copy_vgep (.edge (.vgep hs)))
    have hb : D (Edge g) .rooted .Fbar _ _ :=
      .Fbar_copy (.copybar_vgep (.edge (.vgepbar hs))) .Fbar_eps
    exact ⟨.Fo_F rfl ho hf, .Fobar_F rfl hb hob,
      .inr ⟨.Ft_vgep rfl ho (.edge (.vgep hs)), .Ftbar_vgep rfl (.edge (.vgepbar hs)) hob⟩⟩
  | load hl hp hst hp' _ ihp ihp' ihr =>
    have hv : D (Edge g) .rooted .V _ _ := reach_alias hm ihp' ihp
    have hvb : D (Edge g) .rooted .V _ _ := reach_alias hm ihp ihp'
    have hf : D (Edge g) .rooted .F _ _ := .F_store .F_eps (.edge (.store hst)) hv (.edge (.load hl))
    have hb : D (Edge g) .rooted .Fbar _ _ :=
      .Fbar_load (.edge (.loadbar hl)) hvb (.edge (.storebar hst)) .Fbar_eps
    obtain ⟨ho, hob, hsp⟩ := ihr
    exact ⟨.Fo_F rfl ho hf, .Fobar_F rfl hb hob,
      hsp.imp (FiFreeL.load hl hp hst hp') fun ⟨ht, htb⟩ => ⟨.Ft_F rfl ht hf, .Ftbar_F rfl hb htb⟩⟩

/-- **With loads, the extended grammar derives every alias of the reference, given that master's
    rules derive the aliases of value flows without a variant GEP** (`hm`). The floor rules add no
    obligation of their own. -/
theorem floor_sound_loads {P O : Type} {g : Prog P O}
    (hm : ∀ p q l, FiFreeL g p l → FiFreeL g q l → D (Edge g) .rooted .V (.inl p) (.inl q))
    {p q : P} (h : MayAlias g p q) : D (Edge g) .rooted .V (.inl p) (.inl q) := by
  obtain ⟨l, hp, hq⟩ := h
  exact reach_alias hm (pts_reach hm hp) (pts_reach hm hq)

/-- The same for the anchored rules: the premise is stated for the rooted grammar, which derives
    the same `V` (`anchored_iff`). -/
theorem floor_sound_loads_anchored {P O : Type} {g : Prog P O}
    (hm : ∀ p q l, FiFreeL g p l → FiFreeL g q l → D (Edge g) .rooted .V (.inl p) (.inl q))
    {p q : P} (h : MayAlias g p q) : D (Edge g) .anchored .V (.inl p) (.inl q) :=
  (anchored_iff (edge_terminal g)).mp (floor_sound_loads hm h)

/-! The premise `hm` is satisfiable with a load and a variant GEP. `loadEx`: `c` is a one-field
cell, `o` a two-field struct; `0 = &c; 1 = &o; 2 = 1 + ?; *0 = 2; 3 = *0; 4 = &1->f1`. Pointer 3
reaches field 1 of `o` only through memory and the variant GEP, and pointer 4 through field 1. -/

/-- The program of the example; objects `false` (`c`, one field) and `true` (`o`, two fields). -/
def loadEx : Prog Nat Bool where
  stmts := [.addr 0 false, .addr 1 true, .fi 2 1, .store 0 2, .load 3 0, .gep 4 1 1]
  size := fun b => if b then 2 else 1

/-- The value flows of `loadEx` without a variant GEP: one pointer per location. -/
theorem loadEx_fifree {p : Nat} {l : Bool × Nat} (h : FiFreeL loadEx p l) :
    (p = 0 ∧ l = (false, 0)) ∨ (p = 1 ∧ l = (true, 0)) ∨ (p = 4 ∧ l = (true, 1)) := by
  induction h with
  | addr hs _ =>
    simp [loadEx] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | copy hs => simp [loadEx] at hs
  | gep hs _ _ ih =>
    simp [loadEx] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    rcases ih with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · cases h; simp
    · exact absurd h (by decide)
  | load _ _ hst _ _ ih =>
    simp [loadEx] at hst
    obtain ⟨rfl, rfl⟩ := hst
    rcases ih with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- Master's rules derive the aliases `hm` asks for in `loadEx`. -/
theorem loadEx_hm : ∀ p q l, FiFreeL loadEx p l → FiFreeL loadEx q l →
    D (Edge loadEx) .rooted .V (.inl p) (.inl q) := by
  intro p q l hp hq
  have v0 : D (Edge loadEx) .rooted .V (.inl 0) (.inl 0) :=
    .V_addr (.edge (.addrbar (o := false) (by decide))) (.edge (.addr (by decide)))
  have v1 : D (Edge loadEx) .rooted .V (.inl 1) (.inl 1) :=
    .V_addr (.edge (.addrbar (o := true) (by decide))) (.edge (.addr (by decide)))
  have v4 : D (Edge loadEx) .rooted .V (.inl 4) (.inl 4) :=
    .V_gep (i := 1) (.edge (.gepbar (by decide))) v1 (.edge (.gep (by decide)))
  rcases loadEx_fifree hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases loadEx_fifree hq with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first | exact v0 | exact v1 | exact v4 | exact absurd h (by decide)

/-- **The load case is not vacuous**: in `loadEx`, which satisfies `hm`, the extended grammar
    derives the alias of 3 and 4, which runs through memory and a variant GEP. -/
theorem loadEx_alias : D (Edge loadEx) .rooted .V (.inl 3) (.inl 4) := by
  have h0 : Pts loadEx 0 (false, 0) := .addr (by decide) (by decide)
  have h1 : Pts loadEx 1 (true, 0) := .addr (by decide) (by decide)
  have h2 : Pts loadEx 2 (true, 1) := .fi (f := 0) (by decide) h1 (by decide)
  have h3 : Pts loadEx 3 (true, 1) := .load (p := 0) (by decide) h0 (by decide) h0 h2
  have h4 : Pts loadEx 4 (true, 1) := .gep (k := 1) (by decide) h1 (by decide)
  exact floor_sound_loads loadEx_hm ⟨_, h3, h4⟩

end SvfGrammar
