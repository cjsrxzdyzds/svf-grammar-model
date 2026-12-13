import SvfGrammar
import SvfPeg

/-!
# SVF's CFL alias analysis at field 0 (2026-12-11)

A GEP whose constant field index is 0 does not move a pointer: in the reference of `SvfGrammar`,
`gep q p 0` gives `q` exactly the locations of `p` (`f + 0 = f`). SVF's CFL builders label such a
GEP `gep_0` (`buildBigraph` and `buildBiPEGgraph` label a normal GEP with its constant field index),
and neither grammar treats `gep_0` as a step that keeps the location. Relating a pointer and the result
of its field-0 GEP needs a derivation that crosses one `gep_0` edge and no other edge. The rules that
use `gep_0` all need something else: one `gepbar_0` (`gepbar_i V gep_i`), two or more
(`gepbarpath V gep_0`, PEG's `ArrayPath V gep_0`), or, in the PAG grammar, a following variant GEP or
`gep_1` (`gep_1 -> gep_0 F vgep | gep_0 F gep_1`), which gives a step to field 1. So in `ffEx`, a
pointer to a struct and a pointer to its first field, which hold the same address, do not alias for
CFL (SVF-tools/SVF#1987: all four modes, on master `584e3bd3`).

Results:
- `field0_gap`: in `ffEx` (`a = &s; r = &a->x`) the reference has `a` and `r` alias, and no
  grammar of `SvfGrammar.D` derives `V` between them in either direction: neither master's nor
  master's with the floor rules, rooted or anchored. `peg_field0_gap`: neither does the PEG
  grammar, with the walk (`DP`, master) or with the rooted rules (`DV`, SVF-tools/SVF#1986).
- The repair is the two productions `copy -> gep_0; copybar -> gepbar_0`, in both grammar files.
  No production derives `gep_0` or `gepbar_0` (`gep_derived_edge`, `gepbar_derived_edge`,
  `DP.edge_of`, `DV.edge_of`), so the productions apply exactly at the `gep_0` edges, and adding
  them is adding a copy edge beside each of those edges: the graphs `Zero` and `ZeroP`.
  `zero_mono`, `peg_zero_mono`, `pegv_zero_mono`: the repair only adds derivations, so no alias
  that SVF answers now is lost. `field0_fixed`, `peg_field0_fixed`: the alias of `ffEx` is derived.
- `chain_alias`: without loads, with the repair, two pointers reached from one object through
  copies and constant GEPs whose non-zero labels form the same sequence are related by `V`.
  `field0_floor_sound`: without loads, with the repair and the floor rules, every alias of the
  reference is derived, or both pointers reach the same field (`s.sum = t.sum`) through GEP chains
  whose non-zero labels differ as sequences. That remaining case is the chain sums' (the
  gap of `chain_gap`); `chain_gap_field0` shows the repair does not close it.
- `pts_zc`: in the reference a field-0 GEP is a copy: `zc` turns every `gep q p 0` into
  `copy q p`, and `Pts` does not change. `field0_sound_loads`: with loads and stores, the repair
  and the floor rules derive every alias of the reference, given master's matched-label aliases in
  the program whose field-0 GEPs are copies (the premise `hm` of `floor_sound_loads`, for
  `zc g`). The premise is not true of every program: `chainEx` refutes it
  (`SvfField0Limits.hm_not_general`).

What this is not:
- The reference reads `&o` as field 0 of `o` (`Pts.addr`), so a struct and its first field are
  one location. SVF's Andersen analysis keeps a base object and its first field apart unless
  `-ff-eq-base` is set, so through memory it misses the same flows; that is not modelled here.
- A GEP whose first index is a non-zero constant is labelled by its other indices on master
  (SVF-tools/SVF#1657); with SVF-tools/SVF#1988 it is a variant GEP. The repair reads a `gep_0`
  label as a GEP that does not move. That is wrong for such GEPs without #1988, and also with #1988
  for a later array index, as in `&(*rows)[1].x`, whose index SVF drops by default
  (`SvfField0Limits.slots`, `forced`).
- Precision and cost are not modelled. `SvfField0Limits` has counterexamples to precision: pointers
  that the repair relates although their points-to sets are disjoint.
- SVF's parser, normalizer, label encoding and graph builder are read, not proved.
-/

namespace SvfField0

open SvfGrammar

/-! ## The gap in the PAG grammar -/

/-- `struct S { int *x; int *y; } s; a = &s; r = &a->x;`: pointers `a = 0` and `r = 1`; `s` has
    two fields. The GEP to the first field has field index 0. -/
def ffEx : Prog (Fin 2) Unit where
  stmts := [.addr 0 (), .gep 1 0 0]
  size := fun _ => 2

/-- What a derivation says in a graph whose GEP edges all have label 0 and that has no variant
    GEP, load or store edge, for a set `z` of nodes: a `gep_0` edge ends in `z` and a `gepbar_0`
    edge starts in it; every other edge, `F`, `Fbar` and `V` keep membership. The floor rules'
    `Fo` and `Fobar` are unconstrained; the symbols that only the excluded edges produce hold
    nowhere. -/
def RespZ {N : Type} (z : N → Prop) : Sym → N → N → Prop
  | .gep i, _, v => i = 0 ∧ z v
  | .gepbar i, u, _ => i = 0 ∧ z u
  | .gepbarpath, u, _ => z u
  | .addr, u, v | .addrbar, u, v | .copy, u, v | .copybar, u, v => (z u ↔ z v)
  | .F, u, v | .Fbar, u, v | .V, u, v => (z u ↔ z v)
  | .Fo, _, _ | .Fobar, _, _ => True
  | .vgep, _, _ | .vgepbar, _, _ | .store, _, _ | .storebar, _, _ => False
  | .load, _, _ | .loadbar, _, _ | .Memflow, _, _ | .Memflowbar, _, _ => False
  | .Ft, _, _ | .Ftbar, _, _ => False
  | .Ab1, _, _ | .Ab2, _, _ | .Ab3, _, _ | .Ab, _, _ => False
  | .Af1, _, _ | .Af2, _, _ | .Af3, _, _ | .Af, _, _ => False

/-- **Every derivation respects `RespZ`** when every edge does, for each of the three grammars. -/
theorem D_respZ {N : Type} {E : Sym → N → N → Prop} {ext : Ext} (z : N → Prop)
    (hE : ∀ X u v, E X u v → RespZ z X u v) {X : Sym} {u v : N} (h : D E ext X u v) :
    RespZ z X u v := by
  induction h with
  | edge he => exact hE _ _ _ he
  | F_eps | Fbar_eps => exact Iff.rfl
  | F_copy _ _ ih₁ ih₂ | F_FF _ _ ih₁ ih₂ | Fbar_copy _ _ ih₁ ih₂ | V_addr _ _ ih₁ ih₂ =>
    simp only [RespZ] at *; exact ih₁.trans ih₂
  | V_flow _ _ _ ih₁ ih₂ ih₃ => simp only [RespZ] at *; exact ih₁.trans (ih₂.trans ih₃)
  | V_gep _ _ _ ih₁ _ ih₃ | V_gepF _ _ _ ih₁ _ ih₃ | V_gepFbar _ _ _ ih₁ _ ih₃ =>
    simp only [RespZ] at *; exact iff_of_true ih₁.2 ih₃.2
  | V_path _ _ _ ih₁ _ ih₃ => simp only [RespZ] at *; exact iff_of_true ih₁ ih₃.2
  | path_two _ _ ih₁ _ => simp only [RespZ] at *; exact ih₁.2
  | path_more _ _ ih₁ _ => simp only [RespZ] at *; exact ih₁
  | gep1_gep | gepbar1_gep => simp [RespZ] at *
  | Fo_addr | Fo_F | Fo_gep | Fobar_addr | Fobar_F | Fobar_gep => simp only [RespZ]
  | F_addr | F_store | F_mem | Fbar_addr | Fbar_load | Fbar_mem | copy_vgep | copybar_vgep
  | gep1_vgep | gepbar1_vgep | M_ls | M_Fbar | M_F | M_gep | M_gepbar | Mb_sl | Mb_F | Mb_FF
  | Mb_gep | Mb_gepbar | Ft_vgep | Ft_F | Ft_gep | Ftbar_vgep | Ftbar_F | Ftbar_gep | V_Ft | V_Fo
  | Ab1_vgep | Ab1_F | Ab1_gep | Ab2_addr | Ab3_addr | Ab3_F | Ab3_gep | Ab_base | Ab_F | Ab_gep
  | Af1_vgep | Af1_F | Af1_gep | Af2_addr | Af3_addr | Af3_F | Af3_gep | Af_base | Af_F | Af_gep
  | V_Ab | V_Af => simp only [RespZ] at *

/-- The edges of `ffEx` respect `RespZ` for the set `{r}`. -/
theorem ffEx_respZ : ∀ X u v, Edge ffEx X u v → RespZ (fun n => n = .inl 1) X u v := by
  intro X u v h
  cases h <;> rename_i hm <;> simp [ffEx] at hm <;> simp [RespZ, hm]

/-- **A struct pointer and a pointer to its first field do not alias for CFL.** In the reference
    `a` and `r = &a->x` point to the same location; no grammar of `D` (master's, or with the floor
    rules, rooted or anchored) derives `V` between them, in either direction. -/
theorem field0_gap :
    MayAlias ffEx 0 1 ∧ ∀ ext, ¬ D (Edge ffEx) ext .V (.inl 0) (.inl 1) ∧
      ¬ D (Edge ffEx) ext .V (.inl 1) (.inl 0) := by
  have ha : Pts ffEx 0 ((), 0) := Pts.addr (p := 0) (o := ()) (by decide) (by decide)
  refine ⟨⟨((), 0), ha,
    Pts.gep (q := 1) (p := 0) (k := 0) (o := ()) (f := 0) (by decide) ha (by decide)⟩,
    fun ext => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := D_respZ _ ffEx_respZ h; simp [RespZ] at this
  · have := D_respZ _ ffEx_respZ h; simp [RespZ] at this

/-! ## The repair: `copy -> gep_0; copybar -> gepbar_0` -/

/-- **No production derives `gep_i` for `i ≠ 1`**, so a production with `gep_0` on its right side
    applies only at `gep_0` edges. -/
theorem gep_derived_edge {N : Type} {E : Sym → N → N → Prop} {ext : Ext} {i : Nat} (hi : i ≠ 1)
    {u v : N} (h : D E ext (.gep i) u v) : E (.gep i) u v := by
  generalize hX : Sym.gep i = X at h
  revert hX
  induction h <;> intro hX <;> cases hX <;> first | assumption | exact absurd rfl hi

/-- The same for `gepbar_i`. -/
theorem gepbar_derived_edge {N : Type} {E : Sym → N → N → Prop} {ext : Ext} {i : Nat}
    (hi : i ≠ 1) {u v : N} (h : D E ext (.gepbar i) u v) : E (.gepbar i) u v := by
  generalize hX : Sym.gepbar i = X at h
  revert hX
  induction h <;> intro hX <;> cases hX <;> first | assumption | exact absurd rfl hi

/-- The graph with the repair: a copy edge beside every `gep_0` edge, and a `copybar` edge beside
    every `gepbar_0` edge. By `gep_derived_edge`, deriving over `Zero E` is deriving over `E` with
    the productions `copy -> gep_0; copybar -> gepbar_0` added. -/
inductive Zero {N : Type} (E : Sym → N → N → Prop) : Sym → N → N → Prop where
  | edge {X u v} : E X u v → Zero E X u v
  | copy {u v} : E (.gep 0) u v → Zero E .copy u v
  | copybar {u v} : E (.gepbar 0) u v → Zero E .copybar u v

/-- **Derivations grow with the graph.** -/
theorem D_graph_mono {N : Type} {E E' : Sym → N → N → Prop} {ext : Ext}
    (hEE : ∀ X u v, E X u v → E' X u v) {X : Sym} {u v : N} (h : D E ext X u v) :
    D E' ext X u v := by
  induction h with
  | edge he => exact .edge (hEE _ _ _ he)
  | F_eps => exact .F_eps
  | F_copy _ _ ih1 ih2 => exact .F_copy ih1 ih2
  | F_addr _ _ ih1 ih2 => exact .F_addr ih1 ih2
  | F_store _ _ _ _ ih1 ih2 ih3 ih4 => exact .F_store ih1 ih2 ih3 ih4
  | F_mem _ _ _ ih1 ih2 ih3 => exact .F_mem ih1 ih2 ih3
  | F_FF _ _ ih1 ih2 => exact .F_FF ih1 ih2
  | Fbar_eps => exact .Fbar_eps
  | Fbar_copy _ _ ih1 ih2 => exact .Fbar_copy ih1 ih2
  | Fbar_addr _ _ ih1 ih2 => exact .Fbar_addr ih1 ih2
  | Fbar_load _ _ _ _ ih1 ih2 ih3 ih4 => exact .Fbar_load ih1 ih2 ih3 ih4
  | Fbar_mem _ _ _ ih1 ih2 ih3 => exact .Fbar_mem ih1 ih2 ih3
  | V_flow _ _ _ ih1 ih2 ih3 => exact .V_flow ih1 ih2 ih3
  | V_addr _ _ ih1 ih2 => exact .V_addr ih1 ih2
  | V_gep _ _ _ ih1 ih2 ih3 => exact .V_gep ih1 ih2 ih3
  | V_path _ _ _ ih1 ih2 ih3 => exact .V_path ih1 ih2 ih3
  | V_gepF _ _ _ ih1 ih2 ih3 => exact .V_gepF ih1 ih2 ih3
  | V_gepFbar _ _ _ ih1 ih2 ih3 => exact .V_gepFbar ih1 ih2 ih3
  | copy_vgep _ ih1 => exact .copy_vgep ih1
  | copybar_vgep _ ih1 => exact .copybar_vgep ih1
  | gep1_vgep _ _ _ ih1 ih2 ih3 => exact .gep1_vgep ih1 ih2 ih3
  | gep1_gep _ _ _ ih1 ih2 ih3 => exact .gep1_gep ih1 ih2 ih3
  | gepbar1_gep _ _ _ ih1 ih2 ih3 => exact .gepbar1_gep ih1 ih2 ih3
  | gepbar1_vgep _ _ _ ih1 ih2 ih3 => exact .gepbar1_vgep ih1 ih2 ih3
  | path_two _ _ ih1 ih2 => exact .path_two ih1 ih2
  | path_more _ _ ih1 ih2 => exact .path_more ih1 ih2
  | M_ls _ _ ih1 ih2 => exact .M_ls ih1 ih2
  | M_Fbar _ _ ih1 ih2 => exact .M_Fbar ih1 ih2
  | M_F _ _ _ ih1 ih2 ih3 => exact .M_F ih1 ih2 ih3
  | M_gep _ _ _ ih1 ih2 ih3 => exact .M_gep ih1 ih2 ih3
  | M_gepbar _ _ _ ih1 ih2 ih3 => exact .M_gepbar ih1 ih2 ih3
  | Mb_sl _ _ ih1 ih2 => exact .Mb_sl ih1 ih2
  | Mb_F _ _ ih1 ih2 => exact .Mb_F ih1 ih2
  | Mb_FF _ _ _ ih1 ih2 ih3 => exact .Mb_FF ih1 ih2 ih3
  | Mb_gep _ _ _ ih1 ih2 ih3 => exact .Mb_gep ih1 ih2 ih3
  | Mb_gepbar _ _ _ ih1 ih2 ih3 => exact .Mb_gepbar ih1 ih2 ih3
  | Fo_addr hx _ ih1 => exact .Fo_addr hx ih1
  | Fo_F hx _ _ ih1 ih2 => exact .Fo_F hx ih1 ih2
  | Fo_gep hx _ _ ih1 ih2 => exact .Fo_gep hx ih1 ih2
  | Fobar_addr hx _ ih1 => exact .Fobar_addr hx ih1
  | Fobar_F hx _ _ ih1 ih2 => exact .Fobar_F hx ih1 ih2
  | Fobar_gep hx _ _ ih1 ih2 => exact .Fobar_gep hx ih1 ih2
  | Ft_vgep hx _ _ ih1 ih2 => exact .Ft_vgep hx ih1 ih2
  | Ft_F hx _ _ ih1 ih2 => exact .Ft_F hx ih1 ih2
  | Ft_gep hx _ _ ih1 ih2 => exact .Ft_gep hx ih1 ih2
  | Ftbar_vgep hx _ _ ih1 ih2 => exact .Ftbar_vgep hx ih1 ih2
  | Ftbar_F hx _ _ ih1 ih2 => exact .Ftbar_F hx ih1 ih2
  | Ftbar_gep hx _ _ ih1 ih2 => exact .Ftbar_gep hx ih1 ih2
  | V_Ft hx _ _ ih1 ih2 => exact .V_Ft hx ih1 ih2
  | V_Fo hx _ _ ih1 ih2 => exact .V_Fo hx ih1 ih2
  | Ab1_vgep hx _ ih1 => exact .Ab1_vgep hx ih1
  | Ab1_F hx _ _ ih1 ih2 => exact .Ab1_F hx ih1 ih2
  | Ab1_gep hx _ _ ih1 ih2 => exact .Ab1_gep hx ih1 ih2
  | Ab2_addr hx _ _ ih1 ih2 => exact .Ab2_addr hx ih1 ih2
  | Ab3_addr hx _ _ ih1 ih2 => exact .Ab3_addr hx ih1 ih2
  | Ab3_F hx _ _ ih1 ih2 => exact .Ab3_F hx ih1 ih2
  | Ab3_gep hx _ _ ih1 ih2 => exact .Ab3_gep hx ih1 ih2
  | Ab_base hx _ ih1 => exact .Ab_base hx ih1
  | Ab_F hx _ _ ih1 ih2 => exact .Ab_F hx ih1 ih2
  | Ab_gep hx _ _ ih1 ih2 => exact .Ab_gep hx ih1 ih2
  | Af1_vgep hx _ ih1 => exact .Af1_vgep hx ih1
  | Af1_F hx _ _ ih1 ih2 => exact .Af1_F hx ih1 ih2
  | Af1_gep hx _ _ ih1 ih2 => exact .Af1_gep hx ih1 ih2
  | Af2_addr hx _ _ ih1 ih2 => exact .Af2_addr hx ih1 ih2
  | Af3_addr hx _ _ ih1 ih2 => exact .Af3_addr hx ih1 ih2
  | Af3_F hx _ _ ih1 ih2 => exact .Af3_F hx ih1 ih2
  | Af3_gep hx _ _ ih1 ih2 => exact .Af3_gep hx ih1 ih2
  | Af_base hx _ ih1 => exact .Af_base hx ih1
  | Af_F hx _ _ ih1 ih2 => exact .Af_F hx ih1 ih2
  | Af_gep hx _ _ ih1 ih2 => exact .Af_gep hx ih1 ih2
  | V_Ab hx _ ih1 => exact .V_Ab hx ih1
  | V_Af hx _ ih1 => exact .V_Af hx ih1

/-- **The repair only adds derivations**, for each of the three grammars: no alias that SVF's CFL
    analysis answers now is lost. -/
theorem zero_mono {N : Type} {E : Sym → N → N → Prop} {ext : Ext} {X : Sym} {u v : N}
    (h : D E ext X u v) : D (Zero E) ext X u v :=
  D_graph_mono (fun _ _ _ he => .edge he) h

/-- **The repair derives the alias of `ffEx`**, both ways, in every grammar. -/
theorem field0_fixed (ext : Ext) :
    D (Zero (Edge ffEx)) ext .V (.inl 0) (.inl 1) ∧ D (Zero (Edge ffEx)) ext .V (.inl 1) (.inl 0) := by
  have hg : Stmt.gep (1 : Fin 2) 0 0 ∈ ffEx.stmts := by decide
  have ha : D (Zero (Edge ffEx)) ext .V (.inl 0) (.inl 0) :=
    .V_addr (.edge (.edge (.addrbar (p := 0) (o := ()) (by decide))))
      (.edge (.edge (.addr (p := 0) (o := ()) (by decide))))
  exact ⟨.V_flow .Fbar_eps ha (.F_copy .F_eps (.edge (.copy (.gep hg)))),
    .V_flow (.Fbar_copy (.edge (.copybar (.gepbar hg))) .Fbar_eps) ha .F_eps⟩

/-! ## Without loads, only the chain sums remain -/

/-- A pointer reached from object `o` by an address, copies and constant GEPs; the list holds the
    GEPs' field labels in order. -/
inductive Chain {P O : Type} (g : Prog P O) (o : O) : P → List Nat → Prop where
  | addr {p} : Stmt.addr p o ∈ g.stmts → Chain g o p []
  | copy {q p s} : Stmt.copy q p ∈ g.stmts → Chain g o p s → Chain g o q s
  | gep {q p k s} : Stmt.gep q p k ∈ g.stmts → Chain g o p s → Chain g o q (s ++ [k])

/-- The non-zero labels of a chain, in order. -/
def nz (s : List Nat) : List Nat := s.filter (fun k => k != 0)

theorem nz_zero (s : List Nat) : nz (s ++ [0]) = nz s := by simp [nz]

theorem nz_ne {k : Nat} (hk : k ≠ 0) (s : List Nat) : nz (s ++ [k]) = nz s ++ [k] := by
  simp [nz, hk]

/-- **Matched labels are complete with the repair, without loads**: two pointers reached from one
    object whose GEP chains have the same non-zero labels in the same order are related by `V`,
    in every grammar. -/
theorem chain_alias {P O : Type} {g : Prog P O} {ext : Ext} {o : O} {p : P} {s : List Nat}
    (hp : Chain g o p s) : ∀ {q : P} {t : List Nat}, Chain g o q t → nz s = nz t →
      D (Zero (Edge g)) ext .V (.inl p) (.inl q) := by
  induction hp with
  | addr hp0 =>
    intro q t hq hst
    induction hq with
    | addr hq0 => exact .V_addr (.edge (.edge (.addrbar hp0))) (.edge (.edge (.addr hq0)))
    | copy hc _ ih => exact .V_flow .Fbar_eps (ih hst) (.F_copy .F_eps (.edge (.edge (.copy hc))))
    | @gep _ _ k _ hg _ ih =>
      by_cases hk : k = 0
      · subst hk; rw [nz_zero] at hst
        exact .V_flow .Fbar_eps (ih hst) (.F_copy .F_eps (.edge (.copy (.gep hg))))
      · rw [nz_ne hk] at hst; simp [nz] at hst
  | copy hc _ ih =>
    intro q t hq hst
    exact .V_flow (.Fbar_copy (.edge (.edge (.copybar hc))) .Fbar_eps) (ih hq hst) .F_eps
  | @gep _ _ k _ hgp _ ih =>
    intro q t hq hst
    by_cases hk : k = 0
    · subst hk; rw [nz_zero] at hst
      exact .V_flow (.Fbar_copy (.edge (.copybar (.gepbar hgp))) .Fbar_eps) (ih hq hst) .F_eps
    · rw [nz_ne hk] at hst
      induction hq with
      | addr _ => simp [nz] at hst
      | copy hc _ ih' =>
        exact .V_flow .Fbar_eps (ih' hst) (.F_copy .F_eps (.edge (.edge (.copy hc))))
      | @gep _ _ k' _ hgq hq' ih' =>
        by_cases hk' : k' = 0
        · subst hk'; rw [nz_zero] at hst
          exact .V_flow .Fbar_eps (ih' hst) (.F_copy .F_eps (.edge (.copy (.gep hgq))))
        · rw [nz_ne hk'] at hst
          obtain ⟨h₁, h₂⟩ := List.append_inj' hst rfl
          cases h₂
          exact .V_gep (.edge (.edge (.gepbar hgp))) (ih hq' h₁) (.edge (.edge (.gep hgq)))

/-- A points-to fact without a field-insensitive statement has a chain whose labels sum to its
    field. -/
theorem fifree_chain {P O : Type} {g : Prog P O} {p : P} {l : O × Nat} (h : FiFree g p l) :
    ∃ s, Chain g l.1 p s ∧ s.sum = l.2 := by
  induction h with
  | addr hs _ => exact ⟨[], .addr hs, rfl⟩
  | copy hs _ ih => obtain ⟨s, hc, hsum⟩ := ih; exact ⟨s, .copy hs hc, hsum⟩
  | gep hs _ _ ih =>
    obtain ⟨s, hc, hsum⟩ := ih
    exact ⟨_, .gep hs hc, by simp [List.sum_append, hsum]⟩

/-- **Without loads, the repair and the floor rules leave only the chain sums**: every alias of
    the reference is derived, or the two pointers reach the same field of one object through GEP
    chains whose labels have the same sum and different non-zero sequences (`chain_gap`). -/
theorem field0_floor_sound {P O : Type} {g : Prog P O} (hm : NoLoad g) {p q : P}
    (h : MayAlias g p q) :
    D (Zero (Edge g)) .rooted .V (.inl p) (.inl q) ∨
      ∃ o s t, Chain g o p s ∧ Chain g o q t ∧ s.sum = t.sum ∧ nz s ≠ nz t := by
  rcases floor_sound hm h with hd | ⟨l, hp, hq⟩
  · exact .inl (zero_mono hd)
  · obtain ⟨s, hs, hss⟩ := fifree_chain hp
    obtain ⟨t, ht, hts⟩ := fifree_chain hq
    by_cases he : nz s = nz t
    · exact .inl (chain_alias hs ht he)
    · exact .inr ⟨l.1, s, t, hs, ht, hss.trans hts.symm, he⟩

/-- The repair adds nothing to a graph without field-0 GEPs, so the labelling argument of
    `V_same_path` still applies. -/
theorem zero_resp {P O : Type} {g : Prog P O} (path : P ⊕ O → List Nat)
    (hs : ∀ s ∈ g.stmts, StmtResp path s) : ∀ X u v, Zero (Edge g) X u v → Resp path X u v := by
  intro X u v h
  cases h with
  | edge he => exact edge_resp path hs _ _ _ he
  | copy he =>
    cases he with
    | gep hm => have := hs _ hm; simp only [StmtResp] at this; exact absurd rfl this.1
  | copybar he =>
    cases he with
    | gepbar hm => have := hs _ hm; simp only [StmtResp] at this; exact absurd rfl this.1

/-- **The repair does not close the chain gap**: `chainEx`'s alias is still not derived. -/
theorem chain_gap_field0 : ¬ D (Zero (Edge chainEx)) .none .V (.inl 2) (.inl 3) := by
  intro h
  have := V_same_path chainPath (zero_resp chainPath (by decide)) h
  simp [chainPath] at this

/-! ## With loads: a field-0 GEP is a copy in the reference -/

/-- A field-0 GEP becomes a copy; every other statement stays. -/
def zc1 {P O : Type} : Stmt P O → Stmt P O
  | .addr p o => .addr p o
  | .copy q p => .copy q p
  | .gep q p k => if k = 0 then .copy q p else .gep q p k
  | .fi q p => .fi q p
  | .load q p => .load q p
  | .store p q => .store p q

/-- The program with every field-0 GEP turned into a copy. -/
def zc {P O : Type} (g : Prog P O) : Prog P O := ⟨g.stmts.map zc1, g.size⟩

theorem zc1_inv {P O : Type} {a s : Stmt P O} (h : zc1 a = s) :
    (a = s ∧ ∀ q p, a ≠ .gep q p 0) ∨ ∃ q p, a = .gep q p 0 ∧ s = .copy q p := by
  cases a with
  | gep q p k =>
    by_cases hk : k = 0
    · subst hk; exact .inr ⟨q, p, rfl, by simpa [zc1] using h.symm⟩
    · refine .inl ⟨by simpa [zc1, hk] using h, ?_⟩
      intro q' p' he; cases he; exact hk rfl
  | addr | copy | fi | load | store => exact .inl ⟨h, by intro q p he; cases he⟩

/-- A statement of `zc g` is a statement of `g` other than a field-0 GEP, or the copy made from
    one. -/
theorem zc_mem {P O : Type} {g : Prog P O} {s : Stmt P O} (h : s ∈ (zc g).stmts) :
    (s ∈ g.stmts ∧ ∀ q p, s ≠ .gep q p 0) ∨ ∃ q p, Stmt.gep q p 0 ∈ g.stmts ∧ s = .copy q p := by
  obtain ⟨a, ha, he⟩ := List.mem_map.mp h
  rcases zc1_inv he with ⟨rfl, hne⟩ | ⟨q, p, rfl, hs⟩
  · exact .inl ⟨ha, hne⟩
  · exact .inr ⟨q, p, ha, hs⟩

theorem zc_of_mem {P O : Type} {g : Prog P O} {a : Stmt P O} (h : a ∈ g.stmts) :
    zc1 a ∈ (zc g).stmts :=
  List.mem_map_of_mem (f := zc1) h

/-- Every points-to fact names a field of its object. -/
theorem pts_lt {P O : Type} {g : Prog P O} {p : P} {o : O} {f : Nat} (h : Pts g p (o, f)) :
    f < g.size o := by
  generalize hl : (o, f) = l at h
  induction h generalizing o f with
  | addr _ hz => cases hl; exact hz
  | copy _ _ ih => exact ih hl
  | gep _ _ hlt => cases hl; exact hlt
  | fi _ _ hlt => cases hl; exact hlt
  | load _ _ _ _ _ _ _ ih => exact ih hl

/-- **In the reference a field-0 GEP is a copy**: `g` and `zc g` have the same points-to facts. -/
theorem pts_zc {P O : Type} {g : Prog P O} {p : P} {l : O × Nat} :
    Pts g p l ↔ Pts (zc g) p l := by
  constructor
  · intro h
    induction h with
    | addr hs hz => exact .addr (zc_of_mem hs) hz
    | copy hs _ ih => exact .copy (zc_of_mem hs) ih
    | @gep q p k o f hs _ hlt ih =>
      by_cases hk : k = 0
      · subst hk
        have hc : Stmt.copy q p ∈ (zc g).stmts := by simpa [zc1] using zc_of_mem hs
        simpa using Pts.copy hc ih
      · have hc : Stmt.gep q p k ∈ (zc g).stmts := by simpa [zc1, hk] using zc_of_mem hs
        exact .gep hc ih hlt
    | fi hs _ hlt ih => exact .fi (zc_of_mem hs) ih hlt
    | load hl _ hst _ _ ihp ihp' ihr => exact .load (zc_of_mem hl) ihp (zc_of_mem hst) ihp' ihr
  · intro h
    induction h with
    | addr hs hz =>
      rcases zc_mem hs with ⟨hs', _⟩ | ⟨_, _, _, he⟩
      · exact .addr hs' hz
      · cases he
    | @copy q p l hs _ ih =>
      rcases zc_mem hs with ⟨hs', _⟩ | ⟨q', p', hg, he⟩
      · exact .copy hs' ih
      · cases he
        obtain ⟨o, f⟩ := l
        simpa using Pts.gep (k := 0) hg ih (by simpa using pts_lt ih)
    | gep hs _ hlt ih =>
      rcases zc_mem hs with ⟨hs', _⟩ | ⟨_, _, _, he⟩
      · exact .gep hs' ih hlt
      · cases he
    | fi hs _ hlt ih =>
      rcases zc_mem hs with ⟨hs', _⟩ | ⟨_, _, _, he⟩
      · exact .fi hs' ih hlt
      · cases he
    | load hl _ hst _ _ ihp ihp' ihr =>
      rcases zc_mem hl with ⟨hl', _⟩ | ⟨_, _, _, he⟩
      · rcases zc_mem hst with ⟨hst', _⟩ | ⟨_, _, _, he'⟩
        · exact .load hl' ihp hst' ihp' ihr
        · cases he'
      · cases he

/-- The edges of `zc g` are edges of the repaired graph of `g`. -/
theorem zc_edge {P O : Type} {g : Prog P O} : ∀ X u v, Edge (zc g) X u v → Zero (Edge g) X u v := by
  intro X u v h
  cases h with
  | addr hs | addrbar hs =>
    rcases zc_mem hs with ⟨hs', _⟩ | ⟨_, _, _, he⟩
    · first | exact .edge (.addr hs') | exact .edge (.addrbar hs')
    · cases he
  | copy hs | copybar hs =>
    rcases zc_mem hs with ⟨hs', _⟩ | ⟨_, _, hg, he⟩
    · first | exact .edge (.copy hs') | exact .edge (.copybar hs')
    · cases he; first | exact .copy (.gep hg) | exact .copybar (.gepbar hg)
  | gep hs | gepbar hs =>
    rcases zc_mem hs with ⟨hs', _⟩ | ⟨_, _, _, he⟩
    · first | exact .edge (.gep hs') | exact .edge (.gepbar hs')
    · cases he
  | vgep hs | vgepbar hs =>
    rcases zc_mem hs with ⟨hs', _⟩ | ⟨_, _, _, he⟩
    · first | exact .edge (.vgep hs') | exact .edge (.vgepbar hs')
    · cases he
  | load hs | loadbar hs =>
    rcases zc_mem hs with ⟨hs', _⟩ | ⟨_, _, _, he⟩
    · first | exact .edge (.load hs') | exact .edge (.loadbar hs')
    · cases he
  | store hs | storebar hs =>
    rcases zc_mem hs with ⟨hs', _⟩ | ⟨_, _, _, he⟩
    · first | exact .edge (.store hs') | exact .edge (.storebar hs')
    · cases he

/-- **With loads and stores, the repair and the floor rules derive every alias of the reference**,
    given master's matched-label aliases in the program whose field-0 GEPs are copies (the premise
    `hm` of `floor_sound_loads`, for `zc g`). The repair leaves no obligation of its own. -/
theorem field0_sound_loads {P O : Type} {g : Prog P O}
    (hm : ∀ p q l, FiFreeL (zc g) p l → FiFreeL (zc g) q l →
      D (Edge (zc g)) .rooted .V (.inl p) (.inl q))
    {p q : P} (h : MayAlias g p q) : D (Zero (Edge g)) .rooted .V (.inl p) (.inl q) := by
  obtain ⟨l, hp, hq⟩ := h
  exact D_graph_mono zc_edge (floor_sound_loads hm ⟨l, pts_zc.mp hp, pts_zc.mp hq⟩)

/-! ## The PEG grammar -/

open SvfPeg

/-- `RespZ` for the PEG grammar. Address edges, and `M` and `Memcpy`, which begin and end with
    one, stay outside `z`. -/
def PRespZ {N : Type} (z : N → Prop) : PSym → N → N → Prop
  | .gep i, _, v => i = 0 ∧ z v
  | .gepbar i, u, _ => i = 0 ∧ z u
  | .ArrayPath, u, _ => z u
  | .addr, u, v | .addrbar, u, v | .M, u, v | .Memcpy, u, v => ¬ z u ∧ ¬ z v
  | .copy, u, v | .copybar, u, v | .F, u, v | .Fbar, u, v | .V, u, v => (z u ↔ z v)
  | .Fo, _, _ | .Fobar, _, _ => True
  | .vgep, _, _ | .vgepbar, _, _ | .Ft, _, _ | .Ftbar, _, _ => False

/-- Every derivation of the PEG grammar with the rooted rules respects `PRespZ` when every edge
    does; so does every derivation of master's PEG grammar (`DP.toDV`). -/
theorem DV_respZ {N : Type} {E : PSym → N → N → Prop} (z : N → Prop)
    (hE : ∀ X u v, E X u v → PRespZ z X u v) {X : PSym} {u v : N} (h : DV E X u v) :
    PRespZ z X u v := by
  induction h with
  | edge he => exact hE _ _ _ he
  | F_eps | Fbar_eps | V_eps => exact Iff.rfl
  | F_copy _ _ ih₁ ih₂ | Fbar_copy _ _ ih₁ ih₂ =>
    simp only [PRespZ] at *; exact ih₁.trans ih₂
  | V_flow _ _ _ ih₁ ih₂ ih₃ => simp only [PRespZ] at *; exact ih₁.trans (ih₂.trans ih₃)
  | F_copyM _ _ _ ih₁ ih₂ ih₃ =>
    simp only [PRespZ] at *
    exact ⟨fun hu => absurd (ih₂.mp (ih₁.mp hu)) ih₃.1, fun hv => absurd hv ih₃.2⟩
  | Fbar_Mcopy _ _ _ ih₁ ih₂ ih₃ =>
    simp only [PRespZ] at *
    exact ⟨fun hu => absurd (ih₁.mp hu) ih₂.1, fun hv => absurd (ih₃.mpr hv) ih₂.2⟩
  | M_addr _ _ _ ih₁ _ ih₃ | MC_addr _ _ _ ih₁ _ ih₃ =>
    simp only [PRespZ] at *; exact ⟨ih₁.1, ih₃.2⟩
  | V_gep _ _ _ ih₁ _ ih₃ | V_memcpy _ _ _ ih₁ _ ih₃ =>
    simp only [PRespZ] at *; exact iff_of_true ih₁.2 ih₃.2
  | V_M _ ih => simp only [PRespZ] at *; exact iff_of_false ih.1 ih.2
  | V_memcpybar _ _ _ ih₁ ih₂ _ | MC_gep _ _ _ ih₁ ih₂ _ =>
    simp only [PRespZ] at *; exact absurd ih₁.2 ih₂.1
  | V_array _ _ _ ih₁ _ ih₃ => simp only [PRespZ] at *; exact iff_of_true ih₁ ih₃.2
  | AP_two _ _ ih₁ _ => simp only [PRespZ] at *; exact ih₁.2
  | AP_more _ _ ih₁ _ => simp only [PRespZ] at *; exact ih₁
  | MC_F _ _ _ ih₁ ih₂ ih₃ =>
    simp only [PRespZ] at *
    exact ⟨fun hu => ih₂.1 (ih₁.mp hu), fun hv => ih₂.2 (ih₃.mpr hv)⟩
  | Fo_addr | Fo_F | Fo_gep | Fo_vgep | Fobar_addr | Fobar_F | Fobar_gep | Fobar_vgep =>
    simp only [PRespZ]
  | Ft_vgep | Ft_F | Ft_gep | Ftbar_vgep | Ftbar_F | Ftbar_gep | V_Ft | V_Fo =>
    simp only [PRespZ] at *

theorem ffEx_prespZ : ∀ X u v, PEdge ffEx X u v → PRespZ (fun n => n = .cg (.inl 1)) X u v := by
  intro X u v h
  cases h <;> simp_all [ffEx, PRespZ]

theorem ffEx_prespZV : ∀ X u v, PEdgeV ffEx X u v → PRespZ (fun n => n = .cg (.inl 1)) X u v := by
  intro X u v h
  cases h <;> simp_all [ffEx, PRespZ]

/-- **PEG does not relate a struct pointer to a pointer to its first field either**: neither
    master's PEG grammar with the walk nor the rooted rules of SVF-tools/SVF#1986, in either
    direction. -/
theorem peg_field0_gap :
    (¬ DP (PEdge ffEx) .V (.cg (.inl 0)) (.cg (.inl 1)) ∧
      ¬ DP (PEdge ffEx) .V (.cg (.inl 1)) (.cg (.inl 0))) ∧
    (¬ DV (PEdgeV ffEx) .V (.cg (.inl 0)) (.cg (.inl 1)) ∧
      ¬ DV (PEdgeV ffEx) .V (.cg (.inl 1)) (.cg (.inl 0))) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · have := DV_respZ _ ffEx_prespZ h.toDV; simp [PRespZ] at this
  · have := DV_respZ _ ffEx_prespZ h.toDV; simp [PRespZ] at this
  · have := DV_respZ _ ffEx_prespZV h; simp [PRespZ] at this
  · have := DV_respZ _ ffEx_prespZV h; simp [PRespZ] at this

/-- A derivation of a terminal in the extended PEG grammar is an edge. -/
theorem DV.edge_of {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N} (h : DV E X u v)
    (hX : X.Terminal) : E X u v := by
  cases h <;> first | assumption | simp [PSym.Terminal] at hX

/-- The PEG graph with the repair. -/
inductive ZeroP {N : Type} (E : PSym → N → N → Prop) : PSym → N → N → Prop where
  | edge {X u v} : E X u v → ZeroP E X u v
  | copy {u v} : E (.gep 0) u v → ZeroP E .copy u v
  | copybar {u v} : E (.gepbar 0) u v → ZeroP E .copybar u v

theorem DP_graph_mono {N : Type} {E E' : PSym → N → N → Prop}
    (hEE : ∀ X u v, E X u v → E' X u v) {X : PSym} {u v : N} (h : DP E X u v) : DP E' X u v := by
  induction h with
  | edge he => exact .edge (hEE _ _ _ he)
  | F_eps => exact .F_eps
  | F_copy _ _ ih1 ih2 => exact .F_copy ih1 ih2
  | F_copyM _ _ _ ih1 ih2 ih3 => exact .F_copyM ih1 ih2 ih3
  | Fbar_eps => exact .Fbar_eps
  | Fbar_copy _ _ ih1 ih2 => exact .Fbar_copy ih1 ih2
  | Fbar_Mcopy _ _ _ ih1 ih2 ih3 => exact .Fbar_Mcopy ih1 ih2 ih3
  | M_addr _ _ _ ih1 ih2 ih3 => exact .M_addr ih1 ih2 ih3
  | V_flow _ _ _ ih1 ih2 ih3 => exact .V_flow ih1 ih2 ih3
  | V_gep _ _ _ ih1 ih2 ih3 => exact .V_gep ih1 ih2 ih3
  | V_M _ ih1 => exact .V_M ih1
  | V_eps => exact .V_eps
  | V_memcpy _ _ _ ih1 ih2 ih3 => exact .V_memcpy ih1 ih2 ih3
  | V_memcpybar _ _ _ ih1 ih2 ih3 => exact .V_memcpybar ih1 ih2 ih3
  | V_array _ _ _ ih1 ih2 ih3 => exact .V_array ih1 ih2 ih3
  | AP_two _ _ ih1 ih2 => exact .AP_two ih1 ih2
  | AP_more _ _ ih1 ih2 => exact .AP_more ih1 ih2
  | MC_addr _ _ _ ih1 ih2 ih3 => exact .MC_addr ih1 ih2 ih3
  | MC_gep _ _ _ ih1 ih2 ih3 => exact .MC_gep ih1 ih2 ih3
  | MC_F _ _ _ ih1 ih2 ih3 => exact .MC_F ih1 ih2 ih3

theorem DV_graph_mono {N : Type} {E E' : PSym → N → N → Prop}
    (hEE : ∀ X u v, E X u v → E' X u v) {X : PSym} {u v : N} (h : DV E X u v) : DV E' X u v := by
  induction h with
  | edge he => exact .edge (hEE _ _ _ he)
  | F_eps => exact .F_eps
  | F_copy _ _ ih1 ih2 => exact .F_copy ih1 ih2
  | F_copyM _ _ _ ih1 ih2 ih3 => exact .F_copyM ih1 ih2 ih3
  | Fbar_eps => exact .Fbar_eps
  | Fbar_copy _ _ ih1 ih2 => exact .Fbar_copy ih1 ih2
  | Fbar_Mcopy _ _ _ ih1 ih2 ih3 => exact .Fbar_Mcopy ih1 ih2 ih3
  | M_addr _ _ _ ih1 ih2 ih3 => exact .M_addr ih1 ih2 ih3
  | V_flow _ _ _ ih1 ih2 ih3 => exact .V_flow ih1 ih2 ih3
  | V_gep _ _ _ ih1 ih2 ih3 => exact .V_gep ih1 ih2 ih3
  | V_M _ ih1 => exact .V_M ih1
  | V_eps => exact .V_eps
  | V_memcpy _ _ _ ih1 ih2 ih3 => exact .V_memcpy ih1 ih2 ih3
  | V_memcpybar _ _ _ ih1 ih2 ih3 => exact .V_memcpybar ih1 ih2 ih3
  | V_array _ _ _ ih1 ih2 ih3 => exact .V_array ih1 ih2 ih3
  | AP_two _ _ ih1 ih2 => exact .AP_two ih1 ih2
  | AP_more _ _ ih1 ih2 => exact .AP_more ih1 ih2
  | MC_addr _ _ _ ih1 ih2 ih3 => exact .MC_addr ih1 ih2 ih3
  | MC_gep _ _ _ ih1 ih2 ih3 => exact .MC_gep ih1 ih2 ih3
  | MC_F _ _ _ ih1 ih2 ih3 => exact .MC_F ih1 ih2 ih3
  | Fo_addr _ ih1 => exact .Fo_addr ih1
  | Fo_F _ _ ih1 ih2 => exact .Fo_F ih1 ih2
  | Fo_gep _ _ ih1 ih2 => exact .Fo_gep ih1 ih2
  | Fo_vgep _ _ ih1 ih2 => exact .Fo_vgep ih1 ih2
  | Fobar_addr _ ih1 => exact .Fobar_addr ih1
  | Fobar_F _ _ ih1 ih2 => exact .Fobar_F ih1 ih2
  | Fobar_gep _ _ ih1 ih2 => exact .Fobar_gep ih1 ih2
  | Fobar_vgep _ _ ih1 ih2 => exact .Fobar_vgep ih1 ih2
  | Ft_vgep _ _ ih1 ih2 => exact .Ft_vgep ih1 ih2
  | Ft_F _ _ ih1 ih2 => exact .Ft_F ih1 ih2
  | Ft_gep _ _ ih1 ih2 => exact .Ft_gep ih1 ih2
  | Ftbar_vgep _ _ ih1 ih2 => exact .Ftbar_vgep ih1 ih2
  | Ftbar_F _ _ ih1 ih2 => exact .Ftbar_F ih1 ih2
  | Ftbar_gep _ _ ih1 ih2 => exact .Ftbar_gep ih1 ih2
  | V_Ft _ _ ih1 ih2 => exact .V_Ft ih1 ih2
  | V_Fo _ _ ih1 ih2 => exact .V_Fo ih1 ih2

/-- **The repair only adds derivations** in master's PEG grammar and in the grammar of #1986. -/
theorem peg_zero_mono {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N}
    (h : DP E X u v) : DP (ZeroP E) X u v :=
  DP_graph_mono (fun _ _ _ he => .edge he) h

theorem pegv_zero_mono {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N}
    (h : DV E X u v) : DV (ZeroP E) X u v :=
  DV_graph_mono (fun _ _ _ he => .edge he) h

/-- **With the repair PEG derives the alias of `ffEx`**, both ways, with the walk and with the
    rooted rules. -/
theorem peg_field0_fixed :
    (DP (ZeroP (PEdge ffEx)) .V (.cg (.inl 0)) (.cg (.inl 1)) ∧
      DP (ZeroP (PEdge ffEx)) .V (.cg (.inl 1)) (.cg (.inl 0))) ∧
    (DV (ZeroP (PEdgeV ffEx)) .V (.cg (.inl 0)) (.cg (.inl 1)) ∧
      DV (ZeroP (PEdgeV ffEx)) .V (.cg (.inl 1)) (.cg (.inl 0))) := by
  have hg : Stmt.gep (1 : Fin 2) 0 0 ∈ ffEx.stmts := by decide
  refine ⟨⟨.V_flow .Fbar_eps .V_eps (.F_copy .F_eps (.edge (.copy (.gep hg)))),
    .V_flow (.Fbar_copy .Fbar_eps (.edge (.copybar (.gepbar hg)))) .V_eps .F_eps⟩,
    .V_flow .Fbar_eps .V_eps (.F_copy .F_eps (.edge (.copy (.gep hg)))),
    .V_flow (.Fbar_copy .Fbar_eps (.edge (.copybar (.gepbar hg)))) .V_eps .F_eps⟩

end SvfField0
