import SvfPeg

/-!
# PEG relates loads of one location even when nothing is stored there (2026-12-11)

Two changes lost a NOALIAS check of SVF's Test-Suite under PEG and nowhere else: the PEG rules of
SVF-tools/SVF#1986 (`spec-vortex.c`) and the first-field repair for #1987 (`spec-parser.c`).
Both derivations use one step that this file isolates: PEG relates two loads of one location even
when the program stores no address there.

For each load or retained store through `p`, the PEG builder uses the source of a direct incoming
address edge if one exists. Otherwise it adds a fresh node for that edge and an address edge
to `p`. A load copies from the chosen node. Two loads from one node are related by reflexivity
and copy flow. Even distinct nodes can be related by `M -> addr V addrbar` and `V -> M`
when the two load pointers are related. Neither derivation requires a stored address.

The step explains neither check alone (corrected 2026-12-13):
- `spec-parser.c` compares a load of `sentence[0].string` with `c1`, both null whenever a defined
  execution reaches the check. The derivation also needs the store `e->string = ...` and the two
  callers of one allocation function.
- `spec-vortex.c` compares a load of `PartLib01` with the address of a function, which is not null.
  The derivation also needs the store of that address and two variant GEPs.

- `nullEx`: `p = &o; q1 = *p; q2 = *p`, with no store.
- `nullEx_no_alias`: the reference gives `q1` and `q2` no points-to facts, so they do not alias.
- `nullEx_peg`, `nullEx_pegv`: master's PEG grammar (`DP`) and the one with #1986's rules (`DV`)
  relate them.
- `nullEx_pag`: the PAG grammar, in every variant we model, does not: there a loaded value flows
  only from a store (`F -> store Memflow load`, `Memflow -> load store`).

What this is not:
- A statement about all differences between PEG and the reference. PEG can also relate two pointers
  with disjoint, non-empty points-to sets (`SvfField0Limits.peg_relates_apart`), so a client that asks
  about pointers it dereferences can be affected. An earlier version of this header said otherwise.
- A model of null: `nullEx` has no store, and the model has no null constant.
-/

namespace SvfPegValue

open SvfGrammar SvfPeg

/-- `p = &o; q1 = *p; q2 = *p`: pointers `p = 0`, `q1 = 1`, `q2 = 2`; one object. -/
def nullEx : Prog (Fin 3) Unit where
  stmts := [.addr 0 (), .load 1 0, .load 2 0]
  size := fun _ => 1

/-- Without a store, nothing is loaded. -/
theorem nullEx_pts_load {x : Fin 3} {l : Unit × Nat} (h : Pts nullEx x l) : x = 0 := by
  cases h with
  | addr hs => simp [nullEx] at hs; exact hs
  | copy hs => simp [nullEx] at hs
  | gep hs => simp [nullEx] at hs
  | fi hs => simp [nullEx] at hs
  | load _ _ hst => simp [nullEx] at hst

/-- **The reference: `q1` and `q2` do not alias.** -/
theorem nullEx_no_alias : ¬ MayAlias nullEx 1 2 := by
  rintro ⟨l, h1, _⟩
  have := nullEx_pts_load h1
  simp at this

/-- The node for `*p` is `o` itself, and each load copies from it. -/
theorem nullEx_load (q : Fin 3) (hq : Stmt.load q 0 ∈ nullEx.stmts) :
    PEdge nullEx .copy (.cg (.inr ())) (.cg (.inl q)) ∧
      PEdge nullEx .copybar (.cg (.inl q)) (.cg (.inr ())) := by
  have hd : Deref nullEx 0 (.derefLoad q 0) (.cg (.inr ())) := .obj (by simp [nullEx])
  exact ⟨.load hq hd, .loadbar hq hd⟩

/-- **Master's PEG grammar relates `q1` and `q2`.** -/
theorem nullEx_peg : DP (PEdge nullEx) .V (.cg (.inl 1)) (.cg (.inl 2)) := by
  obtain ⟨_, hb⟩ := nullEx_load 1 (by simp [nullEx])
  obtain ⟨hc, _⟩ := nullEx_load 2 (by simp [nullEx])
  exact .V_flow (.Fbar_copy .Fbar_eps (.edge hb)) .V_eps (.F_copy .F_eps (.edge hc))

/-- **So does the PEG grammar with the rules of #1986.** -/
theorem nullEx_pegv : DV (PEdgeV nullEx) .V (.cg (.inl 1)) (.cg (.inl 2)) := by
  have hd1 : Deref nullEx 0 (.derefLoad 1 0) (.cg (.inr ())) := .obj (by simp [nullEx])
  have hd2 : Deref nullEx 0 (.derefLoad 2 0) (.cg (.inr ())) := .obj (by simp [nullEx])
  have hb : PEdgeV nullEx .copybar (.cg (.inl 1)) (.cg (.inr ())) :=
    .loadbar (by simp [nullEx]) hd1
  have hc : PEdgeV nullEx .copy (.cg (.inr ())) (.cg (.inl 2)) := .load (by simp [nullEx]) hd2
  exact .V_flow (.Fbar_copy .Fbar_eps (.edge hb)) .V_eps (.F_copy .F_eps (.edge hc))

/-! ## PAG's grammar does not relate them -/

/-- What a PAG derivation says in `nullEx`'s graph: its only address edge is `o -> p`; flows and
    `V` stay at one node; nothing that needs a store, a copy or a GEP holds. -/
def NI : Sym → Fin 3 ⊕ Unit → Fin 3 ⊕ Unit → Prop
  | .addr, u, v => u = .inr () ∧ v = .inl 0
  | .addrbar, u, v => u = .inl 0 ∧ v = .inr ()
  | .load, _, _ | .loadbar, _, _ => True
  | .copy, _, _ | .copybar, _, _ | .store, _, _ | .storebar, _, _ => False
  | .gep _, _, _ | .gepbar _, _, _ | .vgep, _, _ | .vgepbar, _, _ => False
  | .F, u, v | .Fbar, u, v | .V, u, v => u = v
  | .Memflow, _, _ | .Memflowbar, _, _ | .gepbarpath, _, _ => False
  | .Fo, _, _ | .Fobar, _, _ => True
  | .Ft, _, _ | .Ftbar, _, _ => False
  | .Ab1, _, _ | .Ab2, _, _ | .Ab3, _, _ | .Ab, _, _ => False
  | .Af1, _, _ | .Af2, _, _ | .Af3, _, _ | .Af, _, _ => False

theorem nullEx_NI {ext : Ext} {X : Sym} {u v : Fin 3 ⊕ Unit} (h : D (Edge nullEx) ext X u v) :
    NI X u v := by
  induction h with
  | edge he =>
    cases he with
    | addr hs => simp [nullEx] at hs; obtain ⟨rfl, -⟩ := hs; exact ⟨rfl, rfl⟩
    | addrbar hs => simp [nullEx] at hs; obtain ⟨rfl, -⟩ := hs; exact ⟨rfl, rfl⟩
    | load => trivial
    | loadbar => trivial
    | copy hs | copybar hs | gep hs | gepbar hs | vgep hs | vgepbar hs | store hs | storebar hs =>
      simp [nullEx] at hs
  | V_addr _ _ ih₁ ih₂ => simp only [NI] at *; rw [ih₁.1, ih₂.2]
  | _ => simp_all [NI]

/-- **Master's PAG grammar, with or without the floor rules, does not relate `q1` and `q2`**: in
    the PAG a load needs a store before its value flows anywhere. -/
theorem nullEx_pag (ext : Ext) : ¬ D (Edge nullEx) ext .V (.inl 1) (.inl 2) := by
  intro h
  have := nullEx_NI h
  simp [NI] at this

end SvfPegValue
