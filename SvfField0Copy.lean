import SvfField0

/-!
# Field 0 as a copy in the builder needs the floor rules (2026-12-11)

`SvfField0.lean` gives two ways to read a GEP to field 0 in CFL: add `copy -> gep_0` to the
grammar (`Zero`, the repair for SVF-tools/SVF#1987), or have the builder emit a copy edge in
place of the `gep_0` edge (`zc`, which the GEP spine of `SvfChainSum` also does). The reference is
the same (`pts_zc`) and `zc`'s graph is part of `Zero`'s (`zc_edge`).

Measured in SVF, the builder form loses an alias on master's grammar that the grammar form keeps
(the Test-Suite's `field-ptr-arith-varIdx.c`). This file shows why, and that the floor rules of #1984 repair it:
- master's grammar reads `gep_0 F vgep` as `gep_1` (`gep1_vgep`, and `gepbar1_vgep` reversed), a
  rule that needs a `gep_0` edge;
- `vEx`: `p = &o; q = &p->f0; r = q + i; s = &p->f1`. Master's grammar relates `r` and `s`
  (`vEx_master`): `r` is read as `&p->f1`;
- with field 0 as a copy, master's grammar does not (`vEx_zc_master_loses`), although the reference
  does (`vEx_alias`);
- with the floor rules it does (`vEx_zc_floor`).

So a builder that reads field 0 as a copy, alone or as part of the spine, must land after #1984.
-/

namespace SvfField0Copy

open SvfGrammar SvfField0

/-- `p = &o; q = &p->f0; r = q + i; s = &p->f1`: pointers `p = 0`, `q = 1`, `r = 2`, `s = 3`. -/
def vEx : Prog (Fin 4) Unit where
  stmts := [.addr 0 (), .gep 1 0 0, .fi 2 1, .gep 3 0 1]
  size := fun _ => 2

/-- The reference relates `r` and `s`: both may point to field 1. -/
theorem vEx_alias : MayAlias vEx 2 3 := by
  have h0 : Pts vEx 0 ((), 0) := .addr (by simp [vEx]) (by simp [vEx])
  have h1 : Pts vEx 1 ((), 0) := by simpa using Pts.gep (k := 0) (by simp [vEx]) h0 (by simp [vEx])
  refine ⟨((), 1), .fi (by simp [vEx]) h1 (by simp [vEx]), ?_⟩
  simpa using Pts.gep (k := 1) (by simp [vEx]) h0 (by simp [vEx])

/-- **Master's grammar relates them**, reading `gep_0 F vgep` as `gep_1`. -/
theorem vEx_master : D (Edge vEx) .none .V (.inl 2) (.inl 3) := by
  have hgb0 : D (Edge vEx) .none (.gepbar 0) (.inl 1) (.inl 0) := .edge (.gepbar (by simp [vEx]))
  have hvb : D (Edge vEx) .none .vgepbar (.inl 2) (.inl 1) := .edge (.vgepbar (by simp [vEx]))
  have hgb1 : D (Edge vEx) .none (.gepbar 1) (.inl 2) (.inl 0) := .gepbar1_vgep hvb .Fbar_eps hgb0
  have hv0 : D (Edge vEx) .none .V (.inl 0) (.inl 0) :=
    .V_addr (w := .inr ()) (.edge (.addrbar (by simp [vEx]))) (.edge (.addr (by simp [vEx])))
  have hg1 : D (Edge vEx) .none (.gep 1) (.inl 0) (.inl 3) := .edge (.gep (by simp [vEx]))
  exact .V_gep hgb1 hv0 hg1

/-- Field paths for `zc vEx`: `s` is one step into the object, everything else none. -/
def vPath : Fin 4 ⊕ Unit → List Nat
  | .inl 3 => [1]
  | _ => []

theorem vEx_zc_resp : ∀ X u v, Edge (zc vEx) X u v → Resp vPath X u v := by
  intro X u v h
  cases h with
  | addr hs | addrbar hs | copy hs | copybar hs | gep hs | gepbar hs | vgep hs | vgepbar hs
  | load hs | loadbar hs | store hs | storebar hs =>
    simp [zc, zc1, vEx] at hs
    all_goals (try obtain ⟨rfl, rfl⟩ := hs) <;> (try obtain ⟨rfl, rfl, rfl⟩ := hs) <;> simp [Resp, vPath]

/-- **With field 0 as a copy, master's grammar loses the alias.** -/
theorem vEx_zc_master_loses : ¬ D (Edge (zc vEx)) .none .V (.inl 2) (.inl 3) := by
  intro h
  have := V_same_path vPath vEx_zc_resp h
  simp [vPath] at this

/-- **With the floor rules it is derived.** -/
theorem vEx_zc_floor : D (Edge (zc vEx)) .rooted .V (.inl 2) (.inl 3) := by
  obtain ⟨l, h2, h3⟩ := vEx_alias
  have hn : NoLoad (zc vEx) := by intro q p h; simp [zc, zc1, vEx] at h
  rcases floor_sound hn ⟨l, pts_zc.mp h2, pts_zc.mp h3⟩ with hd | ⟨l', hr, _⟩
  · exact hd
  · cases hr with
    | addr hs => simp [zc, zc1, vEx] at hs
    | copy hs => simp [zc, zc1, vEx] at hs
    | gep hs => simp [zc, zc1, vEx] at hs

end SvfField0Copy
