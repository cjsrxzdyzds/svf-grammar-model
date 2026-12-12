import SvfGrammar
import SvfPeg

/-!
# SVF's CFL grammars without the three-symbol flow rules (2026-12-11)

A profile of SVF's CFL solver found that SVF's normalizer turns
`V -> Fbar V F` into `V -> Fbar X` and `X -> V F`, and likewise `Memflow -> F Memflow Fbar` and
`Memflowbar -> F Memflowbar Fbar`, and that each temporary `X` then holds exactly its symbol's
edges, because `F` and `Fbar` derive the empty word. In plain mode, on the Test-Suite's C++ container tests, those
symbols and their temporaries hold 63 % to 80 % of the derived edges.

The rewrite: `V -> Fbar V | V F`, `Memflow -> F Memflow | Memflow Fbar`, `Memflowbar -> F
Memflowbar | Memflowbar Fbar`. Each new production is already binary, so the normalizer adds no
temporary for it.

`DB` is `SvfGrammar.D` with the three rules rewritten, every other constructor unchanged (the
floor rules, rooted and anchored, included). `split_iff`: on every graph and for every extension,
`D` and `DB` derive exactly the same edges of every symbol. The argument is that `F` and `Fbar`
have epsilon rules (`F_eps`, `Fbar_eps`): an old rule is the two new ones in sequence, and a new
rule is the old one with an empty flow on one side.

The same holds for `PEGGrammar.txt` (`V -> Fbar V F` and `Memcpy -> F Memcpy Fbar`, whose `F` and
`Fbar` are Kleene stars): `peg_split_iff`, for the graph with the walk (`DP`) and with the rooted
rules (`DV`).

What this is not: SVF solves the normalized grammar, and SVF's normalizer is assumed to keep the
grammar's language, as in `SvfGrammar`. Cost is not modelled.
-/

namespace SvfFlowSplit

open SvfGrammar

/-- `PAGGrammar.txt` with `V -> Fbar V | V F`, `Memflow -> F Memflow | Memflow Fbar` and
    `Memflowbar -> F Memflowbar | Memflowbar Fbar` in place of the three-symbol flow rules. -/
inductive DB {N : Type} (E : Sym → N → N → Prop) (ext : Ext) : Sym → N → N → Prop where
  | edge {X u v} : E X u v → DB E ext X u v
  -- F -> epsilon | F copy | addr Memflow | F store V load | store Memflow load | F F
  | F_eps {u} : DB E ext .F u u
  | F_copy {u w v} : DB E ext .F u w → DB E ext .copy w v → DB E ext .F u v
  | F_addr {u w v} : DB E ext .addr u w → DB E ext .Memflow w v → DB E ext .F u v
  | F_store {u w₁ w₂ w₃ v} : DB E ext .F u w₁ → DB E ext .store w₁ w₂ → DB E ext .V w₂ w₃ → DB E ext .load w₃ v →
      DB E ext .F u v
  | F_mem {u w₁ w₂ v} : DB E ext .store u w₁ → DB E ext .Memflow w₁ w₂ → DB E ext .load w₂ v → DB E ext .F u v
  | F_FF {u w v} : DB E ext .F u w → DB E ext .F w v → DB E ext .F u v
  -- Fbar -> epsilon | copybar Fbar | Memflowbar addrbar | loadbar V storebar Fbar
  --       | loadbar Memflowbar storebar
  | Fbar_eps {u} : DB E ext .Fbar u u
  | Fbar_copy {u w v} : DB E ext .copybar u w → DB E ext .Fbar w v → DB E ext .Fbar u v
  | Fbar_addr {u w v} : DB E ext .Memflowbar u w → DB E ext .addrbar w v → DB E ext .Fbar u v
  | Fbar_load {u w₁ w₂ w₃ v} : DB E ext .loadbar u w₁ → DB E ext .V w₁ w₂ → DB E ext .storebar w₂ w₃ →
      DB E ext .Fbar w₃ v → DB E ext .Fbar u v
  | Fbar_mem {u w₁ w₂ v} : DB E ext .loadbar u w₁ → DB E ext .Memflowbar w₁ w₂ → DB E ext .storebar w₂ v →
      DB E ext .Fbar u v
  -- V -> Fbar V F | addrbar addr | gepbar_i V gep_i | gepbarpath V gep_0 | gepbar_i F gep_i
  --    | gepbar_i Fbar gep_i
  | V_Fl {u w v} : DB E ext .Fbar u w → DB E ext .V w v → DB E ext .V u v
  | V_Fr {u w v} : DB E ext .V u w → DB E ext .F w v → DB E ext .V u v
  | V_addr {u w v} : DB E ext .addrbar u w → DB E ext .addr w v → DB E ext .V u v
  | V_gep {i u w₁ w₂ v} : DB E ext (.gepbar i) u w₁ → DB E ext .V w₁ w₂ → DB E ext (.gep i) w₂ v → DB E ext .V u v
  | V_path {u w₁ w₂ v} : DB E ext .gepbarpath u w₁ → DB E ext .V w₁ w₂ → DB E ext (.gep 0) w₂ v → DB E ext .V u v
  | V_gepF {i u w₁ w₂ v} : DB E ext (.gepbar i) u w₁ → DB E ext .F w₁ w₂ → DB E ext (.gep i) w₂ v → DB E ext .V u v
  | V_gepFbar {i u w₁ w₂ v} : DB E ext (.gepbar i) u w₁ → DB E ext .Fbar w₁ w₂ → DB E ext (.gep i) w₂ v →
      DB E ext .V u v
  -- copy -> vgep; copybar -> vgepbar
  | copy_vgep {u v} : DB E ext .vgep u v → DB E ext .copy u v
  | copybar_vgep {u v} : DB E ext .vgepbar u v → DB E ext .copybar u v
  -- gep_1 -> gep_0 F vgep | gep_0 F gep_1
  | gep1_vgep {u w₁ w₂ v} : DB E ext (.gep 0) u w₁ → DB E ext .F w₁ w₂ → DB E ext .vgep w₂ v → DB E ext (.gep 1) u v
  | gep1_gep {u w₁ w₂ v} : DB E ext (.gep 0) u w₁ → DB E ext .F w₁ w₂ → DB E ext (.gep 1) w₂ v →
      DB E ext (.gep 1) u v
  -- gepbar_1 -> gepbar_1 Fbar gepbar_0 | vgepbar Fbar gepbar_0
  | gepbar1_gep {u w₁ w₂ v} : DB E ext (.gepbar 1) u w₁ → DB E ext .Fbar w₁ w₂ → DB E ext (.gepbar 0) w₂ v →
      DB E ext (.gepbar 1) u v
  | gepbar1_vgep {u w₁ w₂ v} : DB E ext .vgepbar u w₁ → DB E ext .Fbar w₁ w₂ → DB E ext (.gepbar 0) w₂ v →
      DB E ext (.gepbar 1) u v
  -- gepbarpath -> gepbar_0 gepbar_0 | gepbarpath gepbar_0
  | path_two {u w v} : DB E ext (.gepbar 0) u w → DB E ext (.gepbar 0) w v → DB E ext .gepbarpath u v
  | path_more {u w v} : DB E ext .gepbarpath u w → DB E ext (.gepbar 0) w v → DB E ext .gepbarpath u v
  -- Memflow -> load store | Fbar Memflow | F Memflow Fbar | gep_i Memflow gepbar_i
  --          | gepbar_i Memflow gep_i
  | M_ls {u w v} : DB E ext .load u w → DB E ext .store w v → DB E ext .Memflow u v
  | M_Fbar {u w v} : DB E ext .Fbar u w → DB E ext .Memflow w v → DB E ext .Memflow u v
  | M_Fl {u w v} : DB E ext .F u w → DB E ext .Memflow w v → DB E ext .Memflow u v
  | M_Fbr {u w v} : DB E ext .Memflow u w → DB E ext .Fbar w v → DB E ext .Memflow u v
  | M_gep {i u w₁ w₂ v} : DB E ext (.gep i) u w₁ → DB E ext .Memflow w₁ w₂ → DB E ext (.gepbar i) w₂ v →
      DB E ext .Memflow u v
  | M_gepbar {i u w₁ w₂ v} : DB E ext (.gepbar i) u w₁ → DB E ext .Memflow w₁ w₂ → DB E ext (.gep i) w₂ v →
      DB E ext .Memflow u v
  -- Memflowbar -> storebar loadbar | Memflowbar F | F Memflowbar Fbar
  --             | gep_i Memflowbar gepbar_i | gepbar_i Memflowbar gep_i
  | Mb_sl {u w v} : DB E ext .storebar u w → DB E ext .loadbar w v → DB E ext .Memflowbar u v
  | Mb_F {u w v} : DB E ext .Memflowbar u w → DB E ext .F w v → DB E ext .Memflowbar u v
  | Mb_Fl {u w v} : DB E ext .F u w → DB E ext .Memflowbar w v → DB E ext .Memflowbar u v
  | Mb_Fbr {u w v} : DB E ext .Memflowbar u w → DB E ext .Fbar w v → DB E ext .Memflowbar u v
  | Mb_gep {i u w₁ w₂ v} : DB E ext (.gep i) u w₁ → DB E ext .Memflowbar w₁ w₂ → DB E ext (.gepbar i) w₂ v →
      DB E ext .Memflowbar u v
  | Mb_gepbar {i u w₁ w₂ v} : DB E ext (.gepbar i) u w₁ → DB E ext .Memflowbar w₁ w₂ →
      DB E ext (.gep i) w₂ v → DB E ext .Memflowbar u v
  -- The floor rules (not in master's grammar):
  -- Fo -> addr | Fo F | Fo gep_i;  Fobar -> addrbar | Fbar Fobar | gepbar_i Fobar
  -- Ft -> Fo vgep | Ft F | Ft gep_i;  Ftbar -> vgepbar Fobar | Fbar Ftbar | gepbar_i Ftbar
  -- V -> Ftbar Fo | Fobar Ft
  | Fo_addr {u v} (hx : ext = .rooted) : DB E ext .addr u v → DB E ext .Fo u v
  | Fo_F {u w v} (hx : ext = .rooted) : DB E ext .Fo u w → DB E ext .F w v → DB E ext .Fo u v
  | Fo_gep {i u w v} (hx : ext = .rooted) : DB E ext .Fo u w → DB E ext (.gep i) w v →
      DB E ext .Fo u v
  | Fobar_addr {u v} (hx : ext = .rooted) : DB E ext .addrbar u v → DB E ext .Fobar u v
  | Fobar_F {u w v} (hx : ext = .rooted) : DB E ext .Fbar u w → DB E ext .Fobar w v →
      DB E ext .Fobar u v
  | Fobar_gep {i u w v} (hx : ext = .rooted) : DB E ext (.gepbar i) u w → DB E ext .Fobar w v →
      DB E ext .Fobar u v
  | Ft_vgep {u w v} (hx : ext = .rooted) : DB E ext .Fo u w → DB E ext .vgep w v →
      DB E ext .Ft u v
  | Ft_F {u w v} (hx : ext = .rooted) : DB E ext .Ft u w → DB E ext .F w v → DB E ext .Ft u v
  | Ft_gep {i u w v} (hx : ext = .rooted) : DB E ext .Ft u w → DB E ext (.gep i) w v →
      DB E ext .Ft u v
  | Ftbar_vgep {u w v} (hx : ext = .rooted) : DB E ext .vgepbar u w → DB E ext .Fobar w v →
      DB E ext .Ftbar u v
  | Ftbar_F {u w v} (hx : ext = .rooted) : DB E ext .Fbar u w → DB E ext .Ftbar w v →
      DB E ext .Ftbar u v
  | Ftbar_gep {i u w v} (hx : ext = .rooted) : DB E ext (.gepbar i) u w → DB E ext .Ftbar w v →
      DB E ext .Ftbar u v
  | V_Ft {u w v} (hx : ext = .rooted) : DB E ext .Ftbar u w → DB E ext .Fo w v →
      DB E ext .V u v
  | V_Fo {u w v} (hx : ext = .rooted) : DB E ext .Fobar u w → DB E ext .Ft w v →
      DB E ext .V u v
  -- The floor rules anchored at variant GEP edges (not in master's grammar):
  -- Ab1 -> vgepbar | Ab1 Fbar | Ab1 gepbar_i;  Ab2 -> Ab1 addrbar
  -- Ab3 -> Ab2 addr | Ab3 F | Ab3 gep_i;  Ab -> Ab3 | Fbar Ab | gepbar_i Ab
  -- Af1 -> vgep | F Af1 | gep_i Af1;  Af2 -> addr Af1
  -- Af3 -> addrbar Af2 | Fbar Af3 | gepbar_i Af3;  Af -> Af3 | Af F | Af gep_i
  -- V -> Ab | Af
  | Ab1_vgep {u v} (hx : ext = .anchored) : DB E ext .vgepbar u v → DB E ext .Ab1 u v
  | Ab1_F {u w v} (hx : ext = .anchored) : DB E ext .Ab1 u w → DB E ext .Fbar w v → DB E ext .Ab1 u v
  | Ab1_gep {i u w v} (hx : ext = .anchored) : DB E ext .Ab1 u w → DB E ext (.gepbar i) w v →
      DB E ext .Ab1 u v
  | Ab2_addr {u w v} (hx : ext = .anchored) : DB E ext .Ab1 u w → DB E ext .addrbar w v →
      DB E ext .Ab2 u v
  | Ab3_addr {u w v} (hx : ext = .anchored) : DB E ext .Ab2 u w → DB E ext .addr w v →
      DB E ext .Ab3 u v
  | Ab3_F {u w v} (hx : ext = .anchored) : DB E ext .Ab3 u w → DB E ext .F w v → DB E ext .Ab3 u v
  | Ab3_gep {i u w v} (hx : ext = .anchored) : DB E ext .Ab3 u w → DB E ext (.gep i) w v →
      DB E ext .Ab3 u v
  | Ab_base {u v} (hx : ext = .anchored) : DB E ext .Ab3 u v → DB E ext .Ab u v
  | Ab_F {u w v} (hx : ext = .anchored) : DB E ext .Fbar u w → DB E ext .Ab w v → DB E ext .Ab u v
  | Ab_gep {i u w v} (hx : ext = .anchored) : DB E ext (.gepbar i) u w → DB E ext .Ab w v →
      DB E ext .Ab u v
  | Af1_vgep {u v} (hx : ext = .anchored) : DB E ext .vgep u v → DB E ext .Af1 u v
  | Af1_F {u w v} (hx : ext = .anchored) : DB E ext .F u w → DB E ext .Af1 w v → DB E ext .Af1 u v
  | Af1_gep {i u w v} (hx : ext = .anchored) : DB E ext (.gep i) u w → DB E ext .Af1 w v →
      DB E ext .Af1 u v
  | Af2_addr {u w v} (hx : ext = .anchored) : DB E ext .addr u w → DB E ext .Af1 w v →
      DB E ext .Af2 u v
  | Af3_addr {u w v} (hx : ext = .anchored) : DB E ext .addrbar u w → DB E ext .Af2 w v →
      DB E ext .Af3 u v
  | Af3_F {u w v} (hx : ext = .anchored) : DB E ext .Fbar u w → DB E ext .Af3 w v → DB E ext .Af3 u v
  | Af3_gep {i u w v} (hx : ext = .anchored) : DB E ext (.gepbar i) u w → DB E ext .Af3 w v →
      DB E ext .Af3 u v
  | Af_base {u v} (hx : ext = .anchored) : DB E ext .Af3 u v → DB E ext .Af u v
  | Af_F {u w v} (hx : ext = .anchored) : DB E ext .Af u w → DB E ext .F w v → DB E ext .Af u v
  | Af_gep {i u w v} (hx : ext = .anchored) : DB E ext .Af u w → DB E ext (.gep i) w v →
      DB E ext .Af u v
  | V_Ab {u v} (hx : ext = .anchored) : DB E ext .Ab u v → DB E ext .V u v
  | V_Af {u v} (hx : ext = .anchored) : DB E ext .Af u v → DB E ext .V u v


/-- An old derivation is a new one. -/
theorem D_to_DB {N : Type} {E : Sym → N → N → Prop} {ext : Ext} {X : Sym} {u v : N}
    (h : D E ext X u v) : DB E ext X u v := by
  induction h with
  | edge he => exact .edge he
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
  | V_flow _ _ _ ih1 ih2 ih3 => exact .V_Fl ih1 (.V_Fr ih2 ih3)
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
  | M_F _ _ _ ih1 ih2 ih3 => exact .M_Fl ih1 (.M_Fbr ih2 ih3)
  | M_gep _ _ _ ih1 ih2 ih3 => exact .M_gep ih1 ih2 ih3
  | M_gepbar _ _ _ ih1 ih2 ih3 => exact .M_gepbar ih1 ih2 ih3
  | Mb_sl _ _ ih1 ih2 => exact .Mb_sl ih1 ih2
  | Mb_F _ _ ih1 ih2 => exact .Mb_F ih1 ih2
  | Mb_FF _ _ _ ih1 ih2 ih3 => exact .Mb_Fl ih1 (.Mb_Fbr ih2 ih3)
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

/-- A new derivation is an old one. -/
theorem DB_to_D {N : Type} {E : Sym → N → N → Prop} {ext : Ext} {X : Sym} {u v : N}
    (h : DB E ext X u v) : D E ext X u v := by
  induction h with
  | edge he => exact .edge he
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
  | V_Fl _ _ ih1 ih2 => exact .V_flow ih1 ih2 .F_eps
  | V_Fr _ _ ih1 ih2 => exact .V_flow .Fbar_eps ih1 ih2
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
  | M_Fl _ _ ih1 ih2 => exact .M_F ih1 ih2 .Fbar_eps
  | M_Fbr _ _ ih1 ih2 => exact .M_F .F_eps ih1 ih2
  | M_gep _ _ _ ih1 ih2 ih3 => exact .M_gep ih1 ih2 ih3
  | M_gepbar _ _ _ ih1 ih2 ih3 => exact .M_gepbar ih1 ih2 ih3
  | Mb_sl _ _ ih1 ih2 => exact .Mb_sl ih1 ih2
  | Mb_F _ _ ih1 ih2 => exact .Mb_F ih1 ih2
  | Mb_Fl _ _ ih1 ih2 => exact .Mb_FF ih1 ih2 .Fbar_eps
  | Mb_Fbr _ _ ih1 ih2 => exact .Mb_FF .F_eps ih1 ih2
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

/-- **The rewrite keeps every derivation**: on every graph and for every extension (master's
    grammar, the floor rules rooted or anchored), the two grammars derive the same edges of every
    symbol, `V` included. -/
theorem split_iff {N : Type} {E : Sym → N → N → Prop} {ext : Ext} {X : Sym} {u v : N} :
    D E ext X u v ↔ DB E ext X u v :=
  ⟨D_to_DB, DB_to_D⟩

/-! ## The PEG grammar -/

open SvfPeg

/-- `PEGGrammar.txt` (`SvfPeg.DP`) with `V -> Fbar V | V F` and `Memcpy -> F Memcpy | Memcpy Fbar`
    in place of the three-symbol flow rules. -/
inductive DPB {N : Type} (E : PSym → N → N → Prop) : PSym → N → N → Prop where
  | edge {X u v} : E X u v → DPB E X u v
  -- F -> ( copy M ? ) *
  | F_eps {u} : DPB E .F u u
  | F_copy {u w v} : DPB E .F u w → DPB E .copy w v → DPB E .F u v
  | F_copyM {u w x v} : DPB E .F u w → DPB E .copy w x → DPB E .M x v → DPB E .F u v
  -- Fbar -> ( M ? copybar ) *
  | Fbar_eps {u} : DPB E .Fbar u u
  | Fbar_copy {u w v} : DPB E .Fbar u w → DPB E .copybar w v → DPB E .Fbar u v
  | Fbar_Mcopy {u w x v} : DPB E .Fbar u w → DPB E .M w x → DPB E .copybar x v → DPB E .Fbar u v
  -- M -> addr V addrbar
  | M_addr {u w x v} : DPB E .addr u w → DPB E .V w x → DPB E .addrbar x v → DPB E .M u v
  -- V -> Fbar V F | gepbar_i V gep_i | M | epsilon | gepbar_i Memcpy gep_i
  --    | gep_i Memcpy gepbar_i | ArrayPath V gep_0
  | V_Fl {u w v} : DPB E .Fbar u w → DPB E .V w v → DPB E .V u v
  | V_Fr {u w v} : DPB E .V u w → DPB E .F w v → DPB E .V u v
  | V_gep {i u w x v} : DPB E (.gepbar i) u w → DPB E .V w x → DPB E (.gep i) x v → DPB E .V u v
  | V_M {u v} : DPB E .M u v → DPB E .V u v
  | V_eps {u} : DPB E .V u u
  | V_memcpy {i u w x v} : DPB E (.gepbar i) u w → DPB E .Memcpy w x → DPB E (.gep i) x v →
      DPB E .V u v
  | V_memcpybar {i u w x v} : DPB E (.gep i) u w → DPB E .Memcpy w x → DPB E (.gepbar i) x v →
      DPB E .V u v
  | V_array {u w x v} : DPB E .ArrayPath u w → DPB E .V w x → DPB E (.gep 0) x v → DPB E .V u v
  -- ArrayPath -> gepbar_0 gepbar_0 | ArrayPath gepbar_0
  | AP_two {u w v} : DPB E (.gepbar 0) u w → DPB E (.gepbar 0) w v → DPB E .ArrayPath u v
  | AP_more {u w v} : DPB E .ArrayPath u w → DPB E (.gepbar 0) w v → DPB E .ArrayPath u v
  -- Memcpy -> addrbar V addr | gep_i Memcpy gepbar_i | F Memcpy Fbar
  | MC_addr {u w x v} : DPB E .addrbar u w → DPB E .V w x → DPB E .addr x v → DPB E .Memcpy u v
  | MC_gep {i u w x v} : DPB E (.gep i) u w → DPB E .Memcpy w x → DPB E (.gepbar i) x v →
      DPB E .Memcpy u v
  | MC_Fl {u w v} : DPB E .F u w → DPB E .Memcpy w v → DPB E .Memcpy u v
  | MC_Fbr {u w v} : DPB E .Memcpy u w → DPB E .Fbar w v → DPB E .Memcpy u v


theorem DP_to_DPB {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N}
    (h : DP E X u v) : DPB E X u v := by
  induction h with
  | edge he => exact .edge he
  | F_eps => exact .F_eps
  | F_copy _ _ ih1 ih2 => exact .F_copy ih1 ih2
  | F_copyM _ _ _ ih1 ih2 ih3 => exact .F_copyM ih1 ih2 ih3
  | Fbar_eps => exact .Fbar_eps
  | Fbar_copy _ _ ih1 ih2 => exact .Fbar_copy ih1 ih2
  | Fbar_Mcopy _ _ _ ih1 ih2 ih3 => exact .Fbar_Mcopy ih1 ih2 ih3
  | M_addr _ _ _ ih1 ih2 ih3 => exact .M_addr ih1 ih2 ih3
  | V_flow _ _ _ ih1 ih2 ih3 => exact .V_Fl ih1 (.V_Fr ih2 ih3)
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
  | MC_F _ _ _ ih1 ih2 ih3 => exact .MC_Fl ih1 (.MC_Fbr ih2 ih3)

theorem DPB_to_DP {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N}
    (h : DPB E X u v) : DP E X u v := by
  induction h with
  | edge he => exact .edge he
  | F_eps => exact .F_eps
  | F_copy _ _ ih1 ih2 => exact .F_copy ih1 ih2
  | F_copyM _ _ _ ih1 ih2 ih3 => exact .F_copyM ih1 ih2 ih3
  | Fbar_eps => exact .Fbar_eps
  | Fbar_copy _ _ ih1 ih2 => exact .Fbar_copy ih1 ih2
  | Fbar_Mcopy _ _ _ ih1 ih2 ih3 => exact .Fbar_Mcopy ih1 ih2 ih3
  | M_addr _ _ _ ih1 ih2 ih3 => exact .M_addr ih1 ih2 ih3
  | V_Fl _ _ ih1 ih2 => exact .V_flow ih1 ih2 .F_eps
  | V_Fr _ _ ih1 ih2 => exact .V_flow .Fbar_eps ih1 ih2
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
  | MC_Fl _ _ ih1 ih2 => exact .MC_F ih1 ih2 .Fbar_eps
  | MC_Fbr _ _ ih1 ih2 => exact .MC_F .F_eps ih1 ih2

/-- The same for PEG with the rooted rules (`SvfPeg.DV`, SVF-tools/SVF#1986). -/
inductive DVB {N : Type} (E : PSym → N → N → Prop) : PSym → N → N → Prop where
  | edge {X u v} : E X u v → DVB E X u v
  | F_eps {u} : DVB E .F u u
  | F_copy {u w v} : DVB E .F u w → DVB E .copy w v → DVB E .F u v
  | F_copyM {u w x v} : DVB E .F u w → DVB E .copy w x → DVB E .M x v → DVB E .F u v
  | Fbar_eps {u} : DVB E .Fbar u u
  | Fbar_copy {u w v} : DVB E .Fbar u w → DVB E .copybar w v → DVB E .Fbar u v
  | Fbar_Mcopy {u w x v} : DVB E .Fbar u w → DVB E .M w x → DVB E .copybar x v → DVB E .Fbar u v
  | M_addr {u w x v} : DVB E .addr u w → DVB E .V w x → DVB E .addrbar x v → DVB E .M u v
  | V_Fl {u w v} : DVB E .Fbar u w → DVB E .V w v → DVB E .V u v
  | V_Fr {u w v} : DVB E .V u w → DVB E .F w v → DVB E .V u v
  | V_gep {i u w x v} : DVB E (.gepbar i) u w → DVB E .V w x → DVB E (.gep i) x v → DVB E .V u v
  | V_M {u v} : DVB E .M u v → DVB E .V u v
  | V_eps {u} : DVB E .V u u
  | V_memcpy {i u w x v} : DVB E (.gepbar i) u w → DVB E .Memcpy w x → DVB E (.gep i) x v →
      DVB E .V u v
  | V_memcpybar {i u w x v} : DVB E (.gep i) u w → DVB E .Memcpy w x → DVB E (.gepbar i) x v →
      DVB E .V u v
  | V_array {u w x v} : DVB E .ArrayPath u w → DVB E .V w x → DVB E (.gep 0) x v → DVB E .V u v
  | AP_two {u w v} : DVB E (.gepbar 0) u w → DVB E (.gepbar 0) w v → DVB E .ArrayPath u v
  | AP_more {u w v} : DVB E .ArrayPath u w → DVB E (.gepbar 0) w v → DVB E .ArrayPath u v
  | MC_addr {u w x v} : DVB E .addrbar u w → DVB E .V w x → DVB E .addr x v → DVB E .Memcpy u v
  | MC_gep {i u w x v} : DVB E (.gep i) u w → DVB E .Memcpy w x → DVB E (.gepbar i) x v →
      DVB E .Memcpy u v
  | MC_Fl {u w v} : DVB E .F u w → DVB E .Memcpy w v → DVB E .Memcpy u v
  | MC_Fbr {u w v} : DVB E .Memcpy u w → DVB E .Fbar w v → DVB E .Memcpy u v
  -- Fo -> addr | Fo F | Fo gep_i | Fo vgep
  | Fo_addr {u v} : DVB E .addr u v → DVB E .Fo u v
  | Fo_F {u w v} : DVB E .Fo u w → DVB E .F w v → DVB E .Fo u v
  | Fo_gep {i u w v} : DVB E .Fo u w → DVB E (.gep i) w v → DVB E .Fo u v
  | Fo_vgep {u w v} : DVB E .Fo u w → DVB E .vgep w v → DVB E .Fo u v
  -- Fobar -> addrbar | Fbar Fobar | gepbar_i Fobar | vgepbar Fobar
  | Fobar_addr {u v} : DVB E .addrbar u v → DVB E .Fobar u v
  | Fobar_F {u w v} : DVB E .Fbar u w → DVB E .Fobar w v → DVB E .Fobar u v
  | Fobar_gep {i u w v} : DVB E (.gepbar i) u w → DVB E .Fobar w v → DVB E .Fobar u v
  | Fobar_vgep {u w v} : DVB E .vgepbar u w → DVB E .Fobar w v → DVB E .Fobar u v
  -- Ft -> Fo vgep | Ft F | Ft gep_i
  | Ft_vgep {u w v} : DVB E .Fo u w → DVB E .vgep w v → DVB E .Ft u v
  | Ft_F {u w v} : DVB E .Ft u w → DVB E .F w v → DVB E .Ft u v
  | Ft_gep {i u w v} : DVB E .Ft u w → DVB E (.gep i) w v → DVB E .Ft u v
  -- Ftbar -> vgepbar Fobar | Fbar Ftbar | gepbar_i Ftbar
  | Ftbar_vgep {u w v} : DVB E .vgepbar u w → DVB E .Fobar w v → DVB E .Ftbar u v
  | Ftbar_F {u w v} : DVB E .Fbar u w → DVB E .Ftbar w v → DVB E .Ftbar u v
  | Ftbar_gep {i u w v} : DVB E (.gepbar i) u w → DVB E .Ftbar w v → DVB E .Ftbar u v
  -- V -> Ftbar Fo | Fobar Ft
  | V_Ft {u w v} : DVB E .Ftbar u w → DVB E .Fo w v → DVB E .V u v
  | V_Fo {u w v} : DVB E .Fobar u w → DVB E .Ft w v → DVB E .V u v


theorem DV_to_DVB {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N}
    (h : DV E X u v) : DVB E X u v := by
  induction h with
  | edge he => exact .edge he
  | F_eps => exact .F_eps
  | F_copy _ _ ih1 ih2 => exact .F_copy ih1 ih2
  | F_copyM _ _ _ ih1 ih2 ih3 => exact .F_copyM ih1 ih2 ih3
  | Fbar_eps => exact .Fbar_eps
  | Fbar_copy _ _ ih1 ih2 => exact .Fbar_copy ih1 ih2
  | Fbar_Mcopy _ _ _ ih1 ih2 ih3 => exact .Fbar_Mcopy ih1 ih2 ih3
  | M_addr _ _ _ ih1 ih2 ih3 => exact .M_addr ih1 ih2 ih3
  | V_flow _ _ _ ih1 ih2 ih3 => exact .V_Fl ih1 (.V_Fr ih2 ih3)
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
  | MC_F _ _ _ ih1 ih2 ih3 => exact .MC_Fl ih1 (.MC_Fbr ih2 ih3)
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

theorem DVB_to_DV {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N}
    (h : DVB E X u v) : DV E X u v := by
  induction h with
  | edge he => exact .edge he
  | F_eps => exact .F_eps
  | F_copy _ _ ih1 ih2 => exact .F_copy ih1 ih2
  | F_copyM _ _ _ ih1 ih2 ih3 => exact .F_copyM ih1 ih2 ih3
  | Fbar_eps => exact .Fbar_eps
  | Fbar_copy _ _ ih1 ih2 => exact .Fbar_copy ih1 ih2
  | Fbar_Mcopy _ _ _ ih1 ih2 ih3 => exact .Fbar_Mcopy ih1 ih2 ih3
  | M_addr _ _ _ ih1 ih2 ih3 => exact .M_addr ih1 ih2 ih3
  | V_Fl _ _ ih1 ih2 => exact .V_flow ih1 ih2 .F_eps
  | V_Fr _ _ ih1 ih2 => exact .V_flow .Fbar_eps ih1 ih2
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
  | MC_Fl _ _ ih1 ih2 => exact .MC_F ih1 ih2 .Fbar_eps
  | MC_Fbr _ _ ih1 ih2 => exact .MC_F .F_eps ih1 ih2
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

/-- **The same rewrite keeps every derivation of `PEGGrammar.txt`**, with the walk's graph or with
    the rooted rules. -/
theorem peg_split_iff {N : Type} {E : PSym → N → N → Prop} {X : PSym} {u v : N} :
    (DP E X u v ↔ DPB E X u v) ∧ (DV E X u v ↔ DVB E X u v) :=
  ⟨⟨DP_to_DPB, DPB_to_DP⟩, ⟨DV_to_DVB, DVB_to_DV⟩⟩

end SvfFlowSplit
