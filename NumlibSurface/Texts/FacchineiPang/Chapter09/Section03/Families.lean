/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Function
import Numlib.Optimization.FischerBurmeister.Variants
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section04.Norm

/-!
# Other scalar complementarity functions

Source: [facchinei2003finite], Volume II, §9.3.
-/

open Complementarity Numlib.Optimization

namespace FacchineiPang.Chapter09

/-- The three families of Example 9.3.3 have the complementarity zero sets.
The real q-norm in the Luo–Tseng formula uses absolute values. -/
theorem example_9_3_3_c_functions :
    (∀ q > (1 : ℝ), IsComplementarityFunction (fun p ↦ luoTseng q p.1 p.2)) ∧
    (∀ q : ℝ, 0 ≤ q → q < 2 → IsComplementarityFunction (fun p ↦ kanzowKleinmichel q p.1 p.2)) ∧
    (∀ q ≥ (0 : ℝ), IsComplementarityFunction (fun p ↦ chenChenKanzow q p.1 p.2)) :=
  ⟨fun _ hq _ _ ↦ luoTseng_eq_zero_iff hq,
    fun _ hq₀ hq _ _ ↦ kanzowKleinmichel_eq_zero_iff hq₀ hq,
    fun _ hq _ _ ↦ chenChenKanzow_eq_zero_iff hq⟩

set_option maxHeartbeats 800000 in
-- Elaborate the strongly semismooth product and its linear sum on the real plane.
/-- The strong semismoothness assertion in Example 9.3.3 fails for
the Luo–Tseng residual of order three halves. -/
theorem example_9_3_3_luoTseng_strong_semismoothness_counterexample :
    ¬ IsStronglySemismoothAt
      (fun p : ℝ × ℝ ↦ luoTseng (3 / 2 : ℝ) p.1 p.2) (1, 0) := by
  let g (p : ℝ × ℝ) := luoTseng (3 / 2 : ℝ) p.1 p.2
  change ¬ IsStronglySemismoothAt g (1, 0)
  intro h
  let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hc : IsStronglySemismoothAt (L ∘ fun p ↦ (g p, L p)) (1, 0) :=
    IsStronglySemismoothAt.comp (f := fun p : ℝ × ℝ ↦ (g p, L p))
      (g := L) (L.isStronglySemismoothAt (g (1, 0), L (1, 0)))
      (h.prodMk (L.isStronglySemismoothAt (1, 0)))
  have he : (L ∘ fun p : ℝ × ℝ ↦ (g p, L p)) = Chapter07.lpThreeHalves := by
    funext p
    change luoTseng (3 / 2 : ℝ) p.1 p.2 + (p.1 + p.2) = Chapter07.lpThreeHalves p
    rw [luoTseng, sub_add_cancel, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
    rfl
  exact Chapter07.proposition_7_4_8_counterexample (he ▸ hc)

/-- The Kanzow–Kleinmichel differentiability assertion in Example 9.3.3
fails at the minimum-function endpoint q = 0. -/
theorem example_9_3_3_kanzowKleinmichel_endpoint_counterexample :
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ kanzowKleinmichel 0 p.1 p.2) (1, 1) :=
  not_differentiableAt_kanzowKleinmichel_zero_diag 1

/-- The Kanzow–Kleinmichel and Chen–Chen–Kanzow cases of the strong
semismoothness claim in Example 9.3.3. -/
theorem example_9_3_3_strong_semismoothness_kk_cck :
    (∀ (q : ℝ), 0 ≤ q → q < 2 → ∀ p,
      IsStronglySemismoothAt (fun x : ℝ × ℝ ↦ kanzowKleinmichel q x.1 x.2) p) ∧
    (∀ (q : ℝ) (p : ℝ × ℝ),
      IsStronglySemismoothAt (fun x : ℝ × ℝ ↦ chenChenKanzow q x.1 x.2) p) :=
  ⟨fun _ hq₀ hq ↦ isStronglySemismoothAt_kanzowKleinmichel hq₀ hq,
    isStronglySemismoothAt_chenChenKanzow⟩

end FacchineiPang.Chapter09
