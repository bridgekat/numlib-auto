/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.ScalarErrorBound
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.SequentialRegularity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A global error bound from asymptotic Fischer–Burmeister regularity

Source: [facchinei2003finite], Volume II, Proposition 9.1.20, printed pages 819–820.
-/

open Complementarity InnerProductSpace Metric Numlib.Optimization Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem residualNorm_hasFDerivAt {F : E → E} {x : E} (hF : ContDiffAt ℝ 1 F x)
    (hR : fischerBurmeisterResidual F x ≠ 0) :
    HasFDerivAt (fun y ↦ ‖fischerBurmeisterResidual F y‖)
      (‖fischerBurmeisterResidual F x‖⁻¹ • fderiv ℝ (fischerBurmeisterMerit F) x) x := by
  let θ := fischerBurmeisterMerit F
  have he (y : E) : (2 : ℝ) * θ y = ‖fischerBurmeisterResidual F y‖ ^ 2 := by
    unfold θ fischerBurmeisterMerit
    ring
  have hx : 2 * θ x ≠ 0 := by
    rw [he]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hR)
  have hθ := ((contDiffAt_fischerBurmeisterMerit hF).differentiableAt one_ne_zero).hasFDerivAt
  have D := (hθ.const_mul (2 : ℝ)).sqrt hx
  convert D using 1
  · funext y
    rw [he, Real.sqrt_sq (norm_nonneg _)]
  · rw [he, Real.sqrt_sq (norm_nonneg _)]
    simp only [smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hR]

/-- Proposition 9.1.20. Asymptotic FB regularity on the given set and
an error bound outside it give a global Fischer–Burmeister error bound. -/
theorem proposition_9_1_20 {F : E → E} (hF : ContDiff ℝ 1 F)
    (hne : {x | IsNonlinearSolution F x}.Nonempty)
    {W : Set E} {c : ℝ} (hc : 0 < c)
    (hW : IsFischerBurmeisterAsymptoticallyRegularOn F W)
    (hout : ∀ x ∉ W, infDist x {y | IsNonlinearSolution F y} ≤
      c⁻¹ * ‖fischerBurmeisterResidual F x‖) :
    ∃ c' > (0 : ℝ), ∀ x, infDist x {y | IsNonlinearSolution F y} ≤
      c' * ‖fischerBurmeisterResidual F x‖ := by
  let f := fun x ↦ ‖fischerBurmeisterResidual F x‖
  have hZ : {x | f x = 0} = {x | IsNonlinearSolution F x} := by
    ext x
    simp only [f, mem_ofPred_eq, norm_eq_zero,
      isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero]
  have hθ : Continuous (fischerBurmeisterMerit F) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      (contDiffAt_fischerBurmeisterMerit hF.contDiffAt).continuousAt
  have hf : Continuous f := by
    convert ((continuous_const (y := (2 : ℝ))).mul hθ).sqrt using 1
    funext y
    change ‖fischerBurmeisterResidual F y‖ = √((2 : ℝ) * fischerBurmeisterMerit F y)
    rw [show (2 : ℝ) * fischerBurmeisterMerit F y = ‖fischerBurmeisterResidual F y‖ ^ 2 by
      unfold fischerBurmeisterMerit; ring, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨δ, hδ, hlo⟩ :=
    exists_pos_normGradient_lowerBound_of_asymptoticallyRegularOn hW (hF.differentiable one_ne_zero)
  have hderiv (x : E) (hxW : x ∈ W) (hx : f x ≠ 0) :
      DifferentiableAt ℝ f x ∧ δ ≤ ‖fderiv ℝ f x‖ := by
    have hp := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
    have hd := residualNorm_hasFDerivAt hF.contDiffAt (norm_ne_zero_iff.mp hx)
    refine ⟨hd.differentiableAt, ?_⟩
    have hnorm : ‖fderiv ℝ (fischerBurmeisterMerit F) x‖ =
        ‖gradient (fischerBurmeisterMerit F) x‖ := by
      rw [← toDual_gradient, (toDual ℝ E).norm_map]
    rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), hnorm,
      ← div_eq_inv_mul, le_div_iff₀ hp]
    exact hlo x hxW
  obtain ⟨C, hC, h⟩ := exists_infDist_le_mul_of_norm_fderiv_lower_bound hf
    (fun _ ↦ norm_nonneg _) (hZ.symm ▸ hne) hδ (inv_pos.mpr hc) hderiv
    (fun x hx ↦ by rw [hZ]; exact hout x hx)
  exact ⟨C, hC, by simpa only [hZ, f] using h⟩

end FacchineiPang.Chapter09
