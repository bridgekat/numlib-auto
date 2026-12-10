/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingL2

/-!
# Elman, Silvester and Wathen, Chapter 1: Sobolev stability of rectangular averaging

This module accompanies Chapter 1 of [elman2014finite]. The averaging interpolant for zero exterior
trace has a uniform full (H^1) bound over all fitted meshes with given aspect cap and bounded
largest side.
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

private theorem norm_H1_le_L2_add_gradNorm {Ω : Opens V} (v : H[Ω]) :
    ‖v‖ ≤ ‖weakDeriv v 0‖ + gradNorm v := by
  rw [norm_eq_gradNorm (p := 2) ENNReal.ofNat_ne_top v, ENNReal.toReal_ofNat, Real.rpow_two,
    Real.rpow_two,
    ← Real.sqrt_eq_rpow]
  have hx := norm_nonneg (weakDeriv v 0)
  have hy := gradNorm_nonneg v
  apply (Real.sqrt_le_iff).2
  constructor
  · exact add_nonneg hx hy
  · nlinarith [mul_nonneg hx hy]

set_option maxHeartbeats 1000000 in
-- Restriction to each cell is implicit in the existing averaging bounds.
/-- The averaging interpolant for zero exterior trace has a uniform
full (H^1) bound over all fitted meshes with given aspect cap and
bounded largest side. -/
theorem exists_poissonRectangleAveragingInterpolant_H1_norm_le (ρ L : ℝ)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    ∃ K > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
      (u : H[Ω]) {f : V → ℝ} (_hf : ContDiff ℝ 1 f)
      (_hu : fn u =ᵐ[volume.restrict (Ω : Set V)] f)
      (_hz : ∀ e ∈ poissonRectangleDirichletSides M R, Set.EqOn f 0 ((M.cells e.1).edge e.2))
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (_hh : ∀ i, (M.cells i).size ≤ L),
      ‖poissonRectangleAveragingInterpolant M (poissonRectangleDirichletSides M R) f‖ ≤
      K * ‖u‖ := by
  obtain ⟨C, hC, herr⟩ := exists_poissonRectangleAveragingInterpolant_L2_error_le
  let K₀ := (4 * C + 28 * Real.sqrt ρ) * L
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  refine ⟨1 + K₀ + 112 * ρ, by positivity, ?_⟩
  intro Ω I _ _ M R u f hf hu hz ha hh
  let v := poissonRectangleAveragingInterpolant M (poissonRectangleDirichletSides M R) f
  let F := fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume
  have h0 : ‖F (u - v)‖ ≤ K₀ * gradNorm u := herr M R u hf hu hz ha hh
  have h₁ : gradNorm v ≤ 112 * ρ * gradNorm u :=
    poissonRectangleAveragingInterpolant_gradNorm_le M R u hf hu hz ha
  have hV : F v = F u - F (u - v) := by rw [map_sub, sub_sub_cancel]
  calc
    ‖v‖ ≤ ‖F v‖ + gradNorm v := norm_H1_le_L2_add_gradNorm v
    _ ≤ (‖F u‖ + K₀ * gradNorm u) + 112 * ρ * gradNorm u := by
      apply add_le_add _ h₁
      rw [hV]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl h0)
    _ ≤ (‖u‖ + K₀ * ‖u‖) + 112 * ρ * ‖u‖ :=
      add_le_add (add_le_add (norm_fnL_apply_le u)
        (mul_le_mul_of_nonneg_left (gradNorm_le_norm u) hK₀))
        (mul_le_mul_of_nonneg_left (gradNorm_le_norm u) (by positivity))
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter01
