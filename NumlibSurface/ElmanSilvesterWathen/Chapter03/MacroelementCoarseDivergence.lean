/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousGeneralGrid
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

/-! # The coarse divergence test for rectangular Stokes macroelements -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

set_option maxHeartbeats 3800000 in
-- The macroelement projection and the cellwise constant pressure share an ambient L² space.
/-- **Lemma 3.8** of [elman2014finite] for whole-side fitted Cartesian
rectangles. The homogeneous Q₂ transfer preserves every fine-cell
divergence integral, hence all macroelement-constant pressure moments.
Scaling the test gives the exact pressure pairing in (3.126). -/
theorem lemma_3_8_fitted_rectangles
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v) :
    ∃ C > 0, ∀ {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (p : stokesMeanZeroPressure Ω),
      ∃ v : stokesRectangleQ2VelocitySpace M,
        let q := stokesRectangleMacroelementProjection A (p : StokesPressure Ω)
        stokesPressureForm Ω q v = ‖q‖ ^ 2 ∧
          stokesVelocityGradientNorm (v : StokesVelocity Ω) ≤ C * ‖q‖ := by
  obtain ⟨r, hr, hΩ⟩ := hbounded.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr.le hΩ
  let K := 2 * (496 * ρ / Real.sqrt α) * (L + 1)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K + 1, by positivity, ?_⟩
  intro I J _ _ _ M R A ha p
  let q := stokesRectangleMacroelementProjection A (p : StokesPressure Ω)
  have hqCoarse : q ∈ stokesRectangleMacroelementPressureSpace A :=
    (stokesRectangleMacroelementPressureSpace A).starProjection_apply_mem _
  let q₀ : stokesRectanglePZeroMeanZero M :=
    ⟨q, stokesRectangleMacroelementPressureSpace_le A hqCoarse,
      stokesRectangleMacroelementProjection_mem_meanZero A p.property⟩
  obtain ⟨w, hw, hb⟩ := stokesRectangleQ2PZero_divergenceTest (M := M) R hreg hρ hα ha hcoer hdiv q₀
  change ‖w‖ ≤ K * ‖q‖ at hw
  change ‖q‖ ^ 2 ≤ stokesPressureForm Ω q w at hb
  change ∃ v : stokesRectangleQ2VelocitySpace M,
    stokesPressureForm Ω q v = ‖q‖ ^ 2 ∧
      stokesVelocityGradientNorm (v : StokesVelocity Ω) ≤ (K + 1) * ‖q‖
  by_cases hq : q = 0
  · refine ⟨0, by simp [hq], ?_⟩
    exact (stokesVelocityGradientNorm_le (0 : StokesVelocity Ω)).trans_eq (by simp [hq])
  have hbpos : 0 < stokesPressureForm Ω q w := (sq_pos_of_pos (norm_pos_iff.mpr hq)).trans_le hb
  let t := ‖q‖ ^ 2 / stokesPressureForm Ω q w
  have ht₀ : 0 ≤ t := div_nonneg (sq_nonneg _) hbpos.le
  have ht₁ : t ≤ 1 := (div_le_one₀ hbpos).2 hb
  refine ⟨t • w, ?_, ?_⟩
  · change stokesPressureForm Ω q (t • (w : StokesVelocity Ω)) = _
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ hbpos.ne'
  · refine (stokesVelocityGradientNorm_le (↑(t • w) : StokesVelocity Ω)).trans ?_
    change ‖t • w‖ ≤ (K + 1) * ‖q‖
    rw [norm_smul, Real.norm_of_nonneg ht₀]
    exact ((mul_le_of_le_one_left (norm_nonneg w) ht₁).trans hw).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end
end ElmanSilvesterWathen.Chapter03
