/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickDiscontinuousAffinePressureSplit
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickDiscontinuousAffineTensorKernel
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTensorFineMomentTransfer

/-! # Uniform physical enclosed brick Q₂–P₋₁ inf–sup on fitted tensor grids -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3

private theorem sqrtEnergy_le {E b d : ℝ} (hE : 0 ≤ E) (hd : 0 ≤ d)
    (h : E ≤ d * (Real.sqrt b * Real.sqrt E)) : Real.sqrt E ≤ Real.sqrt b * d := by
  by_cases he : E = 0
  · rw [he, Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hd
  have hr : 0 < Real.sqrt E := Real.sqrt_pos.2 (lt_of_le_of_ne hE (Ne.symm he))
  apply le_of_mul_le_mul_right _ hr
  calc
    _ = E := by rw [← pow_two, Real.sq_sqrt hE]
    _ ≤ _ := h.trans_eq (by ring)

set_option maxHeartbeats 2400000 in
-- Use the actual center velocity and retain the orthogonal physical pressure projection.
private theorem fluctuation_control {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonBrickMesh Ω I) (C : ∀ i, StokesBrickCartesianCell M i)
    {h ρ α : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hα : 0 < α)
    (hs : ∀ i k, h ≤ (C i).width k ∧ (C i).width k ≤ ρ * h)
    (hcoer : ∀ u ∈ stokesZeroBoundaryVelocity Ω, α * ‖u‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (p : stokesBrickPMinusOne M) :
    ‖p.val - (stokesBrickCellConstants M).starProjection p.val‖ ≤
      (Real.sqrt 3 * Real.sqrt ((144 * (27 / 16 : ℝ) ^ 2 * ρ ^ 2) / α)) *
        ‖(stokesPressureForm Ω p.val).comp (stokesBrickTaylorHoodVelocity M).subtypeL‖ := by
  let _ := Fintype.ofFinite I
  let X := stokesBrickTaylorHoodVelocity M
  let D := (stokesPressureForm Ω p.val).comp X.subtypeL
  let B := 144 * (27 / 16 : ℝ) ^ 2 * ρ ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  choose c hp using (mem_stokesBrickPMinusOne_iff M p.val).1 p.property
  let E := stokesBrickAffineSlopeEnergy M c
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ =>
    mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg (c i (some k)))
  let r := p.val - (stokesBrickCellConstants M).starProjection p.val
  have hr : ‖r‖ ≤ Real.sqrt 3 * Real.sqrt E := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hE]
    exact stokesBrickAffinePressure_fluctuation_sq_le M C p.val c hp
  obtain ⟨v, hv, hgrad⟩ := stokesBrickAffineSlope_test M C hh hρ hs p.val c hp
  have hco := hcoer v.val (stokesBrickTaylorHoodVelocity_le_zeroBoundary M v.property)
  rw [stokesVelocityForm_self_eq_gradientNorm_sq] at hco
  have hvnorm : ‖v‖ ≤ Real.sqrt (B / α) * Real.sqrt E := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt (div_nonneg hB hα.le), Real.sq_sqrt hE]
    have hv' : ‖v‖ ^ 2 ≤ (B * E) / α := (le_div_iff₀ hα).2 (by
      rw [mul_comm]
      exact hco.trans hgrad)
    exact hv'.trans_eq (by ring)
  have hmoment : E ≤ ‖D‖ * (Real.sqrt (B / α) * Real.sqrt E) := by
    calc
      _ = D v := hv.symm
      _ ≤ ‖D‖ * ‖v‖ := (le_abs_self _).trans (D.le_opNorm v)
      _ ≤ _ := mul_le_mul_of_nonneg_left hvnorm (norm_nonneg _)
  calc
    ‖r‖ ≤ Real.sqrt 3 * Real.sqrt E := hr
    _ ≤ Real.sqrt 3 * (Real.sqrt (B / α) * ‖D‖) := mul_le_mul_of_nonneg_left
      (sqrtEnergy_le hE (norm_nonneg _) hmoment) (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc]

set_option maxHeartbeats 2700000 in
-- The coercivity and divergence-inverse constants are fixed before quantifying over meshes.
/-- The physical discontinuous affine pair is uniformly stable over fitted tensor
meshes on a bounded domain with a continuous divergence inverse and common
fine-width ratio. The bound is in physical L² pressure and full H¹ velocity norms. -/
theorem stokesBrickQ2PMinusOne_uniformInfSup_of_rightInverse (Ω : Opens V)
    [IsFiniteMeasure (volume.restrict (Ω : Set V))] (hb : Bornology.IsBounded (Ω : Set V))
    {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (R : stokesMeanZeroPressure Ω →L[ℝ] stokesZeroBoundaryVelocity Ω) (hR : ‖R‖ ≤ L)
    (hright : Function.RightInverse R (stokesZeroBoundaryDivergence Ω)) :
    ∃ β > 0, ∀ {I : Type*} [Finite I] {M : PoissonBrickMesh Ω I} {nx ny nz : ℕ}
      (G : StokesBrickTaylorHoodTensorGrid M nx ny nz) {h : ℝ}, 0 < h →
      (∀ i k, h ≤ G.width i k ∧ G.width i k ≤ ρ * h) →
      ∀ q : stokesBrickPMinusOneMeanZero M,
        β * ‖q‖ ≤
          ‖(stokesPressureForm Ω q.val).comp (stokesBrickTaylorHoodVelocity M).subtypeL‖ := by
  obtain ⟨rad, hrad, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hrad.le hball
  let S := Real.sqrt 3 * Real.sqrt ((144 * (27 / 16 : ℝ) ^ 2 * ρ ^ 2) / α)
  let C := (Real.sqrt α)⁻¹ * (StokesBrickTaylorHoodTensorGrid.fineAveragingGradientFactor ρ * L)
  let B := ‖stokesPressureForm Ω‖
  let T := S + C * (1 + B * S) + 1
  have hS : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := by
    dsimp only [C, StokesBrickTaylorHoodTensorGrid.fineAveragingGradientFactor]
    positivity
  have hT : 0 < T := by dsimp only [T, B]; positivity
  refine ⟨T⁻¹, inv_pos.2 hT, ?_⟩
  intro I _ M nx ny nz G h hh hwidth q
  let X := stokesBrickTaylorHoodVelocity M
  let p := q.val
  let A := stokesBrickCellConstants M
  let f := A.starProjection p
  let D := (stokesPressureForm Ω p).comp X.subtypeL
  let charts (i : I) := G.cartesianCell (G.cells.symm i) (G.cells.apply_symm_apply i).symm
  have hs : ∀ i k, h ≤ (charts i).width k ∧ (charts i).width k ≤ ρ * h :=
    fun i k => hwidth (G.cells.symm i) k
  have hpf : ‖p - f‖ ≤ S * ‖D‖ :=
    fluctuation_control M charts hh hρ hα hs hcoer ⟨p, q.property.1⟩
  have hfm : f ∈ A := (A.orthogonalProjectionOnto p).property
  obtain ⟨c, hc⟩ := stokesBrickCellConstants_rep M f hfm
  let f₀ : stokesMeanZeroPressure Ω :=
    ⟨f, stokesBrickCellConstants_project_meanZero M p q.property.2⟩
  obtain ⟨v, hpair, hvgrad⟩ := G.exists_fineCellConstantTest hh hρ hwidth R hR hright f₀
    (c ∘ G.cells) (fun i => hc (G.cells i))
  change stokesPressureForm Ω f v.val = ‖f‖ ^ 2 at hpair
  have hv : ‖v‖ ≤ C * ‖f‖ := by
    have hvco := stokesBrickTaylorHood_norm_le_gradient_of_coercivity hα v.val
      (hcoer v.val (stokesBrickTaylorHoodVelocity_le_zeroBoundary M v.property))
    refine hvco.trans ((mul_le_mul_of_nonneg_left hvgrad ?_).trans_eq ?_)
    · exact inv_nonneg.2 (Real.sqrt_nonneg _)
    · dsimp only [C]
      exact (mul_assoc _ _ _).symm
  have hf : ‖f‖ ≤ C * (1 + B * S) * ‖D‖ := by
    by_cases hzero : f = 0
    · rw [hzero, norm_zero]
      positivity
    have hn : 0 < ‖f‖ := norm_pos_iff.mpr hzero
    have he : stokesPressureForm Ω f v.val = D v - stokesPressureForm Ω (p - f) v.val := by
      simp only [D, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_sub,
        sub_apply, sub_sub_cancel]
    have hDv : D v ≤ ‖D‖ * ‖v‖ := (le_abs_self _).trans (D.le_opNorm v)
    have hBv : -stokesPressureForm Ω (p - f) v.val ≤ (B * ‖p - f‖) * ‖v‖ :=
      (neg_le_abs _).trans ((stokesPressureForm Ω).le_opNorm₂ _ v.val)
    have hbound : ‖f‖ ^ 2 ≤ (C * (1 + B * S) * ‖D‖) * ‖f‖ := by
      calc
        _ = stokesPressureForm Ω f v.val := hpair.symm
        _ ≤ (‖D‖ + B * ‖p - f‖) * ‖v‖ := by
          rw [he, add_mul]
          linarith only [hDv, hBv]
        _ ≤ (‖D‖ + B * (S * ‖D‖)) * (C * ‖f‖) :=
          mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpf (norm_nonneg _)))
            hv (norm_nonneg _) (by dsimp only [B]; positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hbound) hn
  have hp : ‖p‖ ≤ T * ‖D‖ := by
    calc
      _ = ‖(p - f) + f‖ := congrArg norm (sub_add_cancel p f).symm
      _ ≤ ‖p - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ S * ‖D‖ + C * (1 + B * S) * ‖D‖ := add_le_add hpf hf
      _ = (S + C * (1 + B * S)) * ‖D‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  change T⁻¹ * ‖p‖ ≤ ‖D‖
  rwa [inv_mul_eq_div, div_le_iff₀ hT, mul_comm]

end
end ElmanSilvesterWathen.Chapter03
