/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.CoarsePressureFlux

/-!
# Elman, Silvester and Wathen, Chapter 3: Coarse divergence tests from a dense velocity class

This module accompanies Chapter 3 of [elman2014finite]. It suffices to construct the
divergence-preserving velocity transfer on a dense test class. Approximating the continuous witness
and scaling by two still gives a uniform coarse-pressure divergence test.
-/

open MeasureTheory TopologicalSpace Set
open ContinuousLinearMap

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

set_option maxHeartbeats 1800000 in
-- The pressure projection is paired on continuous and discrete Sobolev subspaces.
/-- It suffices to construct the divergence-preserving velocity transfer
on a dense test class. Approximating the continuous witness and scaling
by two still gives a uniform coarse-pressure divergence test. -/
theorem stokesRectangle_coarseDivergenceTest_of_dense_transfer
    {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {I J : Type*} [Fintype I] [Fintype J]
    {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
    (A : StokesRectangleMacroelementPartition (J := J) M R)
    (X Xh : Submodule ℝ (StokesVelocity Ω)) {L K : ℝ} (hK : 0 ≤ K)
    (hdiv : ∀ p : stokesMeanZeroPressure Ω, ∃ u : X,
      ‖u‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) u)
    (D : Set X) (hdense : Dense D)
    (hT : ∀ u ∈ D, ∃ v : Xh, ‖v‖ ≤ K * ‖u‖ ∧ ∀ j,
      (∑ i ∈ stokesRectangleMacroelementCells A j,
        ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω v x) =
      ∑ i ∈ stokesRectangleMacroelementCells A j,
        ∫ x in ((M.cells i).cell : Set V), stokesDivergence Ω u x)
    (p : stokesRectanglePZeroMeanZero M) :
    ∃ v : Xh,
      let p₀ := stokesRectangleMacroelementGaugedProjection A p
      ‖v‖ ≤ (2 * K * (L + 1)) * ‖p₀‖ ∧ ‖p₀‖ ^ 2 ≤
        stokesPressureForm Ω (p₀ : StokesPressure Ω) v := by
  let p₀ := stokesRectangleMacroelementGaugedProjection A p
  let q : stokesMeanZeroPressure Ω := ⟨p₀.val, p₀.property.2⟩
  by_cases h0 : p₀ = 0
  · refine ⟨0, ?_⟩
    change ‖(0 : Xh)‖ ≤ (2 * K * (L + 1)) * ‖p₀‖ ∧
      ‖p₀‖ ^ 2 ≤ stokesPressureForm Ω (p₀ : StokesPressure Ω) (0 : Xh)
    simp [h0]
  obtain ⟨u, hu, hpair⟩ := hdiv q
  let ℓ := (stokesPressureForm Ω (p₀ : StokesPressure Ω)).comp X.subtypeL
  have hp : 0 < ‖p₀‖ := norm_pos_iff.mpr h0
  have hℓ : 0 < ‖ℓ‖ + 1 := by positivity
  let ε := min ‖p₀‖ (‖p₀‖ ^ 2 / (2 * (‖ℓ‖ + 1)))
  have hε : 0 < ε := lt_min hp (div_pos (sq_pos_of_pos hp) (by positivity))
  obtain ⟨u₁, hu₁ball, hu₁D⟩ := Metric.dense_iff.mp hdense u ε hε
  have hclose : ‖u₁ - u‖ ≤ ε := by
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hu₁ball).le
  obtain ⟨v, hv, hvdiv⟩ := hT u₁ hu₁D
  have hN : ‖u₁‖ ≤ (L + 1) * ‖p₀‖ := by
    have hEQ : u₁ = u + (u₁ - u) := by abel
    calc
      ‖u₁‖ = ‖u + (u₁ - u)‖ := congrArg norm hEQ
      _ ≤ ‖u‖ + ‖u₁ - u‖ := norm_add_le _ _
      _ ≤ L * ‖p₀‖ + ‖p₀‖ := add_le_add hu (hclose.trans (min_le_left _ _))
      _ = _ := by ring
  have hpairloss : ℓ u - ℓ u₁ ≤ ‖p₀‖ ^ 2 / 2 := by
    rw [← map_sub]
    have hE : ‖ℓ‖ * ε ≤ ‖p₀‖ ^ 2 / 2 := by
      calc
        _ ≤ (‖ℓ‖ + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
        _ ≤ (‖ℓ‖ + 1) * (‖p₀‖ ^ 2 / (2 * (‖ℓ‖ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hℓ.le
        _ = _ := by field_simp [hℓ.ne']
    calc
      _ ≤ ‖ℓ (u - u₁)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖ℓ‖ * ‖u - u₁‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * ε := mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) (norm_nonneg _)
      _ ≤ _ := hE
  have hp₀ : (p₀ : StokesPressure Ω) ∈ stokesRectangleMacroelementPressureSpace A :=
    (stokesRectangleMacroelementPressureSpace A).starProjection_apply_mem (p : StokesPressure Ω)
  have hvpair : stokesPressureForm Ω (p₀ : StokesPressure Ω) v = ℓ u₁ :=
    stokesRectangle_coarsePressure_pairing_eq_of_divergence_preserving A hvdiv hp₀
  refine ⟨(2 : ℝ) • v, ?_, ?_⟩
  · rw [norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hN hK))
      (by norm_num)).trans_eq (by ring)
  · change ‖p₀‖ ^ 2 ≤ stokesPressureForm Ω (p₀ :
      StokesPressure Ω) ((2 : ℝ) • (v : StokesVelocity Ω))
    rw [map_smul, smul_eq_mul, hvpair]
    change ‖p₀‖ ^ 2 ≤ ℓ u at hpair
    linarith only [hpair, hpairloss]

end
end ElmanSilvesterWathen.Chapter03
