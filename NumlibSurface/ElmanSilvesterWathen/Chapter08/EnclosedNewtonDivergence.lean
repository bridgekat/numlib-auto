/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.GalerkinForms
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesZeroBoundaryVelocity

/-! # Continuous divergence tests from enclosed Newton nonsingularity -/

open MeasureTheory Module TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter03
open scoped Chapter08

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {d : ℕ} {Ω : Opens (FlowSpace d)}
  [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace d)))]

local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 200000 in
-- Elaborate the dual of the homogeneous mixed carrier.
set_option maxHeartbeats 4000000 in
-- Restrict the inverse to the pressure row of the mixed weak equations.
/-- The inverse of the enclosed mixed Newton operator gives a bounded
continuous divergence test by solving its pressure row. -/
theorem exists_stokesDivergenceTest_of_scaledNewton_isInvertible
    (E : NavierStokesL4Embedding Ω) (ν : ℝ) (u : U)
    (hNewton : (scaledNavierStokesMixedJacobian Ω E X Q ν u).IsInvertible) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q : Q, ∃ v : X,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : P) v := by
  obtain ⟨J, hJ⟩ := hNewton
  let L := ‖(J.symm : (Pair X Q →L[ℝ] ℝ) →L[ℝ] Pair X Q)‖
  refine ⟨L, norm_nonneg _, fun q => ?_⟩
  let F : Pair X Q →L[ℝ] ℝ :=
    -((innerSL ℝ q).comp (WithLp.sndL 1 ℝ X Q))
  let z := J.symm F
  have hF : ‖F‖ ≤ ‖q‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    change ‖-⟪q, w.snd⟫_ℝ‖ ≤ ‖q‖ * ‖w‖
    rw [norm_neg, WithLp.prod_norm_eq_of_L1]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (norm_nonneg w.fst)) (norm_nonneg q))
  have hz : ‖z.fst‖ ≤ L * ‖q‖ := by
    calc
      _ ≤ ‖z‖ := by rw [WithLp.prod_norm_eq_of_L1]; exact le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ L * ‖F‖ := (J.symm : (Pair X Q →L[ℝ] ℝ) →L[ℝ] Pair X Q).le_opNorm F
      _ ≤ L * ‖q‖ := mul_le_mul_of_nonneg_left hF (norm_nonneg _)
  refine ⟨z.fst, hz, ?_⟩
  let w : Pair X Q := WithLp.toLp 1 (0, q)
  have hvel : stokesMixedPairVelocity Ω X Q w = 0 := rfl
  have hconv : scaledMixedLiftForm Ω E X Q ν u z w = 0 := by
    simp only [scaledMixedLiftForm, smul_apply,
      ContinuousLinearMap.bilinearComp_apply, hvel, ContinuousLinearMap.map_zero, smul_zero]
  have hsolve : scaledNavierStokesMixedJacobian Ω E X Q ν u z = F :=
    (DFunLike.congr_fun hJ z).symm.trans (J.apply_symm_apply F)
  have hrow := DFunLike.congr_fun hsolve w
  rw [scaledNavierStokesMixedJacobian, add_apply, add_apply,
    hconv, add_zero, stokesDiscreteMixedForm_apply, stokesMixedForms_apply] at hrow
  change stokesVelocityForm Ω z.fst 0 - stokesPressureForm Ω q z.fst -
    stokesPressureForm Ω z.snd 0 = -⟪q, q⟫_ℝ at hrow
  rw [ContinuousLinearMap.map_zero, zero_sub, ContinuousLinearMap.map_zero, sub_zero,
    real_inner_self_eq_norm_sq] at hrow
  exact (neg_injective hrow).ge

end
end ElmanSilvesterWathen.Chapter08
