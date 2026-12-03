/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.AffineNewtonModels
import Numlib.Analysis.Variational.Inequality.Sensitivity.PointwiseStability

/-!
# Semistability from affine supported-block model nonsingularity
-/

open Asymptotics Constrained ContinuousLinearMap Filter Metric Set Topology
open scoped NNReal

namespace DGap

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Finite κ]
  {r : κ → E} {b : κ → ℝ} {F : E → E} {x : E}

local notation "I" => ContinuousLinearMap.id ℝ E
local notation "g" => affineInequalities r b
local notation "K" => inequalityFeasible (affineInequalities r b)

/-- The nonsingularity of the Jacobian compressed to every supported row kernel
implies an error bound for the natural residual and hence semistability. -/
theorem isVISemistableSolution_of_affineBlock
    (hcl : IsClosed K) (hconv : Convex ℝ K) (hF : ContDiff ℝ 1 F)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hn : ∀ J ∈ supportedProjectionBlocks g (projectedInput F 1 x),
      ∀ v ∈ affineBlockKernel r J, (affineBlockKernel r J).starProjection (fderiv ℝ F x v) = 0 →
        v = 0) :
    IsVISemistableSolution K F x := by
  classical
  let _ := Fintype.ofFinite κ
  let R := variationalInequalityNaturalMap K F
  let S := projectedInput F 1
  let hg := affineInequalities_contDiff r b
  let hcv := affineInequalities_convexOn r b
  let A (J : Finset κ) := (affineBlockKernel r J).starProjection
  let D := fderiv ℝ S x
  let N (J : Finset κ) := I - (A J).comp D
  have hne : (K).Nonempty := ⟨x, hx.1⟩
  have hS : ContDiff ℝ 1 S := contDiff_id.sub (hF.const_smul (1 : ℝ)⁻¹)
  have hPx : bestApprox K (S x) = x := by
    have he := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hconv).mp hx
    change x - bestApprox K (x - F x) = 0 at he
    simpa only [S, projectedInput, inv_one, one_smul] using (sub_eq_zero.mp he).symm
  have hrep : D = I - fderiv ℝ F x := by
    have hSD : HasFDerivAt S (I - fderiv ℝ F x) x := by
      have h := (hasFDerivAt_id x).sub
        ((hF.differentiable one_ne_zero x).hasFDerivAt.const_smul (1 : ℝ)⁻¹)
      change HasFDerivAt S (I - (1 : ℝ)⁻¹ • fderiv ℝ F x) x at h
      simpa only [inv_one, one_smul] using h
    exact hSD.fderiv
  let Js := supportedProjectionBlocks g (S x)
  have hJ (J : Finset κ) :
      ∃ C : ℝ≥0, 0 < C ∧ (J ∈ Js → ∀ v, ‖v‖ ≤ (C : ℝ) * ‖N J v‖) := by
    by_cases hJ : J ∈ Js
    · have hA : A J ∈ projectionNewtonOperators hg hcv (S x) := by
        rw [projectionNewtonOperators_affine_eq_orthogonal]
        exact ⟨J, hJ, rfl⟩
      have hNJ : N J ∈ naturalNewtonModels hg hcv F 1 x := by
        refine ⟨A J, hA, ?_⟩
        simp only [N, hrep, inv_one, one_smul]
      have hN := naturalNewtonModels_injective_of_affineBlock hcl hconv one_pos hx hn hNJ
      obtain ⟨C, hC, hb⟩ := (N J).toLinearMap.injective_iff_antilipschitz.mp hN
      exact ⟨C, hC, fun _ v => (N J).bound_of_antilipschitz hb v⟩
    · exact ⟨1, one_pos, fun h => (hJ h).elim⟩
  choose C hC hCJ using hJ
  let B : ℝ := 1 + ∑ J : Finset κ, (C J : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hCJ' (J : Finset κ) (hj : J ∈ Js) (v : E) : ‖v‖ ≤ B * ‖N J v‖ := by
    have he : (C J : ℝ) ≤ B :=
      (Finset.single_le_sum (f := fun J => (C J : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
        (Finset.mem_univ J)).trans (le_add_of_nonneg_left zero_le_one)
    exact (hCJ J hj v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  obtain ⟨L, U, hU, hL⟩ := hS.contDiffAt.exists_lipschitzOnWith (x := x)
  obtain ⟨L', U', hU', hL'⟩ := hF.contDiffAt.exists_lipschitzOnWith (x := x)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU'
  have hFL : LipschitzOnWith L' F (ball x δ) := hL'.mono hδU
  refine (isVISemistableSolution_iff_eventually_norm_sub_le_mul_norm_naturalMap hcl hconv
    hF.continuous hx hδ hFL).mpr ⟨2 * B, by positivity, ?_⟩
  have hCRCQ : IsInequalityCRCQPoint g (bestApprox K (S x)) :=
    affineInequalities_CRCQ r b (bestApprox_mem hne hcl hconv (S x))
  let ε := 1 / (4 * B)
  have hε : 0 < ε := by positivity
  have hE := isLittleO_iff.mp ((hS.differentiable one_ne_zero x).hasFDerivAt.isLittleO) hε
  have hP := hS.continuous.continuousAt.eventually
    (projectionNewtonOperators_eventually_first_order hg hcv hCRCQ
      (div_pos hε (by positivity : 0 < (L : ℝ) + 1)))
  obtain ⟨_, _, hstab⟩ := exists_eventually_supportedProjectionBlocks_subset_lipschitz hg hcv hCRCQ
  have hstab' := hS.continuous.continuousAt.eventually hstab
  filter_upwards [hE, hP, hU, hstab'] with y hyE hyP hyU hyB
  obtain ⟨W, hW⟩ := projectionNewtonOperators_nonempty_of_hasProjectionMultiplier hg hcv
    (affineInequalities_hasProjectionMultiplier r b (S y) hne hcl hconv)
  have hW' := hW
  rw [projectionNewtonOperators_affine_eq_orthogonal] at hW'
  obtain ⟨J, hJ, rfl⟩ := hW'
  let v := y - x
  have hSerr : ‖S y - S x - D v‖ ≤ ε * ‖v‖ := hyE
  have hSbound : ‖S y - S x‖ ≤ ((L : ℝ) + 1) * ‖v‖ := by
    have hb := hL.dist_le_mul y hyU x (mem_of_mem_nhds hU)
    rw [dist_eq_norm, dist_eq_norm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hProjErr : ‖bestApprox K (S y) + A J (S x - S y) - x‖ ≤ ε * ‖v‖ := by
    have he := (hyP (A J) hW).trans (mul_le_mul_of_nonneg_left hSbound (by positivity))
    rw [hPx] at he
    refine he.trans_eq ?_
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hR : R y = y - bestApprox K (S y) := by simp [R, S, variationalInequalityNaturalMap,
    projectedInput]
  have he : R y - N J v = -(bestApprox K (S y) + A J (S x - S y) - x) -
      A J (S y - S x - D v) := by
    rw [hR]
    simp only [N, sub_apply, id_apply, comp_apply, map_sub]
    dsimp only [v]
    abel
  have hA := (projectionNewtonOperators_properties hg hcv (S y) hW).2.1
  have hErr : ‖R y - N J v‖ ≤ (2 * ε) * ‖v‖ := by
    rw [he, two_mul, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (by simpa only [norm_neg] using hProjErr)
      (((A J).le_opNorm _).trans ((mul_le_mul hA hSerr (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))))
  have hN : ‖v‖ ≤ B * ‖N J v‖ := hCJ' J (hyB.1 hJ) v
  have ht := norm_sub_le (R y) (R y - N J v)
  rw [sub_sub_cancel] at ht
  have hbd := mul_le_mul_of_nonneg_left (ht.trans (add_le_add le_rfl hErr)) hB.le
  have hεB : B * (2 * ε) = 1 / 2 := by dsimp only [ε]; field_simp; norm_num
  have heq : B * (‖R y‖ + (2 * ε) * ‖v‖) = B * ‖R y‖ + ‖v‖ / 2 := by
    rw [mul_add, ← mul_assoc, hεB]
    ring
  rw [heq] at hbd
  change ‖v‖ ≤ (2 * B) * ‖R y‖
  linarith only [hN, hbd]

end DGap
