/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Prod
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.RowwiseModels
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Clarke
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Products
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Nonlinear.Newton.UniformModelRemainder
import Numlib.Analysis.Calculus.FDeriv.UniformRemainder
import Numlib.Topology.Semicontinuity.CompactModels

/-!
# Approximation by rowwise complementarity models
-/

open Asymptotics Filter Metric Set Topology
open scoped NNReal

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

variable {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {a : EuclideanSpace ℝ ι}
  {ψ : Pair → ℝ} {T : Pair → Set Row}

private theorem contDiff_residualCoordinate (hF : ContDiff ℝ 1 F) (i : ι) :
    ContDiff ℝ 1 (residualCoordinate F i) := by
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
  exact P.contDiff.prodMk (P.contDiff.comp hF)

private theorem continuous_residualCoordinateModel (hF : ContDiff ℝ 1 F) (i : ι) :
    Continuous (residualCoordinateModel F i) := by
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change Continuous (fun x ↦ P.prod (P.comp (fderiv ℝ F x)))
  have hP : Continuous (fun x ↦ P.comp (fderiv ℝ F x)) :=
    continuous_const.clm_comp (hF.continuous_fderiv one_ne_zero)
  let L : ((E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) ≃ₗᵢ[ℝ] (E →L[ℝ] Pair) :=
    ContinuousLinearMap.prodₗᵢ ℝ
  exact L.continuous.comp (continuous_const.prodMk hP)

set_option linter.unusedFintypeInType false in
private theorem continuous_assembleResidualRows :
    Continuous (assembleResidualRows (ι := ι)) := by
  let L : (ι → E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := assembleResidualRows
      map_add' := fun A B ↦ by ext v i; rfl
      map_smul' := fun c A ↦ by ext v i; rfl }
  exact L.continuous_of_finiteDimensional

private theorem continuous_assembly (hF : ContDiff ℝ 1 F) :
    Continuous (fun p : E × (ι → Row) ↦
      assembleResidualRows fun i ↦ (p.2 i).comp (residualCoordinateModel F i p.1)) := by
  apply continuous_assembleResidualRows.comp
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_snd).clm_comp
    ((continuous_residualCoordinateModel hF i).comp continuous_fst)

omit [Fintype ι] in
private theorem residualNewtonModels_nonempty (hne : ∀ p, (T p).Nonempty) (x : E) :
    (residualNewtonModels T F x).Nonempty := by
  choose J hJ using fun i : ι ↦ hne (residualCoordinate F i x)
  exact ⟨assembleResidualRows (fun i ↦ (J i).comp (residualCoordinateModel F i x)),
    J, hJ, fun _ _ ↦ rfl⟩

private theorem norm_le_const_mul_coord (w : E) {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ i, ‖w i‖ ≤ r) :
    ‖w‖ ≤ ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap‖ * r := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
  have hp : ‖WithLp.ofLp w‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr hw
  exact (L.le_opNorm (WithLp.ofLp w)).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))

private theorem coordinate_backwards_remainder (hF : ContDiff ℝ 1 F) (i : ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ‖residualCoordinate F i a - residualCoordinate F i x -
      residualCoordinateModel F i x (a - x)‖ ≤ ε * ‖x - a‖ := by
  let f := residualCoordinate F i
  let A := residualCoordinateModel F i
  have hd := hasFDerivAt_residualCoordinate (hF.differentiable one_ne_zero a) i
  have hnear : ∀ᶠ x in 𝓝 a, ‖A x - A a‖ < ε / 2 := by
    have hc := (continuous_residualCoordinateModel hF i).continuousAt (x := a)
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hc.tendsto _ (half_pos hε)
  filter_upwards [hd.isLittleO.bound (half_pos hε), hnear] with x hx hAx
  change ‖f a - f x - A x (a - x)‖ ≤ ε * ‖x - a‖
  have he : f a - f x - A x (a - x) =
      -((f x - f a - A a (x - a)) + (A a - A x) (x - a)) := by
    rw [sub_apply, ← neg_sub x a, map_neg]
    abel
  rw [he, norm_neg]
  calc
    _ ≤ ‖f x - f a - A a (x - a)‖ + ‖(A a - A x) (x - a)‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖x - a‖ + ε / 2 * ‖x - a‖ := by
      apply add_le_add hx
      refine ((A a - A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_sub_rev]
      exact hAx.le
    _ = _ := by ring

private theorem combine_row_remainders (q r : Pair) {B : Row} {v : Pair} :
    ‖ψ r + B v - ψ q‖ ≤ ‖ψ r + B (q - r) - ψ q‖ + ‖B‖ * ‖q - r - v‖ := by
  have he : ψ r + B v - ψ q =
      (ψ r + B (q - r) - ψ q) - B (q - r - v) := by simp only [map_sub]; ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (B.le_opNorm _))

private theorem scalar_row_remainder (hF : ContDiff ℝ 1 F)
    (hT : ∀ q, Newton.IsLinearApproximationAt ψ T q) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ∀ B ∈ T (residualCoordinate F i x),
      ‖ψ (residualCoordinate F i x) + B (residualCoordinateModel F i x (a - x)) -
        ψ (residualCoordinate F i a)‖ ≤ ε * ‖x - a‖ := by
  let f := residualCoordinate F i
  let A := residualCoordinateModel F i
  have hf := contDiff_residualCoordinate hF i
  obtain ⟨K, U, hU, hK⟩ := hf.contDiffAt.exists_lipschitzOnWith (x := a)
  obtain ⟨C, hC, hB⟩ := (hT (f a)).eventually_norm_le_models
  let d := ε / ((K : ℝ) + C + 1)
  have hd : 0 < d := div_pos hε (by positivity)
  have haU := mem_of_mem_nhds hU
  have hnear := (hT (f a)).approximation.eventually_norm_remainder_le hd
  filter_upwards [hU, (hf.continuous.continuousAt (x := a)).eventually hnear,
    (hf.continuous.continuousAt (x := a)).eventually hB, coordinate_backwards_remainder hF i hd]
    with x hx hT' hbound hrem
  intro B hBx
  have hin : (B : Pair → ℝ) ∈ (fun C : Row ↦ (C : Pair → ℝ)) '' T (f x) :=
    mem_image_of_mem _ hBx
  have hdist : ‖f x - f a‖ ≤ (K : ℝ) * ‖x - a‖ := hK.norm_sub_le hx haU
  have hBD : ‖B‖ ≤ C := hbound B hBx
  calc
    _ ≤ ‖ψ (f x) + B (f a - f x) - ψ (f a)‖ +
        ‖B‖ * ‖f a - f x - A x (a - x)‖ := combine_row_remainders _ _
    _ ≤ d * ((K : ℝ) * ‖x - a‖) + C * (d * ‖x - a‖) := add_le_add
      ((hT' _ hin).trans (mul_le_mul_of_nonneg_left hdist hd.le))
      (mul_le_mul hBD hrem (norm_nonneg _) hC.le)
    _ ≤ ε * ‖x - a‖ := by
      have heq : d * ((K : ℝ) + C + 1) = ε := by dsimp [d]; field_simp
      calc
        _ ≤ d * ((K : ℝ) + C + 1) * ‖x - a‖ := by nlinarith [mul_nonneg hd.le (norm_nonneg (x - a))]
        _ = _ := by rw [heq]

/-- A rowwise residual model is a linear Newton approximation whenever
the scalar schemes give linear Newton approximations. -/
theorem isLinearApproximationAt_residualNewtonModels (hF : ContDiff ℝ 1 F)
    (hT : ∀ q, Newton.IsLinearApproximationAt ψ T q) :
    Newton.IsLinearApproximationAt (euclideanResidual ψ F) (residualNewtonModels T F) a := by
  classical
  have hne := residualNewtonModels_nonempty (fun p ↦ (hT p).nonempty p) (F := F)
  have hcmp (x : E) : IsCompact (Set.pi univ fun i ↦ T (residualCoordinate F i x)) :=
    isCompact_univ_pi fun i ↦ (hT (residualCoordinate F i x)).compact _
  have hUH := upperHemicontinuousAt_pi_of_isCompact (a := a)
    (fun i ↦ (hT (residualCoordinate F i a)).upperHemicontinuousAt.comp
      (contDiff_residualCoordinate hF i).continuous.continuousAt)
    (fun i ↦ (hT (residualCoordinate F i a)).compact _)
  have hψ : LocallyLipschitz ψ := fun p ↦ (hT p).locallyLipschitz
  refine ⟨?_, ?_, hne, fun x ↦ ?_, ?_⟩
  · have hcoord (i : ι) : LocallyLipschitz (fun x : E ↦ ψ (residualCoordinate F i x)) :=
      hψ.comp (contDiff_residualCoordinate hF i).locallyLipschitz
    choose K U hU hK using fun i ↦ hcoord i a
    let V := {x : E | ∀ i, x ∈ U i}
    have hV : V ∈ 𝓝 a := Filter.eventually_all.mpr hU
    let M := (Finset.univ : Finset ι).sup K
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
    refine ⟨‖L‖₊ * M, V, hV, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul]
    have hb := norm_le_const_mul_coord (euclideanResidual ψ F x - euclideanResidual ψ F y)
      (r := (M : ℝ) * ‖x - y‖) (by positivity) fun i ↦ ?_
    · exact hb.trans_eq (by
        change ‖L‖ * (↑M * ‖x - y‖) = (‖L‖ * ↑M) * ‖x - y‖
        ring)
    · change ‖ψ (residualCoordinate F i x) - ψ (residualCoordinate F i y)‖ ≤ _
      exact ((hK i).norm_sub_le (hx i) (hy i)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup (f := K) (Finset.mem_univ i))
          (norm_nonneg _))
  · apply Newton.approximationAt_of_eventually_norm_remainder_le
    · exact Eventually.of_forall fun x ↦ (hne x).image _
    · exact Eventually.of_forall fun x M hM ↦ by rcases hM with ⟨A, _, rfl⟩; exact A.map_zero
    · intro ε hε
      let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
      let d := ε / (‖L‖ + 1)
      have hd : 0 < d := div_pos hε (by positivity)
      have hall := Filter.eventually_all.mpr (fun i ↦ scalar_row_remainder (a := a) hF hT i hd)
      filter_upwards [hall] with x hx M hM
      obtain ⟨A, ⟨J, hJ, hRows⟩, rfl⟩ := hM
      let w := euclideanResidual ψ F x + A (a - x) - euclideanResidual ψ F a
      have he (i : ι) : ‖w i‖ ≤ d * ‖x - a‖ := by
        change ‖ψ (residualCoordinate F i x) + A (a - x) i - ψ (residualCoordinate F i a)‖ ≤ _
        rw [hRows]
        exact hx i (J i) (hJ i)
      calc
        ‖w‖ ≤ ‖L‖ * (d * ‖x - a‖) := norm_le_const_mul_coord w (by positivity) he
        _ ≤ ε * ‖x - a‖ := by
          have ht : d * (‖L‖ + 1) = ε := by dsimp [d]; field_simp
          nlinarith [mul_nonneg hd.le (norm_nonneg (x - a))]
  · rw [residualNewtonModels_eq_image]
    exact (hcmp x).image ((continuous_assembly hF).comp (continuous_const.prodMk continuous_id))
  · have he : residualNewtonModels T F = fun x ↦
        (fun J : ι → Row ↦ assembleResidualRows
          (fun i ↦ (J i).comp (residualCoordinateModel F i x))) ''
          (Set.pi univ fun i ↦ T (residualCoordinate F i x)) :=
      funext (residualNewtonModels_eq_image T F)
    rw [he]
    exact hUH.continuous_image (hcmp a) (continuous_assembly hF)

private theorem scalar_clarke_quadratic_remainder {p : Pair}
    (hψ : IsStronglySemismoothAt ψ p) :
    ∃ C > (0 : ℝ), ∀ᶠ q in 𝓝 p, ∀ B ∈ clarkeJacobianWithin ψ univ q,
      ‖ψ q + B (p - q) - ψ p‖ ≤ C * ‖q - p‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := hψ.2
  have h1 := eventually_norm_radialFunctionError_le (k := 1) hC hψ.1 hbound
  have h2 := eventually_norm_sub_clarke_apply_le (k := 1) (U := univ) hψ.1.self_of_nhds hbound
  refine ⟨2 * C + 1, by positivity, ?_⟩
  filter_upwards [h1, h2] with q hq hJ
  intro B hB
  simp only [Nat.reduceAdd] at hq hJ
  have hE : ψ q + B (p - q) - ψ p =
      (ψ q - ψ p - bouligandDerivative ψ p (q - p)) -
        (B (q - p) - bouligandDerivative ψ p (q - p)) := by
    rw [← neg_sub q p, map_neg]
    ring
  rw [hE]
  exact (norm_sub_le _ _).trans ((add_le_add hq (hJ B hB)).trans
    (by nlinarith [sq_nonneg ‖q - p‖]))

private theorem coordinate_quadratic_remainder (hF : ContDiff ℝ 1 F) {U : Set E} {K : ℝ≥0}
    (hU : U ∈ 𝓝 a) (hJ : LipschitzOnWith K (fderiv ℝ F) U) (i : ι) :
    ∀ᶠ x in 𝓝 a, ‖residualCoordinate F i a - residualCoordinate F i x -
      residualCoordinateModel F i x (a - x)‖ ≤ (K : ℝ) / 2 * ‖x - a‖ ^ 2 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [ball_mem_nhds a hr] with x hx
  have hF' (y : E) (_ : y ∈ ball a r) := (hF.differentiable one_ne_zero y).hasFDerivAt
  have hTaylor := (convex_ball a r).norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le
    hF' hx (mem_ball_self hr) (C := (K : ℝ)) (fun y hy ↦ hJ.norm_sub_le (hsub hy) (hsub hx))
  rw [norm_sub_rev a x] at hTaylor
  change ‖(a i - x i - (a - x) i,
      (F a - F x - fderiv ℝ F x (a - x)) i)‖ ≤ _
  have h0 : a i - x i - (a - x) i = 0 := sub_self _
  rw [h0, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact (PiLp.norm_apply_le _ i).trans hTaylor

private theorem scalar_row_quadratic_remainder (hF : ContDiff ℝ 1 F)
    (hT : ∀ q, Newton.IsLinearApproximationAt ψ T q)
    (hsub : ∀ q, T q ⊆ clarkeJacobianWithin ψ univ q)
    {U : Set E} {K : ℝ≥0} (hU : U ∈ 𝓝 a) (hJ : LipschitzOnWith K (fderiv ℝ F) U)
    (i : ι) (hψ : IsStronglySemismoothAt ψ (residualCoordinate F i a)) :
    ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 a, ∀ B ∈ T (residualCoordinate F i x),
      ‖ψ (residualCoordinate F i x) + B (residualCoordinateModel F i x (a - x)) -
        ψ (residualCoordinate F i a)‖ ≤ C * ‖x - a‖ ^ 2 := by
  let f := residualCoordinate F i
  let A := residualCoordinateModel F i
  have hf := contDiff_residualCoordinate hF i
  obtain ⟨L, V, hV, hL⟩ := hf.contDiffAt.exists_lipschitzOnWith (x := a)
  obtain ⟨C, hC, hbound⟩ := (hT (f a)).eventually_norm_le_models
  obtain ⟨D, hD, hε⟩ := scalar_clarke_quadratic_remainder hψ
  refine ⟨D * (L : ℝ) ^ 2 + C * ((K : ℝ) / 2) + 1, by positivity, ?_⟩
  have haV := mem_of_mem_nhds hV
  filter_upwards [hV, (hf.continuous.continuousAt (x := a)).eventually hε,
    (hf.continuous.continuousAt (x := a)).eventually hbound,
    coordinate_quadratic_remainder hF hU hJ i] with x hx hΨ hBx hE
  intro B hB
  have hdist : ‖f x - f a‖ ≤ (L : ℝ) * ‖x - a‖ := hL.norm_sub_le hx haV
  calc
    _ ≤ ‖ψ (f x) + B (f a - f x) - ψ (f a)‖ +
        ‖B‖ * ‖f a - f x - A x (a - x)‖ := combine_row_remainders _ _
    _ ≤ D * ((L : ℝ) * ‖x - a‖) ^ 2 + C * ((K : ℝ) / 2 * ‖x - a‖ ^ 2) :=
      add_le_add ((hΨ B (hsub _ hB)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hdist _) hD.le))
        (mul_le_mul (hBx B hB) hE (norm_nonneg _) hC.le)
    _ ≤ (D * (L : ℝ) ^ 2 + C * ((K : ℝ) / 2) + 1) * ‖x - a‖ ^ 2 := by
      nlinarith [sq_nonneg ‖x - a‖]

/-- Strong semismoothness at every scalar evaluation pair and a locally
Lipschitz field Jacobian give the quadratic rowwise model estimate. -/
theorem strongApproximationAt_residualNewtonModels (hF : ContDiff ℝ 1 F)
    (hT : ∀ q, Newton.IsLinearApproximationAt ψ T q)
    (hsub : ∀ q, T q ⊆ clarkeJacobianWithin ψ univ q)
    {U : Set E} {K : ℝ≥0} (hU : U ∈ 𝓝 a) (hJ : LipschitzOnWith K (fderiv ℝ F) U)
    (hψ : ∀ i, IsStronglySemismoothAt ψ (residualCoordinate F i a)) :
    Newton.StrongApproximationAt (euclideanResidual ψ F)
      (fun x ↦ (fun A : E →L[ℝ] E ↦ (A : E → E)) '' residualNewtonModels T F x) a := by
  classical
  choose C hC hbound using fun i ↦ scalar_row_quadratic_remainder hF hT hsub hU hJ i (hψ i)
  let D := ∑ i, C i
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ (hC i).le
  refine ⟨‖L‖ * D + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound] with x hx
  refine ⟨(residualNewtonModels_nonempty (fun q ↦ (hT q).nonempty q) x).image _,
    fun B hB ↦ ?_⟩
  obtain ⟨A, ⟨J, hJ, hRows⟩, rfl⟩ := hB
  refine ⟨A.map_zero, ?_⟩
  let w := euclideanResidual ψ F x + A (a - x) - euclideanResidual ψ F a
  have he (i : ι) : ‖w i‖ ≤ D * ‖x - a‖ ^ 2 := by
    change ‖ψ (residualCoordinate F i x) + A (a - x) i - ψ (residualCoordinate F i a)‖ ≤ _
    rw [hRows]
    exact (hx i (J i) (hJ i)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ (hC j).le) (Finset.mem_univ i)) (sq_nonneg _))
  calc
    ‖w‖ ≤ ‖L‖ * (D * ‖x - a‖ ^ 2) := norm_le_const_mul_coord w (by positivity) he
    _ ≤ (‖L‖ * D + 1) * ‖x - a‖ ^ 2 := by nlinarith [sq_nonneg ‖x - a‖]

end Complementarity
