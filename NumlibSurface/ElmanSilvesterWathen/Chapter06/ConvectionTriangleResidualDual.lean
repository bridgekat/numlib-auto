/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionTriangleCorrectionRecovery
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineError
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementGradient

/-! # The physical triangular residual and streamline defect -/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 Chapter03 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H²[" Ω "]" => SobolevEuclidean 2 2 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "L²[" Ω "]" => Lp ℝ 2 μ[Ω]

variable {Ω : Opens V} (M : Triangulation Ω)

section Residual

variable {ΓD : Set V} (hΓD : MeasurableSet ΓD)
  (gN : Lp ℝ 2 (M.boundaryMeasure.restrict (frontier (Ω : Set V) \ ΓD)))

/-- The sum of the squared solved gradient indicators and their physically
weighted volume and side oscillations. -/
def convectionTriangleReliabilitySq (U : ∀ K : M.elems, H²[M.Kopens K])
    {ε : ℝ} (hε : 0 < ε) (r : ∀ K, L²[M.Kopens K])
    (active : M.elems → Finset (Fin 3)) : ℝ :=
  ∑ K, let faces := triangulationCorrectionFaces M hΓD gN U K
    gradNorm (convectionTriangleCorrection M K hε (r K) faces (active K)) ^ 2 +
      convectionTriangleCorrectionOscillationSq M K hΓD gN U (ε := ε) (r K)

/-- The normalized squared residual is controlled by the actual sequence
of solved triangular cell corrections. -/
theorem exists_convectionTriangleWeightedSq_le_reliabilitySq {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C > 0, ∀ {Ω : Opens V} (M : Triangulation Ω) {ΓD : Set V}
      (hΓD : MeasurableSet ΓD)
      (gN : Lp ℝ 2 (M.boundaryMeasure.restrict (frontier (Ω : Set V) \ ΓD)))
      (U : ∀ K : M.elems, H²[M.Kopens K]),
      (∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) →
      ∀ {ε : ℝ} (hε : 0 < ε) (r : ∀ K, L²[M.Kopens K]) (active : M.elems → Finset (Fin 3)),
        (∀ K a, a ∉ active K → edgeResidual ((triangulationCorrectionFaces M hΓD gN U K).data a)
          = 0) →
        poissonTriangleVolumeEdgeWeightedSq M (fun K => ε⁻¹ • r K)
          (fun K a => edgeResidual ((triangulationCorrectionFaces M hΓD gN U K).data a)) ≤
          C * convectionTriangleReliabilitySq M hΓD gN U hε r active := by
  obtain ⟨A, hA, hlocal⟩ := exists_convectionTriangleCorrection_controls_weightedResidual hθ hθ'
  let C := max A 2
  refine ⟨C, (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _), ?_⟩
  intro Ω M ΓD hΓD gN U hangle ε hε r active hactive
  unfold poissonTriangleVolumeEdgeWeightedSq convectionTriangleReliabilitySq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ => ?_
  let faces := triangulationCorrectionFaces M hΓD gN U K
  let c := convectionTriangleCorrection M K hε (r K) faces (active K)
  let o := convectionTriangleCorrectionOscillationSq M K hΓD gN U (ε := ε) (r K)
  have ho : 0 ≤ o := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ =>
    mul_nonneg (poissonTriangleIncidenceLength_pos M K a).le (sq_nonneg _))
  have hn : (poissonTriangleSize (poissonTriangleSimplex M K)) ^ 2 * ‖ε⁻¹ • r K‖ ^ 2 =
      (poissonTriangleSize (poissonTriangleSimplex M K) / ε * ‖r K‖) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), div_eq_mul_inv]
    ring
  rw [hn]
  calc
    _ ≤ A * gradNorm c ^ 2 + 2 * o :=
      hlocal M hΓD gN U K (hangle K) hε (r K) (active K) (hactive K)
    _ ≤ C * gradNorm c ^ 2 + C * o := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ho)
    _ = _ := (mul_add C _ _).symm

/-- The exact weak error acting on an essential-trace-zero test is
diffusivity times the physical scalar residual functional. -/
theorem convectionDiffusionTriangle_residualDual_eq
    (U : ∀ K : M.elems, H²[M.Kopens K]) (hI : M.InteriorEdgesSubset) {ε : ℝ} (hε : 0 < ε)
    (f : L²[Ω]) (w : Lp V ⊤ μ[Ω]) (gD : Lp ℝ 2 (M.boundaryMeasure.restrict ΓD))
    (u uh : H[Ω]) (hU : ∀ K, transportLowerOrder (U K) = triangulationRestrictH1 M K uh)
    (hu : IsWeakConvectionDiffusionSolution Ω (M.traceFamily hI) ΓD ε w gD gN f u)
    (v : H[Ω]) (hv : poissonBoundaryTrace (M.traceFamily hI) ΓD v = 0) :
    convectionDiffusionForm Ω ε w (u - uh) v =
      ε * poissonTriangleVolumeEdgeDual M
        (fun K => ε⁻¹ • triangulationCellResidual M ε f w K (U K))
        (fun K a => edgeResidual ((triangulationCorrectionFaces M hΓD gN U K).data a)) v := by
  rw [convectionDiffusion_residualIdentity M hI hΓD ε f w gD gN u uh v U hU hu hv,
    triangulationResidualAction_eq_cellPairings M hΓD ε f w gN U v,
    poissonTriangleVolumeEdgeDual_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [real_inner_smul_left, mul_sub, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rfl

end Residual

private theorem windDerivative_norm_le_gradient {Ω : Opens V}
    (w : Lp V ⊤ μ[Ω]) (v : H[Ω]) : ‖windDerivative Ω w v‖ ≤ ‖w‖ * gradNorm v := by
  have hsub : (Ω : Set V) ⊆ (Ω : Set V) := Subset.rfl
  have hg : ‖SobolevEuclidean.gradFnL 2 Ω hsub v‖ = gradNorm v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (gradNorm_nonneg _)).mp
    have h := SobolevEuclidean.integral_norm_gradFn_rpow_eq (p := 2) (by norm_num) hsub v
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← h, ← Elliptic.dirichletForm_self_eq_gradNorm_sq, Elliptic.dirichletForm_apply]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [gradFn, pow_two]
  unfold windDerivative
  rw [ContinuousLinearMap.comp_apply]
  refine ((innerSL ℝ).norm_holder_apply_apply_le _ _).trans ?_
  rw [hg]
  have hn : ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖ * ‖w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg w)
  exact mul_le_mul_of_nonneg_right hn (gradNorm_nonneg v)

set_option maxHeartbeats 1800000 in
-- The estimate uses the dependent Sobolev and residual spaces of the cells.
/-- The weighted stabilization term is bounded by the square sum of the
physical volume residuals and the gradient of the conforming test. -/
theorem convectionStreamlineDefect_abs_le {E : Type*} [Fintype E] {ν : Measure V}
    (P : PoissonElementPartition Ω ν E) (w : Lp V ⊤ μ[Ω])
    (δ h : E → ℝ) (hδ : ∀ K, 0 ≤ δ K) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ K, δ K * ‖streamlineCellWind P w K‖ ≤ B * h K)
    (r : ∀ K, L²[P.cell K]) (v : H[Ω]) :
    |∑ K, δ K * ⟪r K, streamlineCellDerivative P w K v⟫_ℝ| ≤
      B * gradNorm v * Real.sqrt (∑ K, (h K * ‖r K‖) ^ 2) := by
  let a (K : E) := h K * ‖r K‖
  let b (K : E) := gradNorm (poissonCellRestriction P K v)
  have hb : Real.sqrt (∑ K, b K ^ 2) = gradNorm v := by
    change Real.sqrt (∑ K, gradNorm (poissonCellRestriction P K v) ^ 2) = _
    rw [streamlineCell_gradNorm_sq_sum P v, Real.sqrt_sq (gradNorm_nonneg _)]
  have hcell (K : E) : |δ K * ⟪r K, streamlineCellDerivative P w K v⟫_ℝ| ≤
      B * (a K * b K) := by
    rw [abs_mul, abs_of_nonneg (hδ K)]
    have hw : ‖streamlineCellDerivative P w K v‖ ≤ ‖streamlineCellWind P w K‖ * b K := by
      change ‖windDerivative (P.cell K) (streamlineCellWind P w K)
        (poissonCellRestriction P K v)‖ ≤ _
      exact windDerivative_norm_le_gradient
        (streamlineCellWind P w K) (poissonCellRestriction P K v)
    calc
      _ ≤ δ K * (‖r K‖ * ‖streamlineCellDerivative P w K v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hδ K)
      _ ≤ δ K * (‖r K‖ * (‖streamlineCellWind P w K‖ * b K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) (hδ K)
      _ = (δ K * ‖streamlineCellWind P w K‖) * (‖r K‖ * b K) := by ring
      _ ≤ (B * h K) * (‖r K‖ * b K) :=
        mul_le_mul_of_nonneg_right (hcap K) (mul_nonneg (norm_nonneg _) (gradNorm_nonneg _))
      _ = _ := by dsimp only [a]; ring
  calc
    _ ≤ ∑ K, |δ K * ⟪r K, streamlineCellDerivative P w K v⟫_ℝ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ K, B * (a K * b K) := Finset.sum_le_sum fun K _ => hcell K
    _ = B * ∑ K, a K * b K := by rw [Finset.mul_sum]
    _ ≤ B * (Real.sqrt (∑ K, a K ^ 2) * Real.sqrt (∑ K, b K ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hB
    _ = _ := by rw [hb]; dsimp only [a]; ring

end

end ElmanSilvesterWathen.Chapter06
