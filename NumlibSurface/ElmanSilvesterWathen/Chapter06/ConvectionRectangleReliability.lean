/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleReliability
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleClementDual
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularAveragingWeakMeans
import NumlibSurface.ElmanSilvesterWathen.Chapter06.ConvectionRectangleCorrection
import NumlibSurface.ElmanSilvesterWathen.Chapter06.StreamlineError

/-! # Reliability of the physical rectangular convection–diffusion correction -/

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "L²[" Ω "]" => Lp ℝ 2 μ[Ω]

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

local notation "ΓD" => M.essentialSides D
local notation "ΓN" => frontier (Ω : Set V) \ ΓD

set_option maxHeartbeats 1000000 in
-- The volume and side pairings use dependent physical cell and arclength spaces.
/-- The actual rectangular error acts as the Poisson-normalized discrete
volume and side residual, multiplied by the physical diffusivity. -/
theorem convectionDiffusionRectangle_residualDual_eq
    (hI : M.triangulation.InteriorEdgesSubset) {ε : ℝ} (hε : 0 < ε)
    (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓD))
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (u : H[Ω]) (uh : M.q1Space)
    (hu : IsWeakConvectionDiffusionSolution Ω (M.triangulation.traceFamily hI) ΓD ε w gD gN f u)
    (v : H[Ω]) (hv : poissonBoundaryTrace (M.triangulation.traceFamily hI) ΓD v = 0) :
    convectionDiffusionForm Ω ε w (u - (uh : H[Ω])) v =
      ε * poissonRectangleVolumeSideDual M R
        (poissonRectangleCellResidual M (convectionDiffusionPoissonSource ε f w uh))
        (poissonRectangleEdgeResidualLp M R D gN uh) v := by
  let v₀ : poissonHomogeneousTraceSpace Ω (poissonBoundaryTrace (M.triangulation.traceFamily hI)
    ΓD) := ⟨v, hv⟩
  have h := convectionDiffusion_residualIdentity_rectangular M R hI
    (M.measurableSet_essentialSides D) hε f w gD gN u uh v₀ hu
  change convectionDiffusionForm Ω ε w (u - (uh : H[Ω])) v = _ at h
  have hcell (i : I) :
      poissonRectangleCellResidual M (convectionDiffusionPoissonSource ε f w uh) i =
        ε⁻¹ • convectionDiffusionRectangleResidual M f w uh i := by
    change (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) :
      L²[Ω] →L[ℝ] L²[(M.cells i).cell]) (ε⁻¹ • (f - windDerivative Ω w uh)) = _
    exact map_smul _ _ _
  have hside (e : I × Fin 4) :
      ⟪poissonRectangleEdgeResidualLp M R D gN uh e, poissonRectangleSideTraceL M R e v⟫_ℝ =
        ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh e x *
          poissonRectangleSideTrace M R e v x ∂poissonRectangleSideMeasure M e := by
    rw [L2.inner_eq_integral_mul]
    exact integral_congr_ae ((poissonRectangleEdgeResidual_memLp M R D gN uh e).coeFn_toLp.mul
      (poissonRectangleSideTraceL_ae_eq M R e v))
  rw [h, poissonRectangleVolumeSideDual_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hcell, real_inner_smul_left, hside, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ hε.ne', one_mul]
  rfl

omit [Fintype I] in
/-- The normalized volume oscillation is the physical oscillation divided by
diffusivity. The side residuals already have derivative units. -/
theorem convectionDiffusionRectangle_normalized_oscillation {ε : ℝ} (hε : 0 < ε)
    (f : L²[Ω]) (w : Lp V ⊤ μ[Ω]) (uh : M.q1Space) (i : I) :
    poissonRectangleResidualOscillation M (convectionDiffusionPoissonSource ε f w uh) i =
      ε⁻¹ * convectionDiffusionRectangleOscillation M f w uh i := by
  let T := M.cells i
  let : IsFiniteMeasure μ[T.cell] := isFiniteMeasure_restrict.mpr
    ((Metric.isBounded_closedBall.subset
      (EuclideanSpace.rect_subset_closedBall _ _ _ _)).measure_lt_top.ne)
  let P := elementResidualCentering (T := T.cell)
  let Q : L²[Ω] →L[ℝ] L²[T.cell] := Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl)
  let r := f - windDerivative Ω w (uh : H[Ω])
  change ‖P (Q (ε⁻¹ • r))‖ = ε⁻¹ * ‖P (Q r)‖
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]

/-- The scaled sum in the corrected reliability estimate contains the solved
corrections and the unresolved volume and arclength components. -/
def convectionRectangleReliabilitySq {ε : ℝ} (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (uh : M.q1Space) : ℝ :=
  ∑ i, (convectionDiffusionRectangleEstimator M R D ε f w gN uh i ^ 2 +
    ((M.cells i).size / ε * convectionDiffusionRectangleOscillation M f w uh i) ^ 2 +
    ∑ a : Fin 4, poissonRectangleSideLength (M.cells i) a *
      poissonRectangleEdgeResidualOscillation M R D gN uh (i, a) ^ 2)

private theorem rectangleExplicitSq_le_reliabilitySq
    (hD : PoissonRectangleEssentialBoundary M R D)
    {ρ ε : ℝ} (hε : 0 < ε) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (uh : M.q1Space)
    (hρ : ∀ i, (M.cells i).aspect ≤ ρ) :
    let A := max ((9 / 4 * Real.sqrt (256 / 45)) * ρ) ((9 / 2) * Real.sqrt ρ)
    poissonRectangleVolumeSideWeightedSq M
        (poissonRectangleCellResidual M (convectionDiffusionPoissonSource ε f w uh))
        (poissonRectangleEdgeResidualLp M R D gN uh) ≤
      max (10 * A ^ 2) 2 * convectionRectangleReliabilitySq M R D (ε := ε) f w gN uh := by
  intro A
  unfold poissonRectangleVolumeSideWeightedSq convectionRectangleReliabilitySq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let F := convectionDiffusionPoissonSource ε f w uh
  have h := poissonRectangleExplicitEstimatorSq_le_bubbles_oscillation M R D hD F gN uh i (hρ i)
  have hη : poissonBubbleEstimator M D R F gN uh i =
      convectionDiffusionRectangleEstimator M R D ε f w gN uh i := rfl
  let ℓ (a : Fin 4) := poissonRectangleSideLength (M.cells i) a
  let s (a : Fin 4) := poissonRectangleEdgeResidualOscillation M R D gN uh (i, a)
  have ho : (M.cells i).size * poissonRectangleResidualOscillation M F i =
      (M.cells i).size / ε * convectionDiffusionRectangleOscillation M f w uh i := by
    rw [convectionDiffusionRectangle_normalized_oscillation M hε]
    ring
  change poissonRectangleExplicitEstimatorSq M R D F gN uh i ≤ _
  have h₀ : 0 ≤ ∑ a, ℓ a * s a ^ 2 := Finset.sum_nonneg fun a _ =>
    mul_nonneg (poissonRectangleSideLength_pos (M.cells i) a).le (sq_nonneg _)
  refine h.trans ?_
  rw [hη, ho]
  have hV := mul_le_mul_of_nonneg_right (le_max_left (10 * A ^ 2) (2 : ℝ))
    (sq_nonneg (convectionDiffusionRectangleEstimator M R D ε f w gN uh i))
  have hE := mul_le_mul_of_nonneg_right (le_max_right (10 * A ^ 2) (2 : ℝ))
    (add_nonneg (sq_nonneg ((M.cells i).size / ε *
      convectionDiffusionRectangleOscillation M f w uh i)) h₀)
  change _ ≤ max (10 * A ^ 2) 2 * (_ + _ + ∑ a, ℓ a * s a ^ 2)
  linarith only [hV, hE]

omit [Fintype I] in
/-- The actual wind on a physical rectangular cell. -/
abbrev convectionDiffusionRectangleCellWind (w : Lp V ⊤ μ[Ω]) (i : I) :
    Lp V ⊤ μ[(M.cells i).cell] :=
  Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) w

private theorem windDerivative_norm_le_gradNorm {U : Opens V} (w : Lp V ⊤ μ[U]) (v : H[U]) :
    ‖windDerivative U w v‖ ≤ ‖w‖ * gradNorm v := by
  have hsub : (U : Set V) ⊆ (U : Set V) := Subset.rfl
  have hG : ‖SobolevEuclidean.gradFnL 2 U hsub v‖ = gradNorm v := by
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
  rw [hG]
  have hw : ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖ * ‖w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg w)
  exact mul_le_mul_of_nonneg_right hw (gradNorm_nonneg v)

omit [Fintype I] in
/-- The smart streamline weight from (6.44) remains controlled in the
actual cell wind norm when the representative speed bounds that norm
up to a specified factor. -/
theorem streamlineDiffusionParameter_mul_cellWind_norm_le
    {ε κ h speed : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) (hh : 0 ≤ h)
    (w : Lp V ⊤ μ[Ω]) (i : I)
    (hw : ‖convectionDiffusionRectangleCellWind M w i‖ ≤ κ * |speed|) :
    streamlineDiffusionParameter speed h ε * ‖convectionDiffusionRectangleCellWind M w i‖ ≤
      (κ / 2) * h := by
  let δ := streamlineDiffusionParameter speed h ε
  have hδ : 0 ≤ δ := streamlineDiffusionParameter_nonneg speed h ε hh
  calc
    δ * ‖convectionDiffusionRectangleCellWind M w i‖ ≤ δ * (κ * |speed|) :=
      mul_le_mul_of_nonneg_left hw hδ
    _ = κ * (δ * |speed|) := by ring
    _ ≤ κ * (h / 2) := mul_le_mul_of_nonneg_left
      (streamlineDiffusionParameter_mul_speed_le speed h ε hh hε) hκ
    _ = (κ / 2) * h := by ring

set_option maxHeartbeats 1100000 in
-- The Cauchy–Schwarz estimate combines the physical dependent cell norms.
/-- The weighted stabilization defect is controlled by the same rectangular
residual norm as the conforming error equation. -/
theorem convectionRectangle_streamlineDefect_abs_le
    (w : Lp V ⊤ μ[Ω]) (δ : I → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hcap : ∀ i, δ i * ‖convectionDiffusionRectangleCellWind M w i‖ ≤ θ * (M.cells i).size)
    (r : ∀ i, L²[(M.cells i).cell])
    (s : ∀ e : I × Fin 4, Lp ℝ 2 (poissonRectangleSideMeasure M e)) (v : H[Ω]) :
    |∑ i, δ i * ⟪r i, convectionDiffusionRectangleWindDerivative M w i v⟫_ℝ| ≤
      θ * gradNorm v * Real.sqrt (poissonRectangleVolumeSideWeightedSq M r s) := by
  let a (i : I) := (M.cells i).size * ‖r i‖
  let b (i : I) := gradNorm (poissonRectangleRestrictH1 M i v)
  have ha : Real.sqrt (∑ i, a i ^ 2) ≤ Real.sqrt (poissonRectangleVolumeSideWeightedSq M r s) := by
    apply Real.sqrt_le_sqrt
    unfold poissonRectangleVolumeSideWeightedSq
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show a i ^ 2 = (M.cells i).size ^ 2 * ‖r i‖ ^ 2 by dsimp [a]; ring]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      mul_nonneg (poissonRectangleSideLength_pos (M.cells i) j).le (sq_nonneg _))
  have hb : Real.sqrt (∑ i, b i ^ 2) = gradNorm v := by
    have h := poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition v
    change ∑ i, b i ^ 2 = gradNorm v ^ 2 at h
    rw [h, Real.sqrt_sq (gradNorm_nonneg _)]
  have hcell (i : I) :
      |δ i * ⟪r i, convectionDiffusionRectangleWindDerivative M w i v⟫_ℝ| ≤
        θ * (a i * b i) := by
    rw [abs_mul, abs_of_nonneg (hδ i)]
    have hW : ‖convectionDiffusionRectangleWindDerivative M w i v‖ ≤
        ‖convectionDiffusionRectangleCellWind M w i‖ * b i :=
      windDerivative_norm_le_gradNorm _ _
    calc
      _ ≤ δ i * (‖r i‖ * ‖convectionDiffusionRectangleWindDerivative M w i v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hδ i)
      _ ≤ δ i * (‖r i‖ * (‖convectionDiffusionRectangleCellWind M w i‖ * b i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (norm_nonneg _)) (hδ i)
      _ = (δ i * ‖convectionDiffusionRectangleCellWind M w i‖) * (‖r i‖ * b i) := by ring
      _ ≤ (θ * (M.cells i).size) * (‖r i‖ * b i) :=
        mul_le_mul_of_nonneg_right (hcap i) (mul_nonneg (norm_nonneg _) (gradNorm_nonneg _))
      _ = _ := by dsimp only [a]; ring
  calc
    _ ≤ ∑ i, |δ i * ⟪r i, convectionDiffusionRectangleWindDerivative M w i v⟫_ℝ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, θ * (a i * b i) := Finset.sum_le_sum fun i _ => hcell i
    _ = θ * ∑ i, a i * b i := by rw [Finset.mul_sum]
    _ ≤ θ * (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hθ
    _ ≤ θ * (Real.sqrt (poissonRectangleVolumeSideWeightedSq M r s) * gradNorm v) := by
      rw [hb]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (gradNorm_nonneg _)) hθ
    _ = _ := by ring

set_option maxHeartbeats 2300000 in
-- The coarse-test defect uses the actual local wind and the full residual dual.
/-- **Theorem 6.9** of [elman2014finite] for fitted rectangular streamline
diffusion, with corrected volume and side oscillations. The trial satisfies
the physical residual form of (6.41) and shares the exact essential trace.
The weight cap compares the chosen stabilization to the actual cell wind. -/
theorem theorem_6_9_rectangular_streamline (ρ θ : ℝ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
      (hI : M.triangulation.InteriorEdgesSubset),
      PoissonRectangleEssentialBoundary M R D →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ {ε : ℝ}, 0 < ε → ∀ (f : L²[Ω]) (w : Lp V ⊤ μ[Ω]) (δ : I → ℝ),
        (∀ i, 0 ≤ δ i) →
        (∀ i, δ i * ‖convectionDiffusionRectangleCellWind M w i‖ ≤ θ * (M.cells i).size) →
        ∀ (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)))
          (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
            (frontier (Ω : Set V) \ M.essentialSides D)))
          (u : H[Ω]) (uh : M.q1Space),
        let T := M.triangulation.traceFamily hI
        let γD := poissonBoundaryTrace T (M.essentialSides D)
        let γN := poissonBoundaryTrace T (frontier (Ω : Set V) \ M.essentialSides D)
        let a := convectionDiffusionForm Ω ε w
        γD (uh : H[Ω]) = gD →
        IsWeakConvectionDiffusionSolution Ω T (M.essentialSides D) ε w gD gN f u →
        (∀ v ∈ M.q1TestSpace T D, a uh v = convectionDiffusionLoad Ω ε γN f gN v +
          ∑ i, δ i * ⟪convectionDiffusionRectangleResidual M f w uh i,
            convectionDiffusionRectangleWindDerivative M w i v⟫_ℝ) →
        (∀ v : H[Ω], γD v = 0 → ε * gradNorm v ^ 2 ≤ a v v) →
        gradNorm (u - (uh : H[Ω])) ≤
          C * Real.sqrt (convectionRectangleReliabilitySq M R D (ε := ε) f w gN uh) := by
  obtain ⟨C, hC, hdual⟩ := poissonRectangleVolumeSideDual_bound_sub_averaging_of_sideChains ρ hρ
  let A := max ((9 / 4 * Real.sqrt (256 / 45)) * ρ) ((9 / 2) * Real.sqrt ρ)
  let B := max (10 * A ^ 2) 2
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _)
  let K := C + θ * (112 * ρ)
  have hK : 0 < K := add_pos_of_pos_of_nonneg hC (by positivity)
  refine ⟨K * Real.sqrt B, mul_pos hK (Real.sqrt_pos.2 hB), ?_⟩
  intro Ω I _ M R D hI hD hchains ha ε hε f w δ hδ hcap gD gN u uh T γD γN a htr hu hg hcoer
  let e := u - (uh : H[Ω])
  let F := convectionDiffusionPoissonSource ε f w uh
  let r := poissonRectangleCellResidual M F
  let s := poissonRectangleEdgeResidualLp M R D gN uh
  let L := poissonRectangleVolumeSideDual M R r s
  let W := Real.sqrt (poissonRectangleVolumeSideWeightedSq M r s)
  let χ := poissonRectangleAveragingInterpolant M D (fn e)
  have hfree : M.q1TestSpace T D ≤ γD.ker := inf_le_right
  have heD : γD e = 0 := by
    have huD : γD u = gD := hu.1
    exact (map_sub γD u (uh : H[Ω])).trans (sub_eq_zero.mpr (huD.trans htr.symm))
  have hrep (v : H[Ω]) (hv : γD v = 0) : a e v = ε * L v :=
    convectionDiffusionRectangle_residualDual_eq M R D hI hε f w gD gN u uh hu v hv
  obtain ⟨hχ, hres⟩ := hdual M R hI D hD hchains ha r s e heD
  have hχD : γD χ = 0 := hfree hχ
  have hχG : gradNorm χ ≤ 112 * ρ * gradNorm e :=
    poissonRectangleAveragingInterpolant_gradNorm_le_weak_of_sideChains M R hI D hD hchains e
      heD hρ ha
  let q (v : H[Ω]) (i : I) := convectionDiffusionRectangleWindDerivative M w i v
  let S := ∑ i, δ i * ⟪r i, q χ i⟫_ℝ
  have hr (i : I) : r i = ε⁻¹ • convectionDiffusionRectangleResidual M f w uh i := by
    change (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) :
      L²[Ω] →L[ℝ] L²[(M.cells i).cell]) (ε⁻¹ • (f - windDerivative Ω w uh)) = _
    exact map_smul _ _ _
  have hS : ε * S =
      ∑ i, δ i * ⟪convectionDiffusionRectangleResidual M f w uh i, q χ i⟫_ℝ := by
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr, real_inner_smul_left]
    calc
      _ = (ε * ε⁻¹) * (δ i * ⟪convectionDiffusionRectangleResidual M f w uh i, q χ i⟫_ℝ) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hε.ne', one_mul]
  have hχEq : L χ = -S := by
    apply (mul_right_inj' hε.ne').mp
    have h := hrep χ hχD
    have huE : a u χ = convectionDiffusionLoad Ω ε γN f gN χ := hu.2 χ hχD
    have hgE := hg χ hχ
    rw [← hS] at hgE
    change a (u - (uh : H[Ω])) χ = _ at h
    rw [map_sub, sub_apply, huE, hgE] at h
    linarith only [h]
  have hcoarse : |L χ| ≤ θ * (112 * ρ * gradNorm e) * W := by
    rw [hχEq, abs_neg]
    exact (convectionRectangle_streamlineDefect_abs_le M w δ hδ hθ hcap r s χ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχG hθ) (Real.sqrt_nonneg _))
  have hsum : |L e| ≤ K * gradNorm e * W := by
    calc
      |L e| = |L (e - χ) + L χ| := by rw [← map_add, sub_add_cancel]
      _ ≤ |L (e - χ)| + |L χ| := abs_add_le _ _
      _ ≤ C * gradNorm e * W + θ * (112 * ρ * gradNorm e) * W := add_le_add hres hcoarse
      _ = _ := by dsimp only [K]; ring
  have henergy : gradNorm e ^ 2 ≤ |L e| := by
    have h := hcoer e heD
    rw [hrep e heD] at h
    exact (le_of_mul_le_mul_left h hε).trans (le_abs_self _)
  have hweighted : W ≤
      Real.sqrt B * Real.sqrt (convectionRectangleReliabilitySq M R D (ε := ε) f w gN uh) := by
    rw [← Real.sqrt_mul hB.le]
    exact Real.sqrt_le_sqrt (rectangleExplicitSq_le_reliabilitySq M R D hD hε f w gN uh ha)
  rcases eq_or_lt_of_le (gradNorm_nonneg e) with h₀ | he
  · change gradNorm e ≤ _
    rw [← h₀]
    positivity
  · apply le_of_mul_le_mul_left (a := gradNorm e) _ he
    calc
      gradNorm e * gradNorm e ≤ |L e| := (pow_two _).symm.trans_le henergy
      _ ≤ K * gradNorm e * W := hsum
      _ ≤ K * gradNorm e * (Real.sqrt B *
          Real.sqrt (convectionRectangleReliabilitySq M R D (ε := ε) f w gN uh)) :=
        mul_le_mul_of_nonneg_left hweighted (by positivity)
      _ = _ := by ring

/-- **Theorem 6.9** of [elman2014finite] for conforming Galerkin on fitted
rectangles with boundary-preserving averaging paths. Corrected reliability
uses the physical volume weight $h_T/\epsilon$ and the unresolved arclength
components in addition to the solved correction. The constant is uniform
in the cell sizes, diffusivity, and wind. -/
theorem theorem_6_9_rectangular_galerkin (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
      (hI : M.triangulation.InteriorEdgesSubset),
      PoissonRectangleEssentialBoundary M R D →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ {ε : ℝ}, 0 < ε → ∀ (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
        (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)))
        (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
          (frontier (Ω : Set V) \ M.essentialSides D)))
        (u : H[Ω]) (uh : M.q1Space) (lift : H[Ω]),
        let T := M.triangulation.traceFamily hI
        let γD := poissonBoundaryTrace T (M.essentialSides D)
        let γN := poissonBoundaryTrace T (frontier (Ω : Set V) \ M.essentialSides D)
        let a := convectionDiffusionForm Ω ε w
        γD lift = gD →
        IsWeakConvectionDiffusionSolution Ω T (M.essentialSides D) ε w gD gN f u →
        IsConvectionDiffusionGalerkin a (convectionDiffusionLoad Ω ε γN f gN)
          (M.q1TestSpace T D) lift uh →
        (∀ v : H[Ω], γD v = 0 → ε * gradNorm v ^ 2 ≤ a v v) →
        gradNorm (u - (uh : H[Ω])) ≤
          C * Real.sqrt (convectionRectangleReliabilitySq M R D (ε := ε) f w gN uh) := by
  obtain ⟨C, hC, hrel⟩ := theorem_6_9_rectangular_streamline ρ 0 hρ le_rfl
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R D hI hD hchains ha ε hε f w gD gN u uh lift T γD γN a hLift hu hg hcoer
  have hfree : M.q1TestSpace T D ≤ γD.ker := inf_le_right
  have htr : γD (uh : H[Ω]) = gD := by
    have h := hfree hg.1
    change γD ((uh : H[Ω]) - lift) = 0 at h
    rw [map_sub, hLift] at h
    exact sub_eq_zero.mp h
  have hgal (v : H[Ω]) (hv : v ∈ M.q1TestSpace T D) :
      a uh v = convectionDiffusionLoad Ω ε γN f gN v +
        ∑ i, (0 : ℝ) * ⟪convectionDiffusionRectangleResidual M f w uh i,
          convectionDiffusionRectangleWindDerivative M w i v⟫_ℝ := by
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    exact hg.2 v hv
  exact hrel M R D hI hD hchains ha hε f w (fun _ => 0) (fun _ => le_rfl)
    (fun _ => by rw [zero_mul, zero_mul]) gD gN u uh htr hu hgal hcoer

/-- The longest chord in a frozen wind direction is bounded by twice the
longest edge of the physical rectangular cell. -/
theorem poissonRectangle_streamlineLength_bounds (K : PoissonRectangle) (w : V) :
    0 ≤ rectangleStreamlineLength K.width K.height w ∧
      rectangleStreamlineLength K.width K.height w ≤ 2 * K.size := by
  by_cases hw : w = 0
  · have hs : 0 ≤ K.size := K.width_pos.le.trans (le_max_left _ _)
    simpa [hw, rectangleStreamlineLength] using (show 0 ≤ (2 : ℝ) * K.size by positivity)
  let L := rectangleStreamlineLength K.width K.height w
  have hl : 0 ≤ L := (le_rectangleStreamlineLength_iff K.width_pos.le K.height_pos.le hw).2
    ⟨by simpa only [zero_mul] using mul_nonneg K.width_pos.le (norm_nonneg w),
      by simpa only [zero_mul] using mul_nonneg K.height_pos.le (norm_nonneg w)⟩
  have hfit := (le_rectangleStreamlineLength_iff K.width_pos.le K.height_pos.le hw).1 le_rfl
  have hnorm : ‖w‖ ≤ |w 0| + |w 1| := by
    apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith only [sq_abs (w 0), sq_abs (w 1), mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1))]
  refine ⟨hl, le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hw)⟩
  calc
    L * ‖w‖ ≤ L * (|w 0| + |w 1|) := mul_le_mul_of_nonneg_left hnorm hl
    _ ≤ K.width * ‖w‖ + K.height * ‖w‖ := by
      rw [mul_add]
      exact add_le_add hfit.1 hfit.2
    _ ≤ K.size * ‖w‖ + K.size * ‖w‖ := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w))
    _ = _ := by ring

/-- The fitted rectangular streamline load uses the broken volume partition
and the separate physical Neumann trace measure. -/
def convectionRectangleStreamlineLoad (ε : ℝ) (w : Lp V ⊤ μ[Ω]) (δ : I → ℝ)
    (f : L²[Ω]) {σ : Measure V} (γN : H[Ω] →L[ℝ] Lp ℝ 2 σ)
    (gN : Lp ℝ 2 σ) : M.q1Space →L[ℝ] ℝ :=
  streamlineDiffusionLoad (streamlineRectangularDirichletPartition M.toPoissonRectanglePartition)
    ε w δ 0 0 f + (ε • (innerSL ℝ gN).comp γN).comp M.q1Space.subtypeL

private theorem convectionRectangleStreamlineLoad_apply (ε : ℝ) (w : Lp V ⊤ μ[Ω])
    (δ : I → ℝ) (f : L²[Ω]) {σ : Measure V} (γN : H[Ω] →L[ℝ] Lp ℝ 2 σ)
    (gN : Lp ℝ 2 σ) (v : M.q1Space) :
    let P := streamlineRectangularDirichletPartition M.toPoissonRectanglePartition
    convectionRectangleStreamlineLoad M ε w δ f γN gN v =
      convectionDiffusionLoad Ω ε γN f gN v +
        ∑ i, δ i * ⟪streamlineCellSource P f i, streamlineCellDerivative P w i v⟫_ℝ := by
  dsimp only
  simp only [convectionRectangleStreamlineLoad, add_apply, streamlineDiffusionLoad_apply,
    convectionDiffusionLoad_apply, inner_zero_left, mul_zero, add_zero,
    ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    Submodule.subtypeL_apply]
  ring

set_option maxHeartbeats 1600000 in
-- The broken H² witness and the physical L² source use the same rectangle restriction.
/-- On the fitted bilinear space, the assembled streamline form of (6.41)
has the residual equation used in the rectangular reliability theorem. -/
theorem convectionRectangle_streamline_eq_residual
    (B : StreamlineBrokenH2 (streamlineRectangularDirichletPartition M.toPoissonRectanglePartition)
      M.q1Space) (hΔ : ∀ i v, streamlineCellLaplacian B i v = 0)
    (ε : ℝ) (w : Lp V ⊤ μ[Ω]) (δ : I → ℝ) (f : L²[Ω])
    {σ : Measure V} (γN : H[Ω] →L[ℝ] Lp ℝ 2 σ) (gN : Lp ℝ 2 σ)
    (uh v : M.q1Space) :
    let P := streamlineRectangularDirichletPartition M.toPoissonRectanglePartition
    streamlineDiffusionForm P B ε w δ uh v = convectionRectangleStreamlineLoad M ε w δ f γN gN v →
    convectionDiffusionForm Ω ε w uh v = convectionDiffusionLoad Ω ε γN f gN v +
      ∑ i, δ i * ⟪convectionDiffusionRectangleResidual M f w uh i,
        convectionDiffusionRectangleWindDerivative M w i v⟫_ℝ := by
  intro P he
  have hD (i : I) (z : H[Ω]) : streamlineCellDerivative P w i z =
      convectionDiffusionRectangleWindDerivative M w i z := rfl
  have hO (i : I) : streamlineCellOperator P B ε w i uh = streamlineCellDerivative P w i uh := by
    rw [streamlineCellOperator, sub_apply, smul_apply, hΔ, smul_zero, sub_zero]
    rfl
  have hR (i : I) : convectionDiffusionRectangleResidual M f w uh i =
      streamlineCellSource P f i - streamlineCellDerivative P w i uh := by
    rw [streamlineCellDerivative_eq_restrict]
    change (Lp.monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) :
      L²[Ω] →L[ℝ] L²[(M.cells i).cell]) (f - windDerivative Ω w uh) = _
    exact map_sub _ _ _
  rw [streamlineDiffusionForm_apply, convectionRectangleStreamlineLoad_apply] at he
  simp only [hO] at he
  let d (z : M.q1Space) (i : I) := streamlineCellDerivative P w i z
  let r (i : I) := streamlineCellSource P f i
  have htest (i : I) :
      ⟪convectionDiffusionRectangleResidual M f w uh i,
        convectionDiffusionRectangleWindDerivative M w i v⟫_ℝ =
      ⟪r i, d v i⟫_ℝ - ⟪d uh i, d v i⟫_ℝ := by
    calc
      _ = ⟪r i - d uh i, d v i⟫_ℝ :=
        congrArg₂ (fun z z' : L²[(M.cells i).cell] => ⟪z, z'⟫_ℝ) (hR i) (hD i v).symm
      _ = _ := inner_sub_left _ _ _
  change convectionDiffusionForm Ω ε w uh v + ∑ i, δ i * ⟪d uh i, d v i⟫_ℝ =
    convectionDiffusionLoad Ω ε γN f gN v + ∑ i, δ i * ⟪r i, d v i⟫_ℝ at he
  simp only [htest, mul_sub, Finset.sum_sub_distrib]
  linarith only [he]

set_option maxHeartbeats 2400000 in
-- The final wrapper uses the assembled Petrov form, the true cell length, and matching traces.
/-- **Theorem 6.9** of [elman2014finite] for physical fitted rectangular
$Q_1$ streamline diffusion with (6.44). Each prescribed representative wind
bounds the true cell wind norm up to a fixed factor. The corrected
estimator includes both volume and arclength oscillation. -/
theorem theorem_6_9_rectangularQ1 (ρ κ : ℝ) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
      (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))
      (hI : M.triangulation.InteriorEdgesSubset),
      PoissonRectangleEssentialBoundary M R D →
      (∀ i a, PoissonRectangleAveragingSideChain M R D i a) →
      (∀ i, (M.cells i).aspect ≤ ρ) →
      let P := streamlineRectangularDirichletPartition M.toPoissonRectanglePartition
      ∃ B : StreamlineBrokenH2 P M.q1Space,
        ∀ {ε : ℝ}, 0 < ε → ∀ (f : L²[Ω]) (w : Lp V ⊤ μ[Ω]) (frozen : I → V),
        (∀ i, ‖convectionDiffusionRectangleCellWind M w i‖ ≤ κ * ‖frozen i‖) →
        ∀ (gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides D)))
          (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
            (frontier (Ω : Set V) \ M.essentialSides D))) (u : H[Ω]) (lift uh : M.q1Space),
        let T := M.triangulation.traceFamily hI
        let γD := poissonBoundaryTrace T (M.essentialSides D)
        let γN := poissonBoundaryTrace T (frontier (Ω : Set V) \ M.essentialSides D)
        let δ i := streamlineDiffusionParameter ‖frozen i‖
          (rectangleStreamlineLength (M.cells i).width (M.cells i).height (frozen i)) ε
        γD (lift : H[Ω]) = gD →
        IsWeakConvectionDiffusionSolution Ω T (M.essentialSides D) ε w gD gN f u →
        IsConvectionDiffusionGalerkin (streamlineDiffusionForm P B ε w δ)
          (convectionRectangleStreamlineLoad M ε w δ f γN gN)
          ((M.q1TestSpace T D).comap M.q1Space.subtype) lift uh →
        (∀ v : H[Ω], γD v = 0 → ε * gradNorm v ^ 2 ≤ convectionDiffusionForm Ω ε w v v) →
        gradNorm (u - (uh : H[Ω])) ≤
          C * Real.sqrt (convectionRectangleReliabilitySq M R D (ε := ε) f w gN uh) := by
  obtain ⟨C, hC, hrel⟩ := theorem_6_9_rectangular_streamline ρ κ hρ hκ
  refine ⟨C, hC, ?_⟩
  intro Ω I _ M R D hI hD hchains ha P
  obtain ⟨B, hΔ⟩ := streamlineDiffusion_fittedRectangularQ1Space M
  refine ⟨B, ?_⟩
  intro ε hε f w frozen hwind gD gN u lift uh T γD γN δ hLift hu hg hcoer
  have hL (i : I) := poissonRectangle_streamlineLength_bounds (M.cells i) (frozen i)
  have hδ (i : I) : 0 ≤ δ i := streamlineDiffusionParameter_nonneg _ _ _ (hL i).1
  have hcap (i : I) :
      δ i * ‖convectionDiffusionRectangleCellWind M w i‖ ≤ κ * (M.cells i).size := by
    have h := streamlineDiffusionParameter_mul_cellWind_norm_le M hε hκ (hL i).1 w i
      (speed := ‖frozen i‖) (by simpa only [abs_norm] using hwind i)
    exact h.trans (by
      have hm := mul_le_mul_of_nonneg_left (hL i).2 (show 0 ≤ κ / 2 by positivity)
      linarith only [hm])
  have hfree : M.q1TestSpace T D ≤ γD.ker := inf_le_right
  have htr : γD (uh : H[Ω]) = gD := by
    have hv : (uh : H[Ω]) - (lift : H[Ω]) ∈ M.q1TestSpace T D := hg.1
    have h := hfree hv
    change γD ((uh : H[Ω]) - (lift : H[Ω])) = 0 at h
    rw [map_sub, hLift] at h
    exact sub_eq_zero.mp h
  refine hrel M R D hI hD hchains ha hε f w δ hδ hcap gD gN u uh htr hu ?_ hcoer
  intro v hv
  have hvq : v ∈ M.q1Space := hv.1
  let v₀ : M.q1Space := ⟨v, hvq⟩
  have hv₀ : v₀ ∈ (M.q1TestSpace T D).comap M.q1Space.subtype := hv
  exact convectionRectangle_streamline_eq_residual M B hΔ ε w δ f γN gN uh v₀ (hg.2 v₀ hv₀)

end

end ElmanSilvesterWathen.Chapter06
