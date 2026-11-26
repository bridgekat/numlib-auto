/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramResidualWeights
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCellRows
import Numlib.Analysis.Sobolev.Boundary.Density

/-! # Affine transfer of the physical cell and whole-side approximation bounds -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

private abbrev S := poissonUnitReferenceRectangle
private abbrev refVertex (a : Fin 4) := quadrilateralReferenceVertex a
private abbrev refSide (a : Fin 4) := edgeMeasure (refVertex a) (refVertex (a + 1))

private theorem ref_vertex_eq (a : Fin 4) : S.vertex a = refVertex a := by
  have h : S.linearPart = ContinuousLinearEquiv.refl ℝ V := by
    ext x j
    rw [PoissonRectangle.linearPart_apply]
    fin_cases j <;> simp [poissonUnitReferenceRectangle]
  rw [PoissonRectangle.vertex, h]
  simp [poissonUnitReferenceRectangle, PoissonRectangle.refVertex, quadrilateralReferenceVertex]
  rfl

private theorem refSide_le (a : Fin 4) : refSide a ≤ (stokesRectangleCellBoundaryData S).σ := by
  rw [stokesRectangleCellBoundaryData_measure_eq_sum_sides]
  have h (b : Fin 4) : edgeMeasure (S.vertex (PoissonRectangle.edgeStart b))
      (S.vertex (PoissonRectangle.edgeEnd b)) ≤
        ∑ k : Fin 4, edgeMeasure (S.vertex (PoissonRectangle.edgeStart k))
          (S.vertex (PoissonRectangle.edgeEnd k)) :=
    Finset.single_le_sum (f := fun k : Fin 4 =>
      edgeMeasure (S.vertex (PoissonRectangle.edgeStart k)) (S.vertex (PoissonRectangle.edgeEnd k)))
      (fun _ _ => bot_le) (Finset.mem_univ b)
  have he (b : Fin 4) : refSide b =
      edgeMeasure (S.vertex (PoissonRectangle.edgeStart b))
        (S.vertex (PoissonRectangle.edgeEnd b)) := by
    simp only [ref_vertex_eq, refSide]
    fin_cases b <;> first | rfl | exact edgeMeasure_symm _ _
  exact (he a).le.trans (h a)

private def refTrace (a : Fin 4) : H[S.cell] →L[ℝ] Lp ℝ 2 (refSide a) :=
  (Lp.monoMeasureL (refSide_le a)).comp ((stokesRectangleCellTraceFamily S).traceL 2 p₂)

private theorem refTrace_ae_eq (a : Fin 4) (z : H[S.cell]) {f : V → ℝ}
    (hf : Continuous f) (hz : fn z =ᵐ[μ[S.cell]] f) : (refTrace a z : V → ℝ) =ᵐ[refSide a] f :=
  (Lp.coeFn_monoMeasureL (refSide_le a) _).trans
    (((stokesRectangleCellTraceFamily S).traceL_ae_eq 2 p₂ z f hz hf.continuousOn).filter_mono
      (ae_mono (refSide_le a)))

private theorem refLength_eq (a : Fin 4) : ‖refVertex (a + 1) - refVertex a‖ = 2 := by
  fin_cases a <;> (
    rw [EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_two, refVertex, quadrilateralReferenceVertex, quadrilateralVertexIndex,
      q1Axis, PiLp.sub_apply, Real.sqrt_eq_iff_mul_self_eq_of_pos])

variable {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
  (hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)

local notation "K[" i "]" => quadrilateralOpenCell (M.vertex i)
local notation "λ[" i "," a "]" => poissonParallelogramSideMeasure M (i, a)
local notation "A[" i "]" => parallelogramLinearPart (M.strictConvex i)
local notation "b[" i "]" => quadrilateralElementMap (M.vertex i) 0
local notation "h[" i "]" => poissonParallelogramCellScale M i
local notation "l[" i "," a "]" => poissonParallelogramSideLength M i a

/-- Square root of the absolute determinant of the physical affine cell chart. -/
def poissonParallelogramJacobianRoot (i : I) : ℝ := Real.sqrt |LinearMap.det (A[i] : V →ₗ[ℝ] V)|

local notation "J[" i "]" => poissonParallelogramJacobianRoot M i

theorem poissonParallelogramJacobianRoot_pos (i : I) : 0 < J[i] :=
  Real.sqrt_pos.2 (abs_pos.mpr (LinearEquiv.isUnit_det' (A[i]).toLinearEquiv).ne_zero)

include hpar in
private theorem image_ref (i : I) :
    (fun x => A[i] x + b[i]) '' (S.cell : Set V) = K[i] := by
  rw [poissonUnitReferenceRectangle_cell]
  exact parallelogram_image_referenceSquare (M.strictConvex i) (hpar i)

include hpar in
private theorem exists_pullback (i : I) (u : H[K[i]]) :
    ∃ z : H[S.cell], fn z =ᵐ[μ[S.cell]] fun x => fn u (A[i] x + b[i]) := by
  have h := memSobolev_comp_affine A[i] b[i] (memSobolev_fn u)
  rw [affinePreimage_eq_of_image_eq _ _ (image_ref M hpar i)] at h
  exact (h.memSobolevMultiIndex (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

include hpar in
private theorem pullback_integral (i : I) (f : V → ℝ) :
    (∫ x, f (A[i] x + b[i]) ∂μ[S.cell]) =
      |LinearMap.det (A[i] : V →ₗ[ℝ] V)|⁻¹ * ∫ x, f x ∂μ[K[i]] := by
  rw [← affinePreimage_eq_of_image_eq _ _ (image_ref M hpar i)]
  change (∫ x in (fun x => A[i] x + b[i]) ⁻¹' (K[i] : Set V), f (A[i] x + b[i])) = _
  rw [setIntegral_comp_affine (μ := volume), ENNReal.toReal_ofReal (abs_nonneg _),
    abs_inv, smul_eq_mul]

include hpar in
private theorem pullback_grad_le (i : I) (u : H[K[i]]) (z : H[S.cell])
    (hz : fn z =ᵐ[μ[S.cell]] fun x => fn u (A[i] x + b[i])) :
    gradNorm z ≤ (h[i] * (J[i])⁻¹) * gradNorm u :=
  parallelogram_gradNorm_pullback_le (M.strictConvex i) (hpar i) u z EventuallyEq.rfl
    (hz.trans (Eventually.of_forall fun x => congrArg (fn u)
      (parallelogramLinearPart_add_center (M.strictConvex i) (hpar i) x)))

private theorem seminorm_zero_toReal_eq (T : Opens V) (u : H[T]) :
    (sobolevSeminorm (fn u) 0 2 T volume).toReal = ‖weakDeriv u 0‖ := by
  have h : poissonTriangleDerivativeSq T 0 (fn u) = ‖weakDeriv u 0‖ ^ 2 := by
    rw [poissonTriangleDerivativeSq_zero
      ((memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1)), Lp.norm_def]
    rfl
  exact (sq_eq_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).mp h

include hpar in
private theorem volume_norm_le_pullback (i : I) (u : H[K[i]]) (z : H[S.cell])
    (hz : fn z =ᵐ[μ[S.cell]] fun x => fn u (A[i] x + b[i])) :
    ‖weakDeriv u 0‖ ≤ J[i] * ‖weakDeriv z 0‖ := by
  have h := sobolevSeminorm_le_comp_affine_of_image A[i] b[i] (image_ref M hpar i)
    ((memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1))
  rw [← sobolevSeminorm_congr_ae hz, pow_zero, one_mul, ← Real.sqrt_eq_rpow] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((memSobolev_fn z).mono_order (by decide : (0 : ℕ∞) ≤ 1)).sobolevSeminorm_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    seminorm_zero_toReal_eq, seminorm_zero_toReal_eq] at hr

include hpar in
private theorem pullback_volume_norm_le (i : I) (u : H[K[i]]) (z : H[S.cell])
    (hz : fn z =ᵐ[μ[S.cell]] fun x => fn u (A[i] x + b[i])) :
    ‖weakDeriv z 0‖ ≤ (J[i])⁻¹ * ‖weakDeriv u 0‖ := by
  have hu := (memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1)
  have h := sobolevSeminorm_comp_affine_le_of_image A[i] b[i] (image_ref M hpar i) hu
  rw [← sobolevSeminorm_congr_ae hz, pow_zero, one_mul, Real.rpow_neg (abs_nonneg _),
    ← Real.sqrt_eq_rpow] at h
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.sobolevSeminorm_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    seminorm_zero_toReal_eq, seminorm_zero_toReal_eq] at hr

include hpar in
private theorem affine_ae_eq (i : I) {f g : V → ℝ} (h : f =ᵐ[μ[K[i]]] g) :
    (fun x => f (A[i] x + b[i])) =ᵐ[μ[S.cell]] fun x => g (A[i] x + b[i]) := by
  let F : V → V := fun x => A[i] x + b[i]
  have hmeas : Measurable F := (measurableEmbedding_affine _ _).measurable
  have hpre : F ⁻¹' (K[i] : Set V) = (S.cell : Set V) :=
    congrArg (fun U : Opens V => (U : Set V))
      (affinePreimage_eq_of_image_eq _ _ (image_ref M hpar i))
  have hq : QuasiMeasurePreserving F μ[S.cell] μ[K[i]] := by
    refine ⟨hmeas, ?_⟩
    rw [← hpre, ← Measure.restrict_map hmeas (K[i]).isOpen.measurableSet]
    change (volume.map (fun x => A[i] x + b[i])).restrict _ ≪ _
    rw [map_affine_addHaar, Measure.restrict_smul]
    exact Measure.smul_absolutelyContinuous
  exact hq.ae_eq_comp h

variable {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
  (t : ∀ i, (BT i).TraceFamily)
  (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))

/-- The cell trace on one side is the physical representative for any
continuous extension of the cell Sobolev function. -/
theorem poissonParallelogramCellSideTraceL_ae_eq_of_rep (i : I) (a : Fin 4) (u : H[K[i]])
    {f : V → ℝ} (hf : ContinuousOn f (closure (K[i] : Set V))) (hu : fn u =ᵐ[μ[K[i]]] f) :
    (poissonParallelogramCellSideTraceL M t hσT i a u : V → ℝ) =ᵐ[λ[i,a]] f :=
  (poissonParallelogramCellSideTraceL_ae_eq M t hσT i a u).trans
    (((t i).traceL_ae_eq 2 p₂ u f hu hf).filter_mono
      (ae_mono (poissonParallelogramSideMeasure_le M hσT i a)))

private theorem l2Norm_sq_of_ae_eq {σ : Measure V} (u : Lp ℝ 2 σ) {f : V → ℝ}
    (h : (u : V → ℝ) =ᵐ[σ] f) : ‖u‖ ^ 2 = ∫ x, f x ^ 2 ∂σ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
  exact integral_congr_ae ((h.mul h).mono
    (fun _ hh => by simpa only [pow_two, Pi.mul_apply] using hh))

include hpar in
private theorem affine_vertex (i : I) (a : Fin 4) :
    A[i] (refVertex a) + b[i] = M.vertex i a := by
  rw [parallelogramLinearPart_add_center (M.strictConvex i) (hpar i)]
  simpa [affineEdgePoint] using quadrilateralElementMap_affineEdgePoint (M.vertex i) a (-1)

include hpar in
private theorem side_trace_norm_le_of_smooth (i : I) (a : Fin 4)
    (u : H[K[i]]) (z : H[S.cell]) {f : V → ℝ}
    (hf : Continuous f) (hu : fn u =ᵐ[μ[K[i]]] f)
    (hz : fn z =ᵐ[μ[S.cell]] fun x => fn u (A[i] x + b[i])) :
    ‖poissonParallelogramCellSideTraceL M t hσT i a u‖ ≤
      Real.sqrt l[i,a] * (‖refTrace a z‖ / Real.sqrt 2) := by
  let g := fun x => f (A[i] x + b[i])
  have hg : Continuous g := hf.comp ((A[i]).continuous.add continuous_const)
  let S₀ := ∫ t in (0 : ℝ)..1, f (AffineMap.lineMap (M.vertex i a) (M.vertex i (a + 1)) t) ^ 2
  have hp : ‖poissonParallelogramCellSideTraceL M t hσT i a u‖ ^ 2 = l[i,a] * S₀ := by
    rw [l2Norm_sq_of_ae_eq _ (poissonParallelogramCellSideTraceL_ae_eq_of_rep M t hσT i a u
      hf.continuousOn hu), poissonParallelogramSideMeasure,
      integral_edgeMeasure (show ContinuousOn (fun x => f x ^ 2) _ from (hf.pow 2).continuousOn)]
    rfl
  have hr : ‖refTrace a z‖ ^ 2 = 2 * S₀ := by
    rw [l2Norm_sq_of_ae_eq _ (refTrace_ae_eq a z hg (hz.trans (affine_ae_eq M hpar i hu))),
      refSide,
      integral_edgeMeasure (show ContinuousOn (fun x => g x ^ 2) _ from (hg.pow 2).continuousOn),
      refLength_eq]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [g, S₀]
    rw [lineMap_affine, affine_vertex M hpar, affine_vertex M hpar]
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  rw [hp, mul_pow, div_pow, Real.sq_sqrt (poissonParallelogramSideLength_pos M i (hpar i) a).le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hr, mul_div_cancel_left₀ S₀ (by norm_num)]

private def refTraceConstant : ℝ := ∑ a : Fin 4, ‖refTrace a‖ / Real.sqrt 2

private theorem refTraceConstant_nonneg : 0 ≤ refTraceConstant :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem refTrace_norm_le (a : Fin 4) (z : H[S.cell]) :
    ‖refTrace a z‖ / Real.sqrt 2 ≤ refTraceConstant * ‖z‖ := by
  have h := Finset.single_le_sum (f := fun b => ‖refTrace b‖ / Real.sqrt 2)
    (fun _ _ => by positivity) (Finset.mem_univ a)
  calc
    _ ≤ (‖refTrace a‖ * ‖z‖) / Real.sqrt 2 :=
      div_le_div_of_nonneg_right ((refTrace a).le_opNorm z) (Real.sqrt_nonneg _)
    _ = (‖refTrace a‖ / Real.sqrt 2) * ‖z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (norm_nonneg _)

set_option maxHeartbeats 2100000 in
-- The trace estimate passes through smooth density on the affine physical cell.
include hpar in
private theorem cellTrace_norm_le (i : I) (a : Fin 4) (u : H[K[i]]) :
    ‖poissonParallelogramCellSideTraceL M t hσT i a u‖ / Real.sqrt l[i,a] ≤
      refTraceConstant * ((J[i])⁻¹ * ‖weakDeriv u 0‖ + 2 * (h[i] * (J[i])⁻¹) * gradNorm u) := by
  let T := poissonParallelogramCellSideTraceL M t hσT i a
  let L := weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 K[i] volume 0
  let q := (J[i])⁻¹
  let g := 2 * (h[i] * q)
  have hl : 0 < Real.sqrt l[i,a] :=
    Real.sqrt_pos.2 (poissonParallelogramSideLength_pos M i (hpar i) a)
  have hExt := (poissonUnitReferenceRectangle.isSobolevExtensionDomainAll.of_image_affine A[i] b[i]
    (image_ref M hpar i)).isSobolevExtensionDomain 2
  obtain ⟨f, hf, _, w, hw, ht⟩ := (hExt.hasSmoothDensity p₂).exists_seq_contDiff_one u
  have hc₁ : Continuous (fun v : H[K[i]] => ‖T v‖ / Real.sqrt l[i,a]) :=
    T.continuous.norm.div_const _
  have hc₂ : Continuous (fun v : H[K[i]] => refTraceConstant * (q * ‖L v‖ + g * gradNorm v)) :=
    continuous_const.mul ((continuous_const.mul L.continuous.norm).add
      (continuous_const.mul SobolevEuclidean.continuous_gradNorm))
  refine le_of_tendsto_of_tendsto' ((hc₁.tendsto u).comp ht) ((hc₂.tendsto u).comp ht) fun n => ?_
  obtain ⟨z, hz⟩ := exists_pullback M hpar i (w n)
  have hK : ‖z‖ ≤ q * ‖L (w n)‖ + g * gradNorm (w n) := by
    have h := norm_le_norm_weakDeriv_zero_add_gradNorm z
    rw [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h.trans (add_le_add (pullback_volume_norm_le M hpar i (w n) z hz)
      (by
        dsimp only [g, q]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (pullback_grad_le M hpar i (w n) z hz) (by norm_num)))
  calc
    _ ≤ ‖refTrace a z‖ / Real.sqrt 2 := (div_le_iff₀ hl).2 (by
      rw [mul_comm]
      exact side_trace_norm_le_of_smooth M hpar t hσT i a (w n) z (hf n).continuous (hw n) hz)
    _ ≤ refTraceConstant * ‖z‖ := refTrace_norm_le a z
    _ ≤ _ := mul_le_mul_of_nonneg_left hK refTraceConstant_nonneg

private def centeredConstant (P : ℝ) : ℝ :=
  1 + P * S.size + refTraceConstant * (P * S.size + 2)

private theorem ref_size_nonneg : 0 ≤ S.size := by
  norm_num [PoissonRectangle.size, poissonUnitReferenceRectangle]

private theorem centeredConstant_pos {P : ℝ} (hP : 0 ≤ P) : 0 < centeredConstant P := by
  unfold centeredConstant
  have hN := mul_nonneg hP ref_size_nonneg
  have h := refTraceConstant_nonneg
  positivity

set_option maxHeartbeats 4000000 in
-- Transfer the fixed reference mean-zero bounds into dependent physical trace spaces.
include hpar in
private theorem centeredCellBounds_of_reference {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ z : H[S.cell], (∫ x, fn z x ∂μ[S.cell]) = 0 →
      ‖weakDeriv z 0‖ ≤ P * S.size * gradNorm z)
    (i : I) (u : H[K[i]]) (h0 : (∫ x, fn u x ∂μ[K[i]]) = 0) :
    ‖weakDeriv u 0‖ / h[i] ≤ centeredConstant P * gradNorm u ∧
      ∀ a : Fin 4, ‖poissonParallelogramCellSideTraceL M t hσT i a u‖ / Real.sqrt l[i,a] ≤
        centeredConstant P * (h[i] * (J[i])⁻¹) * gradNorm u := by
  let N := P * S.size
  have hN : 0 ≤ N := mul_nonneg hP ref_size_nonneg
  obtain ⟨z, hz⟩ := exists_pullback M hpar i u
  have hzero : (∫ x, fn z x ∂μ[S.cell]) = 0 := by
    rw [integral_congr_ae hz, pullback_integral M hpar, h0, mul_zero]
  have hv : ‖weakDeriv u 0‖ ≤ N * h[i] * gradNorm u := calc
    _ ≤ J[i] * ‖weakDeriv z 0‖ := volume_norm_le_pullback M hpar i u z hz
    _ ≤ J[i] * (N * gradNorm z) :=
      mul_le_mul_of_nonneg_left (hp z hzero) (poissonParallelogramJacobianRoot_pos M i).le
    _ ≤ J[i] * (N * ((h[i] * (J[i])⁻¹) * gradNorm u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pullback_grad_le M hpar i u z hz) hN)
        (poissonParallelogramJacobianRoot_pos M i).le
    _ = _ := by
      field_simp [(poissonParallelogramJacobianRoot_pos M i).ne']
  have hnC : N ≤ centeredConstant P := by
    change N ≤ 1 + N + refTraceConstant * (N + 2)
    have hh := mul_nonneg refTraceConstant_nonneg (show 0 ≤ N + 2 by positivity)
    linarith only [hh]
  have htC : refTraceConstant * (N + 2) ≤ centeredConstant P := by
    change refTraceConstant * (N + 2) ≤ 1 + N + refTraceConstant * (N + 2)
    linarith only [hN]
  refine ⟨?_, fun a => ?_⟩
  · apply (div_le_iff₀ (poissonParallelogramCellScale_pos M i)).2
    calc
      _ ≤ N * h[i] * gradNorm u := hv
      _ ≤ centeredConstant P * gradNorm u * h[i] := by
        rw [mul_right_comm N]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnC (gradNorm_nonneg _))
          (poissonParallelogramCellScale_pos M i).le
  · refine (cellTrace_norm_le M hpar t hσT i a u).trans ?_
    calc
      _ ≤ refTraceConstant * ((J[i])⁻¹ * (N * h[i] * gradNorm u) +
          2 * (h[i] * (J[i])⁻¹) * gradNorm u) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hv
            (inv_nonneg.2 (poissonParallelogramJacobianRoot_pos M i).le))
          le_rfl) refTraceConstant_nonneg
      _ = (refTraceConstant * (N + 2)) * (h[i] * (J[i])⁻¹) * gradNorm u := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htC
          (mul_nonneg (poissonParallelogramCellScale_pos M i).le
            (inv_nonneg.2 (poissonParallelogramJacobianRoot_pos M i).le))) (gradNorm_nonneg _)

set_option maxHeartbeats 2300000 in
-- Quantify the universal constant before the affine cell and trace data.
/-- An arbitrary affine cell has the same scaled volume Poincaré constant,
and a whole-side trace constant proportional to the normalized chart norm. -/
theorem exists_poissonParallelogram_centeredCellBounds :
    ∃ C > 0, ∀ {Ω : Opens V} {I : Type*} (M : PoissonConvexQuadrilateralMesh Ω I)
      (_hpar : ∀ i, M.vertex i 0 + M.vertex i 2 = M.vertex i 1 + M.vertex i 3)
      {BT : ∀ i, BoundaryData (quadrilateralOpenCell (M.vertex i))}
      (t : ∀ i, (BT i).TraceFamily)
      (hσT : ∀ i, (BT i).σ = ∑ a : Fin 4, poissonParallelogramSideMeasure M (i, a))
      (i : I) (u : H[quadrilateralOpenCell (M.vertex i)]),
      (∫ x, fn u x ∂μ[quadrilateralOpenCell (M.vertex i)]) = 0 →
      ‖weakDeriv u 0‖ / poissonParallelogramCellScale M i ≤ C * gradNorm u ∧
      ∀ a : Fin 4, ‖poissonParallelogramCellSideTraceL M t hσT i a u‖ /
          Real.sqrt (poissonParallelogramSideLength M i a) ≤
        C * (poissonParallelogramCellScale M i * (poissonParallelogramJacobianRoot M i)⁻¹) *
          gradNorm u := by
  obtain ⟨P, hP, hp⟩ := poissonRectangle_poincare_mean_zero
  refine ⟨centeredConstant P, centeredConstant_pos hP.le, ?_⟩
  intro Ω' I' M' hpar' BT' t' hσT' i u h0
  exact centeredCellBounds_of_reference M' hpar' t' hσT' hP.le (hp S) i u h0

end
end ElmanSilvesterWathen.Chapter03
