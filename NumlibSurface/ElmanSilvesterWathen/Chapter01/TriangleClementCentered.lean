/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.TriangleClementVertex
import Numlib.Analysis.Sobolev.FirstOrderSeminorm

/-! # Centered volume and arclength estimates on physical triangles

Reference-triangle Poincaré and affine scaling give the centered cell bound.
Smooth density and normalized arclength transfer the reference trace bound.
The area estimate controls the scaling by the minimum angle. The resulting
local defect estimates for the assembled interpolant give the weighted
approximation property used by the triangular residual bound.
-/

namespace ElmanSilvesterWathen.Chapter01

open Chapter06 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "p₂" => ENNReal.ofNat_ne_top (n := 2)

private abbrev referenceCell : Opens V :=
  openTriangleOpens (referenceTriangleVertex 0) (referenceTriangleVertex 1)
    (referenceTriangleVertex 2) linearIndependent_referenceTriangleVertex

private theorem referenceCell_eq : referenceCell = referenceTriangle :=
  Opens.ext openTriangle_referenceTriangleVertex

private theorem referenceCell_meanZero :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H[referenceCell],
      (∫ x, fn u x ∂μ[referenceCell]) = 0 → ‖u‖ ≤ C * gradNorm u := by
  rw [referenceCell_eq]
  let S := referenceTriangle
  have hfinite : volume (S : Set V) ≠ ⊤ := isBounded_referenceTriangle.measure_lt_top.ne
  let : IsFiniteMeasure μ[S] := isFiniteMeasure_restrict.mpr hfinite
  have hne : (S : Set V).Nonempty := by
    let x : V := WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4]
    exact ⟨x, by change 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1; norm_num [x]⟩
  have hvol : 0 < volume.real (S : Set V) :=
    ENNReal.toReal_pos (S.isOpen.measure_ne_zero volume hne) hfinite
  let L := Elliptic.load S (Lp.const 2 μ[S] (1 : ℝ))
  have hL (u : H[S]) : L u = ∫ x, fn u x ∂μ[S] := by
    rw [show L = Elliptic.load S (Lp.const 2 μ[S] (1 : ℝ)) from rfl, Elliptic.load_apply]
    exact integral_congr_ae ((Lp.coeFn_const 2 μ[S] (1 : ℝ)).mono fun x hx => by
      change (Lp.const 2 μ[S] (1 : ℝ)) x * fn u x = _
      change (Lp.const 2 μ[S] (1 : ℝ)) x = 1 at hx
      rw [hx, one_mul])
  have hker (u : H[S])
      (hu : ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 0,
        fn u =ᵐ[μ[S]] fun x => MvPolynomial.eval (fun i => x i) q)
      (hzero : L u = 0) : u = 0 := by
    obtain ⟨q, hq, hrep⟩ := hu
    have hq0 : q.totalDegree = 0 := Nat.le_zero.mp
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hq)
    have hc : fn u =ᵐ[μ[S]] fun _ => q.coeff 0 := hrep.mono fun x hx =>
      hx.trans ((congrArg (MvPolynomial.eval (fun i => x i))
        ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hq0)).trans (MvPolynomial.eval_C _))
    rw [hL, integral_congr_ae hc, setIntegral_const, smul_eq_mul] at hzero
    have hc0 : q.coeff 0 = 0 := (mul_eq_zero.mp hzero).resolve_left hvol.ne'
    have hz : fn u =ᵐ[μ[S]] (0 : V → ℝ) := hc.mono fun _ hx => hx.trans hc0
    exact ext_of_fn_ae_eq (hz.trans fn_zero.symm)
  obtain ⟨C, hC, h⟩ :=
    SobolevEuclidean.exists_norm_le_topSeminorm_add_abs_of_isPreconnected (k := 0) (p := 2)
      (isSobolevExtensionDomainAll_referenceTriangle.isSobolevExtensionDomain 2)
      hfinite convex_referenceTriangle.isPreconnected L hker
  refine ⟨C, hC, fun u hu => ?_⟩
  have ht : topSeminorm ℝ (basisFun (Fin 2) ℝ).toBasis (0 + 1)
      ((2 : NNReal) : ℝ≥0∞) S volume u = gradNorm u := topSeminorm_one_eq_gradNorm u
  have hzero : L u = 0 := (hL u).trans hu
  have hu' : ‖u‖ ≤ C * (gradNorm u + |L u|) := by
    rw [← ht]
    exact h u
  rwa [hzero, abs_zero, add_zero] at hu'

variable {D : Opens V} (M : Triangulation D)

private theorem exists_pullback (K : M.elems) (u : H[M.Kopens K]) :
    ∃ z : H[referenceCell],
      fn z =ᵐ[μ[referenceCell]] fun x => fn u (M.linearPart K x + K.val 0) := by
  have h := memSobolev_comp_affine (M.linearPart K) (K.val 0) (memSobolev_fn u)
  rw [affinePreimage_eq_of_image_eq _ _ (M.image_referenceTriangle K), ← referenceCell_eq] at h
  exact (h.memSobolevMultiIndex (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

private abbrev triangleJac (K : M.elems) : ℝ :=
  |LinearMap.det (M.linearPart K : V →ₗ[ℝ] V)|

private theorem triangleJac_pos (K : M.elems) : 0 < triangleJac M K :=
  abs_pos.mpr (LinearEquiv.isUnit_det' (M.linearPart K).toLinearEquiv).ne_zero

private theorem pullback_integral (K : M.elems) (f : V → ℝ) :
    (∫ x, f (M.linearPart K x + K.val 0) ∂μ[referenceCell]) =
      (triangleJac M K)⁻¹ * ∫ x, f x ∂μ[M.Kopens K] := by
  rw [referenceCell_eq, ← affinePreimage_eq_of_image_eq _ _ (M.image_referenceTriangle K)]
  change (∫ x in (fun x => M.linearPart K x + K.val 0) ⁻¹' (M.K K),
      f (M.linearPart K x + K.val 0)) = _
  rw [setIntegral_comp_affine (μ := volume), ENNReal.toReal_ofReal (abs_nonneg _),
    abs_inv, smul_eq_mul]
  rfl

private theorem pullback_grad_le (K : M.elems) (u : H[M.Kopens K]) (z : H[referenceCell])
    (hz : fn z =ᵐ[μ[referenceCell]] fun x => fn u (M.linearPart K x + K.val 0)) :
    gradNorm z ≤ (‖(M.linearPart K : V →L[ℝ] V)‖ * (Real.sqrt (triangleJac M K))⁻¹) *
      gradNorm u := by
  have himage := M.image_referenceTriangle K
  rw [← referenceCell_eq] at himage
  have h := sobolevSeminorm_comp_affine_le_of_image (M.linearPart K) (K.val 0)
    himage (memSobolev_fn u)
  rw [← sobolevSeminorm_congr_ae hz, pow_one, Real.rpow_neg (abs_nonneg _),
    ← Real.sqrt_eq_rpow] at h
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memSobolev_fn u).sobolevSeminorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm,
    SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm] at hreal
  exact hreal

private theorem seminorm_zero_toReal_eq (U : Opens V) (u : H[U]) :
    (sobolevSeminorm (fn u) 0 2 U volume).toReal = ‖weakDeriv u 0‖ := by
  have h : poissonTriangleDerivativeSq U 0 (fn u) = ‖weakDeriv u 0‖ ^ 2 := by
    rw [poissonTriangleDerivativeSq_zero
      ((memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1)), Lp.norm_def]
    rfl
  exact (sq_eq_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).mp h

private theorem volume_norm_le_pullback (K : M.elems) (u : H[M.Kopens K]) (z : H[referenceCell])
    (hz : fn z =ᵐ[μ[referenceCell]] fun x => fn u (M.linearPart K x + K.val 0)) :
    ‖weakDeriv u 0‖ ≤ Real.sqrt (triangleJac M K) * ‖weakDeriv z 0‖ := by
  have himage := M.image_referenceTriangle K
  rw [← referenceCell_eq] at himage
  have h := sobolevSeminorm_le_comp_affine_of_image (M.linearPart K) (K.val 0)
    himage ((memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1))
  rw [← sobolevSeminorm_congr_ae hz, pow_zero, one_mul, ← Real.sqrt_eq_rpow] at h
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((memSobolev_fn z).mono_order (by decide : (0 : ℕ∞) ≤ 1)).sobolevSeminorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    seminorm_zero_toReal_eq, seminorm_zero_toReal_eq] at hreal
  exact hreal

private theorem pullback_volume_norm_le (K : M.elems) (u : H[M.Kopens K]) (z : H[referenceCell])
    (hz : fn z =ᵐ[μ[referenceCell]] fun x => fn u (M.linearPart K x + K.val 0)) :
    ‖weakDeriv z 0‖ ≤ (Real.sqrt (triangleJac M K))⁻¹ * ‖weakDeriv u 0‖ := by
  have himage := M.image_referenceTriangle K
  rw [← referenceCell_eq] at himage
  have hu := (memSobolev_fn u).mono_order (by decide : (0 : ℕ∞) ≤ 1)
  have h := sobolevSeminorm_comp_affine_le_of_image (M.linearPart K) (K.val 0) himage hu
  rw [← sobolevSeminorm_congr_ae hz, pow_zero, one_mul, Real.rpow_neg (abs_nonneg _),
    ← Real.sqrt_eq_rpow] at h
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.sobolevSeminorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    seminorm_zero_toReal_eq, seminorm_zero_toReal_eq] at hreal
  exact hreal

private theorem linearPart_norm_le (K : M.elems) :
    ‖(M.linearPart K : V →L[ℝ] V)‖ ≤ 2 * poissonTriangleSize (poissonTriangleSimplex M K) := by
  have h := (poissonTriangle_affine_norm_bounds (poissonTriangleSimplex M K)).1
  apply (sq_le_sq₀ (norm_nonneg _) (by
    have := poissonTriangleCellSize_pos M K
    positivity)).1
  exact h.trans (by nlinarith [sq_nonneg (poissonTriangleSize (poissonTriangleSimplex M K))])

private abbrev referenceEdgeMeasure (a : Fin 3) : Measure V :=
  edgeMeasure (referenceTriangleVertex a) (referenceTriangleVertex (a + 1))

private abbrev referenceEdgeLength (a : Fin 3) : ℝ :=
  ‖referenceTriangleVertex (a + 1) - referenceTriangleVertex a‖

private theorem referenceEdgeLength_pos (a : Fin 3) : 0 < referenceEdgeLength a :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (fun h =>
    fin3_ne_add_one a
      (EuclideanSpace.vertex_injective linearIndependent_referenceTriangleVertex h.symm)))

private def referenceEdgeTrace (a : Fin 3) :
    H[referenceCell] →L[ℝ] Lp ℝ 2 (referenceEdgeMeasure a) :=
  (Lp.monoMeasureL (edgeMeasure_le_triangleBoundaryMeasure referenceTriangleVertex a)).comp
    ((triangleTraceFamily (referenceTriangleVertex 0) (referenceTriangleVertex 1)
      (referenceTriangleVertex 2) linearIndependent_referenceTriangleVertex).traceL 2 p₂)

private theorem referenceEdgeTrace_ae_eq (a : Fin 3) (z : H[referenceCell]) {f : V → ℝ}
    (hf : Continuous f) (hz : fn z =ᵐ[μ[referenceCell]] f) :
    (referenceEdgeTrace a z : V → ℝ) =ᵐ[referenceEdgeMeasure a] f := by
  let T := triangleTraceFamily (referenceTriangleVertex 0) (referenceTriangleVertex 1)
    (referenceTriangleVertex 2) linearIndependent_referenceTriangleVertex
  let hle := edgeMeasure_le_triangleBoundaryMeasure referenceTriangleVertex a
  exact (Lp.coeFn_monoMeasureL hle (T.traceL 2 p₂ z)).trans
    ((T.traceL_ae_eq 2 p₂ z f hz hf.continuousOn).filter_mono (ae_mono hle))

local notation "σ[" K "," a "]" => poissonTriangleIncidenceMeasure M K a
local notation "ℓ[" K "," a "]" => poissonTriangleIncidenceLength M K a

private def cellEdgeTrace (K : M.elems) (a : Fin 3) : H[M.Kopens K] →L[ℝ] Lp ℝ 2 σ[K,a] :=
  (Lp.monoMeasureL (edgeMeasure_le_triangleBoundaryMeasure K.val a)).comp
    ((M.elemTraceFamily K).traceL 2 p₂)

private theorem cellEdgeTrace_ae_eq (K : M.elems) (a : Fin 3) (u : H[M.Kopens K]) {f : V → ℝ}
    (hf : Continuous f) (hu : fn u =ᵐ[μ[M.Kopens K]] f) :
    (cellEdgeTrace M K a u : V → ℝ) =ᵐ[σ[K,a]] f := by
  let T := M.elemTraceFamily K
  let hle := edgeMeasure_le_triangleBoundaryMeasure K.val a
  exact (Lp.coeFn_monoMeasureL hle (T.traceL 2 p₂ u)).trans
    ((T.traceL_ae_eq 2 p₂ u f hu hf.continuousOn).filter_mono (ae_mono hle))

private theorem exists_centered_cell (K : M.elems) (v : H[D]) :
    ∃ u : H[M.Kopens K],
      (fn u =ᵐ[μ[M.Kopens K]] fun x => fn v x - poissonTriangleCellMean M K v) ∧
      (∫ x, fn u x ∂μ[M.Kopens K]) = 0 ∧
      gradNorm u = gradNorm (triangulationRestrictH1 M K v) ∧
      ∀ a : Fin 3, cellEdgeTrace M K a u =
        poissonTriangleIncidenceTraceL M K a v -
          poissonTriangleEdgeConstant M K a (poissonTriangleCellMean M K v) := by
  let w := triangulationRestrictH1 M K v
  let c := poissonTriangleCellMean M K v
  have hb := M.isBounded_K K
  have hvol : 0 < volume.real (M.K K) := by
    have hne : (M.Kopens K : Set V).Nonempty := by
      rw [← M.image_referenceTriangle K]
      let x : V := WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4]
      exact Nonempty.image _ ⟨x, by change 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1; norm_num [x]⟩
    exact ENNReal.toReal_pos ((M.isOpen_K K).measure_ne_zero volume hne) hb.measure_lt_top.ne
  let : IsFiniteMeasure μ[M.Kopens K] := (M.elemBoundaryData K).isFiniteMeasure_volume_restrict
  have hm : MemSobolev (fun _ : V => c) 1 2 (M.Kopens K) volume :=
    (contDiff_const : ContDiff ℝ 1 fun _ : V => c).memSobolev_of_isBounded hb 2
  obtain ⟨z, hz⟩ := (hm.memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  have hu : fn (w - z) =ᵐ[μ[M.Kopens K]] fun x => fn v x - c :=
    (fn_sub w z).trans ((fn_restrictL (M.Kopens_le K) v).sub hz)
  refine ⟨w - z, hu, ?_, ?_, ?_⟩
  · have hi := ((Lp.memLp (weakDeriv w 0)).integrable (by norm_num)).congr
      (fn_restrictL (M.Kopens_le K) v)
    rw [integral_congr_ae hu, integral_sub hi (integrable_const _), integral_const, smul_eq_mul]
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← Measure.real]
    change (∫ x in M.K K, fn v x) - volume.real (M.K K) * c = 0
    rw [sub_eq_zero]
    exact (mul_div_cancel₀ _ hvol.ne').symm
  · have hderiv (j : Fin 2) : weakDeriv z (MultiIndexLE.single j) = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn
        (M.Kopens K) contDiffOn_const hz j
      exact h.mono fun x hx => by simpa using hx
    have hsub (j : Fin 2) : weakDeriv (w - z) (MultiIndexLE.single j) =
        weakDeriv w (MultiIndexLE.single j) - weakDeriv z (MultiIndexLE.single j) :=
      (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 (M.Kopens K) volume
        (MultiIndexLE.single j)).map_sub w z
    simp only [Elliptic.gradNorm_eq_sqrt, hsub, hderiv, sub_zero]
    rfl
  · intro a
    rw [map_sub]
    congr 1
    apply Lp.ext
    exact (cellEdgeTrace_ae_eq M K a z continuous_const hz).trans (Lp.coeFn_const _ _ _).symm

private theorem centered_cell_volume_eq (K : M.elems) (v : H[D]) (u : H[M.Kopens K])
    (hu : fn u =ᵐ[μ[M.Kopens K]] fun x => fn v x - poissonTriangleCellMean M K v) :
    weakDeriv u 0 = weakDeriv (triangulationRestrictH1 M K v) 0 -
      poissonTriangleCellConstant M K (poissonTriangleCellMean M K v) := by
  let : IsFiniteMeasure μ[M.Kopens K] := (M.elemBoundaryData K).isFiniteMeasure_volume_restrict
  apply Lp.ext
  exact hu.trans ((Lp.coeFn_sub _ _).trans
    ((fn_restrictL (M.Kopens_le K) v).sub (Lp.coeFn_const _ _ _))).symm

/-- The physical cell fluctuation from its volume mean is bounded by the
longest side times the local gradient norm, with a universal constant. -/
theorem exists_poissonTriangle_centeredVolumeBound :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Opens V} (M : Triangulation D) (K : M.elems) (v : H[D]),
      ‖weakDeriv (triangulationRestrictH1 M K v) 0 -
          poissonTriangleCellConstant M K (poissonTriangleCellMean M K v)‖ ≤
        C * poissonTriangleSize (poissonTriangleSimplex M K) *
          gradNorm (triangulationRestrictH1 M K v) := by
  obtain ⟨C, hC, href⟩ := referenceCell_meanZero
  refine ⟨2 * C, by positivity, fun {D} M K v => ?_⟩
  obtain ⟨u, hu, hzero, hgrad, _⟩ := exists_centered_cell M K v
  obtain ⟨z, hz⟩ := exists_pullback M K u
  have hrzero : (∫ x, fn z x ∂μ[referenceCell]) = 0 := by
    rw [integral_congr_ae hz, pullback_integral, hzero, mul_zero]
  rw [← centered_cell_volume_eq M K v u hu, ← hgrad]
  let J := Real.sqrt (triangleJac M K)
  have hJ : 0 < J := Real.sqrt_pos.2 (triangleJac_pos M K)
  calc
    _ ≤ J * ‖weakDeriv z 0‖ := volume_norm_le_pullback M K u z hz
    _ ≤ J * (C * gradNorm z) :=
      mul_le_mul_of_nonneg_left ((norm_weakDeriv_le z 0).trans (href z hrzero)) hJ.le
    _ ≤ J * (C * ((‖(M.linearPart K : V →L[ℝ] V)‖ * J⁻¹) * gradNorm u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pullback_grad_le M K u z hz) hC.le) hJ.le
    _ = C * ‖(M.linearPart K : V →L[ℝ] V)‖ * gradNorm u := by
      rw [show J * (C * ((‖(M.linearPart K : V →L[ℝ] V)‖ * J⁻¹) * gradNorm u)) =
        (J * J⁻¹) * (C * ‖(M.linearPart K : V →L[ℝ] V)‖ * gradNorm u) by ring,
        mul_inv_cancel₀ hJ.ne', one_mul]
    _ ≤ C * (2 * poissonTriangleSize (poissonTriangleSimplex M K)) * gradNorm u :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (linearPart_norm_le M K) hC.le) (gradNorm_nonneg u)
    _ = _ := by ring

private theorem l2Norm_sq_of_ae_eq {μ : Measure V} {u : Lp ℝ 2 μ} {f : V → ℝ}
    (hf : (u : V → ℝ) =ᵐ[μ] f) : ‖u‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx, pow_two]

private theorem affine_ae_eq (K : M.elems) {f g : V → ℝ} (h : f =ᵐ[μ[M.Kopens K]] g) :
    (fun x => f (M.linearPart K x + K.val 0)) =ᵐ[μ[referenceCell]]
      fun x => g (M.linearPart K x + K.val 0) := by
  let F : V → V := fun x => M.linearPart K x + K.val 0
  have hmeas : Measurable F := (measurableEmbedding_affine _ _).measurable
  have hpre : F ⁻¹' (M.Kopens K : Set V) = (referenceCell : Set V) := by
    rw [referenceCell_eq]
    exact congrArg (fun U : Opens V => (U : Set V))
      (affinePreimage_eq_of_image_eq _ _ (M.image_referenceTriangle K))
  have hq : QuasiMeasurePreserving F μ[referenceCell] μ[M.Kopens K] := by
    refine ⟨hmeas, ?_⟩
    rw [← hpre, ← Measure.restrict_map hmeas (M.Kopens K).isOpen.measurableSet]
    change (volume.map (fun x => M.linearPart K x + K.val 0)).restrict _ ≪ _
    rw [map_affine_addHaar, Measure.restrict_smul]
    exact Measure.smul_absolutelyContinuous
  exact hq.ae_eq_comp h

private theorem cellEdgeTrace_norm_le_of_smooth (K : M.elems) (a : Fin 3)
    (u : H[M.Kopens K]) (z : H[referenceCell]) {f : V → ℝ}
    (hf : Continuous f) (hu : fn u =ᵐ[μ[M.Kopens K]] f)
    (hz : fn z =ᵐ[μ[referenceCell]] fun x => fn u (M.linearPart K x + K.val 0)) :
    ‖cellEdgeTrace M K a u‖ ≤
      Real.sqrt ℓ[K,a] * (‖referenceEdgeTrace a z‖ / Real.sqrt (referenceEdgeLength a)) := by
  let g := fun x => f (M.linearPart K x + K.val 0)
  have hg : Continuous g := hf.comp ((M.linearPart K).continuous.add continuous_const)
  let J := ∫ t in (0 : ℝ)..1, f (AffineMap.lineMap (K.val a) (K.val (a + 1)) t) ^ 2
  have hf₂ : Continuous (fun x => f x ^ 2) := hf.pow 2
  have hg₂ : Continuous (fun x => g x ^ 2) := hg.pow 2
  have hp : ‖cellEdgeTrace M K a u‖ ^ 2 = ℓ[K,a] * J := by
    rw [l2Norm_sq_of_ae_eq (cellEdgeTrace_ae_eq M K a u hf hu),
      integral_edgeMeasure hf₂.continuousOn]
    simp [poissonTriangleIncidenceLength, dist_eq_norm, norm_sub_rev, J]
  have hr : ‖referenceEdgeTrace a z‖ ^ 2 = referenceEdgeLength a * J := by
    rw [l2Norm_sq_of_ae_eq (referenceEdgeTrace_ae_eq a z hg (hz.trans (affine_ae_eq M K hu))),
      integral_edgeMeasure hg₂.continuousOn]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    have ht : M.linearPart K
          (AffineMap.lineMap (referenceTriangleVertex a) (referenceTriangleVertex (a + 1)) t) +
          K.val 0 = AffineMap.lineMap (K.val a) (K.val (a + 1)) t := by
      simpa only [AffineMap.lineMap_apply_module', add_comm] using
        M.affine_vertex_lineMap K a (a + 1) t
    exact congrArg (fun q => f q ^ 2) ht
  apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
  rw [hp, mul_pow, div_pow, Real.sq_sqrt (poissonTriangleIncidenceLength_pos M K a).le,
    Real.sq_sqrt (referenceEdgeLength_pos a).le, hr,
    mul_div_cancel_left₀ J (referenceEdgeLength_pos a).ne']

private def referenceTraceConstant : ℝ :=
  ∑ a : Fin 3, ‖referenceEdgeTrace a‖ / Real.sqrt (referenceEdgeLength a)

private theorem referenceTraceConstant_nonneg : 0 ≤ referenceTraceConstant :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem referenceTrace_norm_le (a : Fin 3) (z : H[referenceCell]) :
    ‖referenceEdgeTrace a z‖ / Real.sqrt (referenceEdgeLength a) ≤
      referenceTraceConstant * ‖z‖ := by
  have h₁ := (referenceEdgeTrace a).le_opNorm z
  have h₂ : ‖referenceEdgeTrace a‖ / Real.sqrt (referenceEdgeLength a) ≤ referenceTraceConstant :=
    Finset.single_le_sum (f := fun b => ‖referenceEdgeTrace b‖ / Real.sqrt (referenceEdgeLength b))
      (fun _ _ => by positivity) (Finset.mem_univ a)
  calc
    _ ≤ (‖referenceEdgeTrace a‖ * ‖z‖) / Real.sqrt (referenceEdgeLength a) :=
      div_le_div_of_nonneg_right h₁ (Real.sqrt_nonneg _)
    _ = (‖referenceEdgeTrace a‖ / Real.sqrt (referenceEdgeLength a)) * ‖z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

private def edgeScale (K : M.elems) : ℝ := (Real.sqrt (triangleJac M K))⁻¹

set_option maxHeartbeats 1300000 in
-- Smooth density passes the separately scaled volume, gradient and edge norms to the limit.
private theorem cellEdgeTrace_norm_le (K : M.elems) (a : Fin 3) (u : H[M.Kopens K]) :
    ‖cellEdgeTrace M K a u‖ ≤ Real.sqrt ℓ[K,a] * referenceTraceConstant *
      (edgeScale M K * ‖weakDeriv u 0‖ +
        2 * (‖(M.linearPart K : V →L[ℝ] V)‖ * edgeScale M K) * gradNorm u) := by
  let T := cellEdgeTrace M K a
  let L := weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 (M.Kopens K) volume 0
  let A := edgeScale M K
  let B := 2 * (‖(M.linearPart K : V →L[ℝ] V)‖ * A)
  let C := Real.sqrt ℓ[K,a] * referenceTraceConstant
  have hD : SobolevEuclidean.HasSmoothDensity 2 2 (M.Kopens K) :=
    hasSmoothDensity_openTriangleOpens _ _ _ (M.li K) p₂
  obtain ⟨f, hf, _, w, hw, ht⟩ := hD.exists_seq_contDiff_one u
  have hl := (T.continuous.norm.tendsto u).comp ht
  have hr : Continuous (fun w : H[M.Kopens K] => C * (A * ‖L w‖ + B * gradNorm w)) :=
    continuous_const.mul ((continuous_const.mul L.continuous.norm).add
      (continuous_const.mul SobolevEuclidean.continuous_gradNorm))
  refine le_of_tendsto_of_tendsto' hl ((hr.tendsto u).comp ht) fun n => ?_
  obtain ⟨z, hz⟩ := exists_pullback M K (w n)
  have hK : ‖z‖ ≤ A * ‖L (w n)‖ + B * gradNorm (w n) := by
    have h := norm_le_norm_weakDeriv_zero_add_gradNorm z
    rw [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h.trans (add_le_add (pullback_volume_norm_le M K (w n) z hz)
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (pullback_grad_le M K (w n) z hz) (by norm_num)))
  have hpos : 0 ≤ referenceTraceConstant := referenceTraceConstant_nonneg
  calc
    ‖T (w n)‖ ≤ Real.sqrt ℓ[K,a] * (‖referenceEdgeTrace a z‖ / Real.sqrt (referenceEdgeLength a)) :=
      cellEdgeTrace_norm_le_of_smooth M K a (w n) z (hf n).continuous (hw n) hz
    _ ≤ Real.sqrt ℓ[K,a] * (referenceTraceConstant * ‖z‖) :=
      mul_le_mul_of_nonneg_left (referenceTrace_norm_le a z) (Real.sqrt_nonneg _)
    _ ≤ C * (A * ‖L (w n)‖ + B * gradNorm (w n)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hK (by positivity)

private theorem shape_scale_le (K : M.elems) {θ : ℝ} (hθ : 0 < θ)
    (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) :
    poissonTriangleSize (poissonTriangleSimplex M K) * edgeScale M K ≤
      2 * Real.sqrt (volume.real (referenceCell : Set V) / Real.sin θ) := by
  let h := poissonTriangleSize (poissonTriangleSimplex M K)
  let m := volume.real (referenceCell : Set V)
  let J := triangleJac M K
  let s := Real.sin θ
  have hmin := poissonTriangleMinAngle_le_pi_div_three (poissonTriangleSimplex M K)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hsin : s ≤ Real.sin (poissonTriangleMinAngle (poissonTriangleSimplex M K)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (hmin.trans (by linarith [Real.pi_pos])) hangle
  have hJ : 0 < J := triangleJac_pos M K
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have harea : h ^ 2 / 4 * s ≤ volume.real (M.K K) := by
    rw [poissonTriangleCell_volume_real]
    exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans (proposition_1_14 _).1
  have hchange : m = J⁻¹ * volume.real (M.K K) := by
    have hconst := pullback_integral M K (fun _ => (1 : ℝ))
    change (∫ _ : V in (referenceCell : Set V), (1 : ℝ)) =
      J⁻¹ * ∫ _ : V in M.K K, (1 : ℝ) at hconst
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hconst
  have hh : h ^ 2 ≤ 4 * (m / s) * J := by
    have hvol : volume.real (M.K K) = m * J := by
      calc
        _ = J * (J⁻¹ * volume.real (M.K K)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
        _ = J * m := by rw [← hchange]
        _ = _ := mul_comm _ _
    rw [hvol] at harea
    have ht : h ^ 2 ≤ 4 * (m * J) / s :=
      (le_div_iff₀ hs).2 (by linarith only [harea])
    convert ht using 1
    ring
  change h * (Real.sqrt J)⁻¹ ≤ 2 * Real.sqrt (m / s)
  apply (sq_le_sq₀ (by
    have := poissonTriangleCellSize_pos M K
    positivity) (by positivity)).1
  rw [mul_pow, inv_pow, Real.sq_sqrt hJ.le, mul_pow, Real.sq_sqrt (div_nonneg hm hs.le),
    ← div_eq_mul_inv]
  exact (div_le_iff₀ hJ).2 (by nlinarith only [hh])

/-- For a common positive angle floor, the weak edge trace minus its cell mean
has a shape-dependent bound with the square root of the physical edge length. -/
theorem exists_poissonTriangle_centeredEdgeBound {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} (M : Triangulation D) (K : M.elems),
      θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K) →
      ∀ (a : Fin 3) (v : H[D]),
        ‖poissonTriangleIncidenceTraceL M K a v -
            poissonTriangleEdgeConstant M K a (poissonTriangleCellMean M K v)‖ ≤
          C * Real.sqrt (poissonTriangleIncidenceLength M K a) *
            gradNorm (triangulationRestrictH1 M K v) := by
  obtain ⟨C, hC, hvol⟩ := exists_poissonTriangle_centeredVolumeBound
  let S := 2 * Real.sqrt (volume.real (referenceCell : Set V) / Real.sin θ)
  have hS : 0 ≤ S := by positivity
  have hRef := referenceTraceConstant_nonneg
  refine ⟨referenceTraceConstant * ((C + 4) * S), by positivity, fun {D} M K hangle a v => ?_⟩
  obtain ⟨u, hu, _, hgrad, htrace⟩ := exists_centered_cell M K v
  rw [← htrace a, ← hgrad]
  let h := poissonTriangleSize (poissonTriangleSimplex M K)
  let A := edgeScale M K
  have hA : 0 ≤ A := by unfold A edgeScale; positivity
  have huVol : ‖weakDeriv u 0‖ ≤ C * h * gradNorm u := by
    rw [centered_cell_volume_eq M K v u hu, hgrad]
    exact hvol M K v
  have hL := linearPart_norm_le M K
  have hS' : h * A ≤ S := shape_scale_le M K hθ hangle
  let d := Real.sqrt (poissonTriangleIncidenceLength M K a)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hg : 0 ≤ gradNorm u := gradNorm_nonneg u
  refine (cellEdgeTrace_norm_le M K a u).trans ?_
  change d * referenceTraceConstant *
    (A * ‖weakDeriv u 0‖ + 2 * (‖(M.linearPart K : V →L[ℝ] V)‖ * A) * gradNorm u) ≤
      referenceTraceConstant * ((C + 4) * S) * d * gradNorm u
  calc
    _ ≤ d * referenceTraceConstant *
          (A * (C * h * gradNorm u) + 2 * ((2 * h) * A) * gradNorm u) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left huVol hA)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hA) (by norm_num)) hg))
        (mul_nonneg hd hRef)
    _ = d * referenceTraceConstant * ((C + 4) * (h * A) * gradNorm u) := by ring
    _ ≤ d * referenceTraceConstant * ((C + 4) * S * gradNorm u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS' (by linarith)) hg) (mul_nonneg hd hRef)
    _ = _ := by ring

/-- On meshes with a common angle floor and connected physical vertex stars,
the actual conforming averaging interpolant has first-order local volume
and arclength defects for homogeneous full-trace data. -/
theorem exists_poissonTriangleP1Averaging_localBounds_of_minAngle {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Opens V} (M : Triangulation D),
      interior (closure (D : Set V)) = (D : Set V) →
      M.ConnectedVertexStars →
      (∀ K : M.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) →
      ∀ v : H[D], M.traceL 2 p₂ v = 0 →
        let e := v - (poissonTriangleP1AveragingInterpolant M v : H[D])
        ∀ K : M.elems,
          ‖weakDeriv (triangulationRestrictH1 M K e) 0‖ ≤
            C * poissonTriangleSize (poissonTriangleSimplex M K) *
              Real.sqrt (poissonTriangleVertexPatchEnergy M v K) ∧
          ∀ a : Fin 3, ‖poissonTriangleIncidenceTraceL M K a e‖ ≤
            C * Real.sqrt (poissonTriangleIncidenceLength M K a) *
              Real.sqrt (poissonTriangleVertexPatchEnergy M v K) := by
  obtain ⟨C₀, h₀, hvol⟩ := exists_poissonTriangle_centeredVolumeBound
  obtain ⟨C₁, h₁, hedge⟩ := exists_poissonTriangle_centeredEdgeBound hθ
  let N := 4 * Real.pi / Real.sin θ
  let A := (2 * N + 1) * C₁
  let B := max C₀ C₁
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hN : 0 ≤ N := by positivity
  have hA : 0 ≤ A := by positivity
  have hB : 0 < B := h₀.trans_le (le_max_left _ _)
  refine ⟨B + A, by positivity, fun {D} M hreg hstar hangle v hv => ?_⟩
  have hI := M.interiorEdgesSubset_of_regularOpen hreg
  have he (K : M.elems) (a : Fin 3) :
      ‖poissonTriangleIncidenceTraceL M K a v -
        poissonTriangleEdgeConstant M K a (poissonTriangleCellMean M K v)‖ ≤
      C₁ * Real.sqrt (poissonTriangleIncidenceLength M K a) *
        gradNorm (triangulationRestrictH1 M K v) :=
    hedge M K (hangle K) a v
  refine poissonTriangleP1Averaging_localBounds_of_centered M v hB.le hA ?_ ?_
    (poissonTriangleP1Averaging_nodalBounds M hI hreg hstar hθ hθ' hangle h₁ v hv he)
  · intro K
    exact (hvol M K v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (poissonTriangleCellSize_pos M K).le)
      (gradNorm_nonneg _))
  · intro K a
    exact (he K a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (gradNorm_nonneg _))

/-- The physical weighted approximation property used in the triangular
residual bound has a common constant determined by the angle floor. -/
theorem exists_poissonTriangleP1WeightedApproximation_of_minAngle {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Opens V} (M : Triangulation D),
      interior (closure (D : Set V)) = (D : Set V) →
      M.ConnectedVertexStars →
      (∀ K : M.elems, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M K)) →
      PoissonTriangleP1WeightedApproximation M C := by
  obtain ⟨C, hC, hlocal⟩ := exists_poissonTriangleP1Averaging_localBounds_of_minAngle hθ hθ'
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  refine ⟨2 * C * Real.sqrt (3 * (4 * Real.pi / Real.sin θ)), by positivity, ?_⟩
  intro D M hreg hstar hangle
  exact poissonTriangleP1WeightedApproximation_of_localBounds M
    (M.interiorEdgesSubset_of_regularOpen hreg) hreg hθ hθ' hangle hC.le
    (hlocal M hreg hstar hangle)

end
end ElmanSilvesterWathen.Chapter01
