/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularRedReferenceEnergy
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularRedStokesLift

/-!
# Uniform energy of the red resampling lift

Affine Sobolev estimates in the parent and child charts give a local
gradient estimate. Disjoint-cell energy and coercivity on homogeneous
velocities give the full norm bound for the flux-preserving lift.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" U "]" => SobolevEuclidean 2 1 2 U
local notation "μ[" U "]" => volume.restrict (U : Set V)

variable {D : Opens V} {C F : Triangulation D}

private def cellJac (T : Triangulation D) (K : T.elems) : ℝ :=
  |LinearMap.det (T.linearPart K : V →ₗ[ℝ] V)|

private theorem cellJac_eq (T : Triangulation D) (K : T.elems) :
    cellJac T K = 2 * volume.real (T.K K) := by
  let A := K.val 0
  let B := K.val 1
  let C := K.val 2
  have hchart : HasFDerivAt (triangleAffine A B C) (T.linearPart K).toContinuousLinearMap 0 := by
    rw [← T.affine_eq_triangleAffine K]
    exact (T.linearPart K).toContinuousLinearMap.hasFDerivAt.add_const A
  have hlinear := (triangleElementJacobian A B C 0).unique hchart
  have he := congrArg (fun f : V →L[ℝ] V => LinearMap.det f.toLinearMap) hlinear
  change LinearMap.det ((triangleJacobian A B C)ᵀ.toEuclideanLin) =
    LinearMap.det (T.linearPart K).toLinearEquiv.toLinearMap at he
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    Matrix.det_transpose] at he
  unfold cellJac
  rw [← he]
  exact stokesTriangleTwiceArea_eq_measure T K

private theorem cellJac_pos (T : Triangulation D) (K : T.elems) :
    0 < cellJac T K :=
  abs_pos.mpr (LinearEquiv.isUnit_det' (T.linearPart K).toLinearEquiv).ne_zero

private def cellRestrict (T : Triangulation D) (K : T.elems) : H[D] →L[ℝ] H[T.Kopens K] :=
  restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (T.Kopens_le K)

private theorem pullback_grad_le (T : Triangulation D) (K : T.elems)
    (u : H[T.Kopens K]) (z : H[referenceTriangle])
    (hz : fn z =ᵐ[μ[referenceTriangle]] fun x => fn u (T.linearPart K x + K.val 0)) :
    gradNorm z ≤
      (‖(T.linearPart K : V →L[ℝ] V)‖ * (Real.sqrt (cellJac T K))⁻¹) * gradNorm u := by
  have h := sobolevSeminorm_comp_affine_le_of_image (T.linearPart K) (K.val 0)
    (T.image_referenceTriangle K) (memSobolev_fn u)
  rw [← sobolevSeminorm_congr_ae hz, pow_one, Real.rpow_neg (abs_nonneg _),
    ← Real.sqrt_eq_rpow] at h
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memSobolev_fn u).sobolevSeminorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm,
    SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm] at hreal
  exact hreal

private theorem grad_le_pullback (T : Triangulation D) (K : T.elems)
    (u : H[T.Kopens K]) (z : H[referenceTriangle])
    (hz : fn z =ᵐ[μ[referenceTriangle]] fun x => fn u (T.linearPart K x + K.val 0)) :
    gradNorm u ≤
      (‖((T.linearPart K).symm : V →L[ℝ] V)‖ * Real.sqrt (cellJac T K)) * gradNorm z := by
  have h := sobolevSeminorm_le_comp_affine_of_image (T.linearPart K) (K.val 0)
    (T.image_referenceTriangle K) (memSobolev_fn u)
  rw [← sobolevSeminorm_congr_ae hz, pow_one, ← Real.sqrt_eq_rpow] at h
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memSobolev_fn z).sobolevSeminorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm,
    SobolevEuclidean.sobolevSeminorm_fn_one_toReal_eq_gradNorm] at hreal
  exact hreal

private theorem pullback_interp_ae (T : Triangulation D) (K : T.elems) {d n : ℕ}
    (E : ConformingTriangleElement T d n) (g : V → ℝ) (u : H[D])
    (hu : fn u =ᵐ[μ[D]] T.globalInterp E.node E.shape g) :
    (fun x => fn (cellRestrict T K u) (T.linearPart K x + K.val 0))
      =ᵐ[μ[referenceTriangle]] fun x =>
        ∑ j, E.shape j x * g (T.linearPart K (E.node j) + K.val 0) := by
  have he : fn (cellRestrict T K u) =ᵐ[μ[T.Kopens K]] T.globalInterp E.node E.shape g :=
    (fn_restrictL (T.Kopens_le K) u).trans
      (ae_mono (Measure.restrict_mono (T.K_subset K) le_rfl) hu)
  have himage := T.image_referenceTriangle K
  have hpre := (affinePreimage_eq_of_image_eq _ _ himage).symm
  have hcomp :=
    IsDiffeoOnWithBoundedJacobian.ae_comp_restrict
      (Ω' := affinePreimage (T.linearPart K) (K.val 0) (T.Kopens K))
      (isDiffeoOnWithBoundedJacobian_affine (T.linearPart K) (K.val 0) (T.Kopens K)) he
  rw [← hpre] at hcomp
  filter_upwards [hcomp, ae_restrict_mem referenceTriangle.isOpen.measurableSet] with x hx hx'
  have hc : T.linearPart K x + K.val 0 ∈ T.closedK K := by
    rw [← T.image_closedReferenceTriangle, ← closure_referenceTriangle_eq]
    exact ⟨x, subset_closure hx', rfl⟩
  rw [hx, T.globalInterp_eq_of_mem_closedK E.node E.shape E.conforming K g hc,
    T.localInterp_eq_nodalInterp_comp E.node E.shape, T.affine_symm, nodalInterp_apply]
  simp only [smul_eq_mul]

private theorem physical_childData (R : StokesTriangleRedRefinement C F) (K : C.elems)
    (k : Fin 4) (g : V → ℝ) :
    let a := fun j => g (C.linearPart K (quadraticTriangleNode j) + K.val 0)
    ∀ j : Fin 3, stokesRedReferenceChildData k a j =
      stokesTriangleRedVelocityData C g (F.linearPart (R.cells (K, k))
        (referenceTriangleVertex j) + (R.cells (K, k)).val 0) := by
  intro a j
  have hV (i : Fin 3) :
      stokesRedReferenceQuadratic a (referenceTriangleVertex i) = g (K.val i) := by
    rw [← quadraticTriangleNode_vertex i, stokesRedReferenceQuadratic_node]
    exact congrArg g (triangleP2PhysicalNode_vertex C K i)
  have hM (i : Fin 3) :
      stokesRedReferenceQuadratic a
          (midpoint ℝ (referenceTriangleVertex i) (referenceTriangleVertex (i + 1))) =
        g (midpoint ℝ (K.val i) (K.val (i + 1))) := by
    have hn := C.vertex_ne_vertex_add_one K i
    have hi : i ≠ i + 1 := fun e => hn (congrArg K.val e)
    have he : quadraticTriangleNode (triangleP2MidpointIndex i (i + 1) hi) =
        midpoint ℝ (referenceTriangleVertex i) (referenceTriangleVertex (i + 1)) := by
      rw [quadraticTriangleNode_midpoint, midpoint_eq_smul_add, invOf_eq_inv, one_div]
    rw [← he, stokesRedReferenceQuadratic_node]
    exact congrArg g (triangleP2PhysicalNode_midpoint C K i (i + 1) hi)
  have hnode : F.linearPart (R.cells (K, k)) (referenceTriangleVertex j) +
      (R.cells (K, k)).val 0 = (R.cells (K, k)).val j :=
    F.affine_referenceTriangleVertex (R.cells (K, k)) j
  rw [hnode, R.vertices K k, stokesRedReferenceChildData_apply]
  have hcorrect (i : Fin 3) :
      (4 / 3) * stokesRedReferenceQuadratic a
          (midpoint ℝ (referenceTriangleVertex i) (referenceTriangleVertex (i + 1))) -
        (stokesRedReferenceQuadratic a (referenceTriangleVertex i) +
          stokesRedReferenceQuadratic a (referenceTriangleVertex (i + 1))) / 6 =
      stokesTriangleRedVelocityData C g (midpoint ℝ (K.val i) (K.val (i + 1))) := by
    rw [hM i, hV i, hV (i + 1), stokesTriangleRedVelocityData_midpoint]
  change _ = stokesTriangleRedVelocityData C g
    (redNode (K.val 0) (K.val 1) (K.val 2) (redChildNode k j))
  generalize redChildNode k j = n
  fin_cases n
  · exact (hV 0).trans (stokesTriangleRedVelocityData_vertex C g K 0).symm
  · exact (hV 1).trans (stokesTriangleRedVelocityData_vertex C g K 1).symm
  · exact (hV 2).trans (stokesTriangleRedVelocityData_vertex C g K 2).symm
  · exact hcorrect 0
  · exact hcorrect 1
  · exact hcorrect 2

private theorem cellSize_child_le (R : StokesTriangleRedRefinement C F) (K : C.elems) (k : Fin 4) :
    poissonTriangleSize (poissonTriangleSimplex F (R.cells (K, k))) ≤
      poissonTriangleSize (poissonTriangleSimplex C K) := by
  rw [poissonTriangleSize_eq_diam_K, poissonTriangleSize_eq_diam_K,
    ← Metric.diam_closure (s := F.K _), F.closure_K,
    ← Metric.diam_closure (s := C.K _), C.closure_K]
  exact Metric.diam_mono (R.closedChild_subset K k) (C.isCompact_closedK K).isBounded

private theorem chart_factor_bound (R : StokesTriangleRedRefinement C F)
    (K : C.elems) (k : Fin 4) {θ : ℝ} (hθ : 0 < θ) (hsin : 0 < Real.sin θ)
    (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex C K)) :
    (‖((F.linearPart (R.cells (K, k))).symm : V →L[ℝ] V)‖ *
        Real.sqrt (cellJac F (R.cells (K, k)))) *
      (‖(C.linearPart K : V →L[ℝ] V)‖ * (Real.sqrt (cellJac C K))⁻¹) ≤
        32 / Real.sin θ := by
  let K' := R.cells (K, k)
  let P := poissonTriangleSimplex C K
  let P' := poissonTriangleSimplex F K'
  let d := poissonTriangleSize P
  let d' := poissonTriangleSize P'
  let A := poissonTriangleArea P
  let A' := poissonTriangleArea P'
  have hd : 0 ≤ d := Metric.diam_nonneg
  have hd' : 0 ≤ d' := Metric.diam_nonneg
  have hA' : 0 < A' := by
    have h := cellJac_pos F K'
    rwa [cellJac_eq, poissonTriangleCell_volume_real, mul_pos_iff_of_pos_left two_pos] at h
  have hA : 0 < A := by
    have h := cellJac_pos C K
    rwa [cellJac_eq, poissonTriangleCell_volume_real, mul_pos_iff_of_pos_left two_pos] at h
  have hquarter : A' = A / 4 := by
    simpa only [poissonTriangleCell_volume_real] using R.cellArea_eq_quarter K k
  have hs₁ : ‖(C.linearPart K : V →L[ℝ] V)‖ ≤ 2 * d := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact (poissonTriangle_affine_norm_bounds P).1.trans (by nlinarith [sq_nonneg d])
  have hs₂ : ‖((F.linearPart K').symm : V →L[ℝ] V)‖ ≤ d' / A' := by
    apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hd' hA'.le)).mp
    refine (poissonTriangle_affine_norm_bounds P').2.trans ?_
    rw [div_pow]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith only [sq_nonneg (d' * A')])
  have hsinle : Real.sin θ ≤ Real.sin (poissonTriangleMinAngle P) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      ((poissonTriangleMinAngle_le_pi_div_three P).trans (by linarith [Real.pi_pos])) hangle
  have hshape : d ^ 2 * Real.sin θ ≤ 4 * A := by
    have h := (mul_le_mul_of_nonneg_left hsinle
      (show 0 ≤ d ^ 2 / 4 by positivity)).trans (proposition_1_14 P).1
    nlinarith only [h]
  have hjac : Real.sqrt (cellJac F K') * (Real.sqrt (cellJac C K))⁻¹ ≤ 1 := by
    have h := Real.sqrt_pos.2 (cellJac_pos C K)
    rw [← div_eq_mul_inv, div_le_iff₀ h, one_mul]
    apply Real.sqrt_le_sqrt
    rw [cellJac_eq, cellJac_eq, poissonTriangleCell_volume_real,
      poissonTriangleCell_volume_real]
    change 2 * A' ≤ 2 * A
    linarith
  have hnorm : ‖((F.linearPart K').symm : V →L[ℝ] V)‖ *
      ‖(C.linearPart K : V →L[ℝ] V)‖ ≤ 32 / Real.sin θ := by
    calc
      _ ≤ (d' / A') * (2 * d) :=
        mul_le_mul hs₂ hs₁ (norm_nonneg _) (div_nonneg hd' hA'.le)
      _ ≤ (d / A') * (2 * d) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (cellSize_child_le R K k) hA'.le) (by positivity)
      _ = 8 * d ^ 2 / A := by rw [hquarter]; ring
      _ ≤ _ := (div_le_div_iff₀ hA hsin).mpr (by nlinarith only [hshape])
  calc
    _ = (‖((F.linearPart K').symm : V →L[ℝ] V)‖ * ‖(C.linearPart K : V →L[ℝ] V)‖) *
        (Real.sqrt (cellJac F K') * (Real.sqrt (cellJac C K))⁻¹) := by ring
    _ ≤ (32 / Real.sin θ) * 1 :=
      mul_le_mul hnorm hjac (by positivity) (by positivity)
    _ = _ := mul_one _

private theorem child_grad_le (R : StokesTriangleRedRefinement C F) (K : C.elems)
    (k : Fin 4) {θ B : ℝ} (hθ : 0 < θ) (hsin : 0 < Real.sin θ) (hB : 0 ≤ B)
    (hangle : θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex C K))
    (href : ∀ a j, gradNorm (stokesRedReferenceAffineH1 (stokesRedReferenceChildData j a)) ≤
      B * gradNorm (stokesRedReferenceQuadraticH1 a))
    (g : V → ℝ) (u w : H[D])
    (hu : fn u =ᵐ[μ[D]] C.globalInterp (conformingTriangleP2 C).node
      (conformingTriangleP2 C).shape g)
    (hw : fn w =ᵐ[μ[D]] F.globalInterp referenceTriangleVertex baryCoord
      (stokesTriangleRedVelocityData C g)) :
    gradNorm (cellRestrict F (R.cells (K, k)) w) ≤
      (B * (32 / Real.sin θ)) * gradNorm (cellRestrict C K u) := by
  let K' := R.cells (K, k)
  let a := fun j => g (C.linearPart K (quadraticTriangleNode j) + K.val 0)
  let z := stokesRedReferenceQuadraticH1 a
  let z' := stokesRedReferenceAffineH1 (stokesRedReferenceChildData k a)
  have hzu : fn z =ᵐ[μ[referenceTriangle]]
      fun x => fn (cellRestrict C K u) (C.linearPart K x + K.val 0) :=
    (stokesRedReferenceQuadraticH1_ae a).trans
      (pullback_interp_ae C K (conformingTriangleP2 C) g u hu).symm
  have hzw : fn z' =ᵐ[μ[referenceTriangle]]
      fun x => fn (cellRestrict F K' w) (F.linearPart K' x + K'.val 0) := by
    refine (stokesRedReferenceAffineH1_ae _).trans ?_
    refine (pullback_interp_ae F K' (conformingTriangleP1 F)
      (stokesTriangleRedVelocityData C g) w hw).symm.mono fun x hx => ?_
    refine Eq.trans ?_ hx
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (baryCoord j x * ·) (physical_childData R K k g j)
  let f := ‖((F.linearPart K').symm : V →L[ℝ] V)‖ * Real.sqrt (cellJac F K')
  let e := ‖(C.linearPart K : V →L[ℝ] V)‖ * (Real.sqrt (cellJac C K))⁻¹
  have hf : 0 ≤ f := by dsimp only [f]; positivity
  let t := gradNorm (cellRestrict C K u)
  calc
    _ ≤ f * gradNorm z' := grad_le_pullback F K' _ z' hzw
    _ ≤ f * (B * gradNorm z) := mul_le_mul_of_nonneg_left (href a k) hf
    _ ≤ f * (B * (e * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pullback_grad_le C K _ z hzu) hB) hf
    _ = B * (f * e) * t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (chart_factor_bound R K k hθ hsin hangle) hB) (gradNorm_nonneg _)

private theorem gradNorm_sq_eq_sum (T : Triangulation D) (u : H[D]) :
    gradNorm u ^ 2 = ∑ K, gradNorm (cellRestrict T K u) ^ 2 := by
  rw [← poissonTriangleDerivativeSq_one, triangleDerivativeSq_eq_sum T (memSobolev_fn u)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← poissonTriangleDerivativeSq_one]
  exact triangleDerivativeSq_ae_eq (fn_restrictL (T.Kopens_le K) u).symm

private theorem gradNorm_sq_le_of_children (R : StokesTriangleRedRefinement C F)
    (u w : H[D]) {M : ℝ}
    (h : ∀ K k, gradNorm (cellRestrict F (R.cells (K, k)) w) ≤
      M * gradNorm (cellRestrict C K u)) :
    gradNorm w ^ 2 ≤ (2 * M) ^ 2 * gradNorm u ^ 2 := by
  rw [gradNorm_sq_eq_sum F, gradNorm_sq_eq_sum C, ← Equiv.sum_comp R.cells,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ => ?_
  calc
    _ ≤ ∑ _ : Fin 4, (M * gradNorm (cellRestrict C K u)) ^ 2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (gradNorm_nonneg _) (h K k) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem redP1_mem_zeroBoundary (w : stokesTriangleP1Velocity F) :
    w.val ∈ stokesZeroBoundaryVelocity D := by
  intro i
  have hw := Submodule.mem_pi.mp w.property i (Set.mem_univ i)
  obtain ⟨v, _, hv⟩ := hw
  change v.val = w.val i at hv
  rw [← hv]
  exact v.property

set_option maxHeartbeats 950000 in
-- The norm and flux conditions refer to the same physically assembled velocity.
/-- The flux-preserving red resampling lift has a uniform full Sobolev
bound depending only on the domain and the coarse minimum-angle floor. -/
theorem exists_stokesTriangleRedLift_norm_le (hD : IsLipschitzDomain (D : Set V))
    (hb : Bornology.IsBounded (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ L > 0, ∀ (C F : Triangulation D) (_ : StokesTriangleRedRefinement C F),
      (∀ K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex C K)) →
      ∀ (u : stokesTriangleP2Velocity C
        (C.frontierSubsetEdges_of_regularOpen hD.interior_closure_eq)),
        ∃ w : stokesTriangleP1Velocity F, ‖w‖ ≤ L * ‖u‖ ∧
          ∀ K : C.elems, (∫ x in C.K K, stokesDivergence D w.val x) =
            ∫ x in C.K K, stokesDivergence D u.val x := by
  obtain ⟨B, hB, href⟩ := exists_stokesRedReference_gradNorm_bound
  obtain ⟨ρ, hρ, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hρ.le hball
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  let M := B * (32 / Real.sin θ)
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨2 * M / Real.sqrt α, by positivity, ?_⟩
  intro C F R hangle u
  let hfrontC := C.frontierSubsetEdges_of_regularOpen hD.interior_closure_eq
  let hfrontF := F.frontierSubsetEdges_of_regularOpen hD.interior_closure_eq
  let hI := C.interiorEdgesSubset_of_regularOpen hD.interior_closure_eq
  obtain ⟨g, hg, hu⟩ := exists_stokesTriangleP2Velocity_rep C hfrontC u
  let d := fun i => stokesTriangleRedVelocityData C (g i)
  obtain ⟨w, hw⟩ := exists_stokesTriangleP1Velocity_of_data F hfrontF d
    (fun i => stokesTriangleRedVelocityData_boundary C hI (hg i))
  refine ⟨w, ?_, fun K => ?_⟩
  · have henergy : stokesVelocityForm D w.val w.val ≤ (2 * M) ^ 2 * ‖u.val‖ ^ 2 := by
      rw [stokesVelocityForm_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
      exact Finset.sum_le_sum fun i _ =>
        (gradNorm_sq_le_of_children R (u.val i) (w.val i) (fun K k =>
          child_grad_le R K k hθ hsin hB.le (hangle K) href (g i) _ _ (hu i) (hw i))).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (gradNorm_nonneg _) (gradNorm_le_norm _) 2) (sq_nonneg _))
    have hsq : α * ‖w.val‖ ^ 2 ≤ (2 * M) ^ 2 * ‖u.val‖ ^ 2 :=
      (hcoer w.val (redP1_mem_zeroBoundary w)).trans henergy
    have h' : Real.sqrt α * ‖w.val‖ ≤ (2 * M) * ‖u.val‖ := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hα.le]
      exact hsq
    change ‖w.val‖ ≤ _ * ‖u.val‖
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hα), mul_comm ‖w.val‖]
    exact h'
  · exact R.coarseDivergence_eq_of_redData u.val w.val g hu hw K

variable [IsFiniteMeasure (volume.restrict (D : Set V))]

/-- The physical triangular P1/P0 pair with macroelement jump stabilization
has a mesh-uniform generalized inf–sup bound on conforming red refinements
of coarse meshes with a common positive minimum-angle floor. The
conforming fine meshes and their midpoint-child identification are inputs. -/
theorem stokesTriangleP1P0_uniformJumpInfSup_of_redRefinement {I : Type*}
    (C F : I → Triangulation D) (R : ∀ i, StokesTriangleRedRefinement (C i) (F i))
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ η : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) (hη : 0 < η)
    (hangle : ∀ i K, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex (C i) K)) :
    ∃ δ > 0, ∀ i (p : stokesTriangleP0MeanZero (F i)), δ * ‖p‖ ≤
      ‖(stokesPressureForm D p.val).comp (stokesTriangleP1Velocity (F i)).subtypeL‖ +
        Real.sqrt ((R i).macroelements.jumpForm η p.val p.val) := by
  obtain ⟨L, hL, hLift⟩ := exists_stokesTriangleRedLift_norm_le hD hb hθ hθ'
  exact stokesTriangleP1P0_uniformJumpInfSup_of_redLift C F R hD hb hc hθ hθ' hη hL.le
    hangle (fun i => hLift (C i) (F i) (R i) (hangle i))

end
end ElmanSilvesterWathen.Chapter03
