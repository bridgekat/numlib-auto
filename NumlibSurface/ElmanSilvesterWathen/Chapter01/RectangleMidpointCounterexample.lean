/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleMidpointCounterexampleMesh
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleSideMeans
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBubbleEfficiency

/-!
# Failure of the midpoint correction reliability bound

The two-square example has zero projected volume residual and zero midpoint
edge moments. Its affine interior flux jump acts nontrivially on an odd
conforming edge lift, so the error energy in (1.101) is positive.
-/

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

namespace PoissonMidpointCounterexample

local notation "V" => FlowSpace 2
local notation "H" => SobolevEuclidean 2 1 2 domain
local notation "Γ" => mesh.essentialSides essential
local notation "σ" => mesh.triangulation.boundaryMeasure
local notation "ΓN" => frontier (domain : Set V) \ Γ
local notation "λ[" e "]" => poissonRectangleSideMeasure mesh e

/-- The common nodal data of the pieces $0$ and $xy$. -/
def nodalData (x : V) : ℝ := max 0 (x 0) * x 1

/-- The conforming $Q_1$ trial obtained from the physical corner data. -/
def trial : mesh.q1Space :=
  ⟨mesh.q1Interp nodalData, mesh.q1Interp_mem nodalData⟩

/-- The physical trace on the entire exterior boundary. -/
def traceD : H →L[ℝ] Lp ℝ 2 ((σ).restrict Γ) :=
  poissonBoundaryTrace (mesh.triangulation.traceFamily interiorEdges) Γ

/-- The complementary natural trace, on the empty natural boundary. -/
def traceN : H →L[ℝ] Lp ℝ 2 ((σ).restrict ΓN) :=
  poissonBoundaryTrace (mesh.triangulation.traceFamily interiorEdges) ΓN

/-- Prescribe the actual boundary trace of the conforming trial. -/
def dirichletData : Lp ℝ 2 ((σ).restrict Γ) := traceD trial

/-- Every rectangular corner lies on an essential side, so all discrete tests vanish. -/
theorem discrete_tests_eq_bot :
    mesh.q1TestSpace (mesh.triangulation.traceFamily interiorEdges) essential = ⊥ := by
  apply mesh.q1TestSpace_eq_bot_of_vertexSet_subset_essentialSides
    interiorEdges essential areBoundarySides
  rintro x ⟨⟨i, a⟩, rfl⟩
  have bottom (b : Fin 4) (hb : b = PoissonRectangle.edgeStart 0 ∨
      b = PoissonRectangle.edgeEnd 0) :
      (mesh.cells i).vertex b ∈ mesh.essentialSides essential :=
    mem_iUnion₂.mpr ⟨(i, 0), bottom_mem_essential i,
      (poissonRectangle_corner_mem_side_iff _ _ _).mpr hb⟩
  have top (b : Fin 4) (hb : b = PoissonRectangle.edgeStart 2 ∨
      b = PoissonRectangle.edgeEnd 2) :
      (mesh.cells i).vertex b ∈ mesh.essentialSides essential :=
    mem_iUnion₂.mpr ⟨(i, 2), top_mem_essential i,
      (poissonRectangle_corner_mem_side_iff _ _ _).mpr hb⟩
  fin_cases a
  · exact bottom _ (Or.inl rfl)
  · exact bottom _ (Or.inr rfl)
  · exact top _ (Or.inr rfl)
  · exact top _ (Or.inl rfl)


/-- The trial solves (1.57) with zero source and its prescribed Dirichlet lift. -/
theorem trial_galerkin :
    isPoissonGalerkinSolution
      (mesh.q1TestSpace (mesh.triangulation.traceFamily interiorEdges) essential)
      (mesh.q1EssentialLift nodalData) (poissonLoad traceN 0 0) (trial : H) := by
  refine ⟨?_, ?_⟩
  · change (trial : H) - (trial : H) ∈
      mesh.q1TestSpace (mesh.triangulation.traceFamily interiorEdges) essential
    rw [sub_self]
    exact Submodule.zero_mem _
  · intro w hw
    rw [discrete_tests_eq_bot, Submodule.mem_bot] at hw
    simp [hw]

private def cellPolynomial (i : Bool) : PoissonQ1CellPolynomial :=
  ⟨0, 0, 0, if i then 1 else 0⟩

private theorem trial_polynomial_on_closure (i : Bool) :
    EqOn (poissonQ1CellPolynomial mesh trial i).eval ((mesh.cells i).interpolate nodalData)
      (closure ((mesh.cells i).cell : Set V)) := by
  let T := mesh.cells i
  let q := poissonQ1CellPolynomial mesh trial i
  have hq : Continuous q.eval := by
    unfold PoissonQ1CellPolynomial.eval Chapter06.rectangularQ1
    fun_prop
  have hg : Continuous (T.interpolate nodalData) :=
    (T.tensorInterpolate_contDiff q1Axis nodalData 1).continuous
  exact hq.continuousOn.eqOn_closure_of_ae_eq T.cell.isOpen hg.continuousOn
    ((poissonQ1CellPolynomial_ae_eq mesh trial i).symm.trans
      (mesh.fn_q1Interp_on_cell nodalData i))

private theorem trial_polynomial (i : Bool) :
    poissonQ1CellPolynomial mesh trial i = cellPolynomial i := by
  let T := mesh.cells i
  let q := poissonQ1CellPolynomial mesh trial i
  have hv (a : Fin 4) : q.eval (T.vertex a) = nodalData (T.vertex a) :=
    ((trial_polynomial_on_closure i) (T.vertex_mem_closure_cell a)).trans
      (T.interpolate_vertex nodalData a)
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  change q = cellPolynomial i
  cases h : q with
  | mk a b c d =>
    simp only [h] at h₀ h₁ h₂ h₃
    cases i <;>
      norm_num [T, PoissonQ1CellPolynomial.eval, Chapter06.rectangularQ1, nodalData,
        square_vertex_coord, cellPolynomial, max_def] at h₀ h₁ h₂ h₃ ⊢ <;>
      exact ⟨by linarith only [h₀, h₁, h₂, h₃], by linarith only [h₀, h₁, h₂, h₃],
        by linarith only [h₀, h₁, h₂, h₃], by linarith only [h₀, h₁, h₂, h₃]⟩

/-- The trial equals $0$ on the left square and $xy$ on the right square. -/
theorem trial_on_cell (i : Bool) :
    fn (trial : H) =ᵐ[volume.restrict ((mesh.cells i).cell : Set V)]
      (fun x : V => if i then x 0 * x 1 else 0) := by
  rw [show (fun x : V => if i then x 0 * x 1 else 0) = (cellPolynomial i).eval by
    cases i <;> ext x <;>
      simp [cellPolynomial, PoissonQ1CellPolynomial.eval, Chapter06.rectangularQ1]]
  rw [← trial_polynomial i]
  exact poissonQ1CellPolynomial_ae_eq mesh trial i

private theorem glued_nodalData :
    EqOn (mesh.glued nodalData) nodalData (closure (domain : Set V)) := by
  intro x hx
  rw [mesh.toPoissonRectanglePartition.closure_eq_iUnion_closedCells] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have hpoly := (trial_polynomial_on_closure i) hi
  rw [mesh.glued_on_cell nodalData i hi, ← hpoly, trial_polynomial]
  have hcoord := square_closure_x i hi
  cases i
  · simp [cellPolynomial, PoissonQ1CellPolynomial.eval, Chapter06.rectangularQ1,
      nodalData, max_eq_left hcoord]
  · simp [cellPolynomial, PoissonQ1CellPolynomial.eval, Chapter06.rectangularQ1,
      nodalData, max_eq_right hcoord]

/-- The actual Dirichlet datum is the restriction of $\max(0,x)y$ to the exterior. -/
theorem dirichletData_ae_eq : (dirichletData : V → ℝ) =ᵐ[(σ).restrict Γ] nodalData := by
  let tr := mesh.triangulation.traceFamily interiorEdges
  have hglued : (tr.traceL 2 ENNReal.ofNat_ne_top (trial : H) : V → ℝ)
      =ᵐ[(σ).restrict Γ] mesh.glued nodalData :=
    (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ (mesh.fn_q1Interp nodalData)
      (mesh.continuousOn_glued nodalData)).filter_mono (ae_mono Measure.restrict_le_self)
  exact (poissonBoundaryTrace_ae_eq tr Γ trial).trans (hglued.trans
    ((ae_restrict_mem (mesh.measurableSet_essentialSides essential)).mono fun x hx => by
      rw [essential_eq_frontier] at hx
      exact glued_nodalData (frontier_subset_closure hx)))

private def rightNormal : V :=
  let s := (refinement.side rightSide).val
  edgeNormal (s.1.val s.2) (s.1.val (s.2 + 1)) (s.1.val (s.2 + 2))

private theorem rightNormal_explicit : rightNormal = (WithLp.toLp 2 ![-1, 0] : V) := by
  change edgeNormal ((mesh.cells true).vertex 3) ((mesh.cells true).vertex 0)
    ((mesh.cells true).vertex 1) = _
  have h₀ : (mesh.cells true).vertex 3 = upper := congrArg Prod.snd right_endpoints
  have h₁ : (mesh.cells true).vertex 0 = lower := congrArg Prod.fst right_endpoints
  let third : V := WithLp.toLp 2 ![1, -(1 / 2)]
  have h₂ : (mesh.cells true).vertex 1 = third := by
    ext k
    fin_cases k <;> norm_num [square_vertex_coord, third]
  have hperp : perp (lower - upper) = (WithLp.toLp 2 ![-1, 0] : V) := by
    ext k
    fin_cases k <;> norm_num [lower, upper, PiLp.sub_apply]
  have hsub : lower - upper = (-1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext k
    fin_cases k <;>
      norm_num [lower, upper, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single]
  have hl : ‖lower - upper‖ = 1 := by
    rw [hsub, norm_smul]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hsign : ⟪perp (lower - upper), third - upper⟫_ℝ < 0 := by
    rw [hperp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num [third, upper, PiLp.sub_apply]
  rw [h₀, h₁, h₂, edgeNormal, ite_eq_left hsign, hperp, hl, inv_one, one_smul]

private def jumpFactor : ℝ := rightNormal 0 / 2

private theorem jumpFactor_eq : jumpFactor = -(1 / 2) := by
  norm_num [jumpFactor, rightNormal_explicit]

private theorem left_flux (x : V) :
    poissonRectangleOutwardFlux mesh refinement trial leftSide x = 0 := by
  let s := (refinement.side leftSide).val
  let n := edgeNormal (s.1.val s.2) (s.1.val (s.2 + 1)) (s.1.val (s.2 + 2))
  let q := poissonQ1CellPolynomial mesh trial false
  change n 0 * (q.horizontal + q.mixed * x 1) +
    n 1 * (q.vertical + q.mixed * x 0) = 0
  simp [q, trial_polynomial, cellPolynomial]

private theorem right_flux (x : V) :
    poissonRectangleOutwardFlux mesh refinement trial rightSide x = rightNormal 0 * x 1 := by
  let n := rightNormal
  let q := poissonQ1CellPolynomial mesh trial true
  change n 0 * (q.horizontal + q.mixed * x 1) +
    n 1 * (q.vertical + q.mixed * x 0) = _
  rw [show n = rightNormal from rfl, rightNormal_explicit]
  norm_num [q, trial_polynomial, cellPolynomial, rightNormal_explicit]

private abbrev residual (e : Bool × Fin 4) : V → ℝ :=
  poissonRectangleEdgeResidual mesh refinement Γ 0 trial e

private theorem left_residual (x : V) : residual leftSide x = jumpFactor * x 1 := by
  obtain ⟨h, hp⟩ := left_partner
  unfold residual
  rw [poissonRectangleEdgeResidual, dite_eq_right h, hp, left_flux, right_flux]
  unfold jumpFactor
  ring

private theorem right_residual (x : V) : residual rightSide x = jumpFactor * x 1 := by
  obtain ⟨h, hp⟩ := right_partner
  unfold residual
  rw [poissonRectangleEdgeResidual, dite_eq_right h, hp, left_flux, right_flux]
  unfold jumpFactor
  ring

/-- Each oriented incidence uses the same physical half-jump $-y/2$. -/
theorem interface_half_jump (x : V) :
    poissonRectangleEdgeResidual mesh refinement Γ 0 trial leftSide x = -(1 / 2) * x 1 ∧
    poissonRectangleEdgeResidual mesh refinement Γ 0 trial rightSide x = -(1 / 2) * x 1 := by
  change residual leftSide x = _ ∧ residual rightSide x = _
  rw [left_residual, right_residual, jumpFactor_eq]
  exact ⟨rfl, rfl⟩

private theorem exterior_residual (e : Bool × Fin 4)
    (he : poissonRectangleIsBoundarySide mesh refinement e) (x : V) :
    residual e x = 0 := by
  unfold residual
  rw [poissonRectangleEdgeResidual, dite_eq_left he, essential_eq_frontier, sdiff_self]
  simp


private theorem interface_measure (e : Bool × Fin 4)
    (he : poissonRectangleSideEndpoints mesh e = (lower, upper)) :
    λ[e] = edgeMeasure lower upper := by
  change edgeMeasure (poissonRectangleSideEndpoints mesh e).1
    (poissonRectangleSideEndpoints mesh e).2 = _
  rw [he]

private theorem interface_integral (g : ℝ → ℝ) (hg : Continuous g)
    (e : Bool × Fin 4) (he : poissonRectangleSideEndpoints mesh e = (lower, upper)) :
    (∫ x, g (x 1) ∂λ[e]) = ∫ y in Ioo (-(1 / 2) : ℝ) (1 / 2), g y := by
  rw [interface_measure e he]
  exact integral_verticalEdge_eq (c := -(1 / 2)) (d := 1 / 2) (e := 0) (by norm_num)
    (hg.comp (proj 1).continuous)

private def midpointFactor (y : ℝ) : ℝ := 1 - 4 * y ^ 2

private theorem interface_bubble_ae (e : Bool × Fin 4)
    (he : poissonRectangleSideEndpoints mesh e = (lower, upper)) :
    poissonRectangleBubble (mesh.cells e.1) (some e.2) =ᵐ[λ[e]]
      (fun x => midpointFactor (x 1)) := by
  rw [interface_measure e he]
  filter_upwards [ae_mem_segment lower upper] with x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have h := poissonRectangleBubble_on_side (mesh.cells e.1) (some e.2) e.2 t
  rw [ite_eq_left rfl] at h
  change poissonRectangleBubble (mesh.cells e.1) (some e.2)
    (AffineMap.lineMap (poissonRectangleSideEndpoints mesh e).1
      (poissonRectangleSideEndpoints mesh e).2 t) = _ at h
  rw [he] at h
  rw [h, interface_lineMap]
  change 4 * t * (1 - t) = 1 - 4 * (t - 1 / 2) ^ 2
  ring

private theorem integral_centered_interval_eq_sub {f F : ℝ → ℝ}
    (hc : Continuous f) (hd : ∀ y, HasDerivAt F (f y) y) :
    (∫ y in Ioo (-(1 / 2) : ℝ) (1 / 2), f y) = F (1 / 2) - F (-(1 / 2)) := by
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hc.intervalIntegrable _ _)

private theorem midpoint_integral (c : ℝ) :
    (∫ y in Ioo (-(1 / 2) : ℝ) (1 / 2), c * y * midpointFactor y) = 0 := by
  let F (y : ℝ) := c * (y ^ 2 / 2 - y ^ 4)
  have hd (y : ℝ) : HasDerivAt F (c * y * midpointFactor y) y := by
    apply ((((hasDerivAt_pow 2 y).div_const 2).sub
      (hasDerivAt_pow 4 y)).const_mul c).congr_deriv
    simp only [midpointFactor]
    push_cast
    ring
  rw [integral_centered_interval_eq_sub (by unfold midpointFactor; fun_prop) hd]
  norm_num [F]

private theorem odd_lift_integral (c : ℝ) :
    (∫ y in Ioo (-(1 / 2) : ℝ) (1 / 2), c * y * (y * midpointFactor y)) = c / 30 := by
  let F (y : ℝ) := c * (y ^ 3 / 3 - (4 / 5) * y ^ 5)
  have hd (y : ℝ) : HasDerivAt F (c * y * (y * midpointFactor y)) y := by
    apply ((((hasDerivAt_pow 3 y).div_const 3).sub
      ((hasDerivAt_pow 5 y).const_mul (4 / 5))).const_mul c).congr_deriv
    simp only [midpointFactor]
    push_cast
    ring
  rw [integral_centered_interval_eq_sub (by unfold midpointFactor; fun_prop) hd]
  norm_num [F]
  ring

private theorem interface_midpoint_moment (e : Bool × Fin 4)
    (he : poissonRectangleSideEndpoints mesh e = (lower, upper))
    (hr : ∀ x, residual e x = jumpFactor * x 1) :
    poissonRectangleEdgeMoment mesh refinement essential 0 trial e = 0 := by
  unfold poissonRectangleEdgeMoment
  have hr' : residual e =ᵐ[λ[e]] fun x => jumpFactor * x 1 :=
    Filter.Eventually.of_forall hr
  calc
    _ = (∫ x, (fun y => jumpFactor * y * midpointFactor y) (x 1) ∂λ[e]) :=
      integral_congr_ae (hr'.mul (interface_bubble_ae e he))
    _ = _ := by
      exact (interface_integral (fun y => jumpFactor * y * midpointFactor y)
        (by unfold midpointFactor; fun_prop) e he).trans (midpoint_integral jumpFactor)

/-- Every active midpoint moment vanishes by oddness of the interface flux. -/
theorem midpoint_moments_zero (e : Bool × Fin 4) :
    poissonRectangleEdgeMoment mesh refinement essential 0 trial e = 0 := by
  by_cases hl : e = leftSide
  · subst e
    exact interface_midpoint_moment leftSide left_endpoints left_residual
  by_cases hr : e = rightSide
  · subst e
    exact interface_midpoint_moment rightSide right_endpoints right_residual
  simp only [poissonRectangleEdgeMoment, exterior_residual e (isBoundarySide_of_ne e hl hr),
    zero_mul, integral_zero]

private theorem cell_residual_zero (i : Bool) : poissonRectangleCellResidual mesh 0 i = 0 := by
  unfold poissonRectangleCellResidual
  exact ContinuousLinearMap.map_zero _

private theorem residual_mean_zero (i : Bool) : poissonRectangleResidualMean mesh 0 i = 0 := by
  rw [poissonRectangleResidualMean, cell_residual_zero, Chapter06.elementResidualMean]
  exact (average_congr (Lp.coeFn_zero ℝ 2 _)).trans (average_zero _)

/-- The zero source has zero consistency error on both cells. -/
theorem volume_oscillation_zero (i : Bool) : poissonRectangleResidualOscillation mesh 0 i = 0 :=
  remark_1_25 mesh 0 i ((Lp.coeFn_zero ℝ 2 _).filter_mono
    (ae_mono (Measure.restrict_mono (mesh.cell_le i) le_rfl)))

private theorem correction_load_zero (i : Bool) :
    poissonRectangleBubbleLoad mesh essential refinement 0 0 trial i = 0 := by
  classical
  ext v
  have h := poissonRectangleBubbleLoad_bound_by_moments mesh refinement essential 0 0 trial i v
  simp only [residual_mean_zero, abs_zero, mul_zero, midpoint_moments_zero, ite_self,
    Finset.sum_const_zero, add_zero, abs_nonpos_iff] at h
  exact h

/-- The unique correction in (1.94) is zero in each cell. -/
theorem corrections_zero (i : Bool) :
    poissonRectangleBubbleCorrection mesh essential refinement 0 0 trial i = 0 := by
  have h := existsUnique_poissonRectangleBubbleCorrection mesh refinement essential 0 trial i 0
  have h0 : IsPoissonRectangleBubbleCorrection mesh essential refinement 0 0 trial i 0 := by
    intro v
    rw [correction_load_zero]
    simp
  exact h.unique h.exists.choose_spec h0

/-- Both local energy indicators in (1.95) are zero. -/
theorem estimators_zero (i : Bool) :
    poissonBubbleEstimator mesh essential refinement 0 0 trial i = 0 := by
  rw [poissonBubbleEstimator, corrections_zero]
  change gradNorm (0 : SobolevEuclidean 2 1 2 (mesh.cells i).cell) = 0
  simpa only [zero_smul, abs_zero, zero_mul] using
    gradNorm_smul 0 (0 : SobolevEuclidean 2 1 2 (mesh.cells i).cell)


private theorem exterior_endpoints_ne (e : Bool × Fin 4)
    (he : poissonRectangleIsBoundarySide mesh refinement e) :
    poissonRectangleSideEndpoints mesh e ≠ poissonRectangleSideEndpoints mesh leftSide := by
  intro h
  rcases poissonRectangleSide_eq_or_partner_of_endpoints mesh refinement leftSide e h.symm with
    rfl | ⟨hi, hpartner⟩
  · obtain ⟨hleft, _⟩ := left_partner
    exact hleft he
  · rw [hpartner] at he
    exact poissonRectanglePartner_not_boundary mesh refinement leftSide hi he

private theorem traceD_eq_zero_of_rep (v : H) {F : V → ℝ}
    (hF : ContinuousOn F (closure (domain : Set V)))
    (hv : fn v =ᵐ[volume.restrict (domain : Set V)] F)
    (hz : EqOn F 0 Γ) : traceD v = 0 := by
  let tr := mesh.triangulation.traceFamily interiorEdges
  have ht : (tr.traceL 2 ENNReal.ofNat_ne_top v : V → ℝ) =ᵐ[(σ).restrict Γ] F :=
    (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top v F hv hF).filter_mono
      (ae_mono Measure.restrict_le_self)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (poissonBoundaryTrace_ae_eq tr Γ v).trans (ht.trans
    ((ae_restrict_mem (mesh.measurableSet_essentialSides essential)).mono fun x hx => hz hx))

private theorem odd_lift_pairing (v : H) {F : V → ℝ}
    (hF : ContinuousOn F (closure (domain : Set V)))
    (hv : fn v =ᵐ[volume.restrict (domain : Set V)] F)
    (hs : ∀ f : Bool × Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
      let x := AffineMap.lineMap (poissonRectangleSideEndpoints mesh f).1
        (poissonRectangleSideEndpoints mesh f).2 t
      F x = if poissonRectangleSideEndpoints mesh f = poissonRectangleSideEndpoints mesh leftSide
        then (0 + (proj 1 : V →L[ℝ] ℝ) x) * (4 * t * (1 - t)) else 0)
    (e : Bool × Fin 4) (he : poissonRectangleSideEndpoints mesh e = (lower, upper))
    (hr : ∀ x, residual e x = jumpFactor * x 1) :
    (∫ x, residual e x * poissonRectangleSideTrace mesh refinement e v x ∂λ[e]) =
      jumpFactor / 30 := by
  have hside := poissonRectangleSideTrace_of_representative mesh refinement e v hF hv
  have hφ : F =ᵐ[λ[e]] fun x => x 1 * midpointFactor (x 1) := by
    rw [interface_measure e he]
    filter_upwards [ae_mem_segment lower upper] with x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h := hs e t ht
    dsimp only at h
    rw [ite_eq_left (he.trans left_endpoints.symm)] at h
    rw [he, interface_lineMap] at h
    rw [interface_lineMap, h]
    change (0 + (t - 1 / 2)) * (4 * t * (1 - t)) =
      (t - 1 / 2) * (1 - 4 * (t - 1 / 2) ^ 2)
    ring
  have hr' : residual e =ᵐ[λ[e]] fun x => jumpFactor * x 1 :=
    Filter.Eventually.of_forall hr
  calc
    _ = (∫ x, (fun y => jumpFactor * y * (y * midpointFactor y)) (x 1) ∂λ[e]) :=
      integral_congr_ae (hr'.mul (hside.trans hφ))
    _ = _ := by
      exact (interface_integral (fun y => jumpFactor * y * (y * midpointFactor y))
        (by unfold midpointFactor; fun_prop) e he).trans (odd_lift_integral jumpFactor)

/-- An affine multiple of the shared midpoint bubble is an admissible
homogeneous weak test and detects the interior jump missed by (1.97). -/
theorem odd_test_residual_action :
    ∃ v : poissonHomogeneousTraceSpace domain traceD,
      poissonRectangleResidualAction mesh refinement Γ 0 0 trial v = 1 / 30 := by
  classical
  obtain ⟨v, F, hF, hv, hs, _, _⟩ :=
    exists_poissonRectangleAffineEdgeBubbleLift mesh refinement leftSide 0 (proj 1)
  have hz : EqOn F 0 Γ := by
    intro x hx
    obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hx
    change x ∈ segment ℝ (poissonRectangleSideEndpoints mesh e).1
      (poissonRectangleSideEndpoints mesh e).2 at hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact (hs e t ht).trans
      (ite_eq_right (exterior_endpoints_ne e ((mem_essential e).mp he)))
  let w : poissonHomogeneousTraceSpace domain traceD := ⟨v, traceD_eq_zero_of_rep v hF hv hz⟩
  refine ⟨w, ?_⟩
  change poissonRectangleResidualAction mesh refinement Γ 0 0 trial v = 1 / 30
  let pairing (i : Bool) (a : Fin 4) :=
    ∫ x, residual (i, a) x * poissonRectangleSideTrace mesh refinement (i, a) v x ∂λ[(i, a)]
  have hL : pairing false 1 = jumpFactor / 30 :=
    odd_lift_pairing v hF hv hs leftSide left_endpoints left_residual
  have hR : pairing true 3 = jumpFactor / 30 :=
    odd_lift_pairing v hF hv hs rightSide right_endpoints right_residual
  have hExt (i : Bool) (a : Fin 4) (hl : (i, a) ≠ leftSide) (hr : (i, a) ≠ rightSide) :
      pairing i a = 0 := by
    simp only [pairing, exterior_residual (i, a) (isBoundarySide_of_ne (i, a) hl hr),
      zero_mul, integral_zero]
  have hcell (i : Bool) : ∑ a : Fin 4, pairing i a = jumpFactor / 30 := by
    cases i
    · rw [Finset.sum_eq_single 1, hL]
      · intro a _ ha
        exact hExt false a (fun h => ha (congrArg Prod.snd h))
          (by intro h; cases congrArg Prod.fst h)
      · simp
    · rw [Finset.sum_eq_single 3, hR]
      · intro a _ ha
        exact hExt true a (by intro h; cases congrArg Prod.fst h)
          (fun h => ha (congrArg Prod.snd h))
      · simp
  unfold poissonRectangleResidualAction
  simp only [cell_residual_zero, inner_zero_left, zero_sub]
  change (∑ i : Bool, -(∑ a : Fin 4, pairing i a)) = 1 / 30
  norm_num [hcell, Finset.sum_const, show (Finset.univ : Finset Bool).card = 2 by decide,
    nsmul_eq_mul, jumpFactor_eq]

private theorem essential_measure_ne_zero : (σ) Γ ≠ 0 := by
  let e : Bool × Fin 4 := (false, 0)
  have he : e ∈ essential := bottom_mem_essential false
  have hle : λ[e] ≤ (σ) := by
    rw [← poissonRectangleSideMeasure_eq_triangleEdge mesh refinement e]
    exact mesh.triangulation.edgeMeasure_le_boundaryMeasure ((mem_essential e).mp he)
  have hAE : ∀ᵐ x ∂λ[e], x ∈ Γ :=
    (ae_mem_segment (poissonRectangleSideEndpoints mesh e).1
      (poissonRectangleSideEndpoints mesh e).2).mono
        fun x hx => Set.mem_iUnion₂.mpr ⟨e, he, hx⟩
  have hrestrict : λ[e] ≤ (σ).restrict Γ :=
    (Measure.restrict_eq_self_of_ae_mem hAE).ge.trans (Measure.restrict_mono le_rfl hle)
  intro hz
  have hb := hrestrict univ
  rw [Measure.restrict_apply_univ, hz] at hb
  have hpos := poissonRectangleSideMeasure_real_pos mesh e
  rw [measureReal_def, nonpos_iff_eq_zero.mp hb, ENNReal.toReal_zero] at hpos
  exact (lt_irrefl _ hpos)

/-- The weak harmonic solution exists for the prescribed Dirichlet data. -/
theorem weak_solution_exists :
    ∃ u : H, isWeakPoissonSolution domain traceD traceN dirichletData 0 0 u := by
  obtain ⟨u, hu, _⟩ := weakPoisson_existsUnique
    (mesh.triangulation.traceFamily interiorEdges)
    (mesh.measurableSet_essentialSides essential) essential_measure_ne_zero
    domain_convex.isPreconnected mesh.triangulation.isCompactEmbedding_fnL
    dirichletData 0 0 trial rfl
  refine ⟨u, hu.1, ?_⟩
  intro v
  simpa only [poissonWeakLoad_apply, Elliptic.load_apply_inner, inner_zero_left, add_zero] using
    hu.2 v

private theorem energy_error_pos {u : H}
    (hu : isWeakPoissonSolution domain traceD traceN dirichletData 0 0 u) :
    0 < gradNorm (u - (trial : H)) := by
  obtain ⟨v, hv⟩ := odd_test_residual_action
  have he := poissonRectangularResidualLocalization mesh refinement interiorEdges
    (mesh.measurableSet_essentialSides essential) 0 0 hu trial v
  have hb := Elliptic.abs_dirichletForm_le domain (u - (trial : H)) v
  by_contra! hn
  have hz := le_antisymm hn (gradNorm_nonneg _)
  rw [hz, zero_mul, abs_nonpos_iff] at hb
  rw [he, hv] at hb
  norm_num at hb

/-- **Counterexample to Theorem 1.24 (1.101)** of [elman2014finite] for the
midpoint correction space (1.97). The two unit squares carry the conforming
Galerkin trial with pieces $0$ and $xy$. Its full Dirichlet trace is
prescribed exactly. All local corrections and cell oscillations vanish.
The odd edge test gives strictly positive weak-solution error energy. -/
theorem theorem_1_24_midpoint_counterexample :
    ∃ u : H,
      isWeakPoissonSolution domain traceD traceN dirichletData 0 0 u ∧
      isPoissonGalerkinSolution
        (mesh.q1TestSpace (mesh.triangulation.traceFamily interiorEdges) essential)
        (mesh.q1EssentialLift nodalData) (poissonLoad traceN 0 0) (trial : H) ∧
      Γ = frontier (domain : Set V) ∧
      (∀ i, (mesh.cells i).aspect = 1 ∧ (mesh.cells i).size = 1) ∧
      (∀ C : ℝ, C * Real.sqrt
        ((∑ i : Bool, poissonBubbleEstimator mesh essential refinement 0 0 trial i ^ 2) +
          (1 : ℝ) ^ 2 * ∑ i : Bool, poissonRectangleResidualOscillation mesh 0 i ^ 2) <
        gradNorm (u - (trial : H))) := by
  obtain ⟨u, hu⟩ := weak_solution_exists
  refine ⟨u, hu, trial_galerkin, essential_eq_frontier, square_shape, ?_⟩
  intro C
  simpa only [estimators_zero, volume_oscillation_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
    mul_zero, add_zero, Real.sqrt_zero] using energy_error_pos hu

end PoissonMidpointCounterexample

end
end ElmanSilvesterWathen.Chapter01
