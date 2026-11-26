/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1OutletGradedMesh
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1ProjectionOutlet
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleOutletStability

/-!
# A conforming Q₁ flux lift on the square with a right outlet

A horizontal velocity with a tent profile in the vertical coordinate is
bilinear on each side of its breakpoint. A whole-side matched mesh that
resolves the breakpoint reproduces the same physical Sobolev velocity,
so both its norm and its nonzero outward flux are independent of grading.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Polynomial

noncomputable section

local notation "V" => FlowSpace 2
local notation "S" => squareStokesDomain
local notation "Γ" => poiseuilleOutletᶜ
local notation "μS" => volume.restrict (S : Set V)
local notation "T" => squareStokesTraceFamily
local notation "B" => squareStokesBoundaryData

local instance squareQ1OutletMeasureFinite : IsFiniteMeasure μS :=
  squareStokesBoundaryData.isFiniteMeasure_volume_restrict

/-- Horizontal outlet lift with a vertical tent on the open right edge. -/
def squareQ1OutletProfile (x : V) : ℝ := (x 0 + 1) * (1 - |x 1|)

private theorem outletProfile_continuous : Continuous squareQ1OutletProfile := by
  unfold squareQ1OutletProfile
  fun_prop

private theorem affine_natDegree_le_one (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b : ℝ[X]).natDegree ≤ 1 := by
  have h : (Polynomial.C a * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    simpa using
      (Polynomial.natDegree_mul_le (p := Polynomial.C a) (q := (Polynomial.X : ℝ[X])))
  exact Polynomial.natDegree_add_le_of_degree_le h (by simp)

set_option maxHeartbeats 2500000 in
-- The pullback has separate degree-one polynomial factors in the two coordinates.
private theorem interpolate_affine_product (C : PoissonRectangle) (a b : ℝ) :
    C.interpolate (fun x : V => (x 0 + 1) * (a * x 1 + b)) =
      (fun x : V => (x 0 + 1) * (a * x 1 + b)) := by
  let p₀ : ℝ[X] := Polynomial.C (C.width / 2) * Polynomial.X + Polynomial.C (C.center 0 + 1)
  let p₁ : ℝ[X] := Polynomial.C (a * (C.height / 2)) * Polynomial.X +
    Polynomial.C (a * C.center 1 + b)
  let p : Fin 2 → ℝ[X] := ![p₀, p₁]
  have hdegree (i : Fin 2) : (p i).degree < (Fintype.card (Fin 2) : ℕ) := by
    have hd (s t : ℝ) : (Polynomial.C s * Polynomial.X + Polynomial.C t).degree <
        ((Fintype.card (Fin 2) : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_le_of_natDegree_le (affine_natDegree_le_one s t)).trans_lt (by norm_num)
    fin_cases i
    · exact hd _ _
    · exact hd _ _
  let f : V → ℝ := fun x => (x 0 + 1) * (a * x 1 + b)
  have hp : C.pullback f = fun x : V => ∏ i, (p i).eval (x i) := by
    funext x
    simp only [PoissonRectangle.pullback, f, PiLp.add_apply, PoissonRectangle.linearPart_apply,
      Fin.prod_univ_two]
    change _ = p₀.eval (x 0) * p₁.eval (x 1)
    simp only [p₀, p₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hmem : (fun z : Fin 2 → ℝ => ∏ i, (p i).eval (z i)) ∈
      TensorLagrange.space ℝ (Fin 2) (Fintype.card (Fin 2)) :=
    Submodule.subset_span ⟨p, hdegree, rfl⟩
  have hi := TensorLagrange.nodalInterp_eq q1Axis_injective hmem
  funext x
  let ξ := C.linearPart.symm (x - C.center)
  change poissonReferenceTensor q1Axis (C.pullback f) ξ = f x
  rw [hp]
  change nodalInterp (TensorLagrange.node q1Axis) (TensorLagrange.shape q1Axis)
    (fun z : Fin 2 → ℝ => ∏ i, (p i).eval (z i)) (WithLp.ofLp ξ) = _
  rw [congrFun hi (WithLp.ofLp ξ), ← congrFun hp ξ]
  simp [ξ, PoissonRectangle.pullback]

private theorem interpolate_outletProfile (C : PoissonRectangle)
    (hs : C.coordUpper 1 ≤ 0 ∨ 0 ≤ C.coordLower 1) :
    EqOn (C.interpolate squareQ1OutletProfile) squareQ1OutletProfile
      (closure (C.cell : Set V)) := by
  rcases hs with hleft | hright
  · let f : V → ℝ := fun x => (x 0 + 1) * (1 * x 1 + 1)
    have hf : EqOn squareQ1OutletProfile f (closure (C.cell : Set V)) := by
      intro x hx
      have hy := ((C.mem_closure_cell_iff_coords x).mp hx 1).2.trans hleft
      simp [squareQ1OutletProfile, f, abs_of_nonpos hy, sub_neg_eq_add, add_comm (x 1) 1]
    rw [C.interpolate_congr_vertices (fun j => hf (C.vertex_mem_closure_cell j)),
      show C.interpolate f = f from interpolate_affine_product C 1 1]
    exact hf.symm
  · let f : V → ℝ := fun x => (x 0 + 1) * ((-1) * x 1 + 1)
    have hf : EqOn squareQ1OutletProfile f (closure (C.cell : Set V)) := by
      intro x hx
      have hy := hright.trans ((C.mem_closure_cell_iff_coords x).mp hx 1).1
      simp [squareQ1OutletProfile, f, abs_of_nonneg hy, sub_eq_add_neg, add_comm (-(x 1)) 1]
    rw [C.interpolate_congr_vertices (fun j => hf (C.vertex_mem_closure_cell j)),
      show C.interpolate f = f from interpolate_affine_product C (-1) 1]
    exact hf.symm

private theorem outletProfile_fn_q1Interp {I : Type*} (M : PoissonRectangleQ1Mesh S I)
    (hs : ∀ i, (M.cells i).coordUpper 1 ≤ 0 ∨ 0 ≤ (M.cells i).coordLower 1) :
    fn (M.q1Interp squareQ1OutletProfile) =ᵐ[μS] squareQ1OutletProfile := by
  refine (M.fn_q1Interp _).trans ?_
  filter_upwards [ae_restrict_mem squareStokesDomain.isOpen.measurableSet] with x hx
  obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.subset_iUnion_closedK hx)
  have hcell := M.triangle_in_cell t ht
  rw [M.glued_on_cell _ (M.owner t) hcell]
  exact interpolate_outletProfile (M.cells (M.owner t)) (hs (M.owner t)) hcell

private theorem outletProfile_zero_on_essential {x : V}
    (hx : x ∈ frontier (S : Set V)) (he : x ∈ Γ) :
    squareQ1OutletProfile x = 0 := by
  rw [squareStokesDomain.isOpen.frontier_eq] at hx
  have hbox := (mem_closure_squareDomain_iff x).mp hx.1
  by_cases hl : x 0 = -1
  · norm_num [squareQ1OutletProfile, hl]
  by_cases hb : x 1 = -1
  · norm_num [squareQ1OutletProfile, hb]
  by_cases ht : x 1 = 1
  · norm_num [squareQ1OutletProfile, ht]
  have hy : x 1 ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hbox.2.1 (fun h => hb h.symm), lt_of_le_of_ne hbox.2.2 ht⟩
  have hr : x 0 = 1 := by
    by_contra hn
    exact hx.2 ⟨⟨lt_of_le_of_ne hbox.1.1 (fun h => hl h.symm), lt_of_le_of_ne hbox.1.2 hn⟩, hy⟩
  exact False.elim (he ⟨hr, hy⟩)

private theorem measurable_outlet : MeasurableSet poiseuilleOutlet := by
  have hright : MeasurableSet {x : V | x 0 = 1} :=
    measurableSet_eq_fun (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const
  have hvert : MeasurableSet {x : V | x 1 ∈ Ioo (-1 : ℝ) 1} :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurableSet_Ioo
  exact hright.inter hvert

private theorem outletProfile_trace_zero {u : SobolevEuclidean 2 1 2 S}
    (hu : fn u =ᵐ[μS] squareQ1OutletProfile) :
    poissonBoundaryTrace T Γ u = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine (poissonBoundaryTrace_ae_eq T Γ u).trans ?_
  have htrace := squareStokesTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top u
    squareQ1OutletProfile hu outletProfile_continuous.continuousOn
  refine Filter.EventuallyEq.trans (ae_restrict_of_ae htrace) ?_
  filter_upwards [ae_restrict_of_ae squareStokesBoundaryData.ae_mem_frontier,
    ae_restrict_mem measurable_outlet.compl] with x hx hΓ
  exact outletProfile_zero_on_essential hx hΓ

set_option maxHeartbeats 3300000 in
-- The boundary normal and trace are evaluated in their physical arclength measure.
private theorem outletProfile_outwardFlux_pos {u : SobolevEuclidean 2 1 2 S}
    (hu : fn u =ᵐ[μS] squareQ1OutletProfile) :
    0 < stokesBoundaryFlux S B T (PiLp.single 2 (0 : Fin 2) u) := by
  let v : StokesVelocity S := PiLp.single 2 (0 : Fin 2) u
  let data := squareStokesBoundaryData
  let tr := squareStokesTraceFamily
  let g : V → ℝ := fun x => squareQ1OutletProfile x * data.ν x 0
  let t := tr.traceL 2 ENNReal.ofNat_ne_top u
  have hT : (fun x => t x * data.ν x 0) =ᵐ[data.σ] g :=
    (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u squareQ1OutletProfile hu
      outletProfile_continuous.continuousOn).mono fun x hx => congrArg (· * data.ν x 0) hx
  have hz : (∫ x, (tr.traceL 2 ENNReal.ofNat_ne_top (v 1) : V → ℝ) x *
      data.ν x 1 ∂data.σ) = 0 := by
    rw [show v 1 = 0 from PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0) u, map_zero]
    calc
      _ = ∫ _x : V, (0 : ℝ) ∂data.σ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 data.σ] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      _ = 0 := integral_zero _ _
  have hv0 : v 0 = u := by
    change (PiLp.single 2 (0 : Fin 2) u : StokesVelocity S) 0 = u
    rw [PiLp.single_eq_same]
  have he : stokesBoundaryFlux S B T v = ∫ x, g x ∂data.σ := by
    rw [stokesBoundaryFlux, Fin.sum_univ_two, hz, add_zero, hv0]
    exact integral_congr_ae hT
  change 0 < stokesBoundaryFlux S B T v
  rw [he]
  let : IsFiniteMeasure data.σ := data.isFiniteMeasure
  have hi : Integrable g data.σ := (data.integrable_mul_ν_apply
    ((Lp.memLp t).integrable (by norm_num)) 0).congr hT
  have hpos {x : V} (hx : x ∈ poiseuilleOutlet) : 0 < g x := by
    have hnormal : data.ν x 0 = 1 := by
      change squareStokesNormal x 0 = 1
      rw [squareStokesNormal_eq_poiseuilleOutlet hx]
      simp [poiseuilleData, EuclideanSpace.single]
    have hy : |x 1| < 1 := abs_lt.mpr hx.2
    dsimp only [g, squareQ1OutletProfile]
    rw [hnormal, mul_one, hx.1]
    exact mul_pos (by norm_num) (sub_pos.mpr hy)
  have hnonneg : 0 ≤ᵐ[data.σ] g := by
    filter_upwards [data.ae_mem_frontier] with x hx
    by_cases ho : x ∈ poiseuilleOutlet
    · exact (hpos ho).le
    · simp [g, outletProfile_zero_on_essential hx ho]
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hi).2
  exact poiseuille_outlet_pos.trans_le (measure_mono fun _ hx => (hpos hx).ne')

set_option maxHeartbeats 4200000 in
-- All nodal interpolants represent the same physical H¹ class.
/-- Every mesh in the family contains the same conforming outlet lift
when its rows resolve the horizontal line through the tent breakpoint. -/
theorem squareQ1Outlet_exists_uniform_nodalLift
    {ι : ℕ → Type*} (M : ∀ k, PoissonRectangleQ1Mesh S (ι k))
    (hs : ∀ k i, ((M k).cells i).coordUpper 1 ≤ 0 ∨ 0 ≤ ((M k).cells i).coordLower 1) :
    ∃ w : StokesVelocity S, 0 < stokesBoundaryFlux S B T w ∧
      ∀ k, w ∈ stokesRectangleQ1MixedTestSpace (M k) T Γ ∧
        w = PiLp.single 2 (0 : Fin 2) ((M k).q1Interp squareQ1OutletProfile) := by
  let u := (M 0).q1Interp squareQ1OutletProfile
  have hu := outletProfile_fn_q1Interp (M 0) (hs 0)
  let v : StokesVelocity S := PiLp.single 2 (0 : Fin 2) u
  have hz : stokesBoundaryTrace S T Γ v = 0 := by
    apply PiLp.ext
    intro a
    rw [stokesBoundaryTrace_apply, PiLp.zero_apply]
    fin_cases a
    · change poissonBoundaryTrace T Γ ((PiLp.single 2 (0 : Fin 2) u : StokesVelocity S) 0) = 0
      rw [PiLp.single_eq_same]
      exact outletProfile_trace_zero hu
    · change poissonBoundaryTrace T Γ (v 1) = 0
      rw [show v 1 = 0 from PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0) u, map_zero]
  refine ⟨v, outletProfile_outwardFlux_pos hu, fun k => ?_⟩
  have huM : u = (M k).q1Interp squareQ1OutletProfile :=
    ext_of_fn_ae_eq (hu.trans (outletProfile_fn_q1Interp (M k) (hs k)).symm)
  have hvM : v = PiLp.single 2 (0 : Fin 2) ((M k).q1Interp squareQ1OutletProfile) :=
    congrArg (PiLp.single 2 (0 : Fin 2)) huM
  refine ⟨⟨fun a => ?_, hz⟩, hvM⟩
  change v a ∈ (M k).q1Space
  rw [show v = PiLp.single 2 (0 : Fin 2) ((M k).q1Interp squareQ1OutletProfile) from hvM]
  fin_cases a
  · change (PiLp.single 2 (0 : Fin 2) ((M k).q1Interp squareQ1OutletProfile) :
      StokesVelocity S) 0 ∈ (M k).q1Space
    rw [PiLp.single_eq_same]
    exact (M k).q1Interp_mem _
  · change (PiLp.single 2 (0 : Fin 2) ((M k).q1Interp squareQ1OutletProfile) :
      StokesVelocity S) 1 ∈ (M k).q1Space
    rw [PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0)]
    exact Submodule.zero_mem _

private theorem outletSquare_convex : Convex ℝ (S : Set V) :=
  ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

private theorem outletSquare_contains_ball : Metric.ball (0 : V) 1 ⊆ (S : Set V) := by
  intro x hx
  have hn := Metric.mem_ball.mp hx
  rw [dist_zero_right] at hn
  have h (i : Fin 2) : |x i| < 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans_lt hn
  exact ⟨abs_lt.mp (h 0), abs_lt.mp (h 1)⟩

private theorem outletSquare_regularOpen : interior (closure (S : Set V)) = (S : Set V) := by
  rw [outletSquare_convex.interior_closure_eq_interior_of_nonempty_interior,
    squareStokesDomain.isOpen.interior_eq]
  rw [squareStokesDomain.isOpen.interior_eq]
  exact ⟨0, outletSquare_contains_ball (Metric.mem_ball_self zero_lt_one)⟩

set_option maxHeartbeats 4500000 in
-- The divergence lift and coercivity use the ambient square Sobolev spaces.
/-- Projection-stabilized Q₁–Q₁ is uniformly B-stable on the full
pressure space for an entire right outlet. The aspects are uniformly
bounded and every mesh resolves the horizontal tent breakpoint. -/
theorem squareQ1Outlet_projection_bStable
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (M : ∀ k, PoissonRectangleQ1Mesh S (ι k)) (R : ∀ k, PoissonRectangleSideRefinement (M k))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ k i, ((M k).cells i).aspect ≤ ρ)
    (hs : ∀ k i, ((M k).cells i).coordUpper 1 ≤ 0 ∨ 0 ≤ ((M k).cells i).coordLower 1) :
    let X (k : ℕ) := stokesRectangleQ1MixedTestSpace (M k) T Γ
    let Q (k : ℕ) := stokesRectangleQ1PressureSpace (M k)
    ∃ γ > 0, ∀ k (z : StokesDiscretePair S (X k) (Q k)),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm S (X k) (Q k) -
        stokesRectanglePressureProjectionPenalty (M k) (X k) (Q k)) z‖ := by
  intro X Q
  obtain ⟨w, hw, hspace⟩ := squareQ1Outlet_exists_uniform_nodalLift M hs
  obtain ⟨α, hα, hcoer⟩ := poiseuilleOutlet_velocity_coercive
  have hb := squareStokesBoundaryData.isBounded
  obtain ⟨r, hr, hball⟩ := hb.subset_ball_lt 0 (0 : V)
  obtain ⟨L, hL, hlift⟩ := @exists_uniform_stokesDivergenceLift_starShapedBall 0 S
    squareStokesBoundaryData.isFiniteMeasure_volume_restrict hb
    0 1 zero_lt_one outletSquare_contains_ball
    (fun _ hy => outletSquare_convex.starConvex (outletSquare_contains_ball hy))
  have hdiv (q : stokesMeanZeroPressure S) : ∃ v : stokesZeroBoundaryVelocity S,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm S (q : StokesPressure S) v := by
    obtain ⟨v, hv, hn⟩ := hlift q
    refine ⟨v, hn, ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure S), stokesDivergence S v⟫_ℝ
    rw [hv]
    exact (real_inner_self_eq_norm_sq (q : StokesPressure S)).ge
  exact exists_stokesRectangleQ1Projection_mixed_bStable_of_flux M R T Γ outletSquare_regularOpen
    hρ ha hL.le hr.le hball (norm_nonneg w) hw hα hdiv hcoer
    (fun k => ⟨⟨w, (hspace k).1⟩, le_rfl, le_rfl⟩)

set_option maxHeartbeats 3200000 in
-- Specialize the family theorem to the concrete whole-side matched mesh.
/-- Full-pressure projection stability on the explicit nonuniform square
outlet grid. -/
theorem squareQ1Outlet_gradedMesh_projection_bStable :
    let X := stokesRectangleQ1MixedTestSpace squareQ1OutletGradedMesh T Γ
    let Q := stokesRectangleQ1PressureSpace squareQ1OutletGradedMesh
    ∃ γ > 0, ∀ z : StokesDiscretePair S X Q,
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm S X Q -
        stokesRectanglePressureProjectionPenalty squareQ1OutletGradedMesh X Q) z‖ := by
  intro X Q
  obtain ⟨γ, hγ, h⟩ := squareQ1Outlet_projection_bStable (ι := fun _ => Bool × Bool)
    (fun _ => squareQ1OutletGradedMesh) (fun _ => squareQ1OutletGradedRefinement)
    (ρ := 2) (by norm_num) (fun _ => squareQ1OutletGradedMesh_spec.1)
    (fun _ => squareQ1OutletGradedMesh_spec.2.1)
  exact ⟨γ, hγ, h 0⟩

end
end ElmanSilvesterWathen.Chapter03
