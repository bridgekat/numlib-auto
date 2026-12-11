/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1LocalControl
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousCenterMoments
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2SideCorrection

/-!
# Elman, Silvester and Wathen, Chapter 3: Assembled center and tangential midpoint pressure tests

This module accompanies Chapter 3 of [elman2014finite]. The physical pressure class obtained from
common Q₁ nodal data.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Matrix Set SobolevMultiIndex TopologicalSpace
open scoped Matrix InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" T "]" => volume.restrict (T : Set V)

variable {Ω : Opens V} {I : Type*} {M : PoissonRectangleQ1Mesh Ω I}
  {R : PoissonRectangleSideRefinement M}

local notation "X" => stokesRectangleQ2VelocitySpace M
local notation "E" => StokesRectangleInteriorSide M R
local notation "opp" => stokesRectangleInteriorSidePartner (M := M) (R := R)

/-- The physical pressure class obtained from common Q₁ nodal data. -/
def stokesRectQ1PressureOfData (M : PoissonRectangleQ1Mesh Ω I) (u : V → ℝ) :
    StokesPressure Ω :=
  fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume (M.q1Interp u)

private theorem centerScalar_mem_zero (j : I) :
    M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j)) ∈ SobolevEuclideanZero 2 1 2 Ω := by
  classical
  obtain ⟨u, hu, _⟩ := stokesRectDiscontinuousAssembledCellRows M j 0
  have h := u.property (0 : Fin 2)
  rw [hu 0, ite_eq_left rfl] at h
  exact h

set_option maxHeartbeats 2000000 in
-- Synthesize the membership of the assembled tensor coefficient in the Sobolev subtype.
/-- The assembled homogeneous Q₂ test at a cell center in the indicated component. -/
def stokesRectQ2Q1CenterTest (M : PoissonRectangleQ1Mesh Ω I) (j : I) (a : Fin 2) :
    stokesRectangleQ2VelocitySpace M :=
  let w := M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j))
  ⟨PiLp.single 2 a w,
    stokesRectangleQ2_single_mem a w (M.tensorInterp_mem G₂ _) (centerScalar_mem_zero j)⟩

/-- The assembled homogeneous Q₂ test directed along an interior side at its midpoint. -/
def stokesRectQ2Q1TangentialTest
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E) : X :=
  let w := M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e.val)
  ⟨PiLp.single 2 (poissonRectangleSideTangent e.val.2) w,
    stokesRectangleQ2_single_mem _ w (M.tensorInterp_mem G₂ _)
      (stokesRectSharedSideMidpoint M R hreg e.val e.property).choose_spec.1⟩

private theorem bubble_contDiff (T : PoissonRectangle) (a : Option (Fin 4)) :
    ContDiff ℝ 1 (poissonRectangleBubble T a) :=
  (referenceTensorShape_contDiff q2Axis _ 1).comp
    (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem gradient_as_fderiv (f : V → ℝ) (x : V) (a : Fin 2) :
    fderiv ℝ f x (EuclideanSpace.single a 1) = (gradient f x) a := by
  have h := inner_gradient_left (f := f) (x := x) (y := EuclideanSpace.single a (1 : ℝ))
  rw [EuclideanSpace.inner_single_right] at h
  change (1 : ℝ) * (gradient f x) a = _ at h
  simpa only [one_mul] using h.symm

set_option maxHeartbeats 2000000 in
-- Match the global and cellwise weak derivatives in the assembled pressure pairing.
private theorem pressureForm_single_eq_sum [Fintype I]
    (u : V → ℝ) (w : H[Ω]) (a : Fin 2) (F : I → V → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hw : ∀ i, fn w =ᵐ[μ[(M.cells i).cell]] F i) :
    stokesPressureForm Ω (stokesRectQ1PressureOfData M u) (PiLp.single 2 a w) =
      ∑ i, ∫ x in ((M.cells i).cell : Set V),
        (M.cells i).interpolate u x * (gradient (F i) x) a := by
  let P : StokesElementPartition Ω I :=
    ⟨fun i => (M.cells i).cell, M.cell_le, M.ae_union, M.pairwise_disjoint.aedisjoint⟩
  change ⟪stokesRectQ1PressureOfData M u, stokesDivergence Ω (PiLp.single 2 a w)⟫_ℝ = _
  rw [stokesDivergence_single, L2.inner_eq_integral_mul, P.integral_mul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  have hd := P.weakDeriv_eq_fderiv i w (hF i).contDiffOn (hw i) a
  filter_upwards [M.fn_q1Interp_on_cell u i, hd] with x hp hx
  rw [show (stokesRectQ1PressureOfData M u : V → ℝ) = fn (M.q1Interp u) from rfl,
    hp, hx, gradient_as_fderiv]

open Classical in
private theorem centerScalar_ae_cell (j i : I) :
    fn (M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j))) =ᵐ[μ[(M.cells i).cell]]
      (if i = j then poissonRectangleBubble (M.cells i) none else 0) := by
  classical
  exact (fn_restrictL (M.cell_le i) _).symm.trans (stokesRectCenterComponent_restriction M j i)

open Classical in
private theorem sideScalar_ae_cell
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E) (i : I) :
    fn (M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e.val)) =ᵐ[μ[(M.cells i).cell]]
      (if i = e.val.1 then poissonRectangleBubble (M.cells i) (some e.val.2) else
        if i = (opp e).val.1 then poissonRectangleBubble (M.cells i) (some (opp e).val.2)
        else 0) := by
  classical
  obtain ⟨F, _, _, hrep, hl, hr, hz⟩ := stokesRectSharedSideMidpoint M R hreg e.val e.property
  refine Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hrep) ?_
  filter_upwards [ae_restrict_mem (M.cells i).cell.isOpen.measurableSet] with x hx
  by_cases h₁ : i = e.val.1
  · subst i
    rw [ite_eq_left rfl]
    exact hl (subset_closure hx)
  rw [ite_eq_right h₁]
  by_cases h₂ : i = (opp e).val.1
  · subst i
    rw [ite_eq_left rfl]
    exact hr (subset_closure hx)
  rw [ite_eq_right h₂]
  exact hz i h₁ h₂ (subset_closure hx)

/-- A cell center velocity is zero on all other open cells. -/
theorem stokesRectQ2Q1CenterTest_restrict_eq_zero {i j : I} (h : i ≠ j) (a b : Fin 2) :
    poissonRectangleRestrictH1 M i ((stokesRectQ2Q1CenterTest M j a : StokesVelocity Ω) b) =
      0 := by
  classical
  change poissonRectangleRestrictH1 M i
    ((PiLp.single 2 a (M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j))) :
      StokesVelocity Ω) b) = _
  by_cases hab : b = a
  · subst b
    rw [PiLp.single_eq_same]
    apply ext_of_fn_ae_eq
    exact ((stokesRectCenterComponent_restriction M j i).trans
      (by rw [ite_eq_right h]; exact fn_zero.symm))
  · rw [PiLp.single_eq_of_ne 2 hab]
    exact (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)).map_zero

/-- A tangential midpoint velocity is zero outside the two incident rectangles. -/
theorem stokesRectQ2Q1TangentialTest_restrict_eq_zero
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E)
    {i : I} (hl : i ≠ e.val.1) (hr : i ≠ (opp e).val.1) (a : Fin 2) :
    poissonRectangleRestrictH1 M i ((stokesRectQ2Q1TangentialTest hreg e :
      StokesVelocity Ω) a) = 0 := by
  classical
  let n := poissonRectangleSideTangent e.val.2
  change poissonRectangleRestrictH1 M i
    ((PiLp.single 2 n (M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e.val)) :
      StokesVelocity Ω) a) = _
  by_cases ha : a = n
  · subst a
    rw [PiLp.single_eq_same]
    apply ext_of_fn_ae_eq
    have h := sideScalar_ae_cell hreg e i
    rw [ite_eq_right hl, ite_eq_right hr] at h
    exact (fn_restrictL (M.cell_le i) _).trans (h.trans fn_zero.symm)
  · rw [PiLp.single_eq_of_ne 2 ha]
    exact (restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le i)).map_zero

set_option maxHeartbeats 2000000 in
-- Identify the energy of the assembled velocity through its only active component.
/-- The center tests have a uniform energy bound on aspect-bounded rectangles. -/
theorem stokesRectQ2Q1CenterTest_energy [Finite I] (j : I) (a : Fin 2) :
    stokesVelocityForm Ω (stokesRectQ2Q1CenterTest M j a) (stokesRectQ2Q1CenterTest M j a) ≤
      (256 / 45) * (M.cells j).aspect := by
  change stokesVelocityForm Ω (PiLp.single 2 a _) (PiLp.single 2 a _) ≤ _
  rw [stokesVelocityForm_single, ite_eq_left rfl, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  exact stokesRectCenterComponent_gradNorm_sq_le M j

set_option maxHeartbeats 2000000 in
-- Identify the energy of the assembled velocity through its only active component.
/-- Moving a shared midpoint test in the tangent direction preserves the
scalar energy bound on the two incident rectangles. -/
theorem stokesRectQ2Q1TangentialTest_energy [Finite I]
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E) :
    stokesVelocityForm Ω (stokesRectQ2Q1TangentialTest hreg e)
      (stokesRectQ2Q1TangentialTest hreg e) ≤
        4 * ((M.cells e.val.1).aspect + (M.cells (opp e).val.1).aspect) := by
  change stokesVelocityForm Ω (PiLp.single 2 (poissonRectangleSideTangent e.val.2) _)
    (PiLp.single 2 (poissonRectangleSideTangent e.val.2) _) ≤ _
  rw [stokesVelocityForm_single, ite_eq_left rfl, Elliptic.dirichletForm_self_eq_gradNorm_sq]
  exact stokesRectSharedSideMidpoint_gradNorm_sq_le M R hreg e.val e.property

private theorem integral_gradient_zero (T : PoissonRectangle) (u : V → ℝ) (a : Fin 2) :
    (∫ x in (T.cell : Set V), T.interpolate u x * (gradient (0 : V → ℝ) x) a) = 0 := by
  simp [← gradient_as_fderiv]

set_option maxHeartbeats 2000000 in
-- Specialize the cellwise weak pairing to the assembled center support.
/-- The pressure row of a global center test equals the single-cell row
in (3.53) with the sign convention of the source. -/
theorem stokesRectQ2Q1CenterTest_row [Finite I] (u : V → ℝ) (j : I) (a : Fin 2) :
    -stokesPressureForm Ω (stokesRectQ1PressureOfData M u) (stokesRectQ2Q1CenterTest M j a) =
      (q2q1CenterPressureRows (M.cells j).width (M.cells j).height *ᵥ
        (fun k => u ((M.cells j).vertex k))) a := by
  classical
  let _ := Fintype.ofFinite I
  change -stokesPressureForm Ω (stokesRectQ1PressureOfData M u)
    (PiLp.single 2 a (M.tensorInterp G₂ (stokesRectCenterNodalData (M.cells j)))) = _
  rw [pressureForm_single_eq_sum u _ a
    (fun i => if i = j then poissonRectangleBubble (M.cells i) none else 0)
    (fun i => by split <;> first | exact bubble_contDiff _ _ | exact contDiff_const)
    (centerScalar_ae_cell j), Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
    exact congrFun (q2q1CenterPressureDivergenceRows_eq_physical (M.cells j) u) a
  · intro i _ hi
    rw [ite_eq_right hi, integral_gradient_zero]
  · simp

private theorem tangent_cell_row (T : PoissonRectangle) (e : Fin 4) (u : V → ℝ) :
    -(∫ x in (T.cell : Set V),
       T.interpolate u x * (gradient (poissonRectangleBubble T (some e)) x)
         (poissonRectangleSideTangent e)) =
      q2q1SideTransverseLength T e / 9 *
        (u (T.vertex (PoissonRectangle.edgeEnd e)) -
          u (T.vertex (PoissonRectangle.edgeStart e))) := by
  rw [q2q1Bubble_pressureDivergence_eq_gradient T (some e) (poissonRectangleSideTangent e)
    (fun f hf => by cases Option.some.inj hf; rfl) (q2q1RectangleInterpolate_contDiff T u)]
  by_cases he : poissonRectangleSideTangent e = 0
  · rw [q2q1SideTransverseLength, ite_eq_left he]
    simpa only [he] using q2q1HorizontalSidePressureRow_eq_physical T e he u
  · have ht : poissonRectangleSideTangent e = 1 := by
      rcases Fin.eq_zero_or_eq_succ (poissonRectangleSideTangent e) with h | ⟨b, h⟩
      · exact False.elim (he h)
      · fin_cases b
        exact h
    rw [q2q1SideTransverseLength, ite_eq_right he]
    simpa only [ht] using q2q1VerticalSidePressureRow_eq_physical T e ht u

set_option maxHeartbeats 2000000 in
-- Specialize the cellwise weak pairing and match the two directed endpoints.
/-- The two contributions to an assembled tangential row have a common
directed pressure difference. No pressure or velocity outside the incident pair
enters the row. -/
theorem stokesRectQ2Q1TangentialTest_row [Finite I]
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (e : E) (u : V → ℝ) :
    -stokesPressureForm Ω (stokesRectQ1PressureOfData M u) (stokesRectQ2Q1TangentialTest hreg e) =
      q2q1SharedTangentialRow (M.cells e.val.1) (M.cells (opp e).val.1) e.val.2 (opp e).val.2
        (fun k => u ((M.cells e.val.1).vertex k)) := by
  classical
  let _ := Fintype.ofFinite I
  let f := opp e
  let n := poissonRectangleSideTangent e.val.2
  let F (i : I) := if i = e.val.1 then poissonRectangleBubble (M.cells i) (some e.val.2)
    else if i = f.val.1 then poissonRectangleBubble (M.cells i) (some f.val.2) else 0
  have hef : f.val.1 ≠ e.val.1 := (poissonRectanglePartner_endpoints M R e.val e.property).2
  have hend : poissonRectangleSideEndpoints M f.val = poissonRectangleSideEndpoints M e.val :=
    (poissonRectanglePartner_endpoints M R e.val e.property).1
  have hn : poissonRectangleSideTangent f.val.2 = n := by
    change poissonRectangleSideTangent (poissonRectanglePartner M R e.val e.property).2 = _
    rw [poissonRectangle_partner_side_eq_opposite M R e.val e.property]
    exact (by decide : ∀ a : Fin 4,
      poissonRectangleSideTangent (a + 2) = poissonRectangleSideTangent a) _
  have hF (i : I) : ContDiff ℝ 1 (F i) := by
    unfold F
    split
    · exact bubble_contDiff _ _
    split
    · exact bubble_contDiff _ _
    · exact contDiff_const
  change -stokesPressureForm Ω (stokesRectQ1PressureOfData M u)
    (PiLp.single 2 n (M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e.val))) = _
  rw [pressureForm_single_eq_sum u _ n F hF (sideScalar_ae_cell hreg e)]
  let g (i : I) := ∫ x in ((M.cells i).cell : Set V), (M.cells i).interpolate u x *
    (gradient (F i) x) n
  change -(∑ i, g i) = _
  have hg (i : I) :
      g i = if i = e.val.1 then g e.val.1 else if i = f.val.1 then g f.val.1 else 0 := by
    by_cases hl : i = e.val.1
    · subst i
      rw [ite_eq_left rfl]
    rw [ite_eq_right hl]
    by_cases hr : i = f.val.1
    · subst i
      rw [ite_eq_left rfl]
    rw [ite_eq_right hr]
    change (∫ x in ((M.cells i).cell : Set V), (M.cells i).interpolate u x *
      (gradient (F i) x) n) = _
    rw [show F i = 0 by simp [F, hl, hr], integral_gradient_zero]
  have hsum : ∑ i, g i = g e.val.1 + g f.val.1 := by
    calc
      _ = ∑ i, ((if i = e.val.1 then g e.val.1 else 0) +
          (if i = f.val.1 then g f.val.1 else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hg i]
        by_cases hi : i = e.val.1
        · simp [hi, hef.symm]
        · simp [hi]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum, neg_add]
  have hleft : -g e.val.1 =
      q2q1SideTransverseLength (M.cells e.val.1) e.val.2 / 9 *
        (u (poissonRectangleSideEndpoints M e.val).2 -
          u (poissonRectangleSideEndpoints M e.val).1) := by
    dsimp only [g, F, n]
    rw [ite_eq_left rfl]
    exact tangent_cell_row (M.cells e.val.1) e.val.2 u
  have hright : -g f.val.1 =
      q2q1SideTransverseLength (M.cells f.val.1) f.val.2 / 9 *
        (u (poissonRectangleSideEndpoints M f.val).2 -
          u (poissonRectangleSideEndpoints M f.val).1) := by
    dsimp only [g, F]
    rw [ite_eq_right hef, ite_eq_left rfl, ← hn]
    exact tangent_cell_row (M.cells f.val.1) f.val.2 u
  rw [hleft, hright, hend]
  dsimp only [q2q1SharedTangentialRow, poissonRectangleSideEndpoints, f]
  ring

end
end ElmanSilvesterWathen.Chapter03
