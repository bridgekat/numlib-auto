/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectanglePartitionNorm
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularSideMidpointLocalRows
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousAssembledRows
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section03

/-!
# Elman, Silvester and Wathen, Chapter 3: Shared-side tests for discontinuous pressure

A shared side supplies one conforming midpoint node. The normal velocity at that node detects the
jump of the two pressure means and has explicitly scaled moments against the two normal slopes. The
center velocities control those slopes independently. This material accompanies Chapter 3 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)

variable {Ω : Opens V} {I : Type*}

open Classical in
/-- Unit nodal data at the physical midpoint of a rectangular incidence. -/
def stokesRectSideMidpointNodalData (M : PoissonRectangleQ1Mesh Ω I)
    (e : I × Fin 4) (x : V) : ℝ :=
  if x = poissonRectangleBubbleNode (M.cells e.1) (some e.2) then 1 else 0

private theorem tensorNode_bubbleNode (T : PoissonRectangle) (a : Fin 4) :
    T.tensorNode G₂ (poissonBubbleTensorIndex (some a)) =
      poissonRectangleBubbleNode T (some a) := by
  rw [PoissonRectangle.tensorNode, PoissonRectangleNodalGrid.evenlySpaced_two_axis]
  rfl

private theorem tensorNode_injective (T : PoissonRectangle) :
    Function.Injective (T.tensorNode G₂) := by
  intro n m h
  unfold PoissonRectangle.tensorNode at h
  have href := T.linearPart.injective (add_right_cancel h)
  funext d
  apply (G₂).injective
  exact congrArg (fun y : V => y d) href

private theorem bubble_on_tensorNode (T : PoissonRectangle) (a : Fin 4) (n : Fin 2 → Fin 3) :
    poissonRectangleBubble T (some a) (T.tensorNode G₂ n) =
      if n = poissonBubbleTensorIndex (some a) then 1 else 0 := by
  rw [PoissonRectangle.tensorNode, PoissonRectangleNodalGrid.evenlySpaced_two_axis]
  simp only [poissonRectangleBubble, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  change TensorLagrange.shape q2Axis (poissonBubbleTensorIndex (some a))
      (TensorLagrange.node q2Axis n) = _
  have hn := TensorLagrange.isNodalBasis (ι := Fin 2) q2Axis_injective
  by_cases h : n = poissonBubbleTensorIndex (some a)
  · rw [ite_eq_left h, h]
    exact hn.eval_self _
  · rw [ite_eq_right h]
    exact hn.eval_of_ne _ _ (Ne.symm h)

private theorem tensorInterpolate_bubble (T : PoissonRectangle) (a : Fin 4) :
    T.tensorInterpolate (G₂).axis (poissonRectangleBubble T (some a)) =
      poissonRectangleBubble T (some a) := by
  classical
  have h (n : Fin 2 → Fin 3) := bubble_on_tensorNode T a n
  simp only [PoissonRectangle.tensorNode] at h
  funext x
  simp only [PoissonRectangle.tensorInterpolate, Function.comp_apply, poissonReferenceTensor,
    nodalInterp_apply, PoissonRectangle.pullback, h, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [PoissonRectangleNodalGrid.evenlySpaced_two_axis]
  rfl

private theorem boundarySide_of_frontier (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) {x : V}
    (hx : x ∈ frontier (Ω : Set V)) :
    ∃ e : I × Fin 4, poissonRectangleIsBoundarySide M R e ∧ x ∈ (M.cells e.1).edge e.2 := by
  rw [M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg] at hx
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
  have hb := Triangulation.mem_boundaryEdges.mp hs
  let e := R.side.symm ⟨s, Or.inl hb⟩
  have he : (R.side e).val = s := congrArg Subtype.val (R.side.apply_symm_apply _)
  have hbe : poissonRectangleIsBoundarySide M R e := by
    change M.triangulation.IsBoundaryEdge (R.side e).val.1 (R.side e).val.2
    rw [he]
    exact hb
  refine ⟨e, hbe, ?_⟩
  rw [PoissonRectangle.edge]
  rw [← he] at hx
  rcases R.endpoints e with h | h
  · rwa [h.1, h.2] at hx
  · rwa [h.1, h.2, segment_symm] at hx

set_option maxHeartbeats 1000000 in
-- The nodal comparison elaborates each physical piece before assembling the global weak class.
/-- The shared midpoint cardinal function is the physical midpoint bubble on
each of the two incident cells, and zero on every other cell. The same weak
class belongs to the full zero-boundary Sobolev space and to the tensor
test space for any selected exterior sides. -/
theorem stokesRectSharedSideMidpoint (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    let f := poissonRectanglePartner M R e he
    let w := M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e)
    ∃ F : V → ℝ, w ∈ SobolevEuclideanZero 2 1 2 Ω ∧
      (∀ {B : BoundaryData Ω} (tr : B.TraceFamily) (sides : Finset (I × Fin 4)),
        M.AreBoundarySides sides → w ∈ M.tensorTestSpace G₂ tr sides) ∧
      fn w =ᵐ[μ[Ω]] F ∧
      EqOn F (poissonRectangleBubble (M.cells e.1) (some e.2))
        (closure ((M.cells e.1).cell : Set V)) ∧
      EqOn F (poissonRectangleBubble (M.cells f.1) (some f.2))
        (closure ((M.cells f.1).cell : Set V)) ∧
      ∀ i, i ≠ e.1 → i ≠ f.1 → EqOn F 0 (closure ((M.cells i).cell : Set V)) := by
  classical
  dsimp only
  let f := poissonRectanglePartner M R e he
  have hends : poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e :=
    (poissonRectanglePartner_endpoints M R e he).1
  have hmid : poissonRectangleBubbleNode (M.cells f.1) (some f.2) =
      poissonRectangleBubbleNode (M.cells e.1) (some e.2) := by
    rw [poissonRectangleBubbleNode_midpoint, poissonRectangleBubbleNode_midpoint]
    change AffineMap.lineMap (poissonRectangleSideEndpoints M f).1
        (poissonRectangleSideEndpoints M f).2 (1 / 2 : ℝ) =
      AffineMap.lineMap (poissonRectangleSideEndpoints M e).1
        (poissonRectangleSideEndpoints M e).2 (1 / 2 : ℝ)
    rw [hends]
  obtain ⟨v, F, hF, hv, htrace, hpieces, hzero⟩ :=
    exists_poissonRectangleAffineEdgeBubbleLift M R e 1 0
  have hpiece (g : I × Fin 4) (hg : poissonRectangleSideEndpoints M g =
      poissonRectangleSideEndpoints M e) :
      EqOn F (poissonRectangleBubble (M.cells g.1) (some g.2))
        (closure ((M.cells g.1).cell : Set V)) := by
    intro x hx
    simpa only [poissonRectangleAffineEdgeBubble, zero_apply,
      add_zero, one_mul] using hpieces g hg hx
  have hz (i : I) (hi : i ≠ e.1) (hi' : i ≠ f.1) :
      EqOn F 0 (closure ((M.cells i).cell : Set V)) :=
    hzero i hi fun _ => hi'
  have hfront : EqOn F 0 (frontier (Ω : Set V)) := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := boundarySide_of_frontier M R hreg hx
    have hne : poissonRectangleSideEndpoints M g ≠ poissonRectangleSideEndpoints M e := by
      intro h
      rcases poissonRectangleSide_eq_or_partner_of_endpoints M R e g h.symm with h | ⟨_, h⟩
      · exact he (h ▸ hg)
      · exact poissonRectanglePartner_not_boundary M R e he (h ▸ hg)
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hxg
    obtain ⟨t, ht, rfl⟩ := hxg
    have ht' := htrace g t ht
    dsimp only at ht'
    rw [ite_eq_right hne] at ht'
    exact ht'
  have hnodal (g : I × Fin 4)
      (hm : poissonRectangleBubbleNode (M.cells g.1) (some g.2) =
        poissonRectangleBubbleNode (M.cells e.1) (some e.2)) (n : Fin 2 → Fin 3) :
      stokesRectSideMidpointNodalData M e ((M.cells g.1).tensorNode G₂ n) =
        poissonRectangleBubble (M.cells g.1) (some g.2) ((M.cells g.1).tensorNode G₂ n) := by
    rw [bubble_on_tensorNode]
    simp only [stokesRectSideMidpointNodalData, ← hm, ← tensorNode_bubbleNode,
      (tensorNode_injective (M.cells g.1)).eq_iff]
  let d := stokesRectSideMidpointNodalData M e
  have hmidval : F (poissonRectangleBubbleNode (M.cells e.1) (some e.2)) = 1 := by
    rw [← tensorNode_bubbleNode]
    exact (hpiece e rfl ((M.cells e.1).tensorNode_mem_closure_cell G₂ _)).trans
      ((bubble_on_tensorNode (M.cells e.1) e.2 _).trans (ite_eq_left rfl))
  have hglued : EqOn (M.tensorGlued G₂ d) F (closure (Ω : Set V)) := by
    intro x hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp (M.triangulation.closure_eq_iUnion_closedK ▸ hx)
    let i := M.owner t
    have hi : x ∈ closure ((M.cells i).cell : Set V) := M.triangle_in_cell t ht
    rw [M.tensorGlued_on_cell G₂ d i hi]
    by_cases hl : i = e.1
    · rw [hl]
      rw [(M.cells e.1).tensorInterpolate_congr_nodes G₂ (hnodal e rfl),
        tensorInterpolate_bubble]
      exact (hpiece e rfl (hl ▸ hi)).symm
    by_cases hr : i = f.1
    · rw [hr]
      rw [(M.cells f.1).tensorInterpolate_congr_nodes G₂ (hnodal f hmid),
        tensorInterpolate_bubble]
      exact (hpiece f hends (hr ▸ hi)).symm
    have hd0 (n : Fin 2 → Fin 3) : d ((M.cells i).tensorNode G₂ n) = 0 := by
      have hc := (M.cells i).tensorNode_mem_closure_cell G₂ n
      have hne : (M.cells i).tensorNode G₂ n ≠
          poissonRectangleBubbleNode (M.cells e.1) (some e.2) := by
        intro h
        have hz' := hz i hl hr hc
        rw [h, hmidval] at hz'
        exact one_ne_zero hz'
      exact ite_eq_right hne
    rw [(M.cells i).tensorInterpolate_congr_nodes G₂ (v := 0) hd0, hz i hl hr hi]
    simp [PoissonRectangle.tensorInterpolate, poissonReferenceTensor,
      PoissonRectangle.pullback, nodalInterp_apply]
  have hrep : fn (M.tensorInterp G₂ d) =ᵐ[μ[Ω]] F :=
    (M.fn_tensorInterp G₂ d).trans ((ae_restrict_mem Ω.isOpen.measurableSet).mono
      (fun _ hx => hglued (subset_closure hx)))
  have hvEq : M.tensorInterp G₂ d = v := ext_of_fn_ae_eq (hrep.trans hv.symm)
  refine ⟨F, ?_, ?_, hrep, hpiece e rfl, hpiece f hends, hz⟩
  · rw [hvEq]
    exact SobolevEuclideanZero.mem_of_continuousOn_closure_of_eqOn_frontier ENNReal.ofNat_ne_top
      v hv hF hfront
  · intro B tr sides hs
    refine ⟨M.tensorInterp_mem G₂ d, ?_⟩
    have ha : M.AgreeOnSideNodes G₂ sides d 0 := by
      intro g hg a
      have hx := (M.cells g.1).sideNode_mem_edge G₂ g.2 a
      obtain ⟨t, b, ht, heq⟩ := hs g hg
      have hxfront : (M.cells g.1).sideNode G₂ g.2 a ∈ frontier (Ω : Set V) :=
        M.triangulation.segment_subset_frontier_of_isBoundaryEdge ht (heq ▸ hx)
      calc
        _ = M.tensorGlued G₂ d ((M.cells g.1).sideNode G₂ g.2 a) :=
          (M.tensorGlued_sideNode G₂ d g.1 g.2 a).symm
        _ = F ((M.cells g.1).sideNode G₂ g.2 a) := hglued (frontier_subset_closure hxfront)
        _ = _ := hfront hxfront
    change poissonBoundaryTrace tr (M.essentialSides sides) (M.tensorInterp G₂ d) = 0
    rw [M.tensorInterp_trace_eq_of_agree G₂ tr sides ha,
      show M.tensorInterp G₂ (0 : V → ℝ) = 0 from (M.tensorInterpLinear G₂).map_zero, map_zero]

/-- The squared energy of the assembled midpoint test is at most four
times the sum of the incident aspect ratios. -/
theorem stokesRectSharedSideMidpoint_gradNorm_sq_le [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    let f := poissonRectanglePartner M R e he
    gradNorm (M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e)) ^ 2 ≤
      4 * ((M.cells e.1).aspect + (M.cells f.1).aspect) := by
  classical
  let _ := Fintype.ofFinite I
  let f := poissonRectanglePartner M R e he
  let w := M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e)
  let v (i : I) := poissonRectangleRestrictH1 M i w
  have hne : f.1 ≠ e.1 := (poissonRectanglePartner_endpoints M R e he).2
  obtain ⟨F, _, _, hw, hl, hr, hz⟩ := stokesRectSharedSideMidpoint M R hreg e he
  have hF (i : I) : fn (v i) =ᵐ[μ[(M.cells i).cell]] F :=
    (fn_restrictL (M.cell_le i) w).trans (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hw)
  have hc (i : I) : ∀ᵐ x ∂μ[(M.cells i).cell], x ∈ ((M.cells i).cell : Set V) :=
    ae_restrict_mem (M.cells i).cell.isOpen.measurableSet
  have hb (i : I) (a : Fin 4)
      (h : EqOn F (poissonRectangleBubble (M.cells i) (some a))
        (closure ((M.cells i).cell : Set V))) :
      gradNorm (v i) ^ 2 ≤ 4 * (M.cells i).aspect := by
    have hrep := (hF i).trans ((hc i).mono fun _ hx => h (subset_closure hx))
    have h := poissonRectangleEdgeBubble_gradNorm_le (M.cells i) a (v i) hrep
    have hsq := pow_le_pow_left₀ (gradNorm_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans (M.cells i).one_le_aspect)] at hsq
    norm_num at hsq
    exact hsq
  have hsum := poissonRectanglePartition_gradNorm_sq_sum M.toPoissonRectanglePartition w
  change (∑ i, gradNorm (v i) ^ 2) = gradNorm w ^ 2 at hsum
  change gradNorm w ^ 2 ≤ _
  rw [← hsum]
  calc
    _ ≤ ∑ i, ((if i = e.1 then 4 * (M.cells e.1).aspect else 0) +
        (if i = f.1 then 4 * (M.cells f.1).aspect else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hleft : i = e.1
      · subst i
        rw [ite_eq_left rfl, ite_eq_right hne.symm, add_zero]
        exact hb e.1 e.2 hl
      by_cases hright : i = f.1
      · subst i
        rw [ite_eq_right hne, ite_eq_left rfl, zero_add]
        exact hb f.1 f.2 hr
      have hv0 : v i = 0 := by
        apply ext_of_fn_ae_eq
        have ha : F =ᵐ[μ[(M.cells i).cell]] (0 : V → ℝ) :=
          (hc i).mono fun _ hx => hz i hleft hright (subset_closure hx)
        exact (hF i).trans (ha.trans fn_zero.symm)
      rw [ite_eq_right hleft, ite_eq_right hright, hv0,
        ← Elliptic.dirichletForm_self_eq_gradNorm_sq, map_zero]
      norm_num
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

private theorem stokesPressureForm_physicalBasis_integral (M : PoissonRectangleQ1Mesh Ω I)
    (i : I) (b : Fin 3) (u : StokesVelocity Ω) :
    stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u =
      ∫ x in ((M.cells i).cell : Set V),
        stokesRectPMinusOneShape ((M.cells i).coordLower 0, (M.cells i).coordLower 1)
          (M.cells i).width (M.cells i).height b x * stokesDivergence Ω u x := by
  unfold stokesRectPhysicalPressureBasis stokesRectPMinusOneCellPressure
  exact stokesPressureForm_cellExtension (stokesRectangleElementPartition M) i _ _ u

private theorem stokesRectSideNormalCoord_partner (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    stokesRectSideNormalCoord (poissonRectanglePartner M R e he).2 =
      stokesRectSideNormalCoord e.2 := by
  have h (a : Fin 4) : stokesRectSideNormalCoord (a + 2) = stokesRectSideNormalCoord a := by
    revert a
    decide
  rw [poissonRectangle_partner_side_eq_opposite M R e he, h]

/-- The two incidences of a whole side have the same physical length. -/
theorem stokesRectSideLength_partner (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    let f := poissonRectanglePartner M R e he
    poissonRectangleSideLength (M.cells f.1) f.2 =
      poissonRectangleSideLength (M.cells e.1) e.2 := by
  let f := poissonRectanglePartner M R e he
  change poissonRectangleSideLength (M.cells f.1) f.2 = _
  have hidx : f.2 = e.2 + 2 := poissonRectangle_partner_side_eq_opposite M R e he
  have ht (a : Fin 4) : poissonRectangleSideTangent (a + 2) = poissonRectangleSideTangent a := by
    revert a
    decide
  have ht' : poissonRectangleSideTangent f.2 = poissonRectangleSideTangent e.2 := by
    rw [hidx, ht]
  have hend : poissonRectangleSideEndpoints M f = poissonRectangleSideEndpoints M e :=
    (poissonRectanglePartner_endpoints M R e he).1
  have hchord : (poissonRectangleSideLength (M.cells f.1) f.2) •
      EuclideanSpace.single (poissonRectangleSideTangent f.2) (1 : ℝ) =
      (poissonRectangleSideLength (M.cells e.1) e.2) •
        EuclideanSpace.single (poissonRectangleSideTangent e.2) (1 : ℝ) := by
    rw [← poissonRectangle_side_chord_eq_tangent (M.cells f.1) f.2,
      ← poissonRectangle_side_chord_eq_tangent (M.cells e.1) e.2]
    exact congrArg (fun z : V × V => z.2 - z.1) hend
  rw [ht'] at hchord
  have hh := congrArg (fun x : V => x (poissonRectangleSideTangent e.2)) hchord
  simpa only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_eq_same, smul_eq_mul, mul_one]
    using hh

open Classical in
/-- The actual homogeneous assembled midpoint velocity realizes the two
physical pressure rows, with zero pairing on every other cell. The pairing
here uses the library's positive divergence convention. -/
theorem stokesRectDiscontinuousAssembledSideRows (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    let f := poissonRectanglePartner M R e he
    ∃ u : stokesZeroBoundaryVelocity Ω,
      (u : StokesVelocity Ω) = PiLp.single 2 (stokesRectSideNormalCoord e.2)
        (M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e)) ∧
      (∀ {B : BoundaryData Ω} (tr : B.TraceFamily) (sides : Finset (I × Fin 4)),
        M.AreBoundarySides sides →
          ∀ a, (u : StokesVelocity Ω) a ∈ M.tensorTestSpace G₂ tr sides) ∧
      ∀ i b, stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u =
        if i = e.1 then stokesRectSideMidpointRow (M.cells e.1) e.2 b
        else if i = f.1 then stokesRectSideMidpointRow (M.cells f.1) f.2 b else 0 := by
  classical
  dsimp only
  let f := poissonRectanglePartner M R e he
  let n := stokesRectSideNormalCoord e.2
  let w := M.tensorInterp G₂ (stokesRectSideMidpointNodalData M e)
  obtain ⟨F, hw₀, hwtest, hw, hleft, hright, hzero⟩ := stokesRectSharedSideMidpoint M R hreg e he
  let u : StokesVelocity Ω := PiLp.single 2 n w
  have hu : u ∈ stokesZeroBoundaryVelocity Ω := by
    intro a
    change (PiLp.single 2 n w : StokesVelocity Ω) a ∈ SobolevEuclideanZero 2 1 2 Ω
    by_cases h : a = n
    · subst a
      simpa only [PiLp.single_eq_same] using hw₀
    · rw [PiLp.single_eq_of_ne 2 h]
      exact Submodule.zero_mem _
  refine ⟨⟨u, hu⟩, rfl, ?_, ?_⟩
  · intro B tr sides hs a
    change (PiLp.single 2 n w : StokesVelocity Ω) a ∈ M.tensorTestSpace G₂ tr sides
    by_cases h : a = n
    · subst a
      simpa only [PiLp.single_eq_same] using hwtest tr sides hs
    · rw [PiLp.single_eq_of_ne 2 h]
      exact Submodule.zero_mem _
  intro i b
  change stokesPressureForm Ω (stokesRectPhysicalPressureBasis M i b) u = _
  let v := poissonRectangleRestrictH1 M i w
  have hdiv : (stokesDivergence Ω u : V → ℝ) =ᵐ[μ[(M.cells i).cell]]
      weakDeriv v (MultiIndexLE.single n) := by
    rw [show stokesDivergence Ω u = weakDeriv w (MultiIndexLE.single n) from
      stokesDivergence_single Ω n w]
    exact (weakDeriv_restrictL (M.cell_le i) w (MultiIndexLE.single n)).symm
  rw [stokesPressureForm_physicalBasis_integral,
    integral_congr_ae (hdiv.mono fun x hx => by rw [hx])]
  have hF : fn v =ᵐ[μ[(M.cells i).cell]] F :=
    (fn_restrictL (M.cell_le i) w).trans (ae_restrict_of_ae_restrict_of_subset (M.cell_le i) hw)
  have hcell : ∀ᵐ x ∂μ[(M.cells i).cell], x ∈ ((M.cells i).cell : Set V) :=
    ae_restrict_mem (M.cells i).cell.isOpen.measurableSet
  by_cases h₁ : i = e.1
  · subst i
    rw [ite_eq_left rfl]
    exact stokesRectSideMidpoint_weakRow (M.cells e.1) e.2 b v
      (hF.trans (hcell.mono fun _ hx => hleft (subset_closure hx)))
  rw [ite_eq_right h₁]
  by_cases h₂ : i = f.1
  · subst i
    have hnn : stokesRectSideNormalCoord f.2 = n := stokesRectSideNormalCoord_partner M R e he
    rw [ite_eq_left rfl, ← hnn]
    exact stokesRectSideMidpoint_weakRow (M.cells f.1) f.2 b v
      (hF.trans (hcell.mono fun _ hx => hright (subset_closure hx)))
  rw [ite_eq_right h₂]
  have hv : v = 0 := by
    apply ext_of_fn_ae_eq
    have hz : F =ᵐ[μ[(M.cells i).cell]] (0 : V → ℝ) :=
      hcell.mono fun _ hx => hzero i h₁ h₂ (subset_closure hx)
    exact hF.trans (hz.trans fn_zero.symm)
  have hder : weakDeriv v (MultiIndexLE.single n) = 0 := by
    rw [hv]
    exact (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 (M.cells i).cell volume
      (MultiIndexLE.single n)).map_zero
  rw [hder]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 μ[(M.cells i).cell]] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

end

end ElmanSilvesterWathen.Chapter03
