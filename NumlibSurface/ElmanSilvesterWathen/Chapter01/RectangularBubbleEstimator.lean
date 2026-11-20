/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ResidualLocalization

/-!
# Rectangular Poisson bubble correction

Equations (1.94)–(1.97) in §1.5.2 of [elman2014finite] use the center and
selected edge-midpoint shapes of the physical tensor-product $Q_2$ element.
The volume datum is the mean of the $Q_1$ cell residual. The edge datum
uses the corrected natural sign of the physical residual identity.

## Not formalized

The mesh-uniform reliability and local efficiency estimates require
separate quasi-interpolation and patch bounds.
-/

namespace ElmanSilvesterWathen.Chapter01

open Approximation Chapter06 EuclideanSpace Filter MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 (T : Opens V)
local notation "μ[" T "]" => volume.restrict (T : Set V)
local notation "L²[" T "]" => Lp ℝ 2 μ[T]

/-- The center index (`none`) and the four physical midpoint indices,
in the bottom, right, top, left side order of `PoissonRectangle.edgeStart`. -/
def poissonBubbleTensorIndex : Option (Fin 4) → Fin 2 → Fin 3
  | none => ![1, 1]
  | some a => ![![1, 0], ![2, 1], ![1, 2], ![0, 1]] a

private theorem poissonBubbleTensorIndex_injective : Function.Injective poissonBubbleTensorIndex := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · fin_cases b <;> norm_num [poissonBubbleTensorIndex] at h0 <;> norm_num [poissonBubbleTensorIndex] at h1
  · fin_cases a <;> norm_num [poissonBubbleTensorIndex] at h0 <;> norm_num [poissonBubbleTensorIndex] at h1
  · fin_cases a <;> fin_cases b <;> first
    | rfl
    | (norm_num [poissonBubbleTensorIndex] at h0; done)
    | norm_num [poissonBubbleTensorIndex] at h1

/-- The physical tensor-product shape at the center or one of the side midpoints. -/
def poissonRectangleBubble (T : PoissonRectangle) (a : Option (Fin 4)) (x : V) : ℝ :=
  TensorLagrange.shape q2Axis (poissonBubbleTensorIndex a)
    (fun j => T.linearPart.symm (x - T.center) j)

/-- The image of the center or side midpoint under the physical affine map. -/
def poissonRectangleBubbleNode (T : PoissonRectangle) (a : Option (Fin 4)) : V :=
  T.linearPart (poissonReferenceTensorNode q2Axis (poissonBubbleTensorIndex a)) + T.center

private theorem poissonRectangleBubble_contDiff (T : PoissonRectangle) (a : Option (Fin 4))
    {m : ℕ∞ω} : ContDiff ℝ m (poissonRectangleBubble T a) :=
  (referenceTensorShape_contDiff q2Axis _ m).comp
    (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The five candidate bubbles are nodal at the physical midpoints and center. -/
theorem poissonRectangleBubble_at_node (T : PoissonRectangle) (a b : Option (Fin 4)) :
    poissonRectangleBubble T a (poissonRectangleBubbleNode T b) = if a = b then 1 else 0 := by
  have h : poissonRectangleBubble T a (poissonRectangleBubbleNode T b) =
      TensorLagrange.shape q2Axis (poissonBubbleTensorIndex a)
        (TensorLagrange.node q2Axis (poissonBubbleTensorIndex b)) := by
    simp [poissonRectangleBubble, poissonRectangleBubbleNode, poissonReferenceTensorNode]
  rw [h]
  by_cases hab : a = b
  · subst b
    simpa using (TensorLagrange.isNodalBasis (ι := Fin 2) q2Axis_injective).eval_self (poissonBubbleTensorIndex a)
  · rw [ite_eq_right hab]
    exact (TensorLagrange.isNodalBasis (ι := Fin 2) q2Axis_injective).eval_of_ne _ _
      (poissonBubbleTensorIndex_injective.ne hab)

private def referenceSidePoint (a : Fin 4) (s : ℝ) : V :=
  WithLp.toLp 2 (![![2 * s - 1, -1], ![1, 2 * s - 1],
    ![2 * s - 1, 1], ![-1, 2 * s - 1]] a)

private theorem poissonRectangle_side_lineMap (T : PoissonRectangle) (a : Fin 4) (s : ℝ) :
    AffineMap.lineMap (T.vertex (PoissonRectangle.edgeStart a))
        (T.vertex (PoissonRectangle.edgeEnd a)) s =
      T.linearPart (referenceSidePoint a s) + T.center := by
  unfold PoissonRectangle.vertex
  rw [AffineMap.lineMap_apply_module]
  have h : (1 - s) • poissonReferenceTensorNode q1Axis
        (quadrilateralVertexIndex (PoissonRectangle.edgeStart a)) +
      s • poissonReferenceTensorNode q1Axis
        (quadrilateralVertexIndex (PoissonRectangle.edgeEnd a)) = referenceSidePoint a s := by
    ext j
    change (1 - s) * q1Axis (quadrilateralVertexIndex (PoissonRectangle.edgeStart a) j) +
      s * q1Axis (quadrilateralVertexIndex (PoissonRectangle.edgeEnd a) j) = _
    fin_cases a <;> fin_cases j <;>
      norm_num [PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd, quadrilateralVertexIndex,
        referenceSidePoint, q1Axis] <;> ring
  change (1 - s) • (T.linearPart (poissonReferenceTensorNode q1Axis
    (quadrilateralVertexIndex (PoissonRectangle.edgeStart a))) + T.center) +
    s • (T.linearPart (poissonReferenceTensorNode q1Axis
    (quadrilateralVertexIndex (PoissonRectangle.edgeEnd a))) + T.center) = _
  rw [← h, map_add, map_smul, map_smul]
  module

/-- The center node is the physical center of the rectangle. -/
@[simp] theorem poissonRectangleBubbleNode_center (T : PoissonRectangle) :
    poissonRectangleBubbleNode T none = T.center := by
  have h : poissonReferenceTensorNode q2Axis (poissonBubbleTensorIndex none) = 0 := by
    ext j
    fin_cases j <;> norm_num [poissonReferenceTensorNode, poissonBubbleTensorIndex,
      TensorLagrange.node, q2Axis]
  simp [poissonRectangleBubbleNode, h]

/-- The edge node is the geometric midpoint of the actual physical side. -/
theorem poissonRectangleBubbleNode_midpoint (T : PoissonRectangle) (a : Fin 4) :
    poissonRectangleBubbleNode T (some a) =
      AffineMap.lineMap (T.vertex (PoissonRectangle.edgeStart a))
        (T.vertex (PoissonRectangle.edgeEnd a)) (1 / 2 : ℝ) := by
  rw [poissonRectangle_side_lineMap, poissonRectangleBubbleNode]
  congr 2
  ext j
  fin_cases a <;> fin_cases j <;> norm_num [referenceSidePoint, poissonReferenceTensorNode,
    TensorLagrange.node, poissonBubbleTensorIndex, q2Axis]

private theorem q2Basis_at_left (a : Fin 3) :
    (Lagrange.basis Finset.univ q2Axis a).eval (-1) = if a = 0 then 1 else 0 := by
  change (Lagrange.basis Finset.univ q2Axis a).eval (q2Axis 0) = _
  by_cases ha : a = 0
  · subst a
    simpa using Lagrange.eval_basis_self (i := (0 : Fin 3)) q2Axis_injective.injOn
      (Finset.mem_univ 0)
  · rw [ite_eq_right ha]
    exact Lagrange.eval_basis_of_ne ha (Finset.mem_univ 0)

private theorem q2Basis_at_right (a : Fin 3) :
    (Lagrange.basis Finset.univ q2Axis a).eval 1 = if a = 2 then 1 else 0 := by
  change (Lagrange.basis Finset.univ q2Axis a).eval (q2Axis 2) = _
  by_cases ha : a = 2
  · subst a
    simpa using Lagrange.eval_basis_self (i := (2 : Fin 3)) q2Axis_injective.injOn
      (Finset.mem_univ 2)
  · rw [ite_eq_right ha]
    exact Lagrange.eval_basis_of_ne ha (Finset.mem_univ 2)

private theorem q2Basis_center (x : ℝ) :
    (Lagrange.basis Finset.univ q2Axis 1).eval x = 1 - x ^ 2 := by
  rw [Lagrange.basis, show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide]
  norm_num [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Lagrange.basisDivisor, q2Axis]
  ring

/-- The physical center shape is the product of the two quadratic midpoint polynomials. -/
theorem poissonRectangleBubble_center_apply (T : PoissonRectangle) (x : V) :
    poissonRectangleBubble T none x =
      (1 - (T.linearPart.symm (x - T.center) 0) ^ 2) *
        (1 - (T.linearPart.symm (x - T.center) 1) ^ 2) := by
  simp [poissonRectangleBubble, poissonBubbleTensorIndex, TensorLagrange.shape,
    Fin.prod_univ_two, q2Basis_center]

/-- On the actual physical side the associated edge shape has trace $4s(1-s)$.
The center shape and every other edge shape have zero trace there. -/
theorem poissonRectangleBubble_on_side (T : PoissonRectangle) (a : Option (Fin 4))
    (b : Fin 4) (s : ℝ) :
    poissonRectangleBubble T a
      (AffineMap.lineMap (T.vertex (PoissonRectangle.edgeStart b))
        (T.vertex (PoissonRectangle.edgeEnd b)) s) =
      if a = some b then 4 * s * (1 - s) else 0 := by
  rw [poissonRectangle_side_lineMap]
  unfold poissonRectangleBubble
  rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply, TensorLagrange.shape,
    Fin.prod_univ_two]
  cases a with
  | none =>
      fin_cases b <;> simp [poissonBubbleTensorIndex, referenceSidePoint,
        q2Basis_at_left, q2Basis_at_right]
  | some a =>
      fin_cases a <;> fin_cases b <;>
        norm_num [poissonBubbleTensorIndex, referenceSidePoint, q2Basis_at_left,
          q2Basis_at_right, q2Basis_center] <;> ring

/-- Every candidate shape vanishes at all four physical vertices. -/
theorem poissonRectangleBubble_zero_vertices (T : PoissonRectangle) (a : Option (Fin 4))
    (k : Fin 4) : poissonRectangleBubble T a (T.vertex k) = 0 := by
  have h (b : Fin 4) :
      poissonRectangleBubble T a (T.vertex (PoissonRectangle.edgeStart b)) = 0 ∧
      poissonRectangleBubble T a (T.vertex (PoissonRectangle.edgeEnd b)) = 0 := by
    constructor
    · simpa using (poissonRectangleBubble_on_side T a b 0).trans (by split <;> ring)
    · simpa using (poissonRectangleBubble_on_side T a b 1).trans (by split <;> ring)
  fin_cases k
  · exact (h 0).1
  · exact (h 1).1
  · exact (h 1).2
  · exact (h 2).1

private theorem poissonRectangle_center_mem (T : PoissonRectangle) :
    T.center ∈ (T.cell : Set V) := by
  have hw := T.width_pos
  have hh := T.height_pos
  simp only [PoissonRectangle.cell, EuclideanSpace.mem_rect]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The interior bubble is positive on the open cell, is bounded by one,
and attains one there exactly at the physical center. -/
theorem poissonRectangleInteriorBubble_bounds (T : PoissonRectangle) {x : V}
    (hx : x ∈ (T.cell : Set V)) :
    0 < poissonRectangleBubble T none x ∧ poissonRectangleBubble T none x ≤ 1 ∧
      (poissonRectangleBubble T none x = 1 ↔ x = T.center) := by
  rw [← T.image_ref] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have h0 : -1 < y 0 ∧ y 0 < 1 := ⟨hy.1, hy.2.1⟩
  have h1 : -1 < y 1 ∧ y 1 < 1 := ⟨hy.2.2.1, hy.2.2.2⟩
  have hpos (a : ℝ) (ha : -1 < a ∧ a < 1) : 0 < 1 - a ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 - a by linarith [ha.2]) (show 0 < 1 + a by linarith [ha.1])]
  have hb (a : Fin 2) : 1 - y a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y a)]
  have hpos0 := hpos (y 0) h0
  have hpos1 := hpos (y 1) h1
  have h : poissonRectangleBubble T none (T.linearPart y + T.center) =
      (1 - y 0 ^ 2) * (1 - y 1 ^ 2) := by
    simp only [poissonRectangleBubble_center_apply, add_sub_cancel_right,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [h]
  refine ⟨mul_pos hpos0 hpos1, (mul_le_mul (hb 0) (hb 1) hpos1.le zero_le_one).trans_eq (one_mul 1), ?_⟩
  constructor
  · intro he
    have hle0 := mul_le_mul_of_nonneg_left (hb 1) hpos0.le
    have hle1 := mul_le_mul_of_nonneg_right (hb 0) hpos1.le
    rw [he, mul_one] at hle0
    rw [he, one_mul] at hle1
    have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0)]
    have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 1)]
    have hz : y = 0 := by ext j; fin_cases j <;> assumption
    simp [hz]
  · intro he
    have hy0 : y = 0 := T.linearPart.injective (by simpa using eq_sub_of_add_eq he)
    simp [hy0]

private theorem poissonRectangleBubbleNode_mem_closure (T : PoissonRectangle)
    (a : Option (Fin 4)) : poissonRectangleBubbleNode T a ∈ closure (T.cell : Set V) := by
  cases a with
  | none => exact poissonRectangleBubbleNode_center T ▸ subset_closure (poissonRectangle_center_mem T)
  | some a =>
      rw [poissonRectangleBubbleNode_midpoint]
      apply T.edge_subset_closure_cell a
      rw [PoissonRectangle.edge, segment_eq_image_lineMap]
      exact ⟨1 / 2, by norm_num, rfl⟩

private theorem poissonRectangle_bounded (T : PoissonRectangle) :
    Bornology.IsBounded (T.cell : Set V) :=
  Metric.isBounded_closedBall.subset (EuclideanSpace.rect_subset_closedBall _ _ _ _)

private theorem poissonRectangle_preconnected (T : PoissonRectangle) :
    IsPreconnected (T.cell : Set V) := by
  have he : (T.cell : Set V) =
      ((EuclideanSpace.proj 0 : V →L[ℝ] ℝ) ⁻¹'
        Ioo (T.center 0 - T.width / 2) (T.center 0 + T.width / 2)) ∩
      ((EuclideanSpace.proj 1 : V →L[ℝ] ℝ) ⁻¹'
        Ioo (T.center 1 - T.height / 2) (T.center 1 + T.height / 2)) := by
    ext x
    simp only [PoissonRectangle.cell, EuclideanSpace.mem_rect, mem_inter_iff, mem_preimage, mem_Ioo]
    tauto
  rw [he]
  exact (((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj 1).toLinearMap)).isPreconnected


section BubbleSpace

variable (T : PoissonRectangle) (A : Finset (Fin 4))

private abbrev BubbleIndex := Option ↥A

private def bubbleLabel (a : BubbleIndex A) : Option (Fin 4) := a.map Subtype.val

private theorem bubbleLabel_injective : Function.Injective (bubbleLabel A) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · exact congrArg some (Subtype.ext (Option.some.inj h))

private theorem poissonRectangleBubbleH1_exists (a : Option (Fin 4)) :
    ∃ u : H[T.cell], fn u =ᵐ[μ[T.cell]] poissonRectangleBubble T a := by
  exact ((poissonRectangleBubble_contDiff T a (m := 1)).memSobolev_of_isBounded
    (poissonRectangle_bounded T) 2 |>.memSobolevMultiIndex
      (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex

/-- The physical bubble polynomial regarded as a Sobolev test. -/
def poissonRectangleBubbleH1 (a : Option (Fin 4)) : H[T.cell] :=
  (poissonRectangleBubbleH1_exists T a).choose

/-- The Sobolev bubble and its polynomial agree almost everywhere. -/
theorem fn_poissonRectangleBubbleH1 (a : Option (Fin 4)) :
    fn (poissonRectangleBubbleH1 T a) =ᵐ[μ[T.cell]] poissonRectangleBubble T a :=
  (poissonRectangleBubbleH1_exists T a).choose_spec

private def rectangleBubbleExpansion : (BubbleIndex A → ℝ) →ₗ[ℝ] H[T.cell] :=
  ∑ a, (LinearMap.proj a).smulRight (poissonRectangleBubbleH1 T (bubbleLabel A a))

private theorem rectangleBubbleExpansion_apply (c : BubbleIndex A → ℝ) :
    rectangleBubbleExpansion T A c = ∑ a, c a • poissonRectangleBubbleH1 T (bubbleLabel A a) := by
  simp [rectangleBubbleExpansion, LinearMap.sum_apply]

/-- The physical polynomial represented by the center and selected edge coefficients. -/
def poissonRectangleBubbleCombination (c : BubbleIndex A → ℝ) (x : V) : ℝ :=
  ∑ a, c a * poissonRectangleBubble T (bubbleLabel A a) x

private theorem poissonRectangleBubbleCombination_continuous (c : BubbleIndex A → ℝ) :
    Continuous (poissonRectangleBubbleCombination T A c) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul
    (poissonRectangleBubble_contDiff T (bubbleLabel A a) (m := 1)).continuous

private theorem fn_rectangleBubbleExpansion (c : BubbleIndex A → ℝ) :
    fn (rectangleBubbleExpansion T A c) =ᵐ[μ[T.cell]] poissonRectangleBubbleCombination T A c := by
  let L := fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 T.cell volume
  rw [← fnL_apply, rectangleBubbleExpansion_apply]
  change (L (∑ a, c a • poissonRectangleBubbleH1 T (bubbleLabel A a)) : V → ℝ) =ᵐ[_] _
  rw [map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h (a : BubbleIndex A) :
      (L (c a • poissonRectangleBubbleH1 T (bubbleLabel A a)) : V → ℝ) =ᵐ[μ[T.cell]]
        fun x => c a * poissonRectangleBubble T (bubbleLabel A a) x := by
    rw [map_smul]
    refine (Lp.coeFn_smul _ _).trans ?_
    exact (fn_poissonRectangleBubbleH1 T (bubbleLabel A a)).mono fun x hx => by
      change c a * fn (poissonRectangleBubbleH1 T (bubbleLabel A a)) x = _
      rw [hx]
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact Finset.sum_congr rfl fun a _ => hx a

private theorem poissonRectangleBubbleCombination_at_node (c : BubbleIndex A → ℝ)
    (b : BubbleIndex A) :
    poissonRectangleBubbleCombination T A c (poissonRectangleBubbleNode T (bubbleLabel A b)) =
      c b := by
  classical
  simp only [poissonRectangleBubbleCombination, poissonRectangleBubble_at_node,
    (bubbleLabel_injective A).eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

private theorem rectangleBubbleExpansion_injective : Function.Injective (rectangleBubbleExpansion T A) := by
  intro c d h
  have he := (fn_rectangleBubbleExpansion T A c).symm.trans
    (h ▸ fn_rectangleBubbleExpansion T A d)
  have hc := (poissonRectangleBubbleCombination_continuous T A c).continuousOn.eqOn_closure_of_ae_eq
    T.cell.isOpen (poissonRectangleBubbleCombination_continuous T A d).continuousOn he
  funext a
  simpa only [poissonRectangleBubbleCombination_at_node] using
    hc (poissonRectangleBubbleNode_mem_closure T (bubbleLabel A a))

/-- The concrete local correction space, spanned by the center bubble and the
edge bubbles indexed by the selected physical sides. -/
def poissonRectangleBubbleSpace : Submodule ℝ H[T.cell] :=
  (rectangleBubbleExpansion T A).range

instance : FiniteDimensional ℝ (poissonRectangleBubbleSpace T A) :=
  LinearMap.finiteDimensional_range (rectangleBubbleExpansion T A)

/-- Independent center and edge nodal values give coordinates on the correction space. -/
def poissonRectangleBubbleCoordinates :
    (BubbleIndex A → ℝ) ≃ₗ[ℝ] poissonRectangleBubbleSpace T A :=
  LinearEquiv.ofInjective (rectangleBubbleExpansion T A) (rectangleBubbleExpansion_injective T A)

/-- The local space has one center degree of freedom and one for each selected side. -/
theorem poissonRectangleBubbleSpace_finrank :
    Module.finrank ℝ (poissonRectangleBubbleSpace T A) = 1 + A.card := by
  rw [← (poissonRectangleBubbleCoordinates T A).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_option, Fintype.card_coe, add_comm]

/-- The continuous polynomial representative of a correction function.
Its values on sides are the traces used in the local equation. -/
def poissonRectangleBubbleRep (u : poissonRectangleBubbleSpace T A) : V → ℝ :=
  poissonRectangleBubbleCombination T A ((poissonRectangleBubbleCoordinates T A).symm u)

/-- The Sobolev function agrees almost everywhere with its local bubble polynomial. -/
theorem fn_poissonRectangleBubbleRep (u : poissonRectangleBubbleSpace T A) :
    fn (u : H[T.cell]) =ᵐ[μ[T.cell]] poissonRectangleBubbleRep T A u := by
  have h := fn_rectangleBubbleExpansion T A ((poissonRectangleBubbleCoordinates T A).symm u)
  have he : rectangleBubbleExpansion T A ((poissonRectangleBubbleCoordinates T A).symm u) =
      (u : H[T.cell]) := congrArg Subtype.val ((poissonRectangleBubbleCoordinates T A).apply_symm_apply u)
  rwa [he] at h

/-- A correction function has zero trace on every side excluded from the space. -/
theorem poissonRectangleBubbleRep_zero_on_excluded_side (u : poissonRectangleBubbleSpace T A)
    {a : Fin 4} (ha : a ∉ A) : Set.EqOn (poissonRectangleBubbleRep T A u) 0 (T.edge a) := by
  intro x hx
  rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
  obtain ⟨s, _, rfl⟩ := hx
  unfold poissonRectangleBubbleRep poissonRectangleBubbleCombination
  refine Finset.sum_eq_zero fun b _ => ?_
  have hne : bubbleLabel A b ≠ some a := by
    cases b with
    | none => simp [bubbleLabel]
    | some b =>
        intro h
        have hba : b.val = a := Option.some.inj h
        exact ha (hba ▸ b.property)
  rw [poissonRectangleBubble_on_side, ite_eq_right hne, mul_zero]

/-- On a selected side the local polynomial restricts to its midpoint
coefficient times the single edge shape. -/
theorem poissonRectangleBubbleRep_on_active_side (u : poissonRectangleBubbleSpace T A)
    {a : Fin 4} (ha : a ∈ A) :
    Set.EqOn (poissonRectangleBubbleRep T A u)
      (fun x => (poissonRectangleBubbleCoordinates T A).symm u (some ⟨a, ha⟩) *
        poissonRectangleBubble T (some a) x) (T.edge a) := by
  classical
  intro x hx
  rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
  obtain ⟨s, _, rfl⟩ := hx
  unfold poissonRectangleBubbleRep poissonRectangleBubbleCombination
  rw [Finset.sum_eq_single (some (⟨a, ha⟩ : ↥A))]
  · rfl
  · intro b _ hb
    have hn : bubbleLabel A b ≠ some a := fun h =>
      hb (bubbleLabel_injective A (show bubbleLabel A b = bubbleLabel A (some ⟨a, ha⟩) from h))
    rw [poissonRectangleBubble_on_side, ite_eq_right hn, mul_zero]
  · simp

private theorem dirichletForm_self_pos_on_bubble
    (u : poissonRectangleBubbleSpace T A) (hu : u ≠ 0) :
    0 < Elliptic.dirichletForm T.cell (u : H[T.cell]) u := by
  let z : H[T.cell] := u
  refine lt_of_le_of_ne (Elliptic.dirichletForm_self_nonneg T.cell z) ?_
  intro hz
  have he : ∑ j : Fin 2, ‖weakDeriv z (MultiIndexLE.single j)‖ ^ 2 = 0 :=
    (Elliptic.dirichletForm_self_eq T.cell z).symm.trans hz.symm
  have hderiv (j : Fin 2) : weakDeriv z (MultiIndexLE.singleLE j) = 0 := by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp he j (Finset.mem_univ j)
    simpa [show (MultiIndexLE.single j : MultiIndexLE (Fin 2) 1) =
      MultiIndexLE.singleLE j from Subtype.ext rfl] using hj
  obtain ⟨k, hk⟩ := SobolevMultiIndex.exists_ae_eq_add_const_of_forall_fderiv_apply_ae_eq
    (poissonRectangle_preconnected T) z (g := fun _ => 0) contDiff_const (fun j => by
      rw [hderiv j]
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ[T.cell])] with x hx
      simpa using hx.symm)
  have hconst : fn z =ᵐ[μ[T.cell]] fun _ => k := by simpa using hk
  let c := (poissonRectangleBubbleCoordinates T A).symm u
  have hrep : Set.EqOn (poissonRectangleBubbleCombination T A c) (fun _ => k)
      (closure (T.cell : Set V)) :=
    (poissonRectangleBubbleCombination_continuous T A c).continuousOn.eqOn_closure_of_ae_eq
      T.cell.isOpen continuousOn_const ((fn_poissonRectangleBubbleRep T A u).symm.trans hconst)
  have hk0 : k = 0 := by
    have hv := hrep (T.vertex_mem_closure_cell 0)
    change poissonRectangleBubbleCombination T A c (T.vertex 0) = k at hv
    simpa [poissonRectangleBubbleCombination, poissonRectangleBubble_zero_vertices] using hv.symm
  have hc : c = 0 := by
    funext a
    have ha := hrep (poissonRectangleBubbleNode_mem_closure T (bubbleLabel A a))
    simpa only [poissonRectangleBubbleCombination_at_node, hk0, Pi.zero_apply] using ha
  exact hu ((poissonRectangleBubbleCoordinates T A).symm.injective (hc.trans (map_zero _).symm))

/-- The energy form is coercive on the actual finite-dimensional bubble space.
This follows from the vertex vanishing, which rules out nonzero constants. -/
theorem poissonRectangleBubbleSpace_coercive :
    ((Elliptic.dirichletForm T.cell).restrict (poissonRectangleBubbleSpace T A)).IsCoercive := by
  let Q := poissonRectangleBubbleSpace T A
  let a : SesqForm ℝ Q := (Elliptic.dirichletForm T.cell).restrict Q
  let L : Q →ₗ[ℝ] Q := (SesqForm.toOperator a).toLinearMap
  have h := (@LinearMap.isCoercive_iff_forall_pos ℝ Q inferInstance inferInstance
    (Submodule.innerProductSpace Q) inferInstance L).mpr fun v hv => by
    change 0 < RCLike.re ⟪SesqForm.toOperator a v, v⟫_ℝ
    rw [SesqForm.inner_toOperator, RCLike.re_to_real]
    exact dirichletForm_self_pos_on_bubble T A v hv
  obtain ⟨γ, hγ, hL⟩ := h
  exact ⟨γ, hγ, (a.isCoerciveWith_iff_toOperator γ).mpr hL⟩

end BubbleSpace

section BubbleMatrix

variable (T : PoissonRectangle) (A : Finset (Fin 4))

/-- The basis of center and selected midpoint functions, ordered by the nodal indices. -/
def poissonRectangleBubbleBasis : Module.Basis (BubbleIndex A) ℝ (poissonRectangleBubbleSpace T A) :=
  Module.Basis.ofEquivFun (poissonRectangleBubbleCoordinates T A).symm

/-- The stiffness matrix of the physical local correction problem in the bubble basis. -/
def poissonRectangleBubbleStiffness : Matrix (BubbleIndex A) (BubbleIndex A) ℝ :=
  poissonStiffness (poissonRectangleBubbleBasis T A)

/-- The local stiffness matrix is positive definite and hence nonsingular, including
cells where some or all of the edge shapes have been excluded. -/
theorem poissonRectangleBubbleStiffness_posDef : (poissonRectangleBubbleStiffness T A).PosDef := by
  refine poissonStiffness_posDef _ fun v hv => ?_
  have h := dirichletForm_self_pos_on_bubble T A v hv
  rw [Elliptic.dirichletForm_self_eq_gradNorm_sq] at h
  exact lt_of_le_of_ne (gradNorm_nonneg _) (fun hz => by simp [← hz] at h)

end BubbleMatrix

section Correction

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M) (D : Finset (I × Fin 4))

private abbrev cell (i : I) := (M.cells i).cell
local notation "C[" i "]" => cell M i
local notation "ΓD" => PoissonRectangleQ1Mesh.essentialSides M D
local notation "ΓN" => (frontier (Ω : Set V) \ ΓD)
local notation "λ[" e "]" => poissonRectangleSideMeasure M e

/-- The selected essential incidences are exterior physical sides. -/
def PoissonRectangleEssentialBoundary : Prop :=
  ∀ e ∈ D, poissonRectangleIsBoundarySide M R e

/-- All physical sides other than the prescribed essential sides carry an edge bubble. -/
def poissonRectangleActiveBubbleSides (i : I) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun a => (i, a) ∉ D

/-- On a fitted boundary split, a local side carries a bubble exactly when it is
interior or is an exterior side without prescribed essential data. -/
theorem poissonRectangle_mem_activeBubbleSides_iff
    (hD : PoissonRectangleEssentialBoundary M R D) (i : I) (a : Fin 4) :
    a ∈ poissonRectangleActiveBubbleSides D i ↔
      ¬ poissonRectangleIsBoundarySide M R (i, a) ∨
        (poissonRectangleIsBoundarySide M R (i, a) ∧ (i, a) ∉ D) := by
  classical
  simp only [poissonRectangleActiveBubbleSides, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : poissonRectangleIsBoundarySide M R (i, a)
  · simp [h]
  · exact ⟨fun _ => Or.inl h, fun _ ha => h (hD (i, a) ha)⟩

local notation "Q[" i "]" =>
  poissonRectangleBubbleSpace (PoissonRectanglePartition.cells M.toPoissonRectanglePartition i)
    (poissonRectangleActiveBubbleSides D i)
local notation "rep[" i "]" =>
  poissonRectangleBubbleRep (PoissonRectanglePartition.cells M.toPoissonRectanglePartition i)
    (poissonRectangleActiveBubbleSides D i)

/-- Every correction test vanishes along each prescribed essential side of the cell. -/
theorem poissonRectangleBubbleRep_zero_on_essential (i : I) (v : Q[i]) {a : Fin 4}
    (ha : (i, a) ∈ D) : Set.EqOn (rep[i] v) 0 ((M.cells i).edge a) := by
  apply poissonRectangleBubbleRep_zero_on_excluded_side
  classical
  simp [poissonRectangleActiveBubbleSides, ha]

private theorem sideMeasure_le_boundary {e : I × Fin 4}
    (he : poissonRectangleIsBoundarySide M R e) : λ[e] ≤ M.triangulation.boundaryMeasure := by
  let t := (R.side e).val
  have h : M.triangulation.IsBoundaryEdge t.1 t.2 := he
  have hm : edgeMeasure (t.1.val t.2) (t.1.val (t.2 + 1)) = λ[e] := by
    rcases R.endpoints e with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · unfold poissonRectangleSideMeasure
      change t.1.val t.2 = _ at hP
      change t.1.val (t.2 + 1) = _ at hQ
      rw [hP, hQ]
    · unfold poissonRectangleSideMeasure
      change t.1.val t.2 = _ at hP
      change t.1.val (t.2 + 1) = _ at hQ
      rw [hP, hQ, edgeMeasure_symm]
  rw [← hm]
  exact M.triangulation.edgeMeasure_le_boundaryMeasure h

private theorem continuous_outwardFlux (uh : M.q1Space) (e : I × Fin 4) :
    Continuous (poissonRectangleOutwardFlux M R uh e) := by
  let q := poissonQ1CellPolynomial M uh e.1
  let t := (R.side e).val
  let n := edgeNormal (t.1.val t.2) (t.1.val (t.2 + 1)) (t.1.val (t.2 + 2))
  change Continuous (fun x : V => n 0 * (q.horizontal + q.mixed * x 1) +
    n 1 * (q.vertical + q.mixed * x 0))
  fun_prop

private theorem memLp_continuous_side (e : I × Fin 4) {f : V → ℝ} (hf : Continuous f) :
    MemLp f 2 λ[e] := by
  let P := (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)
  let Q := (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2)
  change MemLp f 2 (edgeMeasure P Q)
  obtain ⟨B, hB⟩ := (isCompact_segment P Q).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable B ((ae_mem_segment P Q).mono fun x hx => hB x hx)

private theorem memLp_rectangle_edgeResidual
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (e : I × Fin 4) :
    MemLp (poissonRectangleEdgeResidual M R ΓD gN uh e) 2 λ[e] := by
  classical
  have hf := memLp_continuous_side M e (continuous_outwardFlux M R uh e)
  by_cases he : poissonRectangleIsBoundarySide M R e
  · have hΓ : MeasurableSet ΓN :=
      isClosed_frontier.measurableSet.diff (M.measurableSet_essentialSides D)
    rw [poissonRectangleEdgeResidual, dite_eq_left he,
      memLp_indicator_iff_restrict hΓ.nullMeasurableSet]
    exact (hf.mono_measure Measure.restrict_le_self).sub ((Lp.memLp gN).mono_measure
      (Measure.restrict_mono subset_rfl (sideMeasure_le_boundary M R he)))
  · rw [poissonRectangleEdgeResidual, dite_eq_right he]
    refine ((hf.add (memLp_continuous_side M e (continuous_outwardFlux M R uh
      (poissonRectanglePartner M R e he)))).const_smul (1 / 2 : ℝ)).ae_eq ?_
    exact Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv, mul_comm]

private theorem bubbleRep_continuous (i : I) (v : Q[i]) : Continuous (rep[i] v) :=
  poissonRectangleBubbleCombination_continuous _ _ _

private theorem bubbleRep_add (i : I) (v w : Q[i]) (x : V) :
    rep[i] (v + w) x = rep[i] v x + rep[i] w x := by
  simp [poissonRectangleBubbleRep, poissonRectangleBubbleCombination, add_mul,
    Finset.sum_add_distrib]

private theorem bubbleRep_smul (i : I) (c : ℝ) (v : Q[i]) (x : V) :
    rep[i] (c • v) x = c * rep[i] v x := by
  simp only [poissonRectangleBubbleRep, poissonRectangleBubbleCombination, map_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem cellMeasure_finite (T : PoissonRectangle) : IsFiniteMeasure μ[T.cell] :=
  isFiniteMeasure_restrict.mpr (poissonRectangle_bounded T).measure_lt_top.ne

/-- The constant volume datum $R_T^0$ is the average of the physical $Q_1$
residual, which is the restriction of the load. -/
def poissonRectangleResidualMean (f : L²[Ω]) (i : I) : ℝ :=
  elementResidualMean (poissonRectangleCellResidual M f i)

variable (f : L²[Ω]) (uh : M.q1Space) (i : I)

private theorem integrable_cellBubble (v : Q[i]) : Integrable (rep[i] v) μ[C[i]] := by
  let := cellMeasure_finite (M.cells i)
  exact (((memSobolev_fn (v : H[C[i]])).memLp).ae_eq
    (fn_poissonRectangleBubbleRep _ _ v)).integrable (by norm_num)

private theorem integrable_edgeResidual_mul_bubble
    (g : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (v : Q[i]) (a : Fin 4) :
    Integrable (fun x => poissonRectangleEdgeResidual M R ΓD g uh (i, a) x * rep[i] v x)
      λ[(i, a)] := by
  exact (memLp_rectangle_edgeResidual M R D g uh (i, a)).integrable_mul
    (memLp_continuous_side M (i, a) (bubbleRep_continuous M D i v))

private def bubbleMoment (r : V → ℝ) (ν : Measure V)
    (hr : ∀ v : Q[i], Integrable (fun x => r x * rep[i] v x) ν) : Q[i] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∫ x, r x * rep[i] v x ∂ν
      map_add' := fun v w => by
        simp only [bubbleRep_add, mul_add]
        exact integral_add (hr v) (hr w)
      map_smul' := fun c v => by
        simp only [bubbleRep_smul, RingHom.id_apply, smul_eq_mul, mul_left_comm (r _) c,
          integral_const_mul] }

/-- The continuous local correction load in (1.94), using physical volume
and arclength. The polynomial representative supplies the actual side traces. -/
def poissonRectangleBubbleLoad (geom : PoissonRectangleSideRefinement M)
    (source : L²[Ω]) (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (trial : M.q1Space) (cellIndex : I) : Q[cellIndex] →L[ℝ] ℝ := by
  let bulk : Q[cellIndex] →L[ℝ] ℝ := bubbleMoment M D cellIndex
    (fun _ => poissonRectangleResidualMean M source cellIndex) μ[C[cellIndex]]
    (fun v => (integrable_cellBubble M D cellIndex v).const_mul _)
  let sides (a : Fin 4) : Q[cellIndex] →L[ℝ] ℝ := bubbleMoment M D cellIndex
    (poissonRectangleEdgeResidual M geom ΓD natural trial (cellIndex, a)) λ[(cellIndex, a)]
    (fun v => integrable_edgeResidual_mul_bubble M geom D trial cellIndex natural v a)
  exact bulk - ∑ a, sides a

/-- The local correction load has the volume and edge pairings of (1.94). -/
theorem poissonRectangleBubbleLoad_apply
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (v : Q[i]) :
    poissonRectangleBubbleLoad M D R f natural uh i v =
      (∫ x, poissonRectangleResidualMean M f i * rep[i] v x ∂μ[C[i]]) -
        ∑ a : Fin 4, (∫ x, poissonRectangleEdgeResidual M R ΓD natural uh (i, a) x *
          rep[i] v x ∂λ[(i, a)]) := by
  simp only [poissonRectangleBubbleLoad, sub_apply, sum_apply]
  rfl

/-- The finite-dimensional variational problem (1.94) on the physical bubble space. -/
def IsPoissonRectangleBubbleCorrection (geom : PoissonRectangleSideRefinement M)
    (source : L²[Ω]) (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (trial : M.q1Space) (cellIndex : I) (u : Q[cellIndex]) : Prop :=
  ∀ v : Q[cellIndex], Elliptic.dirichletForm C[cellIndex] (u : H[C[cellIndex]]) (v : H[C[cellIndex]]) =
    poissonRectangleBubbleLoad M D geom source natural trial cellIndex v

/-- The rectangular bubble correction is well posed for every residual load.
In particular, no Neumann compatibility condition is needed for this space. -/
theorem existsUnique_poissonRectangleBubbleCorrection
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) :
    ∃! u, IsPoissonRectangleBubbleCorrection M D R f natural uh i u := by
  obtain ⟨c, hc, h⟩ := poissonRectangleBubbleSpace_coercive (M.cells i)
    (poissonRectangleActiveBubbleSides D i)
  exact ((Elliptic.dirichletForm C[i]).restrict Q[i]).laxMilgram
    (poissonRectangleBubbleLoad M D R f natural uh i) hc h

/-- The solution of the physical local bubble correction problem. -/
def poissonRectangleBubbleCorrection (geom : PoissonRectangleSideRefinement M)
    (source : L²[Ω]) (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (trial : M.q1Space) (cellIndex : I) : Q[cellIndex] :=
  (existsUnique_poissonRectangleBubbleCorrection (M := M) (R := geom) (D := D)
    (f := source) (natural := natural) (uh := trial) (i := cellIndex)).exists.choose

/-- The local solution satisfies the energy identity against each selected
midpoint bubble and each linear combination in the correction space. -/
theorem poissonRectangleBubbleCorrection_spec
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (v : Q[i]) :
    Elliptic.dirichletForm C[i] (poissonRectangleBubbleCorrection M D R f natural uh i : H[C[i]])
      (v : H[C[i]]) =
      (∫ x, poissonRectangleResidualMean M f i * rep[i] v x ∂μ[C[i]]) -
        ∑ a : Fin 4, (∫ x, poissonRectangleEdgeResidual M R ΓD natural uh (i, a) x *
          rep[i] v x ∂λ[(i, a)]) := by
  exact ((existsUnique_poissonRectangleBubbleCorrection M R D f uh i natural).exists.choose_spec v).trans
    (poissonRectangleBubbleLoad_apply M R D f uh i natural v)

/-- **Equations (1.94)–(1.95)** of [elman2014finite]. The local estimator is
the gradient norm of the unique correction in the physical bubble space. -/
def poissonBubbleEstimator (geom : PoissonRectangleSideRefinement M)
    (source : L²[Ω]) (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (trial : M.q1Space) (cellIndex : I) : ℝ :=
  gradNorm (poissonRectangleBubbleCorrection M D geom source natural trial cellIndex : H[C[cellIndex]])

/-- Testing the correction with itself gives its squared energy estimator. -/
theorem poissonBubbleEstimator_sq
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) :
    poissonBubbleEstimator M D R f natural uh i ^ 2 =
      poissonRectangleBubbleLoad M D R f natural uh i (poissonRectangleBubbleCorrection M D R f natural uh i) :=
  ((Elliptic.dirichletForm_self_eq_gradNorm_sq C[i] _).symm.trans
    ((existsUnique_poissonRectangleBubbleCorrection M R D f uh i natural).exists.choose_spec _))

set_option maxHeartbeats 800000 in
-- The coercions from the nodal basis into the cell Sobolev space take extra elaboration.
/-- The nodal coefficients of the local correction satisfy the stiffness system
whose right-hand side is the residual load evaluated on the individual bubbles. -/
theorem poissonRectangleBubbleCorrection_mulVec
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) :
    let B := poissonRectangleBubbleBasis (M.cells i) (poissonRectangleActiveBubbleSides D i)
    let u := poissonRectangleBubbleCorrection M D R f natural uh i
    (poissonRectangleBubbleStiffness (M.cells i) (poissonRectangleActiveBubbleSides D i)).mulVec
      (B.equivFun u) = fun a => poissonRectangleBubbleLoad M D R f natural uh i (B a) := by
  dsimp only
  let B := poissonRectangleBubbleBasis (M.cells i) (poissonRectangleActiveBubbleSides D i)
  let u := poissonRectangleBubbleCorrection M D R f natural uh i
  let a : SesqForm ℝ Q[i] := (Elliptic.dirichletForm C[i]).restrict Q[i]
  change (a.gramMatrix B).mulVec (B.equivFun u) = _
  funext j
  rw [SesqForm.gramMatrix_mulVec_apply, ← B.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
  exact (existsUnique_poissonRectangleBubbleCorrection M R D f uh i natural).exists.choose_spec (B j)

set_option maxHeartbeats 800000 in
-- The matrix uses the dependent type of selected boundary sides.
/-- The local coefficients are the inverse stiffness matrix applied to the
volume and edge residual moments of the selected basis functions. -/
theorem poissonRectangleBubbleCorrection_eq_inverse_mulVec
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) :
    let A := poissonRectangleActiveBubbleSides D i
    let B := poissonRectangleBubbleBasis (M.cells i) A
    let K := poissonRectangleBubbleStiffness (M.cells i) A
    B.equivFun (poissonRectangleBubbleCorrection M D R f natural uh i) =
      K⁻¹.mulVec (fun a => poissonRectangleBubbleLoad M D R f natural uh i (B a)) := by
  let A := poissonRectangleActiveBubbleSides D i
  let B := poissonRectangleBubbleBasis (M.cells i) A
  let K := poissonRectangleBubbleStiffness (M.cells i) A
  let x := B.equivFun (poissonRectangleBubbleCorrection M D R f natural uh i)
  let b : BubbleIndex A → ℝ := fun a => poissonRectangleBubbleLoad M D R f natural uh i (B a)
  have h : K.mulVec x = b := poissonRectangleBubbleCorrection_mulVec M R D f uh i natural
  have hK : IsUnit K.det := K.isUnit_iff_isUnit_det.mp
    (poissonRectangleBubbleStiffness_posDef (M.cells i) A).isUnit
  change x = K⁻¹.mulVec b
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hK, Matrix.one_mulVec]

/-- **Equation (1.100)** of [elman2014finite]. On a cell with four interior
sides the unrestricted local Neumann equation, tested with the constant one,
requires that the volume load balance the sum of the outward half jumps.
The bubble correction itself is well posed without this compatibility condition. -/
theorem poissonRectangleNeumannFluxBalance
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (hInterior : ∀ a : Fin 4, ¬ poissonRectangleIsBoundarySide M R (i, a))
    (w vOne : H[C[i]]) (hOne : fn vOne =ᵐ[μ[C[i]]] fun _ => (1 : ℝ))
    (hEq : Elliptic.dirichletForm C[i] w vOne =
      (∫ _ : V, poissonRectangleResidualMean M f i ∂μ[C[i]]) -
        ∑ a : Fin 4, ∫ x, poissonRectangleEdgeResidual M R ΓD natural uh (i, a) x ∂λ[(i, a)]) :
    (∫ x, poissonRectangleCellResidual M f i x ∂μ[C[i]]) =
      ∑ a : Fin 4, ∫ x, (poissonRectangleOutwardFlux M R uh (i, a) x +
        poissonRectangleOutwardFlux M R uh (poissonRectanglePartner M R (i, a) (hInterior a)) x) /
          2 ∂λ[(i, a)] := by
  have hz (j : Fin 2) : weakDeriv vOne (MultiIndexLE.single j) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn C[i] contDiffOn_const hOne j
    exact h.mono fun x hx => by simpa using hx
  have hE : Elliptic.dirichletForm C[i] w vOne = 0 := by
    rw [Elliptic.dirichletForm_apply_inner]
    simp only [hz, inner_zero_right, Finset.sum_const_zero]
  have hM : (∫ _ : V, poissonRectangleResidualMean M f i ∂μ[C[i]]) =
      ∫ x, poissonRectangleCellResidual M f i x ∂μ[C[i]] := by
    let := cellMeasure_finite (M.cells i)
    exact integral_average _ _
  rw [hE, hM] at hEq
  refine (sub_eq_zero.mp hEq.symm).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [poissonRectangleEdgeResidual, dite_eq_right (hInterior a)]

end Correction

section Oscillation

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I) (f : L²[Ω]) (i : I)

private theorem cellMeasure_neZero (T : PoissonRectangle) : NeZero μ[T.cell] := by
  refine ⟨fun h => ?_⟩
  have hpos := T.cell.isOpen.measure_ne_zero (μ := volume) ⟨T.center, poissonRectangle_center_mem T⟩
  apply hpos
  have he := congrArg (fun μ : Measure V => μ univ) h
  simpa using he

/-- The $L^2$ oscillation of the $Q_1$ residual around its cell average. -/
def poissonRectangleResidualOscillation : ℝ :=
  letI := cellMeasure_finite (M.cells i)
  elementResidualOscillation (poissonRectangleCellResidual M f i)

/-- **Remark 1.25** of [elman2014finite]. If the load is constant almost
everywhere on this cell, the rectangular $Q_1$ consistency error is zero. -/
theorem remark_1_25 {c : ℝ} (h : (f : V → ℝ) =ᵐ[μ[(M.cells i).cell]] fun _ => c) :
    poissonRectangleResidualOscillation M f i = 0 := by
  let := cellMeasure_finite (M.cells i)
  let := cellMeasure_neZero (M.cells i)
  exact (elementResidualOscillation_eq_zero_iff _).2
    ⟨c, (Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) f).trans h⟩


/-- Subtracting a constant on a bounded rectangle preserves the
gradient seminorm and subtracts that constant from the representative. -/
theorem exists_poissonRectangle_centered_H1 (T : PoissonRectangle) (u : H[T.cell]) (a : ℝ) :
    ∃ v : H[T.cell], fn v =ᵐ[μ[T.cell]] (fun x => fn u x - a) ∧ gradNorm v = gradNorm u := by
  have ha : ContDiff ℝ 1 (fun _ : V => a) := contDiff_const
  have hm : MemSobolev (fun _ : V => a) 1 2 T.cell volume :=
    ha.memSobolev_of_isBounded (poissonRectangle_bounded T) 2
  obtain ⟨z, hz⟩ := (hm.memSobolevMultiIndex
    (b := (basisFun (Fin 2) ℝ).toBasis)).exists_sobolevMultiIndex
  refine ⟨u - z, (fn_sub u z).trans (Filter.EventuallyEq.rfl.sub hz), ?_⟩
  have hderiv (j : Fin 2) : weakDeriv z (MultiIndexLE.single j) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have h := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T.cell contDiffOn_const hz j
    exact h.mono fun x hx => by simpa using hx
  have hsub (j : Fin 2) : weakDeriv (u - z) (MultiIndexLE.single j) =
      weakDeriv u (MultiIndexLE.single j) - weakDeriv z (MultiIndexLE.single j) :=
    (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 T.cell volume (MultiIndexLE.single j)).map_sub u z
  simp only [Elliptic.gradNorm_eq_sqrt, hsub, hderiv, sub_zero]

/-- On an axis-aligned rectangle the $L^2$ distance of an $H^1$ function from
its volume average is bounded by its gradient times the longest side. -/
theorem poissonRectangle_poincare_centered :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : PoissonRectangle) (u : H[T.cell]),
      letI := cellMeasure_finite T
      elementResidualOscillation (weakDeriv u 0) ≤ C * T.size * gradNorm u := by
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_mean_zero
  refine ⟨C, hC, fun T u => ?_⟩
  let := cellMeasure_finite T
  let r := weakDeriv u 0
  let a := elementResidualMean r
  obtain ⟨v, hv, hg⟩ := exists_poissonRectangle_centered_H1 T u a
  have h0 : (∫ x, fn v x ∂μ[T.cell]) = 0 :=
    (integral_congr_ae hv).trans (integral_elementResidual_sub_mean r)
  have he : weakDeriv v 0 = r - Lp.const 2 μ[T.cell] a :=
    Lp.ext (hv.trans ((Lp.coeFn_sub r (Lp.const 2 μ[T.cell] a)).trans
      (Filter.EventuallyEq.rfl.sub (Lp.coeFn_const 2 μ[T.cell] a))).symm)
  change ‖r - Lp.const 2 μ[T.cell] a‖ ≤ C * T.size * gradNorm u
  rw [← he, ← hg]
  exact hP T v h0

/-- **Remark 1.25** of [elman2014finite]. A physical $Q_1$ residual whose
volume load has an $H^1$ representative has oscillation at most the longest
side times the $L^2$ gradient norm of that representative, with a uniform
constant over all axis-aligned rectangles. -/
theorem remark_1_25_H1_oscillation :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
      (f : L²[Ω]) (i : I) (u : H[(M.cells i).cell]),
      fn u =ᵐ[μ[(M.cells i).cell]] (f : V → ℝ) →
      poissonRectangleResidualOscillation M f i ≤ C * (M.cells i).size * gradNorm u := by
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_centered
  refine ⟨C, hC, fun {Ω} {I} M f i u hu => ?_⟩
  let T := M.cells i
  let := cellMeasure_finite T
  have hres : poissonRectangleCellResidual M f i = weakDeriv u 0 :=
    Lp.ext ((Lp.coeFn_monoMeasureL (Measure.restrict_mono (M.cell_le i) le_rfl) f).trans hu.symm)
  change elementResidualOscillation (poissonRectangleCellResidual M f i) ≤ _
  rw [hres]
  exact hP T u


/-- The actual rectangular volume residual less its mean. -/
def poissonRectangleResidualDefect : L²[(M.cells i).cell] :=
  letI := cellMeasure_finite (M.cells i)
  poissonRectangleCellResidual M f i -
    Lp.const 2 μ[(M.cells i).cell] (poissonRectangleResidualMean M f i)

private theorem poissonRectangleResidualDefect_ae_eq :
    (poissonRectangleResidualDefect M f i : V → ℝ) =ᵐ[μ[(M.cells i).cell]]
      fun x => poissonRectangleCellResidual M f i x - poissonRectangleResidualMean M f i := by
  let := cellMeasure_finite (M.cells i)
  exact (Lp.coeFn_sub _ _).trans
    (Filter.EventuallyEq.rfl.sub (Lp.coeFn_const _ _ _))

/-- The centered rectangular residual annihilates constants in its volume pairing. -/
theorem poissonRectangleResidualDefect_integral :
    (∫ x, poissonRectangleResidualDefect M f i x ∂μ[(M.cells i).cell]) = 0 := by
  let := cellMeasure_finite (M.cells i)
  exact (integral_congr_ae (poissonRectangleResidualDefect_ae_eq M f i)).trans
    (integral_elementResidual_sub_mean (poissonRectangleCellResidual M f i))

private theorem poissonRectangleResidualDefect_inner_const (a : ℝ) :
    letI := cellMeasure_finite (M.cells i)
    ⟪poissonRectangleResidualDefect M f i, Lp.const 2 μ[(M.cells i).cell] a⟫_ℝ = 0 := by
  let := cellMeasure_finite (M.cells i)
  rw [L2.inner_eq_integral_mul]
  calc
    _ = ∫ x, poissonRectangleResidualDefect M f i x * a ∂μ[(M.cells i).cell] :=
      integral_congr_ae (Filter.EventuallyEq.rfl.mul (Lp.coeFn_const _ _ _))
    _ = 0 := by rw [integral_mul_const, poissonRectangleResidualDefect_integral, zero_mul]

/-- The consistency contribution of replacing the actual volume load by its
cell mean is bounded for every $H^1$ test, for general $L^2$ data. -/
theorem poissonRectangleResidualDefect_load_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
      (f : L²[Ω]) (i : I) (v : H[(M.cells i).cell]),
      |Elliptic.load (M.cells i).cell (poissonRectangleResidualDefect M f i) v| ≤
        C * (M.cells i).size * poissonRectangleResidualOscillation M f i * gradNorm v := by
  obtain ⟨C, hC, hP⟩ := poissonRectangle_poincare_centered
  refine ⟨C, hC, fun {Ω} {I} M f i v => ?_⟩
  let T := M.cells i
  let := cellMeasure_finite T
  let r := poissonRectangleResidualDefect M f i
  let v₀ := weakDeriv v 0 - Lp.const 2 μ[T.cell] (elementResidualMean (weakDeriv v 0))
  have hp : ‖v₀‖ ≤ C * T.size * gradNorm v := hP T v
  have hzero : ⟪r, Lp.const 2 μ[T.cell] (elementResidualMean (weakDeriv v 0))⟫_ℝ = 0 :=
    poissonRectangleResidualDefect_inner_const M f i _
  have he : ⟪r, v₀⟫_ℝ = Elliptic.load T.cell r v := by
    simp only [v₀, inner_sub_right, hzero, sub_zero, Elliptic.load_apply_inner]
  calc
    _ = |⟪r, v₀⟫_ℝ| := congrArg abs he.symm
    _ ≤ ‖r‖ * ‖v₀‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖r‖ * (C * T.size * gradNorm v) := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := by
      change ‖r‖ * (C * T.size * gradNorm v) = C * T.size * ‖r‖ * gradNorm v
      ring

end Oscillation

section CorrectionOscillation

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (D : Finset (I × Fin 4)) (R : PoissonRectangleSideRefinement M)
  (f : L²[Ω]) (uh : M.q1Space) (i : I)

local notation "C[" i "]" => cell M i
local notation "ΓD" => PoissonRectangleQ1Mesh.essentialSides M D
local notation "ΓN" => (frontier (Ω : Set V) \ ΓD)
local notation "Q[" i "]" =>
  poissonRectangleBubbleSpace (PoissonRectanglePartition.cells M.toPoissonRectanglePartition i)
    (poissonRectangleActiveBubbleSides D i)

/-- The bubble load with the full volume residual. Its side residuals are
exactly those of the projected correction in (1.94). -/
def poissonRectangleFullBubbleLoad
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) : Q[i] →L[ℝ] ℝ :=
  poissonRectangleBubbleLoad M D R f natural uh i +
    (Elliptic.load C[i] (poissonRectangleResidualDefect M f i)).comp (Q[i]).subtypeL

/-- Replacing the mean volume term by the full volume term leaves the
side contributions to the bubble load unchanged. -/
theorem poissonRectangleFullBubbleLoad_apply
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (v : Q[i]) :
    letI := cellMeasure_finite (M.cells i)
    poissonRectangleFullBubbleLoad M D R f uh i natural v =
      poissonRectangleBubbleLoad M D R f natural uh i v -
        Elliptic.load C[i] (Lp.const 2 μ[C[i]] (poissonRectangleResidualMean M f i)) (v : H[C[i]]) +
        Elliptic.load C[i] (poissonRectangleCellResidual M f i) (v : H[C[i]]) := by
  unfold poissonRectangleFullBubbleLoad
  simp only [add_apply, ContinuousLinearMap.comp_apply, Elliptic.load_apply_inner]
  change _ + ⟪poissonRectangleResidualDefect M f i, weakDeriv (v : H[C[i]]) 0⟫_ℝ = _
  simp only [poissonRectangleResidualDefect, inner_sub_left]
  ring

/-- The full-volume correction is uniquely solvable on the same physical bubble space. -/
theorem existsUnique_poissonRectangleFullBubbleCorrection
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) :
    ∃! u : Q[i], ∀ v : Q[i], Elliptic.dirichletForm C[i] (u : H[C[i]]) (v : H[C[i]]) =
      poissonRectangleFullBubbleLoad M D R f uh i natural v := by
  obtain ⟨c, hc, h⟩ := poissonRectangleBubbleSpace_coercive (M.cells i)
    (poissonRectangleActiveBubbleSides D i)
  exact ((Elliptic.dirichletForm C[i]).restrict Q[i]).laxMilgram
    (poissonRectangleFullBubbleLoad M D R f uh i natural) hc h

/-- The bubble correction driven by the unprojected volume residual. -/
def poissonRectangleFullBubbleCorrection
    (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) : Q[i] :=
  (existsUnique_poissonRectangleFullBubbleCorrection M D R f uh i natural).exists.choose

private theorem gradNorm_reverse_triangle (T : PoissonRectangle) (u v : H[T.cell]) :
    |gradNorm u - gradNorm v| ≤ gradNorm (u - v) := by
  have h : grad (u - v) = grad u - grad v := by
    ext1 j
    exact (weakDerivL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 T.cell volume
      (MultiIndexLE.single j)).map_sub u v
  simp only [gradNorm, h]
  exact abs_norm_sub_norm_le _ _

/-- The general $L^2$ volume oscillation contributes at most $C h_T$ times
its cell norm to the gradient of the difference between the two corrections.
The same bound controls the change in the gradient estimator. -/
theorem poissonRectangleBubbleEstimator_oscillation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
      (D : Finset (I × Fin 4)) (R : PoissonRectangleSideRefinement M)
      (f : L²[Ω]) (uh : M.q1Space) (i : I)
      (natural : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict
        (frontier (Ω : Set V) \ M.essentialSides D))),
      let w := (poissonRectangleFullBubbleCorrection M D R f uh i natural : H[(M.cells i).cell])
      let e := (poissonRectangleBubbleCorrection M D R f natural uh i : H[(M.cells i).cell])
      gradNorm (w - e) ≤ C * (M.cells i).size * poissonRectangleResidualOscillation M f i ∧
        |gradNorm w - poissonBubbleEstimator M D R f natural uh i| ≤
          C * (M.cells i).size * poissonRectangleResidualOscillation M f i := by
  obtain ⟨C, hC, hdefect⟩ := poissonRectangleResidualDefect_load_bound
  refine ⟨C, hC, fun {Ω} {I} M D R f uh i natural => ?_⟩
  let T := M.cells i
  let w := poissonRectangleFullBubbleCorrection M D R f uh i natural
  let e := poissonRectangleBubbleCorrection M D R f natural uh i
  let q := w - e
  let v : H[T.cell] := q
  have hw := (existsUnique_poissonRectangleFullBubbleCorrection M D R f uh i natural).exists.choose_spec q
  have he := (existsUnique_poissonRectangleBubbleCorrection M R D f uh i natural).exists.choose_spec q
  have henergy : Elliptic.dirichletForm T.cell v v =
      Elliptic.load T.cell (poissonRectangleResidualDefect M f i) v := by
    change Elliptic.dirichletForm T.cell ((w : H[T.cell]) - (e : H[T.cell])) v = _
    change Elliptic.dirichletForm T.cell (w : H[T.cell]) v = _ at hw
    change Elliptic.dirichletForm T.cell (e : H[T.cell]) v =
      poissonRectangleBubbleLoad M D R f natural uh i q at he
    rw [map_sub, sub_apply, hw, he]
    simp [poissonRectangleFullBubbleLoad, v]
    rfl
  have htest := hdefect M f i v
  rw [← henergy, Elliptic.dirichletForm_self_eq_gradNorm_sq, abs_of_nonneg (sq_nonneg _)] at htest
  have hbound : gradNorm v ≤ C * T.size * poissonRectangleResidualOscillation M f i := by
    by_cases hz : gradNorm v = 0
    · have hsize : 0 ≤ T.size := T.width_pos.le.trans (le_max_left _ _)
      have hosc : 0 ≤ poissonRectangleResidualOscillation M f i :=
        (show 0 ≤ ‖poissonRectangleResidualDefect M f i‖ from norm_nonneg _)
      rw [hz]
      exact mul_nonneg (mul_nonneg hC.le hsize) hosc
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using htest)
        (lt_of_le_of_ne (gradNorm_nonneg _) (Ne.symm hz))
  exact ⟨hbound, (gradNorm_reverse_triangle T (w : H[T.cell]) (e : H[T.cell])).trans hbound⟩

end CorrectionOscillation

end
end ElmanSilvesterWathen.Chapter01
