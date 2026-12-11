/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds

/-!
# Elman, Silvester and Wathen, Chapter 1: Side chains at fitted rectangle vertices

The four physical corner slots describe the cells incident to a vertex. Consecutive occupied slots
share a whole side. At a free vertex there is a short chain between any two incident cells. At a
vertex on the exterior boundary, every incident cell has a short chain to an exterior side. This
material accompanies Chapter 1 of [elman2014finite].
-/

open EuclideanSpace Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

/-- The physical arclength of an axis-aligned rectangular side. -/
def poissonRectangleSideLength (T : PoissonRectangle) (e : Fin 4) : ℝ :=
  ![T.width, T.height] (poissonRectangleSideTangent e)

/-- Every side of a nondegenerate Poisson rectangle has positive length. -/
theorem poissonRectangleSideLength_pos (T : PoissonRectangle) (e : Fin 4) :
    0 < poissonRectangleSideLength T e := by
  fin_cases e <;> first | exact T.width_pos | exact T.height_pos

private theorem cornerCoordinate (T : PoissonRectangle) (i : Fin 4) (k : Fin 2) :
    T.vertex i k = (![T.width / 2, T.height / 2] : Fin 2 → ℝ) k *
      q1Axis (quadrilateralVertexIndex i k) + T.center k := by
  change (T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) +
    T.center) k = _
  rw [PiLp.add_apply, PoissonRectangle.linearPart_apply]
  rfl

/-- The ordered endpoints of a rectangle side differ by a positive
multiple of its coordinate tangent. -/
theorem poissonRectangle_side_chord_eq_tangent (T : PoissonRectangle) (e : Fin 4) :
    T.vertex (PoissonRectangle.edgeEnd e) - T.vertex (PoissonRectangle.edgeStart e) =
      poissonRectangleSideLength T e • EuclideanSpace.single (poissonRectangleSideTangent e) 1 := by
  ext k
  fin_cases e <;> fin_cases k <;>
    norm_num [PiLp.sub_apply, PiLp.smul_apply, cornerCoordinate, PoissonRectangle.edgeStart,
      PoissonRectangle.edgeEnd, quadrilateralVertexIndex, q1Axis, poissonRectangleSideLength,
      poissonRectangleSideTangent]

private theorem corner_at_tangent_endpoint (T : PoissonRectangle) (e j : Fin 4) :
    let k := poissonRectangleSideTangent e
    T.vertex j k = T.vertex (PoissonRectangle.edgeStart e) k ∨
      T.vertex j k = T.vertex (PoissonRectangle.edgeEnd e) k := by
  fin_cases e <;> fin_cases j <;>
    norm_num [cornerCoordinate, PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      quadrilateralVertexIndex, q1Axis, poissonRectangleSideTangent]

private theorem side_lineMap_not_corner (T : PoissonRectangle) (e : Fin 4) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (j : Fin 4) :
    AffineMap.lineMap (T.vertex (PoissonRectangle.edgeStart e))
      (T.vertex (PoissonRectangle.edgeEnd e)) t ≠ T.vertex j := by
  let k := poissonRectangleSideTangent e
  let P := T.vertex (PoissonRectangle.edgeStart e)
  let Q := T.vertex (PoissonRectangle.edgeEnd e)
  let l := poissonRectangleSideLength T e
  have hl : 0 < l := poissonRectangleSideLength_pos T e
  have hPQ : Q - P = l • EuclideanSpace.single k 1 := poissonRectangle_side_chord_eq_tangent T e
  have hQ : Q k - P k = l := by
    have h := congrArg (fun x : V => x k) hPQ
    simpa only [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_eq_same,
      smul_eq_mul, mul_one]
      using h
  intro he
  have h := congrArg (fun x : V => x k) he
  change AffineMap.lineMap P Q t k = T.vertex j k at h
  rw [AffineMap.lineMap_apply_module', hPQ] at h
  simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_eq_same,
    smul_eq_mul, mul_one] at h
  rcases corner_at_tangent_endpoint T e j with hj | hj
  · rw [show T.vertex j k = P k from hj] at h
    nlinarith only [h, mul_pos ht.1 hl]
  · rw [show T.vertex j k = Q k from hj] at h
    nlinarith only [h, hQ, mul_pos (sub_pos.mpr ht.2) hl]

private theorem common_side_interior_of_cornerRay (T S : PoissonRectangle) (e f : Fin 4)
    (hdir : poissonRectangleSideTangent e = poissonRectangleSideTangent f)
    (hcorner : T.vertex (PoissonRectangle.edgeStart e) = S.vertex (PoissonRectangle.edgeStart f) ∨
      T.vertex (PoissonRectangle.edgeEnd e) = S.vertex (PoissonRectangle.edgeEnd f)) :
    ∃ x ∈ T.edge e, x ∈ S.edge f ∧ (∀ j, x ≠ T.vertex j) ∧ (∀ j, x ≠ S.vertex j) := by
  let P := T.vertex (PoissonRectangle.edgeStart e)
  let Q := T.vertex (PoissonRectangle.edgeEnd e)
  let P' := S.vertex (PoissonRectangle.edgeStart f)
  let Q' := S.vertex (PoissonRectangle.edgeEnd f)
  let u : V := EuclideanSpace.single (poissonRectangleSideTangent e) 1
  let l := poissonRectangleSideLength T e
  let l' := poissonRectangleSideLength S f
  let d := min l l' / 2
  have hl : 0 < l := poissonRectangleSideLength_pos T e
  have hl' : 0 < l' := poissonRectangleSideLength_pos S f
  have hd : 0 < d := div_pos (lt_min hl hl') (by norm_num)
  have hdl : d < l := (half_lt_self (lt_min hl hl')).trans_le (min_le_left _ _)
  have hdl' : d < l' := (half_lt_self (lt_min hl hl')).trans_le (min_le_right _ _)
  have ht : d / l ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd hl, (div_lt_one hl).mpr hdl⟩
  have ht' : d / l' ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd hl', (div_lt_one hl').mpr hdl'⟩
  have hPQ : Q - P = l • u := poissonRectangle_side_chord_eq_tangent T e
  have hPQ' : Q' - P' = l' • u := by
    simpa only [u, hdir] using poissonRectangle_side_chord_eq_tangent S f
  have hpair : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ t' ∈ Ioo (0 : ℝ) 1,
      AffineMap.lineMap P Q t = AffineMap.lineMap P' Q' t' := by
    rcases hcorner with hP | hQ
    · refine ⟨d / l, ht, d / l', ht', ?_⟩
      change P = P' at hP
      rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', hPQ, hPQ', hP,
        smul_smul, smul_smul, div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hl'.ne']
    · refine ⟨1 - d / l, ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩,
        1 - d / l', ⟨sub_pos.mpr ht'.2, sub_lt_self _ ht'.1⟩, ?_⟩
      change Q = Q' at hQ
      rw [AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply_one_sub,
        AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
        show P - Q = -(Q - P) from (neg_sub _ _).symm, show P' - Q' = -(Q' - P')
        from (neg_sub _ _).symm,
        hPQ, hPQ', smul_neg, smul_neg, smul_smul, smul_smul,
        div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hl'.ne', hQ]
  obtain ⟨t, ht, t', ht', heq⟩ := hpair
  refine ⟨AffineMap.lineMap P Q t, lineMap_mem_segment' P Q (Ioo_subset_Icc_self ht), ?_, ?_, ?_⟩
  · exact heq.symm ▸ lineMap_mem_segment' P' Q' (Ioo_subset_Icc_self ht')
  · exact side_lineMap_not_corner T e ht
  · rw [heq]
    exact side_lineMap_not_corner S f ht'

/-- Distinct cells that extend from a common corner in the same coordinate
direction share a full side in a fitted mesh. -/
theorem poissonRectangle_exists_partner_of_common_corner_ray
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) {i j : I} (hij : i ≠ j) (e f : Fin 4)
    (hdir : poissonRectangleSideTangent e = poissonRectangleSideTangent f)
    (hcorner : (M.cells i).vertex (PoissonRectangle.edgeStart e) =
      (M.cells j).vertex (PoissonRectangle.edgeStart f) ∨
      (M.cells i).vertex (PoissonRectangle.edgeEnd e) =
      (M.cells j).vertex (PoissonRectangle.edgeEnd f)) :
    ∃ a : Fin 4, ∃ h : ¬ poissonRectangleIsBoundarySide M R (i, a),
      (poissonRectanglePartner M R (i, a) h).1 = j := by
  obtain ⟨x, hi, hj, hvi, hvj⟩ :=
    common_side_interior_of_cornerRay (M.cells i) (M.cells j) e f hdir hcorner
  rcases M.meet i j hij x ((M.cells i).edge_subset_closure_cell _ hi)
      ((M.cells j).edge_subset_closure_cell _ hj) with ⟨a, _, ha, _⟩ | ⟨a, b, ha, hb, _⟩
  · exact (hvi a ha).elim
  · have he : poissonRectangleSideEndpoints M (i, a) = poissonRectangleSideEndpoints M (j, b) :=
      Prod.ext ha hb
    rcases poissonRectangleSide_eq_or_partner_of_endpoints M R (i, a) (j, b) he with h | ⟨h, h'⟩
    · exact (hij ((congrArg Prod.fst h).symm)).elim
    · exact ⟨a, h, (congrArg Prod.fst h').symm⟩

/-- The four physical rectangle corners are distinct. -/
theorem poissonRectangle_corner_injective (T : PoissonRectangle) : Function.Injective T.vertex := by
  intro i j h
  change T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) + T.center =
    T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex j)) + T.center at h
  have hv := T.linearPart.injective (add_right_cancel h)
  apply (show Function.Injective quadrilateralVertexIndex from by decide)
  funext k
  exact q1Axis_injective (congrArg (fun x : V => x k) hv)

/-- Only the two endpoint slots of a side are corners on that side. -/
theorem poissonRectangle_corner_mem_side_iff (T : PoissonRectangle) (i e : Fin 4) :
    T.vertex i ∈ T.edge e ↔ i = PoissonRectangle.edgeStart e ∨ i = PoissonRectangle.edgeEnd e := by
  constructor
  · intro hx
    rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, he⟩ := hx
    rcases ht.1.eq_or_lt with h | h
    · left
      subst t
      exact poissonRectangle_corner_injective T (by simpa using he.symm)
    rcases ht.2.lt_or_eq with h' | h'
    · exact (side_lineMap_not_corner T e ⟨h, h'⟩ i he).elim
    · right
      subst t
      exact poissonRectangle_corner_injective T (by simpa using he.symm)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- Every fitted cell whose closure meets a mesh vertex uses that point
as one of its own corners. -/
theorem poissonRectangle_corner_of_vertex_mem_closure {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) {x : V} (hx : x ∈ M.vertexSet)
    (j : I) (hj : x ∈ closure ((M.cells j).cell : Set V)) :
    ∃ r : Fin 4, (M.cells j).vertex r = x := by
  obtain ⟨⟨i, r⟩, hr⟩ := hx
  change (M.cells i).vertex r = x at hr
  by_cases hij : i = j
  · subst j
    exact ⟨r, hr⟩
  have hi := hr ▸ (M.cells i).vertex_mem_closure_cell r
  rcases M.meet i j hij x hi hj with ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb, he⟩
  · exact ⟨b, hb.symm⟩
  have h : (M.cells i).vertex r ∈ (M.cells i).edge a := hr.symm ▸ he
  rcases (poissonRectangle_corner_mem_side_iff (M.cells i) r a).mp h with h' | h'
  · exact ⟨PoissonRectangle.edgeStart b, ha.symm.trans (h' ▸ hr)⟩
  · exact ⟨PoissonRectangle.edgeEnd b, hb.symm.trans (h' ▸ hr)⟩

/-- Consecutive corner slots at a common vertex correspond to cells
joined by a full physical side. -/
theorem poissonRectangle_partner_of_consecutive_cornerSlots {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    {i j : I} (a : Fin 4)
    (h : (M.cells i).vertex a = (M.cells j).vertex (a + 1)) :
    ∃ e : Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R (i, e),
      (poissonRectanglePartner M R (i, e) he).1 = j := by
  have hij : i ≠ j := by
    intro hij
    subst j
    have ha := poissonRectangle_corner_injective (M.cells i) h
    exact (show ∀ a : Fin 4, a ≠ a + 1 by decide) a ha
  fin_cases a
  · exact poissonRectangle_exists_partner_of_common_corner_ray M R hij 3 1 rfl (Or.inl h)
  · exact poissonRectangle_exists_partner_of_common_corner_ray M R hij 0 2 rfl (Or.inr h)
  · exact poissonRectangle_exists_partner_of_common_corner_ray M R hij 1 3 rfl (Or.inr h)
  · exact poissonRectangle_exists_partner_of_common_corner_ray M R hij 2 0 rfl (Or.inl h)

private def cornerDirection (a : Fin 4) : V :=
  WithLp.toLp 2 (fun k => -q1Axis (quadrilateralVertexIndex a k))

private theorem rectangleClosure_coordinate_between (T : PoissonRectangle) (k : Fin 2)
    {x : V} (hx : x ∈ closure (T.cell : Set V)) :
    x k ∈ Icc
      (T.center k - (![T.width, T.height] : Fin 2 → ℝ) k / 2)
      (T.center k + (![T.width, T.height] : Fin 2 → ℝ) k / 2) := by
  refine closure_minimal (t := (fun y : V => y k) ⁻¹' Icc _ _) ?_
    (isClosed_Icc.preimage (EuclideanSpace.proj k).continuous) hx
  intro y hy
  rw [PoissonRectangle.cell, EuclideanSpace.mem_rect] at hy
  fin_cases k
  · exact ⟨hy.1.le, hy.2.1.le⟩
  · exact ⟨hy.2.2.1.le, hy.2.2.2.le⟩

set_option maxHeartbeats 800000 in
-- The possible corner slots are compared in both physical coordinates.
private theorem rectangle_corner_slot_of_inward_sample (T : PoissonRectangle) (a r : Fin 4)
    {t : ℝ} (ht : 0 < t)
    (hx : T.vertex r + t • cornerDirection a ∈ closure (T.cell : Set V)) : r = a := by
  have hx₀ := rectangleClosure_coordinate_between T 0 hx
  have hx₁ := rectangleClosure_coordinate_between T 1 hx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cornerCoordinate,
    cornerDirection, Set.mem_Icc] at hx₀ hx₁
  fin_cases a <;> fin_cases r <;>
    norm_num [q1Axis, quadrilateralVertexIndex] at hx₀ hx₁ ⊢ <;>
    exfalso <;> linarith only [hx₀.1, hx₀.2, hx₁.1, hx₁.2, ht]

/-- An interior mesh vertex has a physical cell in each of the four
corner slots. A sufficiently small probe in each coordinate quadrant
meets only cells whose closures contain the vertex. -/
theorem poissonRectangle_exists_cell_at_interior_corner {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (z : M.Vertex) (hz : z.val ∈ (Ω : Set V))
    (a : Fin 4) : ∃ i : I, (M.cells i).vertex a = z.val := by
  classical
  let _ := Fintype.ofFinite I
  let S := Finset.univ.filter (fun i => z.val ∉ closure ((M.cells i).cell : Set V))
  let A := ⋃ i ∈ S, closure ((M.cells i).cell : Set V)
  have hA : IsClosed A := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hzA : z.val ∉ A := by
    intro hzA
    obtain ⟨i, hi, hm⟩ := Set.mem_iUnion₂.mp hzA
    exact (Finset.mem_filter.mp hi).2 hm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (Ω.isOpen.sdiff hA) z.val ⟨hz, hzA⟩
  let v := cornerDirection a
  let t := ε / (2 * (‖v‖ + 1))
  have ht : 0 < t := by
    dsimp only [t]
    exact div_pos hε (by positivity)
  let x := z.val + t • v
  have hx : x ∈ Metric.ball z.val ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖z.val + t • v - z.val‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    change ε / (2 * (‖v‖ + 1)) * ‖v‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith only [hε, mul_nonneg hε.le (norm_nonneg v)]
  have hxU := hball hx
  have hxC : x ∈ closure (Ω : Set V) := subset_closure hxU.1
  obtain ⟨K, hK⟩ := Set.mem_iUnion.mp (M.triangulation.closure_eq_iUnion_closedK ▸ hxC)
  let i := M.owner K
  have hi : x ∈ closure ((M.cells i).cell : Set V) := M.triangle_in_cell K hK
  have hzi : z.val ∈ closure ((M.cells i).cell : Set V) := by
    by_contra hn
    exact hxU.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩, hi⟩)
  obtain ⟨r, hr⟩ := poissonRectangle_corner_of_vertex_mem_closure M z.property i hzi
  have hx' : (M.cells i).vertex r + t • cornerDirection a ∈ closure ((M.cells i).cell : Set V) := by
    rw [hr]
    exact hi
  have he := rectangle_corner_slot_of_inward_sample (M.cells i) a r ht hx'
  exact ⟨i, he ▸ hr⟩

private theorem rectangle_inward_sample_mem (T : PoissonRectangle) (a : Fin 4)
    {t : ℝ} (ht : 0 < t) (hw : t < T.width) (hh : t < T.height) :
    T.vertex a + t • cornerDirection a ∈ (T.cell : Set V) := by
  rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cornerCoordinate, cornerDirection]
  fin_cases a <;>
    norm_num [q1Axis, quadrilateralVertexIndex] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ht, hw, hh]

/-- Two cells using the same corner slot at a vertex coincide. Otherwise
a short sample into that quadrant would belong to both cell interiors. -/
theorem poissonRectangle_same_cornerSlot_eq {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) {i j : I} (a : Fin 4)
    (h : (M.cells i).vertex a = (M.cells j).vertex a) : i = j := by
  by_contra hij
  let T := M.cells i
  let S := M.cells j
  let s := min (min T.width T.height) (min S.width S.height)
  have hs : 0 < s := lt_min (lt_min T.width_pos T.height_pos) (lt_min S.width_pos S.height_pos)
  let t := s / 2
  have ht : 0 < t := half_pos hs
  have hts : t < s := half_lt_self hs
  have hi := rectangle_inward_sample_mem T a ht
    (hts.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (hts.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hj := rectangle_inward_sample_mem S a ht
    (hts.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (hts.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  exact Set.disjoint_left.mp (M.pairwise_disjoint hij) hi (h.symm ▸ hj)

private theorem vertex_sideChain_of_all_cornerSlots {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (z : M.Vertex) (hSlots : ∀ a : Fin 4, ∃ i : I, (M.cells i).vertex a = z.val) (i j : I)
    (hi : ∃ a : Fin 4, (M.cells i).vertex a = z.val)
    (hj : ∃ a : Fin 4, (M.cells j).vertex a = z.val) :
    ∃ (cells : ℕ → I) (m : ℕ), m ≤ 3 ∧ cells 0 = i ∧ cells m = j ∧
      (∀ k, ∃ a : Fin 4, (M.cells (cells k)).vertex a = z.val) ∧
      ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
        cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1 := by
  classical
  choose c hc using hSlots
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  let m : ℕ := (b - a).val
  let cells (k : ℕ) := c (a + Fin.ofNat 4 k)
  have hm : m ≤ 3 := Nat.lt_succ_iff.mp (b - a).isLt
  have h0 : cells 0 = i := by
    change c (a + 0) = i
    rw [add_zero]
    exact poissonRectangle_same_cornerSlot_eq M a ((hc a).trans ha.symm)
  have hstep (k : ℕ) : a + Fin.ofNat 4 (k + 1) = (a + Fin.ofNat 4 k) + 1 := by
    apply Fin.ext
    simp [Fin.val_add, Fin.ofNat]
    omega
  have hend : cells m = j := by
    change c (a + Fin.ofNat 4 (b - a).val) = j
    have he : Fin.ofNat 4 (b - a).val = b - a := by
      exact Fin.ext (Nat.mod_eq_of_lt (b - a).isLt)
    rw [he, add_comm a, sub_add_cancel]
    exact poissonRectangle_same_cornerSlot_eq M b ((hc b).trans hb.symm)
  refine ⟨cells, m, hm, h0, hend, fun k => ⟨_, hc (a + Fin.ofNat 4 k)⟩, ?_⟩
  intro k _
  obtain ⟨e, he, hp⟩ := poissonRectangle_partner_of_consecutive_cornerSlots M R
    (a + Fin.ofNat 4 k) ((hc _).trans (hc _).symm)
  refine ⟨(cells k, e), he, rfl, ?_⟩
  change c (a + Fin.ofNat 4 (k + 1)) =
    (poissonRectanglePartner M R (cells k, e) he).1
  rw [hstep]
  exact hp.symm

/-- Any two cells incident to an interior fitted vertex are joined by at
most three whole-side steps through cells incident to that same vertex. -/
theorem poissonRectangle_interior_vertex_sideChain {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (z : M.Vertex) (hz : z.val ∈ (Ω : Set V)) (i j : I)
    (hi : ∃ a : Fin 4, (M.cells i).vertex a = z.val)
    (hj : ∃ a : Fin 4, (M.cells j).vertex a = z.val) :
    ∃ (cells : ℕ → I) (m : ℕ), m ≤ 3 ∧ cells 0 = i ∧ cells m = j ∧
      (∀ k, ∃ a : Fin 4, (M.cells (cells k)).vertex a = z.val) ∧
      ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
        cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1 :=
  vertex_sideChain_of_all_cornerSlots M R z (poissonRectangle_exists_cell_at_interior_corner M z hz)
    i j hi hj

/-- Across an interior physical side the neighboring cell uses the
opposite local side index. -/
theorem poissonRectangle_partner_side_eq_opposite {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e) :
    (poissonRectanglePartner M R e he).2 = e.2 + 2 := by
  let f := poissonRectanglePartner M R e he
  let T := M.cells e.1
  let S := M.cells f.1
  obtain ⟨hEndpoints, hne⟩ := poissonRectanglePartner_endpoints M R e he
  have hP : S.vertex (PoissonRectangle.edgeStart f.2) = T.vertex (PoissonRectangle.edgeStart e.2) :=
    congrArg Prod.fst hEndpoints
  have hQ : S.vertex (PoissonRectangle.edgeEnd f.2) = T.vertex (PoissonRectangle.edgeEnd e.2) :=
    congrArg Prod.snd hEndpoints
  let a := poissonRectangleSideTangent e.2
  let b := poissonRectangleSideTangent f.2
  have hChord : poissonRectangleSideLength T e.2 • EuclideanSpace.single a (1 : ℝ) =
      poissonRectangleSideLength S f.2 • EuclideanSpace.single b (1 : ℝ) := by
    rw [← poissonRectangle_side_chord_eq_tangent T e.2,
      ← poissonRectangle_side_chord_eq_tangent S f.2, hP, hQ]
  have hab : a = b := by
    by_contra hn
    have h := congrArg (fun x : V => x a) hChord
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_eq_same,
      PiLp.single_apply, ite_eq_right hn, mul_one, mul_zero] at h
    exact (poissonRectangleSideLength_pos T e.2).ne' h
  have hidx : ∀ i j : Fin 4, poissonRectangleSideTangent i = poissonRectangleSideTangent j →
      i = j ∨ j = i + 2 := by decide
  rcases hidx e.2 f.2 hab with hEq | hOpp
  · have hP' : S.vertex (PoissonRectangle.edgeStart e.2) =
        T.vertex (PoissonRectangle.edgeStart e.2) := by
      simpa only [← hEq] using hP
    exact (hne (poissonRectangle_same_cornerSlot_eq M _ hP')).elim
  · exact hOpp

/-- Local side crossed when moving one slot counterclockwise around a
mesh vertex. -/
def poissonRectangleCornerSuccessorSide (a : Fin 4) : Fin 4 := ![3, 0, 1, 2] a

/-- An interior side in the successor direction has its neighboring
corner in the next slot at the same physical vertex. -/
theorem poissonRectangle_partner_successor_corner {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (i : I) (a : Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R (i, poissonRectangleCornerSuccessorSide a)) :
    let e := (i, poissonRectangleCornerSuccessorSide a)
    let f := poissonRectanglePartner M R e he
    (M.cells f.1).vertex (a + 1) = (M.cells i).vertex a := by
  let e := (i, poissonRectangleCornerSuccessorSide a)
  let f := poissonRectanglePartner M R e he
  have hside := poissonRectangle_partner_side_eq_opposite M R e he
  have h := (poissonRectanglePartner_endpoints M R e he).1
  have hP : (M.cells f.1).vertex (PoissonRectangle.edgeStart f.2) =
      (M.cells i).vertex (PoissonRectangle.edgeStart e.2) := congrArg Prod.fst h
  have hQ : (M.cells f.1).vertex (PoissonRectangle.edgeEnd f.2) =
      (M.cells i).vertex (PoissonRectangle.edgeEnd e.2) := congrArg Prod.snd h
  rw [show f.2 = e.2 + 2 from hside] at hP hQ
  change (M.cells f.1).vertex (a + 1) = (M.cells i).vertex a
  fin_cases a
  · exact hP
  · exact hQ
  · exact hQ
  · exact hP

private theorem corner_slot_succ (a : Fin 4) (k : ℕ) :
    a + Fin.ofNat 4 (k + 1) = a + Fin.ofNat 4 k + 1 := by
  apply Fin.ext
  simp [Fin.val_add, Fin.ofNat]
  omega

/-- The side in the successor direction contains its initial corner. -/
theorem poissonRectangle_corner_mem_successorSide (T : PoissonRectangle) (a : Fin 4) :
    T.vertex a ∈ T.edge (poissonRectangleCornerSuccessorSide a) := by
  rw [poissonRectangle_corner_mem_side_iff]
  exact (show ∀ a : Fin 4, a = PoissonRectangle.edgeStart (poissonRectangleCornerSuccessorSide a) ∨
    a = PoissonRectangle.edgeEnd (poissonRectangleCornerSuccessorSide a) by decide) a

/-- If one corner slot is missing, every incident cell can reach a
boundary side at that vertex through at most three fitted side steps. -/
theorem poissonRectangle_vertex_sideChain_to_boundary_of_missing_slot
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (z : M.Vertex) (i : I) (a : Fin 4)
    (hi : (M.cells i).vertex a = z.val)
    (hmissing : ∃ b : Fin 4, ¬ ∃ j : I, (M.cells j).vertex b = z.val) :
    ∃ (cells : ℕ → I) (m : ℕ) (e : Fin 4), m ≤ 3 ∧ cells 0 = i ∧
      poissonRectangleIsBoundarySide M R (cells m, e) ∧
      z.val ∈ (M.cells (cells m)).edge e ∧
      (∀ k ≤ m, ∃ b : Fin 4, (M.cells (cells k)).vertex b = z.val) ∧
      ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
        cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1 := by
  classical
  let slot (k : ℕ) := a + Fin.ofNat 4 k
  let active (k : ℕ) := ∃ j : I, (M.cells j).vertex (slot k) = z.val
  obtain ⟨b, hb⟩ := hmissing
  let n₀ := (b - a).val
  have he : Fin.ofNat 4 n₀ = b - a := Fin.ext (Nat.mod_eq_of_lt (b - a).isLt)
  have hslot₀ : slot n₀ = b := by
    change a + Fin.ofNat 4 n₀ = b
    rw [he, add_comm a, sub_add_cancel]
  have hn₀ : ¬ active n₀ := by
    unfold active
    rwa [hslot₀]
  let hExists : ∃ k, ¬ active k := ⟨n₀, hn₀⟩
  let n := Nat.find hExists
  have hn : ¬ active n := Nat.find_spec hExists
  have hnl : n ≤ n₀ := Nat.find_min' hExists hn₀
  have hp (k : ℕ) (hk : k < n) : active k := by
    by_contra h
    exact (Nat.find_min hExists hk) h
  have hzero : active 0 := by
    refine ⟨i, ?_⟩
    change (M.cells i).vertex (a + 0) = z.val
    simpa using hi
  have hnPos : 0 < n := by
    by_contra! hh
    have hn0 := Nat.eq_zero_of_le_zero hh
    exact hn (hn0.symm ▸ hzero)
  let m := n - 1
  have hm : m < n := by omega
  have hmn : m + 1 = n := by omega
  have hm3 : m ≤ 3 := by
    have hn₀₄ : n₀ < 4 := (b - a).isLt
    omega
  let cells (k : ℕ) := if h : k < n then (hp k h).choose else i
  have hC (k : ℕ) (hk : k < n) : (M.cells (cells k)).vertex (slot k) = z.val := by
    unfold cells
    rw [dite_eq_left hk]
    exact (hp k hk).choose_spec
  have hs (k : ℕ) : slot (k + 1) = slot k + 1 := corner_slot_succ a k
  let e := poissonRectangleCornerSuccessorSide (slot m)
  have hbd : poissonRectangleIsBoundarySide M R (cells m, e) := by
    by_contra h
    have hy := poissonRectangle_partner_successor_corner M R (cells m) (slot m) h
    have hNext : active n := by
      rw [← hmn]
      refine ⟨(poissonRectanglePartner M R (cells m, e) h).1, ?_⟩
      rw [hs]
      exact hy.trans (hC m hm)
    exact hn hNext
  have hstart : cells 0 = i := by
    have hC₀ := hC 0 hnPos
    change (M.cells (cells 0)).vertex (a + 0) = z.val at hC₀
    rw [add_zero] at hC₀
    exact poissonRectangle_same_cornerSlot_eq M a (hC₀.trans hi.symm)
  refine ⟨cells, m, e, hm3, hstart, hbd, ?_, ?_, ?_⟩
  · rw [← hC m hm]
    exact poissonRectangle_corner_mem_successorSide _ _
  · intro k hk
    exact ⟨slot k, hC k (hk.trans_lt hm)⟩
  · intro k hk
    have hk' := Nat.succ_le_of_lt hk
    have hC₁ := hC k (hk.trans hm)
    have hC₂ := hC (k + 1) (hk'.trans_lt hm)
    rw [hs] at hC₂
    obtain ⟨f, hf, hp⟩ :=
      poissonRectangle_partner_of_consecutive_cornerSlots M R (slot k) (hC₁.trans hC₂.symm)
    exact ⟨(cells k, f), hf, rfl, hp.symm⟩

private def sideNormalAxis (e : Fin 4) : Fin 2 := ![1, 0, 1, 0] e

private theorem rectangle_side_normal_coordinate (T : PoissonRectangle) (e : Fin 4)
    {x : V} (hx : x ∈ T.edge e) :
    x (sideNormalAxis e) = T.vertex (PoissonRectangle.edgeStart e) (sideNormalAxis e) := by
  rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have hn : sideNormalAxis e ≠ poissonRectangleSideTangent e :=
    (show ∀ e, sideNormalAxis e ≠ poissonRectangleSideTangent e by decide) e
  rw [AffineMap.lineMap_apply_module', poissonRectangle_side_chord_eq_tangent]
  simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hn]

private theorem rectangle_side_tangent_strict (T : PoissonRectangle) (e : Fin 4)
    {x : V} (hx : x ∈ T.edge e) (hv : ∀ j, x ≠ T.vertex j) :
    x (poissonRectangleSideTangent e) ∈ Ioo
      (T.vertex (PoissonRectangle.edgeStart e) (poissonRectangleSideTangent e))
      (T.vertex (PoissonRectangle.edgeEnd e) (poissonRectangleSideTangent e)) := by
  let k := poissonRectangleSideTangent e
  let P := T.vertex (PoissonRectangle.edgeStart e)
  let Q := T.vertex (PoissonRectangle.edgeEnd e)
  let l := poissonRectangleSideLength T e
  have hl : 0 < l := poissonRectangleSideLength_pos T e
  have hc : Q - P = l • EuclideanSpace.single k 1 := poissonRectangle_side_chord_eq_tangent T e
  have hQP : Q k - P k = l := by
    have h := congrArg (fun y : V => y k) hc
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_eq_same, mul_one] using h
  rw [PoissonRectangle.edge, segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, htX⟩ := hx
  have ht₀ : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact (hv (PoissonRectangle.edgeStart e) (by simpa using htX.symm)).elim
    · exact h
  have ht₁ : t < 1 := by
    rcases ht.2.lt_or_eq with h | h
    · exact h
    · subst t
      exact (hv (PoissonRectangle.edgeEnd e) (by simpa using htX.symm)).elim
  rw [← htX]
  change (AffineMap.lineMap P Q t) k ∈ Ioo (P k) (Q k)
  rw [AffineMap.lineMap_apply_module', hc]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.single_eq_same, mul_one, Set.mem_Ioo]
  exact ⟨by nlinarith only [mul_pos ht₀ hl], by nlinarith only [hQP, mul_pos (sub_pos.mpr ht₁) hl]⟩

/-- Two distinct sides of an axis-aligned rectangle meet only at corners. -/
theorem poissonRectangle_side_unique_of_not_corner (T : PoissonRectangle) {e f : Fin 4}
    {x : V} (he : x ∈ T.edge e) (hf : x ∈ T.edge f) (hv : ∀ j, x ≠ T.vertex j) : e = f := by
  by_cases ht : poissonRectangleSideTangent e = poissonRectangleSideTangent f
  · have hidx : e = f ∨ f = e + 2 :=
      (show ∀ e f : Fin 4, poissonRectangleSideTangent e = poissonRectangleSideTangent f →
        e = f ∨ f = e + 2 by decide) e f ht
    rcases hidx with h | h
    · exact h
    subst f
    exfalso
    have h₁ := rectangle_side_normal_coordinate T e he
    have h₂ := rectangle_side_normal_coordinate T (e + 2) hf
    have hEq : sideNormalAxis (e + 2) = sideNormalAxis e :=
      (show ∀ e, sideNormalAxis (e + 2) = sideNormalAxis e by decide) e
    rw [hEq, h₁] at h₂
    have hW := T.width_pos
    have hH := T.height_pos
    fin_cases e <;>
      norm_num [cornerCoordinate, sideNormalAxis, PoissonRectangle.edgeStart, q1Axis,
        quadrilateralVertexIndex] at h₂ <;> linarith only [h₂, hW, hH]
  · exfalso
    have hAxis : sideNormalAxis f = poissonRectangleSideTangent e :=
      (show ∀ e f : Fin 4, poissonRectangleSideTangent e ≠ poissonRectangleSideTangent f →
        sideNormalAxis f = poissonRectangleSideTangent e by decide) e f ht
    have h := rectangle_side_normal_coordinate T f hf
    rw [hAxis] at h
    have he' := rectangle_side_tangent_strict T e he hv
    rw [h] at he'
    rcases corner_at_tangent_endpoint T e (PoissonRectangle.edgeStart f) with hP | hQ
    · exact (lt_irrefl _) (hP ▸ he'.1)
    · exact (lt_irrefl _) (hQ ▸ he'.2)

/-- A fitted side extending along the same ray as a side of another
cell actually has that side as its neighbor. -/
theorem poissonRectangle_not_boundary_of_common_corner_ray
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) {i j : I} (hij : i ≠ j) (e f : Fin 4)
    (hdir : poissonRectangleSideTangent e = poissonRectangleSideTangent f)
    (hcorner : (M.cells i).vertex (PoissonRectangle.edgeStart e) =
      (M.cells j).vertex (PoissonRectangle.edgeStart f) ∨
      (M.cells i).vertex (PoissonRectangle.edgeEnd e) =
      (M.cells j).vertex (PoissonRectangle.edgeEnd f)) :
    ¬ poissonRectangleIsBoundarySide M R (i, e) := by
  obtain ⟨x, hi, hj, hvi, hvj⟩ := common_side_interior_of_cornerRay
    (M.cells i) (M.cells j) e f hdir hcorner
  rcases M.meet i j hij x ((M.cells i).edge_subset_closure_cell _ hi)
      ((M.cells j).edge_subset_closure_cell _ hj) with ⟨a, _, ha, _⟩ | ⟨a, b, ha, hb, hx⟩
  · exact (hvi a ha).elim
  · have hE := poissonRectangle_side_unique_of_not_corner (M.cells i) hi hx hvi
    subst a
    have hS : poissonRectangleSideEndpoints M (i, e) = poissonRectangleSideEndpoints M (j, b) :=
      Prod.ext ha hb
    rcases poissonRectangleSide_eq_or_partner_of_endpoints M R (i, e) (j, b) hS with h | ⟨h, _⟩
    · exact (hij ((congrArg Prod.fst h).symm)).elim
    · exact h

/-- A mesh vertex on an exterior side has a missing corner slot. -/
theorem poissonRectangle_missing_cornerSlot_of_boundarySide {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (z : M.Vertex) (e : I × Fin 4) (he : poissonRectangleIsBoundarySide M R e)
    (hz : z.val ∈ (M.cells e.1).edge e.2) :
    ∃ a : Fin 4, ¬ ∃ i : I, (M.cells i).vertex a = z.val := by
  classical
  by_contra! hall
  let f := e.2 + 2
  have ht : poissonRectangleSideTangent e.2 = poissonRectangleSideTangent f :=
    (show ∀ e, poissonRectangleSideTangent e = poissonRectangleSideTangent (e + 2) by decide) e.2
  have hStart : PoissonRectangle.edgeStart e.2 ≠ PoissonRectangle.edgeStart f :=
    (show ∀ e, PoissonRectangle.edgeStart e ≠ PoissonRectangle.edgeStart (e + 2) by decide) e.2
  have hEnd : PoissonRectangle.edgeEnd e.2 ≠ PoissonRectangle.edgeEnd f :=
    (show ∀ e, PoissonRectangle.edgeEnd e ≠ PoissonRectangle.edgeEnd (e + 2) by decide) e.2
  obtain ⟨a, ha⟩ := poissonRectangle_corner_of_vertex_mem_closure M z.property e.1
    ((M.cells e.1).edge_subset_closure_cell e.2 hz)
  have hc : (M.cells e.1).vertex a ∈ (M.cells e.1).edge e.2 := ha.symm ▸ hz
  rcases (poissonRectangle_corner_mem_side_iff (M.cells e.1) a e.2).mp hc with ha' | ha'
  · have hP : (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2) = z.val := ha' ▸ ha
    obtain ⟨j, hj⟩ := hall (PoissonRectangle.edgeStart f)
    have hne : e.1 ≠ j := by
      intro hh
      exact hStart (poissonRectangle_corner_injective (M.cells e.1) (hh.symm ▸ hP.trans hj.symm))
    exact poissonRectangle_not_boundary_of_common_corner_ray M R hne e.2 f ht
      (Or.inl (hP.trans hj.symm)) he
  · have hQ : (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2) = z.val := ha' ▸ ha
    obtain ⟨j, hj⟩ := hall (PoissonRectangle.edgeEnd f)
    have hne : e.1 ≠ j := by
      intro hh
      exact hEnd (poissonRectangle_corner_injective (M.cells e.1) (hh.symm ▸ hQ.trans hj.symm))
    exact poissonRectangle_not_boundary_of_common_corner_ray M R hne e.2 f ht
      (Or.inr (hQ.trans hj.symm)) he

/-- The exterior fine sides used for homogeneous Dirichlet data. -/
def poissonRectangleDirichletSides {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M) :
      Finset (I × Fin 4) := by
  classical
  exact Finset.univ.filter fun e => poissonRectangleIsBoundarySide M R e

/-- A vertex on the full exterior boundary has a side chain to an
exterior side, starting from any of its incident cells. -/
theorem poissonRectangle_essential_vertex_sideChain
    {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M) (z : M.Vertex)
    (hz : z.val ∈ M.essentialSides (poissonRectangleDirichletSides M R)) (i : I)
    (hi : ∃ a : Fin 4, (M.cells i).vertex a = z.val) :
    ∃ (cells : ℕ → I) (m : ℕ) (e : Fin 4), m ≤ 3 ∧ cells 0 = i ∧
      (cells m, e) ∈ poissonRectangleDirichletSides M R ∧
      z.val ∈ (M.cells (cells m)).edge e ∧
      (∀ k ≤ m, ∃ b : Fin 4, (M.cells (cells k)).vertex b = z.val) ∧
      ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
        cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1 := by
  classical
  obtain ⟨e, hE, hzE⟩ := Set.mem_iUnion₂.mp hz
  have he : poissonRectangleIsBoundarySide M R e := (Finset.mem_filter.mp hE).2
  obtain ⟨a, ha⟩ := hi
  obtain ⟨cells, m, f, hm, hi₀, hf, hzF, hnodes, hp⟩ :=
    poissonRectangle_vertex_sideChain_to_boundary_of_missing_slot M R z i a ha
      (poissonRectangle_missing_cornerSlot_of_boundarySide M R z e he hzE)
  exact ⟨cells, m, f, hm, hi₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, hzF, hnodes, hp⟩

/-- A free vertex for the full Dirichlet boundary has a fitted cell in
every corner slot. A missing slot would give an exterior side at the vertex. -/
theorem poissonRectangle_exists_cell_at_free_corner {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (z : M.Vertex) (hz : z.val ∉ M.essentialSides (poissonRectangleDirichletSides M R))
    (a : Fin 4) : ∃ i : I, (M.cells i).vertex a = z.val := by
  classical
  by_contra h
  obtain ⟨⟨i, r⟩, hr⟩ := z.property
  obtain ⟨cells, m, e, _, _, he, hm, _, _⟩ :=
    poissonRectangle_vertex_sideChain_to_boundary_of_missing_slot M R z i r hr ⟨a, h⟩
  apply hz
  exact Set.mem_iUnion₂.mpr ⟨(cells m, e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, hm⟩

/-- Any two cells incident to a free vertex for the full Dirichlet
boundary can be joined through at most three whole sides. -/
theorem poissonRectangle_free_vertex_sideChain {Ω : Opens V} {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (z : M.Vertex) (hz : z.val ∉ M.essentialSides (poissonRectangleDirichletSides M R)) (i j : I)
    (hi : ∃ a : Fin 4, (M.cells i).vertex a = z.val)
    (hj : ∃ a : Fin 4, (M.cells j).vertex a = z.val) :
    ∃ (cells : ℕ → I) (m : ℕ), m ≤ 3 ∧ cells 0 = i ∧ cells m = j ∧
      (∀ k, ∃ a : Fin 4, (M.cells (cells k)).vertex a = z.val) ∧
      ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
        cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1 :=
  vertex_sideChain_of_all_cornerSlots M R z (poissonRectangle_exists_cell_at_free_corner M R z hz)
    i j hi hj

end
end ElmanSilvesterWathen.Chapter01
