/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Topology.Degree.Index
import Numlib.Topology.Degree.Perturbation

/-!
# Local VI solvability from a nonzero index

Nonexpansiveness of projection bounds the Euclidean change of the natural map at a
fixed input by the change of the field there. The change of the normal map is exactly
the field change at the projection. Degree stability then implies local solvability
under sufficiently small perturbations.
-/

open Bornology Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K U S : Set E} {F G : E → E} {x : E}

omit [InnerProductSpace ℝ E] in
/-- At any input the change of the normal map is exactly the field change evaluated at
the projection. -/
theorem dist_variationalInequalityNormalMap_eq_dist (z : E) :
    dist (variationalInequalityNormalMap K F z) (variationalInequalityNormalMap K G z) =
      dist (F (bestApprox K z)) (G (bestApprox K z)) := by
  simp only [variationalInequalityNormalMap, dist_eq_norm, sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub]

section Complete

variable [CompleteSpace E] (hne : K.Nonempty) (hK : IsClosed K) (hconv : Convex ℝ K)
include hne hK hconv

/-- For fixed input the natural map is nonexpansive in the field value in the Hilbert norm. -/
theorem dist_variationalInequalityNaturalMap_le_dist (z : E) :
    dist (variationalInequalityNaturalMap K F z) (variationalInequalityNaturalMap K G z) ≤
      dist (F z) (G z) := by
  simpa only [variationalInequalityNaturalMap, dist_eq_norm, sub_sub_sub_cancel_left] using
    norm_bestApprox_sub_bestApprox_le hne hK hconv (z - G z) (z - F z)

/-- The natural map is continuous on each set on which its field is continuous. -/
theorem continuousOn_variationalInequalityNaturalMap (hF : ContinuousOn F U) :
    ContinuousOn (variationalInequalityNaturalMap K F) U := by
  unfold variationalInequalityNaturalMap
  exact continuousOn_id.sub ((lipschitzWith_bestApprox hne hK hconv).continuous.comp_continuousOn
    (continuousOn_id.sub hF))

/-- The normal map is continuous on a set if the field is continuous on its projection. -/
theorem continuousOn_variationalInequalityNormalMap (hF : ContinuousOn F S)
    (hP : MapsTo (bestApprox K) U S) : ContinuousOn (variationalInequalityNormalMap K F) U := by
  have hc := (lipschitzWith_bestApprox hne hK hconv).continuous.continuousOn (s := U)
  unfold variationalInequalityNormalMap
  exact ((hF.comp hc hP).add continuousOn_id).sub hc

/-- If the natural-map index is nonzero, any field perturbation smaller than the base
residual norm at each boundary point preserves local solvability. -/
theorem exists_variationalInequalitySolution_of_naturalMap_boundary_close (d : BrouwerDegree E)
    (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hiso : BrouwerDegree.IsIsolatingNeighborhood (variationalInequalityNaturalMap K F) x U)
    (hind : d.index (variationalInequalityNaturalMap K F) x ≠ 0)
    (hG : ContinuousOn G (closure U))
    (hclose : ∀ z ∈ frontier U, dist (G z) (F z) < dist (variationalInequalityNaturalMap K F z) 0) :
    ∃ y ∈ U, IsVariationalInequalitySolution G 0 0 K y := by
  have hx₀ := (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).1 hx
  have ha : BrouwerDegree.Admissible (variationalInequalityNaturalMap K F) U 0 := hx₀ ▸ hiso.1
  have hn : d.value (variationalInequalityNaturalMap K F) U 0 ≠ 0 := by
    rwa [d.index_eq_value hiso, hx₀] at hind
  have hNatClose (z : E) (hz : z ∈ frontier U) :
      dist (variationalInequalityNaturalMap K G z) (variationalInequalityNaturalMap K F z) <
        dist (variationalInequalityNaturalMap K F z) 0 :=
    (dist_variationalInequalityNaturalMap_le_dist hne hK hconv z).trans_lt (hclose z hz)
  obtain ⟨hGa, he⟩ := d.admissible_and_value_eq_of_boundary_close ha
    (continuousOn_variationalInequalityNaturalMap hne hK hconv hG) hNatClose
  obtain ⟨y, hy, hy₀⟩ := d.exists_preimage_of_value_ne_zero hGa (he ▸ hn)
  exact ⟨y, hy, (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).2 hy₀⟩

end Complete

/-- Nonzero normal-map index ensures solutions for small continuous field perturbations.
Only the error on the feasible part of the localization is needed, because a small
closed ball about the normal-map zero projects into that localization. -/
theorem exists_pos_forall_exists_variationalInequalitySolution_of_normalMap_index_ne_zero
    [FiniteDimensional ℝ E] (d : BrouwerDegree E) (hK : IsClosed K) (hconv : Convex ℝ K)
    (hx : IsVariationalInequalitySolution F 0 0 K x) (hU : U ∈ 𝓝 x)
    (hind : d.index (variationalInequalityNormalMap K F) (x - F x) ≠ 0) :
    ∃ ε > 0, ∀ G : E → E, ContinuousOn G (K ∩ U) →
      (∀ y ∈ K ∩ U, ‖G y - F y‖ < ε) → ∃ y ∈ U, IsVariationalInequalitySolution G 0 0 K y := by
  let := FiniteDimensional.completeSpace ℝ E
  let z₀ := x - F x
  let P := bestApprox K
  let normalF := variationalInequalityNormalMap K F
  have hne : K.Nonempty := ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
  have hPx : x = bestApprox K z₀ := sub_eq_zero.mp
    ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hK hconv).mp hx)
  have h0 : normalF z₀ = 0 := by
    change variationalInequalityNormalMap K F z₀ = 0
    exact (variationalInequalityNormalMap_eq_zero_iff hne hK hconv).2
      ⟨hPx ▸ hx, by rw [← hPx]⟩
  change d.index normalF z₀ ≠ 0 at hind
  have hExists : ∃ V, BrouwerDegree.IsIsolatingNeighborhood normalF z₀ V := by
    by_contra hn
    exact hind (by simp only [BrouwerDegree.index, dite_eq_right hn])
  obtain ⟨V, hV⟩ := hExists
  have hPV : P ⁻¹' U ∈ 𝓝 z₀ := (lipschitzWith_bestApprox hne hK hconv).continuous.continuousAt
    (hPx ▸ hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hV.1.1.mem_nhds hV.2.1) hPV)
  let W := ball z₀ (r / 2)
  have hzW : z₀ ∈ W := mem_ball_self (half_pos hr)
  have hWV : closure W ⊆ V ∩ P ⁻¹' U := closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self hr)).trans hball)
  have hmap : MapsTo P (closure W) (K ∩ U) := fun z hz ↦
    ⟨bestApprox_mem hne hK hconv z, (hWV hz).2⟩
  have hWF : ContinuousOn normalF (closure W) :=
    hV.1.2.2.1.mono fun z hz ↦ subset_closure (hWV hz).1
  have hiso : BrouwerDegree.IsIsolatingNeighborhood normalF z₀ W := by
    refine ⟨⟨isOpen_ball, isBounded_ball, hWF, ?_⟩, hzW, fun z hz he ↦
      hV.2.2 z (hWV (subset_closure hz)).1 he⟩
    rintro ⟨z, hz, he⟩
    have hz₀ := hV.2.2 z (hWV (frontier_subset_closure hz)).1 he
    apply hz.2
    rw [(show IsOpen W from isOpen_ball).interior_eq, hz₀]
    exact hzW
  have ha : BrouwerDegree.Admissible normalF W 0 := h0 ▸ hiso.1
  have hn : d.value normalF W 0 ≠ 0 := by rwa [← h0, ← d.index_eq_value hiso]
  have hfrontier : IsCompact (frontier W) := isBounded_ball.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hclosed := (hfrontier.image_of_continuousOn (hWF.mono frontier_subset_closure)).isClosed
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 0 ha.2.2.2
  refine ⟨ε, hε, fun G hGc hclose ↦ ?_⟩
  have hnormalG := continuousOn_variationalInequalityNormalMap hne hK hconv hGc hmap
  have hboundary (z : E) (hz : z ∈ frontier W) :
      dist (variationalInequalityNormalMap K G z) (normalF z) < dist (normalF z) 0 := by
    have he : ε ≤ dist (normalF z) 0 := le_of_not_gt fun hlt ↦
      (hεball (mem_ball.2 hlt)) (mem_image_of_mem normalF hz)
    rw [show normalF z = variationalInequalityNormalMap K F z from rfl,
      dist_variationalInequalityNormalMap_eq_dist, dist_eq_norm]
    exact (hclose _ (hmap (frontier_subset_closure hz))).trans_le he
  obtain ⟨hGa, he⟩ := d.admissible_and_value_eq_of_boundary_close ha hnormalG hboundary
  obtain ⟨z, hz, hz₀⟩ := d.exists_preimage_of_value_ne_zero hGa (he ▸ hn)
  exact ⟨P z, (hmap (subset_closure hz)).2, ((variationalInequalityNormalMap_eq_zero_iff hne hK
    hconv).1 hz₀).1⟩
