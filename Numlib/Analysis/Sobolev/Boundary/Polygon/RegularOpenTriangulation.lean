/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Numlib.Analysis.Sobolev.Boundary.Polygon.PolygonTrace

/-!
# Polygon trace geometry of regular open triangulated domains
-/

open EuclideanSpace Set TopologicalSpace
open scoped InnerProductSpace

/-- In a real normed space of dimension greater than one, removing a countable set from an
open ball of positive radius leaves a preconnected set. -/
theorem Metric.isPreconnected_ball_sdiff_countable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hrank : 1 < Module.rank ℝ E) {s : Set E} (hs : s.Countable)
    (x : E) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ s) := by
  let f : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall x r
  have hsource : f.source = univ := OpenPartialHomeomorph.univBall_source x r
  have htarget : f.target = Metric.ball x r := OpenPartialHomeomorph.univBall_target x hr
  have hmem (y : E) : y ∈ f.source := hsource ▸ mem_univ y
  have hinj : Function.Injective f := fun a b h => f.injOn (hmem a) (hmem b) h
  have himage : f '' (f ⁻¹' s)ᶜ = Metric.ball x r \ s := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨htarget ▸ f.map_source (hmem z), hz⟩
    · rintro ⟨hy, hys⟩
      have hyt : y ∈ f.target := htarget.symm ▸ hy
      exact ⟨f.symm y, show f (f.symm y) ∉ s by rwa [f.right_inv hyt], f.right_inv hyt⟩
  rw [← himage]
  have hpc : IsPathConnected (f ⁻¹' s)ᶜ :=
    Set.Countable.isPathConnected_compl_of_one_lt_rank hrank (hs.preimage hinj)
  exact hpc.isConnected.isPreconnected.image f
    (OpenPartialHomeomorph.continuous_univBall x r).continuousOn

namespace Triangulation

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem exists_open_inter_edgeHalfPlane_subset_triangle
    {A B C x : V} (h : LinearIndependent ℝ ![B - A, C - A])
    (hx : x ∈ openSegment ℝ A B) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, 0 ≤ ⟪perp (B - A), C - A⟫_ℝ * ⟪perp (B - A), y - A⟫_ℝ →
        y ∈ closedTriangle A B C := by
  let L := triangleEquiv A B C h
  let w (y : V) := L.symm (y - A)
  have hw : Continuous w := L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hw₀ : Continuous (fun y => w y 0) := (EuclideanSpace.proj 0).continuous.comp hw
  have hw₁ : Continuous (fun y => w y 1) := (EuclideanSpace.proj 1).continuous.comp hw
  have hdecomp (y : V) : y = A + w y 0 • (B - A) + w y 1 • (C - A) := by
    have he : y - A = w y 0 • (B - A) + w y 1 • (C - A) := by
      rw [← triangleEquiv_apply A B C h]
      exact (L.apply_symm_apply (y - A)).symm
    rw [← add_sub_cancel_left A (w y 0 • (B - A) + w y 1 • (C - A))] at he
    rw [← add_assoc] at he
    exact sub_left_injective he
  obtain ⟨t, ht₀, ht₁, he⟩ := mem_openSegment_iff'.mp hx
  have hcoords := eq_of_affine_eq h ((hdecomp x).symm.trans
    (show x = A + t • (B - A) + (0 : ℝ) • (C - A) by simpa only [zero_smul, add_zero] using he))
  refine ⟨{y | 0 < w y 0} ∩ {y | w y 0 + w y 1 < 1},
    (isOpen_lt continuous_const hw₀).inter (isOpen_lt (hw₀.add hw₁) continuous_const), ?_, ?_⟩
  · change 0 < w x 0 ∧ w x 0 + w x 1 < 1
    rw [hcoords.1, hcoords.2, add_zero]
    exact ⟨ht₀, ht₁⟩
  · intro y hy hside
    change 0 < w y 0 ∧ w y 0 + w y 1 < 1 at hy
    have hnormal : y - A = w y 0 • (B - A) + w y 1 • (C - A) := by
      nth_rw 1 [hdecomp y]
      abel
    rw [hnormal, inner_add_right, inner_smul_right, inner_smul_right,
      inner_perp_self, mul_zero, zero_add, ← mul_left_comm] at hside
    have hs : 0 < ⟪perp (B - A), C - A⟫_ℝ * ⟪perp (B - A), C - A⟫_ℝ :=
      mul_self_pos.mpr ((linearIndependent_pair_iff_inner_perp_ne_zero _ _).mp h)
    exact mem_closedTriangle.mpr
      ⟨w y 0, w y 1, hy.1.le, nonneg_of_mul_nonneg_left hside hs, hy.2.le, hdecomp y⟩

/-- The shared open edge of two nondegenerate triangles on opposite sides
of its line lies in the interior of their closed union. -/
theorem openSegment_subset_interior_closedTriangle_union {A B C C' : V}
    (h : LinearIndependent ℝ ![B - A, C - A]) (h' : LinearIndependent ℝ ![B - A, C' - A])
    (hopp : ⟪perp (B - A), C - A⟫_ℝ * ⟪perp (B - A), C' - A⟫_ℝ < 0) :
    openSegment ℝ A B ⊆ interior (closedTriangle A B C ∪ closedTriangle A B C') := by
  intro x hx
  obtain ⟨U, hU, hxU, hsub⟩ := exists_open_inter_edgeHalfPlane_subset_triangle h hx
  obtain ⟨U', hU', hxU', hsub'⟩ := exists_open_inter_edgeHalfPlane_subset_triangle h' hx
  refine mem_interior.mpr ⟨U ∩ U', ?_, hU.inter hU', ⟨hxU, hxU'⟩⟩
  intro y hy
  rcases le_or_gt 0 (⟪perp (B - A), C - A⟫_ℝ * ⟪perp (B - A), y - A⟫_ℝ) with hs | hs
  · exact Or.inl (hsub y hy.1 hs)
  · have hm := mul_pos_of_neg_of_neg hopp hs
    rw [show (⟪perp (B - A), C - A⟫_ℝ * ⟪perp (B - A), C' - A⟫_ℝ) *
      (⟪perp (B - A), C - A⟫_ℝ * ⟪perp (B - A), y - A⟫_ℝ) =
      (⟪perp (B - A), C' - A⟫_ℝ * ⟪perp (B - A), y - A⟫_ℝ) *
      (⟪perp (B - A), C - A⟫_ℝ * ⟪perp (B - A), C - A⟫_ℝ) by ring] at hm
    exact Or.inr (hsub' y hy.2 (pos_of_mul_pos_left hm (mul_self_nonneg _)).le)

/-- On a regular open domain, each shared open triangle edge lies in the
domain. Its two closed triangles cover a neighborhood of each point of the edge. -/
theorem interiorEdgesSubset_of_regularOpen {D : Opens V} (T : Triangulation D)
    (hD : interior (closure (D : Set V)) = (D : Set V)) : T.InteriorEdgesSubset := by
  intro t a ha
  obtain ⟨s, b, h⟩ := (Triangulation.not_isBoundaryEdge_iff_exists_partner t a).mp ha
  have hs : T.closedK s = closedTriangle (t.val a) (t.val (a + 1)) (s.val (b + 2)) := by
    rw [← T.closure_K, h.K_eq, closure_openTriangle]
  rw [← hD]
  refine (openSegment_subset_interior_closedTriangle_union (T.li_rot t a) h.li
    h.inner_perp_mul_neg).trans (interior_mono ?_)
  rw [← T.closedK_eq_rot t a, ← hs]
  exact union_subset (T.closedK_subset_closure t) (T.closedK_subset_closure s)

/-- On a regular open domain with a finite conforming triangulation, the
frontier is the union of the closed exterior triangle edges. -/
theorem frontier_eq_iUnion_boundaryEdges_of_regularOpen {D : Opens V}
    (T : Triangulation D) (hD : interior (closure (D : Set V)) = (D : Set V)) :
    frontier (D : Set V) =
      ⋃ e ∈ T.boundaryEdges, segment ℝ (e.1.val e.2) (e.1.val (e.2 + 1)) := by
  classical
  let F := ⋃ e ∈ T.boundaryEdges, segment ℝ (e.1.val e.2) (e.1.val (e.2 + 1))
  have hF : IsClosed F := T.boundaryEdges.finite_toSet.isClosed_biUnion fun _ _ =>
    (isCompact_segment _ _).isClosed
  have hIF := interiorEdgesSubset_of_regularOpen T hD
  apply Subset.antisymm
  · intro x hx
    by_contra hxF
    change x ∉ F at hxF
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hF.isOpen_compl.mem_nhds hxF)
    let vertices : Set V := T.vertices
    have hv : vertices.Countable := T.vertices.finite_toSet.countable
    have hrank : 1 < Module.rank ℝ V := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have hp := Metric.isPreconnected_ball_sdiff_countable hrank hv x hr
    have ho : IsOpen (closure (D : Set V))ᶜ := isClosed_closure.isOpen_compl
    have hs : Metric.ball x r \ vertices ⊆ (D : Set V) ∪ (closure (D : Set V))ᶜ := by
      intro y hy
      by_contra hn
      have hf : y ∈ frontier (D : Set V) := by
        rw [D.isOpen.frontier_eq]
        exact ⟨not_not.mp (fun he => hn (Or.inr he)), fun he => hn (Or.inl he)⟩
      rcases Triangulation.mem_vertices_or_exists_isBoundaryEdge_of_mem_frontier hIF hf with
        hvertex | ⟨t, a, hba, hya⟩
      · exact hy.2 hvertex
      · exact hball hy.1 (mem_iUnion₂.mpr
          ⟨(t, a), Triangulation.mem_boundaryEdges.mpr hba, openSegment_subset_segment ℝ _ _ hya⟩)
    have hdisj : Disjoint (D : Set V) (closure (D : Set V))ᶜ :=
      disjoint_left.mpr fun _ hy hz => hz (subset_closure hy)
    rw [D.isOpen.frontier_eq] at hx
    have hx' : x ∈ closure (closure (D : Set V))ᶜ := by
      rw [closure_compl, hD]
      exact hx.2
    have hxball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
    have hdense := Set.Countable.dense_compl ℝ hv
    rcases IsPreconnected.subset_or_subset D.isOpen ho hdisj hs hp with h | h
    · obtain ⟨y, ⟨hy, hyout⟩, hyv⟩ := hdense.inter_open_nonempty _
        (Metric.isOpen_ball.inter ho) (mem_closure_iff.mp hx' _ Metric.isOpen_ball hxball)
      exact hyout (subset_closure (h ⟨hy, hyv⟩))
    · obtain ⟨y, ⟨hy, hyin⟩, hyv⟩ := hdense.inter_open_nonempty _
        (Metric.isOpen_ball.inter D.isOpen) (mem_closure_iff.mp hx.1 _ Metric.isOpen_ball hxball)
      exact h ⟨hy, hyv⟩ (subset_closure hyin)
  · exact iUnion₂_subset fun _ he =>
      Triangulation.segment_subset_frontier_of_isBoundaryEdge
        (Triangulation.mem_boundaryEdges.mp he)

/-- A regular open triangulated domain has a frontier covered by complete
exterior edges, including its frontier vertices. -/
theorem frontierSubsetEdges_of_regularOpen {D : Opens V}
    (T : Triangulation D) (hD : interior (closure (D : Set V)) = (D : Set V)) :
    T.FrontierSubsetEdges := by
  intro x hx
  rw [frontier_eq_iUnion_boundaryEdges_of_regularOpen T hD] at hx
  obtain ⟨⟨t, a⟩, he, hx⟩ := mem_iUnion₂.mp hx
  exact ⟨t, a, a + 1, fin3_ne_add_one a, hx,
    Triangulation.segment_subset_frontier_of_isBoundaryEdge (Triangulation.mem_boundaryEdges.mp he)⟩

end
end Triangulation
