/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.LocalHomeomorphism.Proper

/-!
# Covering maps from uniform local inverse bounds
-/

open Filter Function Metric Set Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Nonempty X] [PreconnectedSpace Y]
variable {f : X → Y} {r L : ℝ}

set_option maxHeartbeats 900000 in
-- The sheets are open balls about the mutually separated points in a fiber.
/-- A uniform local inverse bound and a uniform image neighborhood give a
covering map onto a connected target. -/
theorem isCoveringMap_of_uniform_local_inverse
    (hf : Continuous f) (hr : 0 < r) (hL : 0 < L)
    (hanti : ∀ x y, dist x y < 4 * r → dist x y ≤ L * dist (f x) (f y))
    (hball : ∀ x, ball (f x) (r / L) ⊆ f '' ball x r) :
    IsCoveringMap f := by
  have hrL : 0 < r / L := div_pos hr hL
  have hr4 : r < 4 * r := by linarith only [hr]
  have hopen : IsOpenMap f := by
    intro W hW
    apply Metric.isOpen_iff.mpr
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.mp hW a ha
    refine ⟨min (r / L) (s / L), lt_min hrL (div_pos hs hL), ?_⟩
    intro y hy
    have hyr := ball_subset_ball (min_le_left _ _) hy
    obtain ⟨x, hxr, hxy⟩ := hball a hyr
    refine ⟨x, hsW (mem_ball.mpr ?_), hxy⟩
    have hx := hanti x a ((mem_ball.mp hxr).trans hr4)
    rw [hxy] at hx
    have hys : dist y (f a) < s / L := mem_ball.mp ((ball_subset_ball (min_le_right _ _)) hy)
    exact hx.trans_lt (by rwa [← lt_div_iff₀' hL])
  have hrangeC : IsClosed (range f) := by
    apply isClosed_of_closure_subset
    intro y hy
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hy (r / L) hrL
    obtain ⟨z, _, hz⟩ := hball x (mem_ball.mpr hx)
    exact ⟨z, hz⟩
  have hrangeO : IsOpen (range f) := by
    simpa only [image_univ] using hopen univ isOpen_univ
  have hsurj : Function.Surjective f := by
    rcases isClopen_iff.mp ⟨hrangeC, hrangeO⟩ with h | h
    · obtain ⟨x⟩ : Nonempty X := inferInstance
      have : f x ∈ (∅ : Set Y) := h ▸ mem_range_self x
      exact this.elim
    · intro y
      exact (show y ∈ range f from h.symm ▸ mem_univ y)
  intro y
  let I := f ⁻¹' ({y} : Set Y)
  have : Nonempty I := by
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨⟨x, hx⟩⟩
  have hfy (a : I) : f a = y := a.property
  have same (a b : I) (h : dist (a : X) (b : X) < 4 * r) : a = b := by
    apply Subtype.ext
    have hh := hanti a b h
    rw [hfy a, hfy b, dist_self, mul_zero] at hh
    exact dist_le_zero.mp hh
  have : DiscreteTopology I := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro a
    have he : ({a} : Set I) = Subtype.val ⁻¹' ball (a : X) r := by
      ext b
      change (b = a) ↔ dist (b : X) (a : X) < r
      exact ⟨fun h ↦ h.symm ▸ (dist_self (a : X) ▸ hr),
        fun h ↦ same b a (h.trans hr4)⟩
    rw [he]
    exact isOpen_ball.preimage continuous_subtype_val
  let V := ball y (r / L)
  let U (a : I) := ball (a : X) r ∩ f ⁻¹' V
  have hinj (a : I) : InjOn f (U a) := by
    intro x hx z hz he
    have hdist : dist x z < 4 * r :=
      (dist_triangle x (a : X) z).trans_lt
        ((add_lt_add (mem_ball.mp hx.1) (by simpa only [dist_comm (a : X) z] using
          (mem_ball.mp hz.1))).trans_le (by linarith only [hr]))
    have h := hanti x z hdist
    rw [he, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  have hsur (a : I) : SurjOn f (U a) V := by
    intro z hz
    have hb : z ∈ ball (f a) (r / L) := by rwa [hfy]
    obtain ⟨x, hx, h⟩ := hball a hb
    refine ⟨x, ⟨hx, ?_⟩, h⟩
    change f x ∈ V
    rw [h]
    exact hz
  have hdis : Pairwise (Disjoint on U) := by
    intro a b hab
    apply disjoint_left.mpr
    intro x hx hy
    apply hab
    apply same
    apply (dist_triangle (a : X) x (b : X)).trans_lt
    exact (add_lt_add (by simpa only [dist_comm (a : X) x] using (mem_ball.mp hx.1))
      (mem_ball.mp hy.1)).trans_le (by linarith only [hr])
  have hall : f ⁻¹' V ⊆ ⋃ a, U a := by
    intro x hx
    have hb : y ∈ ball (f x) (r / L) :=
      mem_ball.mpr (by simpa only [dist_comm y (f x)] using (mem_ball.mp hx))
    obtain ⟨a, ha, haeq⟩ := hball x hb
    refine mem_iUnion.mpr ⟨⟨a, haeq⟩, ?_, hx⟩
    exact mem_ball.mpr (by simpa only [dist_comm x a] using (mem_ball.mp ha))
  have hUO (a : I) : IsOpen (U a) := isOpen_ball.inter (isOpen_ball.preimage hf)
  have hiff (a : I) {W : Set Y} (hWV : W ⊆ V) :
      IsOpen W ↔ IsOpen (f ⁻¹' W ∩ U a) := by
    refine ⟨fun hW ↦ (hW.preimage hf).inter (hUO a), fun hW ↦ ?_⟩
    have he : f '' (f ⁻¹' W ∩ U a) = W := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx.1
      · intro hz
        obtain ⟨x, hx, rfl⟩ := hsur a (hWV hz)
        exact ⟨x, ⟨hz, hx⟩, rfl⟩
    rw [← he]
    exact hopen _ hW
  let Tr := IsOpen.trivializationDiscrete U V isOpen_ball hiff hinj hsur hdis hall
  have hy : y ∈ Tr.baseSet := mem_ball_self hrL
  exact IsEvenlyCovered.of_trivialization hy
