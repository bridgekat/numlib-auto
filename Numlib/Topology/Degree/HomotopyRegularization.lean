/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.RegularApproximation

/-!
# Smoothing homotopies with prescribed regular slices
-/

open Bornology MeasureTheory Metric Set Topology
open scoped ContDiff

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- A continuous family on a compact set can be approximated by a jointly
smooth map with a prescribed regular target on any countable collection of
parameter slices. A single target translation suffices for all those slices. -/
theorem exists_smooth_approximation_regular_on_slices {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {K : Set (P × E)} {H : P × E → E}
    (hK : IsCompact K) (hH : ContinuousOn H K) {S : Set P} (hS : S.Countable)
    (p : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : P × E → E, ContDiff ℝ ∞ G ∧ (∀ z ∈ K, dist (G z) (H z) < ε) ∧
      ∀ t ∈ S, ∀ x, G (t, x) = p → (fderiv ℝ (fun y ↦ G (t, y)) x).det ≠ 0 := by
  obtain ⟨g, hg, hnear⟩ := exists_smooth_compactApproximation hK hH (half_pos hε)
  let f (t : P) (x : E) := g (t, x)
  have hf (t : P) : ContDiff ℝ ∞ (f t) := hg.comp (contDiff_const.prodMk contDiff_id)
  let B (t : P) := f t '' {x : E | (fderiv ℝ (f t) x).det = 0}
  have hnull (t : P) : volume (B t) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ ↦ ((hf t).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx ↦ hx)
  have hu : volume (⋃ t ∈ S, B t) = 0 := (measure_biUnion_null_iff hS).mpr fun t _ ↦ hnull t
  obtain ⟨r, hr, hrB⟩ : ∃ r ∈ ball p (ε / 2), r ∉ ⋃ t ∈ S, B t := by
    by_contra! hn
    exact (not_le_of_gt (measure_ball_pos volume p (half_pos hε))) ((measure_mono hn).trans_eq hu)
  let G (z : P × E) := g z + (p - r)
  refine ⟨G, hg.add contDiff_const, ?_, ?_⟩
  · intro z hz
    have he : dist (G z) (g z) = dist r p := by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖g z + (p - r) - g z‖ = ‖r - p‖
      rw [add_sub_cancel_left, norm_sub_rev]
    exact (dist_triangle _ _ _).trans_lt (by rw [he]; linarith only [mem_ball.mp hr, hnear z hz])
  · intro t ht x hx
    have hxr : f t x = r := by
      change f t x + (p - r) = p at hx
      apply sub_eq_zero.mp
      calc
        f t x - r = (f t x + (p - r)) - p := by abel
        _ = 0 := sub_eq_zero.mpr hx
    rw [show fderiv ℝ (fun y ↦ G (t, y)) x = fderiv ℝ (f t) x from fderiv_add_const _]
    exact fun hz ↦ hrB (mem_iUnion₂.mpr ⟨t, ht, x, hz, hxr⟩)

/-- An admissible continuous homotopy can be approximated, after moving
its target to zero, by a smooth homotopy avoiding zero on the side
boundary. The approximation can have regular fibers at any countable set
of prescribed times, in particular at the two endpoints. -/
theorem exists_smooth_regularSlices_of_homotopy {U : Set E} {H : ℝ × E → E} {p : ℝ → E}
    (hB : IsBounded U) (hH : ContinuousOn H (Icc 0 1 ×ˢ closure U))
    (hp : ContinuousOn p (Icc 0 1))
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t, x) ≠ p t)
    {S : Set ℝ} (hS : S.Countable) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ × E → E, ContDiff ℝ ∞ G ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U, dist (G (t, x)) (H (t, x) - p t) < ε) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U,
        dist (G (t, x)) (H (t, x) - p t) < ‖H (t, x) - p t‖) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, G (t, x) ≠ 0) ∧
      ∀ t ∈ S, ∀ x, G (t, x) = 0 → (fderiv ℝ (fun y ↦ G (t, y)) x).det ≠ 0 := by
  let D := Icc (0 : ℝ) 1 ×ˢ closure U
  let B := Icc (0 : ℝ) 1 ×ˢ frontier U
  let R (z : ℝ × E) := H z - p z.1
  have hD : IsCompact D := isCompact_Icc.prod hB.isCompact_closure
  have hfront : IsCompact (frontier U) :=
    hB.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hside : IsCompact B := isCompact_Icc.prod hfront
  have hBD : B ⊆ D := prod_mono Subset.rfl frontier_subset_closure
  have hR : ContinuousOn R D := hH.sub (hp.comp continuousOn_fst fun _ hz ↦ hz.1)
  obtain ⟨δ, hδ, hsep⟩ := hside.exists_forall_le' (hR.mono hBD).norm
    (fun z hz ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (havoid z.1 hz.1 z.2 hz.2)))
  obtain ⟨G, hG, hnear, hreg⟩ := exists_smooth_approximation_regular_on_slices hD hR hS
    (0 : E) (lt_min hε hδ)
  have hrelative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : E) (hx : x ∈ frontier U) :
      dist (G (t, x)) (R (t, x)) < ‖R (t, x)‖ :=
    ((hnear (t, x) ⟨ht, frontier_subset_closure hx⟩).trans_le
      (min_le_right _ _)).trans_le (hsep (t, x) ⟨ht, hx⟩)
  refine ⟨G, hG, fun t ht x hx ↦ (hnear (t, x) ⟨ht, hx⟩).trans_le (min_le_left _ _),
    hrelative, ?_, hreg⟩
  intro t ht x hx hz
  have hn := hrelative t ht x hx
  rw [hz, dist_zero_left] at hn
  exact lt_irrefl _ hn

end BrouwerDegree
