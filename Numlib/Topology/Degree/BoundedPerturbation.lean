/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.Index
import Numlib.Topology.Degree.Perturbation

/-!
# Global bounded perturbations of a map with linear lower growth

The local index at the origin determines the degree of any uniformly bounded
perturbation on bounded open domains containing the perturbed zero set.
-/

open Bornology Metric Set

namespace BrouwerDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : BrouwerDegree E) {f g : E → E} {U : Set E} {c B : ℝ}

/-- If a continuous map vanishes at zero and has a linear lower norm bound, a
uniformly bounded perturbation has the same degree on any bounded open domain
containing all of its zeros as the local index of the original map at zero. -/
theorem admissible_and_value_eq_index_of_bounded_dist
    (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = 0)
    (hc : 0 < c) (hlower : ∀ x, c * ‖x‖ ≤ ‖f x‖) (hclose : ∀ x, dist (g x) (f x) ≤ B)
    (ho : IsOpen U) (hb : IsBounded U) (hcover : ∀ x, g x = 0 → x ∈ U) :
    Admissible g U 0 ∧ d.value g U 0 = d.index f 0 := by
  obtain ⟨r, hr, hsub⟩ := hb.subset_ball_lt (max 0 (B / c)) 0
  let V := ball (0 : E) r
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
  have hrB : B < c * r := by
    have hh := (le_max_right (0 : ℝ) (B / c)).trans_lt hr
    simpa only [mul_comm r c] using (div_lt_iff₀ hc).mp hh
  have hz (x : E) (hx : f x = 0) : x = 0 := by
    have hl := hlower x
    rw [hx, norm_zero] at hl
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right
      (by simpa only [mul_comm c] using hl) hc) (norm_nonneg _))
  have hV : IsOpen V := isOpen_ball
  have hfAd : Admissible f V 0 := by
    refine ⟨hV, isBounded_ball, hf.continuousOn, ?_⟩
    rintro ⟨x, hx, he⟩
    exact hx.2 (hV.interior_eq.symm ▸ ((hz x he).symm ▸ mem_ball_self hr0))
  have hIso : IsIsolatingNeighborhood f 0 V :=
    ⟨hf0.symm ▸ hfAd, mem_ball_self hr0, fun x _ hx => hz x (hx.trans hf0)⟩
  have hnear (x : E) (hx : x ∈ frontier V) : dist (g x) (f x) < dist (f x) 0 := by
    have hxr : ‖x‖ = r := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx)
    rw [dist_zero_right]
    exact (hclose x).trans_lt (hrB.trans_le (hxr ▸ hlower x))
  obtain ⟨hgAd, hfg⟩ := d.admissible_and_value_eq_of_boundary_close hfAd hg.continuousOn hnear
  have hgU : Admissible g U 0 := by
    refine ⟨ho, hb, hg.continuousOn, ?_⟩
    rintro ⟨x, hx, he⟩
    exact hx.2 (ho.interior_eq.symm ▸ hcover x he)
  refine ⟨hgU, ?_⟩
  calc
    d.value g U 0 = d.value g V 0 :=
      (d.excision hgAd hsub ho (fun x _ hx => hcover x hx)).symm
    _ = d.value f V 0 := hfg.symm
    _ = d.index f 0 := by rw [d.index_eq_value hIso, hf0]

/-- Nonzero index forces the existence of a zero for every continuous uniformly
bounded perturbation of a map with a linear lower norm bound. -/
theorem exists_zero_of_index_ne_zero_of_bounded_dist
    (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = 0)
    (hc : 0 < c) (hlower : ∀ x, c * ‖x‖ ≤ ‖f x‖) (hclose : ∀ x, dist (g x) (f x) ≤ B)
    (hind : d.index f 0 ≠ 0) : ∃ x, g x = 0 := by
  let r := (max B 0 + 1) / c
  have hin (x : E) (hx : g x = 0) : x ∈ ball (0 : E) r := by
    have hh := hclose x
    rw [hx, dist_zero_left] at hh
    rw [mem_ball_zero_iff, lt_div_iff₀ hc, mul_comm]
    linarith only [(hlower x).trans hh, le_max_left B 0]
  obtain ⟨hAd, he⟩ := d.admissible_and_value_eq_index_of_bounded_dist hf hg hf0 hc hlower hclose
    isOpen_ball isBounded_ball hin
  obtain ⟨x, -, hx⟩ := d.exists_preimage_of_value_ne_zero hAd (he.symm ▸ hind)
  exact ⟨x, hx⟩

end BrouwerDegree
