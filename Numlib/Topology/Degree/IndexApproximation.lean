/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Asymptotics.Defs
import Numlib.Topology.Degree.Index
import Numlib.Topology.Degree.Perturbation

/-!
# Stability of the local index under first-order approximation
-/

open Asymptotics Filter Metric Set
open scoped Topology

namespace BrouwerDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : BrouwerDegree E) {U : Set E} {f g : E → E} {x : E}

/-- If a first-order approximant has linear lower growth at the reference point,
both functions isolate their common value and have the same index. -/
theorem index_eq_of_firstOrderApproximation (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g (closure U))
    (hsmall : (fun y => f y - g y) =o[𝓝 x] (fun y => y - x)) {c : ℝ} (hc : 0 < c)
    (hlarge : ∀ᶠ y in 𝓝 x, c * ‖y - x‖ ≤ ‖g y - g x‖) :
    f x = g x ∧ (∃ V, IsIsolatingNeighborhood f x V ∧ IsIsolatingNeighborhood g x V) ∧
      d.index f x = d.index g x := by
  have hev := (hsmall.bound (half_pos hc)).and (hlarge.and (ho.mem_nhds hx))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let V := ball x (r / 2)
  have hxV : x ∈ V := mem_ball_self (half_pos hr)
  have hcl : closure V ⊆ ball x r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  have hclU : closure V ⊆ U := fun y hy => (hball y (hcl hy)).2.2
  have hxEq : f x = g x := by
    have h0 := (hball x (mem_ball_self hr)).1
    simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] at h0
    exact sub_eq_zero.mp h0
  have hstrict (y : E) (hy : y ∈ closure V) (hne : y ≠ x) :
      dist (f y) (g y) < dist (g y) (g x) := by
    obtain ⟨hsmall', hlarge', -⟩ := hball y (hcl hy)
    rw [dist_eq_norm, dist_eq_norm]
    exact hsmall'.trans_lt ((mul_lt_mul_of_pos_right (half_lt_self hc)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).trans_le hlarge')
  have hxNo (y : E) (hy : y ∈ frontier V) : y ≠ x := by
    rintro rfl
    exact hy.2 ((isOpen_ball : IsOpen V).interior_eq.symm ▸ hxV)
  have hGad : Admissible g V (g x) := by
    refine ⟨isOpen_ball, isBounded_ball, hg.mono (hclU.trans subset_closure), ?_⟩
    rintro ⟨y, hy, he⟩
    exact (hstrict y hy.1 (hxNo y hy)).not_ge (by simp only [he, dist_self]; exact dist_nonneg)
  obtain ⟨hFad, he⟩ := d.admissible_and_value_eq_of_boundary_close hGad
    (hf.mono (hclU.trans subset_closure)) (fun y hy => hstrict y hy.1 (hxNo y hy))
  have hGi : IsIsolatingNeighborhood g x V := by
    refine ⟨hGad, hxV, fun y hy hyEq => ?_⟩
    by_contra hn
    have hh := hstrict y (subset_closure hy) hn
    rw [hyEq, dist_self] at hh
    exact hh.not_ge dist_nonneg
  have hFi : IsIsolatingNeighborhood f x V := by
    refine ⟨hxEq.symm ▸ hFad, hxV, fun y hy hyEq => ?_⟩
    by_contra hn
    have hh := hstrict y (subset_closure hy) hn
    rw [hyEq, hxEq, dist_comm (g x) (g y)] at hh
    exact (lt_irrefl _) hh
  refine ⟨hxEq, ⟨V, hFi, hGi⟩, ?_⟩
  rw [d.index_eq_value hFi, d.index_eq_value hGi, hxEq, he]

end BrouwerDegree
