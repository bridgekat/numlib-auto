/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Numlib.Analysis.Variational.Inequality.Sensitivity.SetStability

/-!
# Localized existence under weighted perturbations of a VI
-/

open Bornology Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E}

/-- Localized solvability under continuous field perturbations controlled
in norm by a small multiple of a weight. -/
def HasVariationalInequalityPerturbationExistence (K : Set E) (F : E → E)
    (w : E → ℝ) : Prop :=
  ∀ U, IsOpen U → {x | IsVariationalInequalitySolution F 0 0 K x} ⊆ U →
    ∃ ε > (0 : ℝ), ∀ G : E → E, Continuous G →
      (∀ x ∈ K ∩ closure U, ‖G x - F x‖ < ε * w x) →
      ∃ x ∈ U, IsVariationalInequalitySolution G 0 0 K x

/-- Stability under perturbations scaled by one plus the norm implies
stability under uniformly small perturbations. -/
theorem HasVariationalInequalityPerturbationExistence.uniform_of_weighted
    (h : HasVariationalInequalityPerturbationExistence K F (fun x => 1 + ‖x‖)) :
    HasVariationalInequalityPerturbationExistence K F 1 := by
  intro U ho hs
  obtain ⟨ε, hε, hG⟩ := h U ho hs
  refine ⟨ε, hε, fun G hcont hclose => hG G hcont fun x hx => ?_⟩
  have he : ε ≤ ε * (1 + ‖x‖) :=
    le_mul_of_one_le_right hε.le (le_add_of_nonneg_right (norm_nonneg _))
  exact (by simpa only [Pi.one_apply, mul_one] using hclose x hx : ‖G x - F x‖ < ε).trans_le he

/-- For a bounded solution set, solvability under uniform perturbations
implies solvability under perturbations scaled by one plus the norm. -/
theorem HasVariationalInequalityPerturbationExistence.weighted_of_uniform_of_isBounded
    (h : HasVariationalInequalityPerturbationExistence K F 1)
    (hb : IsBounded {x | IsVariationalInequalitySolution F 0 0 K x}) :
    HasVariationalInequalityPerturbationExistence K F (fun x => 1 + ‖x‖) := by
  intro U ho hs
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (0 : E)).mp hb
  let V := U ∩ ball (0 : E) R
  have hVV : closure V ⊆ closedBall 0 (max R 0) :=
    closure_minimal (inter_subset_right.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (le_max_left _ _)))) isClosed_closedBall
  obtain ⟨ε, hε, hG⟩ := h V (ho.inter isOpen_ball) (subset_inter hs hR)
  have hpos : 0 < 1 + max R 0 := by positivity
  let δ := ε / (1 + max R 0)
  have hδ : 0 < δ := div_pos hε hpos
  refine ⟨δ, hδ, fun G hcont hclose => ?_⟩
  have hV : ∀ x ∈ K ∩ closure V, ‖G x - F x‖ < ε * (1 : E → ℝ) x := by
    intro x hx
    have hxU : x ∈ K ∩ closure U := ⟨hx.1, closure_mono inter_subset_left hx.2⟩
    have hxR := hVV hx.2
    rw [mem_closedBall, dist_zero_right] at hxR
    calc
      ‖G x - F x‖ < δ * (1 + ‖x‖) := hclose x hxU
      _ ≤ δ * (1 + max R 0) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hxR) hδ.le
      _ = ε * (1 : E → ℝ) x := by simp [δ, hpos.ne']
  obtain ⟨x, hx, hsol⟩ := hG G hcont hV
  exact ⟨x, hx.1, hsol⟩

/-- A stable affine VI with bounded solution set remains locally solvable
when both the constant part and the linear part are perturbed. -/
theorem IsVariationalInequalityStable.exists_affine_perturbation_solution
    {q : E} {A : E →L[ℝ] E} (h : IsVariationalInequalityStable K (fun x => q + A x))
    (hb : IsBounded {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x})
    {U : Set E} (ho : IsOpen U)
    (hs : {x | IsVariationalInequalitySolution (fun y => q + A y) 0 0 K x} ⊆ U) :
    ∃ ε > (0 : ℝ), ∀ q' : E, ∀ A' : E →L[ℝ] E, ‖q - q'‖ + ‖A - A'‖ < ε →
      ∃ x ∈ U, IsVariationalInequalitySolution (fun y => q' + A' y) 0 0 K x := by
  have h₀ : HasVariationalInequalityPerturbationExistence K (fun x => q + A x) 1 := by
    simpa only [HasVariationalInequalityPerturbationExistence, Pi.one_apply, mul_one] using h.2
  obtain ⟨ε, hε, hG⟩ := h₀.weighted_of_uniform_of_isBounded hb U ho hs
  refine ⟨ε, hε, fun q' A' hclose =>
    hG (fun y => q' + A' y) (continuous_const.add A'.continuous) fun x _ => ?_⟩
  have hdiff : q' + A' x - (q + A x) = (q' - q) + (A' - A) x := by
    rw [sub_apply]
    abel
  have hp : 0 < 1 + ‖x‖ := by positivity
  rw [hdiff]
  calc
    ‖(q' - q) + (A' - A) x‖ ≤ ‖q' - q‖ + ‖(A' - A) x‖ := norm_add_le _ _
    _ ≤ ‖q' - q‖ + ‖A' - A‖ * ‖x‖ := add_le_add le_rfl ((A' - A).le_opNorm x)
    _ = ‖q - q'‖ + ‖A - A'‖ * ‖x‖ := by rw [norm_sub_rev q' q, norm_sub_rev A' A]
    _ ≤ (‖q - q'‖ + ‖A - A'‖) * (1 + ‖x‖) := by
      nlinarith only [norm_nonneg (A - A'), mul_nonneg (norm_nonneg (q - q')) (norm_nonneg x)]
    _ < ε * (1 + ‖x‖) := mul_lt_mul_of_pos_right hclose hp
