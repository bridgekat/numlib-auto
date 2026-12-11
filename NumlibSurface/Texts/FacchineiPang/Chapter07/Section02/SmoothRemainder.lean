/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.FDeriv.UniformRemainder

/-!
# Local uniform Taylor remainders

The modulus in Proposition 7.2.9 of [facchinei2003finite] is obtained on a
compact convex subneighborhood. The whole printed neighborhood can lack a
uniform modulus, as with the exponential function on the real line.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {m n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 7.2.9** of [facchinei2003finite]. A continuous derivative gives a
uniform first-order remainder on a sufficiently small ball inside the differentiability
neighborhood. If the derivative is locally Lipschitz, the remainder is quadratic.
The first conclusion uses a subneighborhood because continuity on an arbitrary open
neighborhood need not give uniform continuity. -/
theorem proposition_7_2_9 {G : E → F} {J : E → E →L[ℝ] F} {a : E} {Ω : Set E}
    (hΩ : Ω ∈ 𝓝 a) (hderiv : ∀ x ∈ Ω, HasFDerivAt G (J x) x) (hJ : ContinuousOn J Ω) :
    (∃ r > 0, ball a r ⊆ Ω ∧ ∃ Δ : ℝ → ℝ, Monotone Δ ∧ (∀ t, 0 ≤ Δ t) ∧
      Δ 0 = 0 ∧ ContinuousAt Δ 0 ∧
      ∀ x ∈ ball a r, ∀ z ∈ ball a r,
        ‖G x + J x (z - x) - G z‖ ≤ ‖x - z‖ * Δ ‖x - z‖) ∧
    ((∃ U ∈ 𝓝 a, ∃ L : ℝ≥0, LipschitzOnWith L J U) →
      ∃ r > 0, ball a r ⊆ Ω ∧ ∃ C > 0, ∀ x ∈ ball a r, ∀ z ∈ ball a r,
        ‖G x + J x (z - x) - G z‖ ≤ C * ‖x - z‖ ^ 2) := by
  constructor
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hΩ
    let S := closedBall a (r / 2)
    have hsub : S ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hball
    obtain ⟨Δ, hmono, hnonneg, h0, hcont, hbound⟩ :=
      (convex_closedBall a (r / 2)).exists_modulus_norm_image_sub_sub_le
        (isCompact_closedBall _ _) ⟨a, mem_closedBall_self (by positivity)⟩
        (fun x hx ↦ hderiv x (hsub hx)) (hJ.mono hsub)
    refine ⟨r / 2, half_pos hr, ball_subset_closedBall.trans hsub, Δ, hmono, hnonneg,
      h0, hcont, fun x hx z hz ↦ ?_⟩
    have hh := hbound x (ball_subset_closedBall hx) z (ball_subset_closedBall hz)
    rw [norm_sub_rev x z, ← norm_neg (G x + J x (z - x) - G z),
      show -(G x + J x (z - x) - G z) = G z - G x - J x (z - x) by abel]
    exact hh
  · rintro ⟨U, hU, L, hL⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hΩ hU)
    have hΩ' : ball a r ⊆ Ω := hball.trans inter_subset_left
    have hU' : ball a r ⊆ U := hball.trans inter_subset_right
    refine ⟨r, hr, hΩ', (L : ℝ) / 2 + 1, by positivity, fun x hx z hz ↦ ?_⟩
    have hh := (convex_ball a r).norm_image_sub_sub_le_of_norm_hasFDerivAt_sub_le
      (fun y hy ↦ hderiv y (hΩ' hy)) hx hz (fun y hy ↦ by
        simpa only [dist_eq_norm] using hL.dist_le_mul y (hU' hy) x (hU' hx))
    have he : ‖G x + J x (z - x) - G z‖ = ‖G z - G x - J x (z - x)‖ := by
      rw [← norm_neg (G x + J x (z - x) - G z)]
      congr 1
      abel
    rw [he, norm_sub_rev x z]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end FacchineiPang.Chapter07
