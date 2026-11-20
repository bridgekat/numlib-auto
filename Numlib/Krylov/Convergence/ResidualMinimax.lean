/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Subadditive
import Numlib.RingTheory.Polynomial.ChebyshevEllipse

/-!
# Complex residual minimax values

The normalized polynomial minimax value on a complex set is the infimum of uniform
nonnegative bounds for polynomials of degree at most the iteration count, with value one
at the origin. The roots of these values converge by submultiplicativity.
-/

open Polynomial
open scoped Topology

namespace Krylov

private def residualBounds (E : Set ℂ) (k : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ p : ℂ[X], p.degree ≤ k ∧ p.eval 0 = 1 ∧ ∀ z ∈ E, ‖p.eval z‖ ≤ a}

private theorem residualBounds_nonempty (E : Set ℂ) (k : ℕ) :
    (residualBounds E k).Nonempty :=
  ⟨1, zero_le_one, 1, by simp, by simp, fun _ _ => by simp⟩

/-- The infimum of the uniform nonnegative bounds for normalized complex residual polynomials
of degree at most $k$. On a nonempty compact set each polynomial has a maximum modulus. -/
noncomputable def residualMinimax (E : Set ℂ) (k : ℕ) : ℝ := sInf (residualBounds E k)

/-- The residual minimax value is nonnegative. -/
theorem residualMinimax_nonneg (E : Set ℂ) (k : ℕ) : 0 ≤ residualMinimax E k :=
  le_csInf (residualBounds_nonempty E k) fun _ ha => ha.1

/-- A uniform bound for any normalized residual polynomial bounds the minimax value. -/
theorem residualMinimax_le {E : Set ℂ} {k : ℕ} {a : ℝ} (ha : 0 ≤ a) {p : ℂ[X]}
    (hp : p.degree ≤ k) (hp₀ : p.eval 0 = 1) (h : ∀ z ∈ E, ‖p.eval z‖ ≤ a) :
    residualMinimax E k ≤ a :=
  csInf_le ⟨0, fun _ ht => ht.1⟩ ⟨ha, p, hp, hp₀, h⟩

/-- A lower bound for every admissible uniform bound is a lower bound for the minimax value. -/
theorem le_residualMinimax {E : Set ℂ} {k : ℕ} {a : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → ∀ p : ℂ[X], p.degree ≤ k → p.eval 0 = 1 →
      (∀ z ∈ E, ‖p.eval z‖ ≤ t) → a ≤ t) : a ≤ residualMinimax E k :=
  le_csInf (residualBounds_nonempty E k) fun t ⟨ht, p, hp, hp₀, hb⟩ => h t ht p hp hp₀ hb

/-- Enlarging the approximation set can only increase the minimax value. -/
theorem residualMinimax_mono {E F : Set ℂ} (h : E ⊆ F) (k : ℕ) :
    residualMinimax E k ≤ residualMinimax F k :=
  le_residualMinimax fun _ ht _ hp hp₀ hb => residualMinimax_le ht hp hp₀ fun z hz => hb z (h hz)

/-- Products of residual polynomials yield submultiplicativity in the degree. -/
theorem submultiplicative_residualMinimax (E : Set ℂ) :
    Submultiplicative (residualMinimax E) := by
  intro j k
  have hmul (a : ℝ) (ha : a ∈ residualBounds E j) :
      residualMinimax E (j + k) ≤ a * residualMinimax E k := by
    change residualMinimax E (j + k) ≤ a • sInf (residualBounds E k)
    rw [← Real.sInf_smul_of_nonneg ha.1]
    refine le_csInf ((residualBounds_nonempty E k).smul_set) ?_
    rintro _ ⟨b, ⟨hb, q, hq, hq₀, hqb⟩, rfl⟩
    obtain ⟨ha, p, hp, hp₀, hpa⟩ := ha
    refine residualMinimax_le (mul_nonneg ha hb) (degree_mul_le_of_le hp hq)
      (by simp [hp₀, hq₀]) fun z hz => ?_
    rw [eval_mul, norm_mul]
    exact mul_le_mul (hpa z hz) (hqb z hz) (norm_nonneg _) ha
  rw [mul_comm]
  change residualMinimax E (j + k) ≤ residualMinimax E k • sInf (residualBounds E j)
  rw [← Real.sInf_smul_of_nonneg (residualMinimax_nonneg E k)]
  refine le_csInf ((residualBounds_nonempty E j).smul_set) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact (hmul a ha).trans_eq (mul_comm _ _)

/-- The infimum of the positive-index roots of the minimax values. -/
noncomputable def asymptoticResidualFactor (E : Set ℂ) : ℝ :=
  (submultiplicative_residualMinimax E).lim

/-- The positive-index roots of the minimax values converge to the asymptotic factor. -/
theorem tendsto_asymptoticResidualFactor (E : Set ℂ) :
    Filter.Tendsto (fun k : ℕ => residualMinimax E k ^ (1 / (k : ℝ))) Filter.atTop
      (𝓝 (asymptoticResidualFactor E)) := by
  simpa only [one_div, asymptoticResidualFactor] using
    (submultiplicative_residualMinimax E).tendsto_lim (residualMinimax_nonneg E)

end Krylov
