/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Scaling a projected residual

The displacement along a projected ray is monotone in the step size.
The displacement divided by the step size is antitone.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {x : E}

/-- The projection displacement grows with positive step size, while its ratio to the
step size decreases. This is Exercise 4.8.4 of [facchinei2003finite]. -/
theorem norm_sub_bestApprox_smul_bounds (hcl : IsClosed K) (hK : Convex ℝ K)
    (hx : x ∈ K) (d : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖x - bestApprox K (x - s • d)‖ ≤ ‖x - bestApprox K (x - t • d)‖ ∧
    s * ‖x - bestApprox K (x - t • d)‖ ≤ t * ‖x - bestApprox K (x - s • d)‖ := by
  let p := bestApprox K (x - s • d)
  let q := bestApprox K (x - t • d)
  let u := x - p
  let v := x - q
  have hne : K.Nonempty := ⟨x, hx⟩
  have hp := inner_sub_bestApprox_le_zero hne hcl hK (x - s • d) q
    (bestApprox_mem hne hcl hK _)
  have hq := inner_sub_bestApprox_le_zero hne hcl hK (x - t • d) p
    (bestApprox_mem hne hcl hK _)
  change inner ℝ (x - s • d - p) (q - p) ≤ 0 at hp
  change inner ℝ (x - t • d - q) (p - q) ≤ 0 at hq
  rw [show x - s • d - p = u - s • d by dsimp only [u]; abel,
    show q - p = u - v by dsimp only [u, v]; abel,
    inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at hp
  rw [show x - t • d - q = v - t • d by dsimp only [v]; abel,
    show p - q = -(u - v) by dsimp only [u, v]; abel,
    inner_neg_right, inner_sub_left, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm u v] at hq
  have ht : 0 < t := hs.trans_le hst
  have hi := real_inner_le_norm u v
  have hprod : (‖u‖ - ‖v‖) * (t * ‖u‖ - s * ‖v‖) ≤ 0 := by
    nlinarith only [mul_le_mul_of_nonneg_left hp ht.le,
      mul_le_mul_of_nonneg_left hq hs.le, mul_le_mul_of_nonneg_left hi (add_pos ht hs).le]
  have hle : ‖u‖ ≤ ‖v‖ := by
    by_contra! huv
    have hpos : 0 < t * ‖u‖ - s * ‖v‖ :=
      sub_pos.mpr ((mul_le_mul_of_nonneg_right hst (norm_nonneg v)).trans_lt
        (mul_lt_mul_of_pos_left huv ht))
    exact (mul_pos (sub_pos.mpr huv) hpos).not_ge hprod
  refine ⟨hle, ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · by_contra! h
    exact (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr h)).not_ge hprod
  · rw [heq]
    exact mul_le_mul_of_nonneg_right hst (norm_nonneg v)

/-- The unscaled natural residual is bounded by a positive multiple of any positively
scaled natural residual, uniformly on the feasible set. -/
theorem norm_naturalMap_le_max_inv_mul_scaled (hcl : IsClosed K) (hK : Convex ℝ K)
    (hx : x ∈ K) (F : E → E) {τ : ℝ} (hτ : 0 < τ) :
    ‖variationalInequalityNaturalMap K F x‖ ≤
      max 1 τ⁻¹ * ‖variationalInequalityNaturalMap K (fun z ↦ τ • F z) x‖ := by
  simp only [variationalInequalityNaturalMap]
  rcases le_total 1 τ with h | h
  · have hp := (norm_sub_bestApprox_smul_bounds hcl hK hx (F x) zero_lt_one h).1
    exact (by simpa only [one_smul] using hp :
      ‖x - bestApprox K (x - F x)‖ ≤ ‖x - bestApprox K (x - τ • F x)‖).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · have hp := (norm_sub_bestApprox_smul_bounds hcl hK hx (F x) hτ h).2
    have hb := (le_div_iff₀ hτ).mpr (by
      simpa only [mul_comm _ τ, one_mul, one_smul] using hp :
      ‖x - bestApprox K (x - F x)‖ * τ ≤ ‖x - bestApprox K (x - τ • F x)‖)
    rw [div_eq_mul_inv, mul_comm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
