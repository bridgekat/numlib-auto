import Numlib.Analysis.SpecialFunctions.Log.Bounds

/-!
# Comparison of quadratic logarithm remainders

Rescaling the logarithm remainder gives a bound at every coordinate of a
finite vector from a single evaluation at its Euclidean norm.
-/

open Set

namespace Real

/-- For $-1<xleq r$ and $r>0$, the remainder $x-log(1+x)$ is at least
the remainder at $r$ multiplied by $(x/r)^2$. -/
theorem sq_div_sq_mul_log_remainder_le {x r : ℝ} (hx : -1 < x) (hxr : x ≤ r)
    (hr : 0 < r) :
    x ^ 2 / r ^ 2 * (r - log (1 + r)) ≤ x - log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦
    (t * x - log (1 + t * x)) - x ^ 2 / r ^ 2 * (t * r - log (1 + t * r))
  have hden (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 + t * x := by
    by_cases hx₀ : 0 ≤ x
    · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.1 hx₀)
    · have h := mul_le_mul_of_nonpos_right ht.2 (le_of_not_ge hx₀)
      linarith only [hx, h]
  have hdiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (t * x ^ 2 / (1 + t * x) - t * x ^ 2 / (1 + t * r)) t := by
    have hdenr : 0 < 1 + t * r :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.1 hr.le)
    have hlin (a : ℝ) : HasDerivAt (fun u : ℝ ↦ u * a) a t := by
      simpa using (hasDerivAt_id t).mul_const a
    have hrx (a : ℝ) (ha : 1 + t * a ≠ 0) :
        HasDerivAt (fun u ↦ u * a - log (1 + u * a)) (t * a ^ 2 / (1 + t * a)) t := by
      convert (hlin a).sub (((hlin a).const_add 1).log ha) using 1
      field_simp
      ring
    convert (hrx x (hden t ht).ne').sub ((hrx r hdenr.ne').const_mul (x ^ 2 / r ^ 2)) using 1
    field_simp [hr.ne', hdenr.ne']
  have hmono : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    rw [(hdiff t ht').deriv]
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_left (mul_nonneg ht'.1 (sq_nonneg x))
    · exact hden t ht'
    · gcongr
      exact ht'.1
  have h := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [f, zero_mul, add_zero, log_one, sub_zero, mul_zero, one_mul] at h
  exact sub_nonneg.mp h

/-- The log-product of a positive vector of mean one is bounded by a single
logarithm remainder at the Euclidean norm of its deviation from one. -/
theorem sum_log_le_log_one_add_norm_sub_norm {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hsum : ∑ i, (x i - 1) = 0) :
    let r := ‖(WithLp.toLp 2 (fun i ↦ x i - 1) : EuclideanSpace ℝ ι)‖
    ∑ i, log (x i) ≤ log (1 + r) - r := by
  dsimp only
  let d : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ x i - 1)
  let r := ‖d‖
  change ∑ i, log (x i) ≤ log (1 + r) - r
  by_cases hr : r = 0
  · have hcoord (i : ι) : x i = 1 := by
      have h := PiLp.norm_apply_le d i
      change |x i - 1| ≤ r at h
      rw [hr] at h
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
    simp [hr, hcoord]
  · have hr₀ := (norm_nonneg d).lt_of_ne' hr
    have hcoord (i : ι) : (x i - 1) ^ 2 / r ^ 2 * (r - log (1 + r)) ≤
        x i - 1 - log (x i) := by
      have h := PiLp.norm_apply_le d i
      change |x i - 1| ≤ r at h
      simpa only [show 1 + (x i - 1) = x i by ring] using
        sq_div_sq_mul_log_remainder_le (by linarith [hx i]) ((abs_le.mp h).2) hr₀
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hcoord i)
    have hsq : ∑ i, (x i - 1) ^ 2 = r ^ 2 := by
      rw [show r = ‖d‖ from rfl, PiLp.norm_sq_eq_of_L2]
      simp only [d, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, ← Finset.sum_div, hsq, div_self (pow_ne_zero _ hr), one_mul,
      Finset.sum_sub_distrib, hsum, zero_sub] at h
    linarith

end Real
