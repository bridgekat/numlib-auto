import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quadratic logarithm remainder

For $|x|\leq r<1$, the remainder $x-\log(1+x)$ is bounded by $x^2/(2(1-r))$.
Summation yields the estimate for finite vectors in terms of their sup and Euclidean norms.
-/

open scoped BigOperators

namespace Real

/-- If $|x|\leq r<1$, then $x-x^2/(2(1-r))\leq\log(1+x)$. -/
theorem sub_sq_div_le_log_one_add_of_abs_le {x r : ℝ} (hx : |x| ≤ r) (hr : r < 1) :
    x - x ^ 2 / (2 * (1 - r)) ≤ log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ t * x - log (1 + t * x) - (t * x) ^ 2 / (2 * (1 - r))
  have hr' : 0 < 1 - r := sub_pos.mpr hr
  have hbase (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 - r ≤ 1 + t * x := by
    have hproduct := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ht.1
    have hr0 : 0 ≤ r := (abs_nonneg x).trans hx
    have hrt := mul_le_mul_of_nonneg_right ht.2 hr0
    nlinarith only [hproduct, hrt]
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt f (t * x ^ 2 / (1 + t * x) - t * x ^ 2 / (1 - r)) t := by
    have hp : 0 < 1 + t * x := hr'.trans_le (hbase t ht)
    have hlin : HasDerivAt (fun u : ℝ ↦ u * x) x t := by
      simpa using (hasDerivAt_id t).mul_const x
    have hlog := (hlin.const_add 1).log hp.ne'
    have hsq := (hlin.pow 2).div_const (2 * (1 - r))
    convert (hlin.sub hlog).sub hsq using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hmono : AntitoneOn f (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht' := interior_subset ht
    rw [(hdiff t ht').deriv]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_left
      (mul_nonneg ht'.1 (sq_nonneg x)) hr' (hbase t ht'))
  have h := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [f, one_mul, zero_mul, add_zero, log_one, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div] at h
  linarith

/-- For a finite real vector with $\|d\|_\infty<1$,
$$\sum_i d_i - \frac{\|d\|_2^2}{2(1-\|d\|_\infty)}
\leq \sum_i \log(1+d_i) \leq \sum_i d_i.$$
The square of the Euclidean norm is written as the sum of the coordinate squares. -/
theorem sum_log_one_add_bounds {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ‖d‖ < 1) :
    (∑ i, d i) - (∑ i, d i ^ 2) / (2 * (1 - ‖d‖)) ≤ ∑ i, log (1 + d i) ∧
      (∑ i, log (1 + d i)) ≤ ∑ i, d i := by
  have hcoord (i : ι) : |d i| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
  constructor
  · rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ sub_sq_div_le_log_one_add_of_abs_le (hcoord i) hd
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpos : 0 < 1 + d i := by linarith [(abs_le.mp (hcoord i)).1]
    simpa only [add_sub_cancel_left] using log_le_sub_one_of_pos hpos

end Real
