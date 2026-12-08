import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The finite logarithmic potential

The elementary tangent inequality for the logarithm bounds changes in a finite sum of
logarithms by the sum of the normalized coordinate changes.
-/

open scoped BigOperators

namespace Real

variable {ι : Type*} [Fintype ι]

/-- For positive finite vectors $s,t$, the change in the sum of logarithms is bounded by
$$\sum_i \log t_i - \sum_i \log s_i \leq \sum_i (t_i/s_i - 1).$$ -/
theorem sum_log_sub_sum_log_le_sum_div_sub_one {s t : ι → ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) :
    (∑ i, log (t i)) - (∑ i, log (s i)) ≤ ∑ i, (t i / s i - 1) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← log_div (ht i).ne' (hs i).ne']
  exact log_le_sub_one_of_pos (div_pos (ht i) (hs i))

/-- If positive finite vectors $s,t$ differ, then the logarithmic tangent inequality is strict. -/
theorem sum_log_sub_sum_log_lt_sum_div_sub_one {s t : ι → ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hst : t ≠ s) :
    (∑ i, log (t i)) - (∑ i, log (s i)) < ∑ i, (t i / s i - 1) := by
  have hterm (i : ι) : log (t i) - log (s i) ≤ t i / s i - 1 := by
    rw [← log_div (ht i).ne' (hs i).ne']
    exact log_le_sub_one_of_pos (div_pos (ht i) (hs i))
  have hex : ∃ i, t i ≠ s i := Function.ne_iff.mp hst
  obtain ⟨i, hi⟩ := hex
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_lt_sum (fun j _ ↦ hterm j) ⟨i, Finset.mem_univ _, ?_⟩
  rw [← log_div (ht i).ne' (hs i).ne']
  exact log_lt_sub_one_of_pos (div_pos (ht i) (hs i))
    (fun h ↦ hi ((div_eq_iff (hs i).ne').mp h |>.trans (one_mul _)))

end Real
