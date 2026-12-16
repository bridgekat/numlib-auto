/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.SelectiveScaling
import Numlib.Analysis.Normed.Lp.PiLp

/-!
# Chapter 5.1. Arithmetic operation

Selective diagonal scaling lets a primal interior-point algorithm approximate normal matrices
with fewer rank-one inverse updates. A coordinate is reset whenever its relative distance
from the retained diagonal coordinate crosses the tolerance.

## Main definitions

* `Ye.selectiveDiagonalUpdate` is the sequence of selective scales at tolerance $1/10$.

## Main results

* `Ye.lemma_5_1` gives the relative approximation and total update bounds.

## Deviations from the source

* **Lemma 5.1** (Typo). The reset set compares the old scale $d^{t-1}$ to the new iterate
  $x^t$ in agreement with the recurrence and the counting argument.
-/

namespace Ye

/-- The diagonal coordinate sequence obtained by selective scaling with tolerance $1/10$. -/
noncomputable def selectiveDiagonalUpdate {ι : Type*} (x : ℕ → ι → ℝ) : ℕ → ι → ℝ :=
  InteriorPoint.selectiveScale (1 / 10) x

/-- **Lemma 5.1.** The supremum norm of the relative selective scaling error is at
most $1/10$. The cumulative number of updates is at most $11\sqrt{n}$ times the
sum of the Euclidean norms of the relative displacements, with $n$ coordinates.

The update set tests the old diagonal scale against the new iterate. The source's
standalone formula for the update set uses the already updated scale, which always
satisfies the relative threshold test. -/
theorem lemma_5_1 {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (hx : ∀ k i, 0 < x k i) :
    let d := selectiveDiagonalUpdate x
    (∀ t, ‖fun i => (x t i - d t i) / d t i‖ ≤ (1 : ℝ) / 10) ∧
    ∀ K, (∑ k ∈ Finset.range K, ((InteriorPoint.scalingUpdateIndices (1 / 10) x k).card : ℝ)) ≤
      11 * Real.sqrt (Fintype.card ι) *
        (∑ k ∈ Finset.range K, ‖WithLp.toLp 2 (fun i => (x (k + 1) i - x k i) / d k i)‖) := by
  let d := selectiveDiagonalUpdate x
  obtain ⟨herr, hcost⟩ := InteriorPoint.selectiveScale_bounds (δ := 1 / 10) (by norm_num) x hx
  refine ⟨fun t => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_, fun K => ?_⟩
  · simpa only [d, selectiveDiagonalUpdate, Real.norm_eq_abs] using herr t i
  · let u := fun k i => (x (k + 1) i - x k i) / d k i
    have hcostK := hcost K
    norm_num at hcostK
    have hnorm (k : ℕ) : ∑ i, |u k i| ≤
        Real.sqrt (Fintype.card ι) * ‖WithLp.toLp 2 (u k)‖ := by
      simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using
        PiLp.norm_toLp_one_le_sqrt_card_mul_norm_toLp_two (β := fun _ : ι => ℝ) (u k)
    have hnormK : (∑ k ∈ Finset.range K, ∑ i, |u k i|) ≤
        Real.sqrt (Fintype.card ι) * (∑ k ∈ Finset.range K, ‖WithLp.toLp 2 (u k)‖) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => hnorm k)
    change _ ≤ 11 * Real.sqrt (Fintype.card ι) * _
    rw [mul_assoc]
    have hcostK' : (∑ k ∈ Finset.range K,
        ((InteriorPoint.scalingUpdateIndices (1 / 10) x k).card : ℝ)) * (1 / 11 : ℝ) ≤
        ∑ k ∈ Finset.range K, ∑ i, |u k i| := by
      exact hcostK
    linarith [hcostK'.trans hnormK]

end Ye
