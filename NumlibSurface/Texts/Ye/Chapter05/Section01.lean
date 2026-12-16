/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.SelectiveScaling
import Numlib.Analysis.Normed.Lp.PiLp

/-!
# Ye, Section 5.1: Arithmetic operation

Section 5.1 of [ye1997interior] reduces the arithmetic cost of an interior-point iteration by
inverting an approximate normal matrix $AD^2A^T$, whose diagonal scale $D$ keeps the old coordinate
$d_j$ while $1/1.1 \le d_j / x_j \le 1.1$ and resets it to $x_j$ otherwise. Each reset costs one
rank-one update. This module defines the selective scales and proves Lemma 5.1, which bounds the
relative error of the scales and the total number of resets. The recurrence is
`InteriorPoint.selectiveScale` in `Numlib.Optimization.InteriorPoint.SelectiveScaling`.

## Main definitions

* `Ye.selectiveDiagonalUpdate`: the selective scales $d^t$ with relative tolerance $1/10$.

## Main results

* Lemma 5.1, `Ye.lemma_5_1`: $\|(D^t)^{-1}(x^t - d^t)\|_\infty \le 1/10$, and the number of resets
  in the first $k$ steps is at most $11\sqrt n \sum_{t=1}^k \|(D^{t-1})^{-1}(x^t - x^{t-1})\|$.

## Deviations from the source

* **Lemma 5.1** (typo). The source tests the updated scale $d^t$ against $x^t$ in the reset set
  $I^t$; the reset set tests the old scale $d^{t-1}$, as in the recurrence. See `Ye.lemma_5_1`.
-/

namespace Ye

/-- The diagonal coordinate sequence obtained by selective scaling with tolerance $1/10$. -/
noncomputable def selectiveDiagonalUpdate {ι : Type*} (x : ℕ → ι → ℝ) : ℕ → ι → ℝ :=
  InteriorPoint.selectiveScale (1 / 10) x

/-- **Lemma 5.1** of [ye1997interior]. Let $x^0, x^1, \dots$ be positive vectors in
$\mathbb{R}^n$ and let $d^t$ be the selective scales: $d^0 = x^0$, and $d^t_j = d^{t-1}_j$ if
$1/1.1 \le d^{t-1}_j / x^t_j \le 1.1$, otherwise $d^t_j = x^t_j$. Let $I^t$ be the set of
coordinates reset at step $t$. Then $\|(D^t)^{-1}(x^t - d^t)\|_\infty \le 1/10$ for every $t$,
and
$$\sum_{t=1}^k |I^t| \le 11 \sqrt{n} \sum_{t=1}^k \|(D^{t-1})^{-1}(x^t - x^{t-1})\|.$$

**Typo.** The source defines $I^t$ by the test $d^t_j / x^t_j \notin [1/1.1, 1.1]$, with the
already updated scale $d^t$, which always passes the test. The recurrence and the counting
argument of the proof use the old scale $d^{t-1}$, and the update set here does the same. -/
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
