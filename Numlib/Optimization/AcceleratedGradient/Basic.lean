/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Accelerated gradient descent: iterates, step sums and averaged iterates

Let $E$ be a real Hilbert space, $f : E \to \mathbb{R}$, $L \in \mathbb{R}$ (the inverse step size),
$\theta : \mathbb{N} \to \mathbb{R}$ a momentum sequence and $x_0 \in E$. Nesterov's accelerated
gradient descent (AGD) generates $y_0 = x_0$ and, for $k \ge 1$,
$$x_k = y_{k-1} - \frac1L \nabla f(y_{k-1}), \qquad y_k = x_k + \theta_k (x_k - x_{k-1}),$$
which is (4.1) of [marumo2024parameter], with the convention $x_{-1} := x_0$. This file defines
these iterates, the squared step sum $S_k = \sum_{i=1}^k \|x_i - x_{i-1}\|^2$ of (4.3), and the
averaging weights, normalizer and averaged iterate of (4.5),
$$p_{k,i} = \frac1{Z_k} \prod_{j=i+1}^{k-1} \theta_j, \qquad
  Z_k = \sum_{i=0}^{k-1} \prod_{j=i+1}^{k-1} \theta_j, \qquad
  \bar y_k = \sum_{i=0}^{k-1} p_{k,i} y_i,$$
together with the momentum $\theta_k = k / (k + 1)$ of (4.2), where $\theta_0 := \theta_1^2 = 1/4$.

It proves the algebraic facts that the analysis of [marumo2024parameter] uses: the recursions
$Z_{k+1} = 1 + \theta_k Z_k$ and $\bar y_{k+1} = Z_{k+1}^{-1}(y_k + \theta_k Z_k \bar y_k)$, the
basic properties of the weights, condition (5.3) $\theta_{k+1}^2 \le \theta_k \le \theta_{k+1}$ and
the closed forms (4.6) for $\theta_k = k/(k+1)$, the telescoping identity (5.13) and the bound on
pairwise distances from the proof of (5.12),
$$\sum_{i=0}^{k-1} p_{k,i} \nabla f(y_i) = -\frac{L}{Z_k}(x_k - x_{k-1}), \qquad
  \sum_{0 \le i < j < k} \|y_i - y_j\|^2 \le \frac{(k-1)(k+5)^2}{8} S_{k-1}.$$
Nothing here uses smoothness of $f$: the iterates are defined with `gradient f`, whatever $f$ is.

## Main definitions

* `AcceleratedGradient.xIter`, `AcceleratedGradient.yIter`: the iterates $x_k$ and $y_k$, the two
  components of `AcceleratedGradient.iterates`.
* `AcceleratedGradient.sqStepSum`: the squared step sum $S_k$.
* `AcceleratedGradient.avgNormalizer`, `AcceleratedGradient.avgWeight`,
  `AcceleratedGradient.avgIter`: $Z_k$, $p_{k,i}$ and $\bar y_k$.
* `AcceleratedGradient.restartMomentum`: $\theta_k = k/(k+1)$ for $k \ge 1$, $\theta_0 = 1/4$.

## Main results

* `AcceleratedGradient.xIter_succ`, `AcceleratedGradient.yIter_eq`: the two equations of (4.1).
* `AcceleratedGradient.sqStepSum_succ`, `AcceleratedGradient.sqStepSum_mono`:
  $S_{k+1} = S_k + \|x_{k+1} - x_k\|^2$, and $S_k$ is nondecreasing.
* `AcceleratedGradient.iterates_eq_of_sqStepSum_eq_zero`: if $S_k = 0$, then
  $x_i = y_i = x_0$ for $i \le k$.
* `AcceleratedGradient.iterates_congr`: the iterates depend on $f$ only through $\nabla f$ at the
  points $y_i$.
* `AcceleratedGradient.avgNormalizer_succ`: $Z_{k+1} = 1 + \theta_k Z_k$; with
  `AcceleratedGradient.one_le_avgNormalizer`, $Z_k \ge 1$ for $k \ge 1$ and $\theta \ge 0$.
* `AcceleratedGradient.avgWeight_nonneg`, `AcceleratedGradient.sum_avgWeight`,
  `AcceleratedGradient.avgWeight_sub_one_self`, `AcceleratedGradient.avgWeight_sub_one`,
  `AcceleratedGradient.avgWeight_le_inv_avgNormalizer`: $p_{k,i} \ge 0$, $\sum_i p_{k,i} = 1$,
  $p_{k,k-1} = 1/Z_k$, $p_{k,i-1} = \theta_i p_{k,i}$ and $p_{k,i} \le 1/Z_k$.
* `AcceleratedGradient.avgIter_succ`: the recursion for $\bar y_k$.
* `AcceleratedGradient.restartMomentum_mem_Ico`, `AcceleratedGradient.restartMomentum_monotone`,
  `AcceleratedGradient.sq_restartMomentum_succ_le`: $1/4 \le \theta_k < 1$ and condition (5.3).
* `AcceleratedGradient.avgNormalizer_restartMomentum`,
  `AcceleratedGradient.avgWeight_restartMomentum`, `AcceleratedGradient.avgIter_restartMomentum`:
  the closed forms (4.6).
* `AcceleratedGradient.sum_avgWeight_smul_gradient`: the telescoping identity (5.13).
* `AcceleratedGradient.sum_sum_norm_yIter_sub_sq_le`: the bound on the pairwise distances of
  $y_0, \dots, y_{k-1}$ from the proof of (5.12).

## Proof outline

For the pairwise bound, $y_i - y_j$ is a combination of the steps $x_l - x_{l-1}$, $i \le l \le j$,
with coefficients of absolute value at most $1$, except at most $2$ for $l = j$. The Cauchy–Schwarz
inequality gives $\|y_i - y_j\|^2 \le (j - i + 4) \sum_{l=i}^{j} \|x_l - x_{l-1}\|^2$. Exchanging
the order of summation, the coefficient of $\|x_l - x_{l-1}\|^2$ in the double sum is
$\frac{k+7}{2}(l+1)(k-l) - 4 \le \frac{(k+7)(k+1)^2}{8} - 4 = \frac{(k-1)(k+5)^2}{8}$.

## Implementation notes

* The convention $x_{-1} := x_0$ is realized by natural subtraction: $x_{k-1}$ is
  `xIter f L θ x₀ (k - 1)`, so that $x_{0-1} = x_0$, and the second equation of (4.1) also holds for
  $k = 0$.
* The products $\prod_{j=i+1}^{k-1}$ are over `Finset.Ioo i k`, the sums over `Finset.range k`;
  $S_k$ sums over `Finset.Icc 1 k`.
* `AcceleratedGradient.avgWeight θ k i` is defined for all $i$, and is meaningful for $i < k$. For
  $k = 0$ the normalizer is $0$ and every weight is $0$ by Lean's convention $a / 0 = 0$.
* Later modules in `Numlib.Optimization.AcceleratedGradient` state their results for a general
  momentum satisfying the hypotheses they need ($0 \le \theta_k \le 1$, or (5.3)), and specialize to
  `AcceleratedGradient.restartMomentum`.
* The paper bounds the pairwise sum by a multiple of $S_k$; the proof gives the sharper $S_{k-1}$,
  which is what `AcceleratedGradient.sum_sum_norm_yIter_sub_sq_le` states.
-/

open Finset

open scoped RealInnerProductSpace

namespace AcceleratedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The iterates -/

/-- The **AGD iterates** as pairs $(x_k, y_k)$ for the function $f : E \to \mathbb{R}$, the inverse
step size $L$, the momentum $\theta$ and the starting point $x_0$: $(x_0, y_0) = (x_0, x_0)$
and, writing $(x, y)$ for the pair at step $k$ and $x' = y - L^{-1} \nabla f(y)$, the pair at
step $k + 1$ is $(x', x' + \theta_{k+1}(x' - x))$. This is (4.1) of [marumo2024parameter].

The gradient is Mathlib's `gradient f`, which is $0$ where $f$ is not differentiable. For
$L = 0$, $L^{-1} = 0$ by Lean's convention. -/
noncomputable def iterates (f : E → ℝ) (L : ℝ) (θ : ℕ → ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let q := iterates f L θ x₀ k
    let x' := q.2 - L⁻¹ • gradient f q.2
    (x', x' + θ (k + 1) • (x' - q.1))

/-- The **iterate** $x_k$ of accelerated gradient descent (4.1) of [marumo2024parameter]: the first
component of `AcceleratedGradient.iterates`. -/
noncomputable def xIter (f : E → ℝ) (L : ℝ) (θ : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  (iterates f L θ x₀ k).1

/-- The **extrapolated iterate** $y_k$ of accelerated gradient descent (4.1) of
[marumo2024parameter]: the second component of `AcceleratedGradient.iterates`. -/
noncomputable def yIter (f : E → ℝ) (L : ℝ) (θ : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  (iterates f L θ x₀ k).2

variable (f : E → ℝ) (L : ℝ) (θ : ℕ → ℝ) (x₀ : E)

/-- The initial iterate: $x_0$ is the starting point. -/
@[simp]
theorem xIter_zero : xIter f L θ x₀ 0 = x₀ := rfl

/-- The initial extrapolated iterate: $y_0 = x_0$. -/
@[simp]
theorem yIter_zero : yIter f L θ x₀ 0 = x₀ := rfl

/-- The gradient step of (4.1) of [marumo2024parameter]: for every $k \in \mathbb{N}$,
$$x_{k+1} = y_k - \frac1L \nabla f(y_k).$$
-/
theorem xIter_succ (k : ℕ) :
    xIter f L θ x₀ (k + 1) = yIter f L θ x₀ k - L⁻¹ • gradient f (yIter f L θ x₀ k) := rfl

/-- The extrapolation step of (4.1) of [marumo2024parameter]: for every $k \in \mathbb{N}$,
$$y_k = x_k + \theta_k (x_k - x_{k-1}),$$
where $x_{-1} = x_0$.

Here $x_{k-1}$ is `xIter f L θ x₀ (k - 1)` with natural subtraction, so the case $k = 0$ reads
$y_0 = x_0$. -/
theorem yIter_eq (k : ℕ) :
    yIter f L θ x₀ k =
      xIter f L θ x₀ k + θ k • (xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)) := by
  cases k with
  | zero => simp
  | succ k => rfl

/-- For every $k$, $y_k - x_k = \theta_k (x_k - x_{k-1})$, where $x_{-1} = x_0$. -/
theorem yIter_sub_xIter (k : ℕ) :
    yIter f L θ x₀ k - xIter f L θ x₀ k =
      θ k • (xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)) := by
  rw [yIter_eq, add_sub_cancel_left]

/-- For every $k$, $y_k - x_{k-1} = (1 + \theta_k)(x_k - x_{k-1})$, where $x_{-1} = x_0$. -/
theorem yIter_sub_xIter_sub_one (k : ℕ) :
    yIter f L θ x₀ k - xIter f L θ x₀ (k - 1) =
      (1 + θ k) • (xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)) := by
  rw [yIter_eq, add_smul, one_smul]
  abel

/-- If $L \ne 0$, then $\nabla f(y_k) = L (y_k - x_{k+1})$ for every $k$. -/
theorem gradient_yIter (hL : L ≠ 0) (k : ℕ) :
    gradient f (yIter f L θ x₀ k) = L • (yIter f L θ x₀ k - xIter f L θ x₀ (k + 1)) := by
  rw [xIter_succ, sub_sub_cancel, smul_inv_smul₀ hL]

/-! ### The squared step sum -/

/-- The **squared step sum** $S_k = \sum_{i=1}^{k} \|x_i - x_{i-1}\|^2$ of (4.3) of
[marumo2024parameter]. In particular $S_0 = 0$. -/
noncomputable def sqStepSum (k : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 k, ‖xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)‖ ^ 2

/-- $S_0 = 0$. -/
@[simp]
theorem sqStepSum_zero : sqStepSum f L θ x₀ 0 = 0 := by simp [sqStepSum]

/-- The recursion of the squared step sum: $S_{k+1} = S_k + \|x_{k+1} - x_k\|^2$ for every $k$. -/
theorem sqStepSum_succ (k : ℕ) :
    sqStepSum f L θ x₀ (k + 1) =
      sqStepSum f L θ x₀ k + ‖xIter f L θ x₀ (k + 1) - xIter f L θ x₀ k‖ ^ 2 := by
  rw [sqStepSum, sum_Icc_succ_top (by omega), add_tsub_cancel_right, sqStepSum]

/-- $S_k \ge 0$ for every $k$. -/
theorem sqStepSum_nonneg (k : ℕ) : 0 ≤ sqStepSum f L θ x₀ k :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared step sum $k \mapsto S_k$ is nondecreasing. -/
theorem sqStepSum_mono : Monotone (sqStepSum f L θ x₀) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [sqStepSum_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Every squared step is bounded by the step sum: $\|x_k - x_{k-1}\|^2 \le S_k$ for every $k$,
where $x_{-1} = x_0$. -/
theorem sq_norm_xIter_sub_le_sqStepSum (k : ℕ) :
    ‖xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)‖ ^ 2 ≤ sqStepSum f L θ x₀ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sqStepSum_succ, add_tsub_cancel_right]
    exact le_add_of_nonneg_left (sqStepSum_nonneg ..)

/-- $S_k = \sum_{i=0}^{k} \|x_i - x_{i-1}\|^2$, where $x_{-1} = x_0$, so that the term $i = 0$
vanishes. -/
theorem sqStepSum_eq_sum_range (k : ℕ) :
    sqStepSum f L θ x₀ k =
      ∑ i ∈ range (k + 1), ‖xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sqStepSum_succ, ih, sum_range_succ _ (k + 1), add_tsub_cancel_right]

/-- $\sum_{i=0}^{k-1} \|x_{i+1} - x_i\|^2 = S_k$ for every $k$. -/
theorem sum_range_sq_norm_xIter_succ_sub (k : ℕ) :
    ∑ i ∈ range k, ‖xIter f L θ x₀ (i + 1) - xIter f L θ x₀ i‖ ^ 2 = sqStepSum f L θ x₀ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, sqStepSum_succ]

/-- $\sum_{i=1}^{k-1} \|x_i - x_{i-1}\|^2 = S_{k-1}$ for every $k$; for $k = 0$ both sides are
$0$. -/
theorem sum_Ico_sq_norm_xIter_sub (k : ℕ) :
    ∑ i ∈ Ico 1 k, ‖xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)‖ ^ 2 = sqStepSum f L θ x₀ (k - 1) :=
  sum_congr (by ext i; simp only [mem_Icc, mem_Ico]; omega) fun _ _ ↦ rfl

/-- If $S_k = 0$, then $x_i = y_i = x_0$ for all $i \le k$. -/
theorem iterates_eq_of_sqStepSum_eq_zero {k : ℕ} (hS : sqStepSum f L θ x₀ k = 0) {i : ℕ}
    (hi : i ≤ k) : xIter f L θ x₀ i = x₀ ∧ yIter f L θ x₀ i = x₀ := by
  have hstep : ∀ i ≤ k, xIter f L θ x₀ i = xIter f L θ x₀ (i - 1) := fun i hi ↦ by
    have h1 := sq_norm_xIter_sub_le_sqStepSum f L θ x₀ i
    have h2 := sqStepSum_mono f L θ x₀ hi
    rw [hS] at h2
    have : ‖xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)‖ = 0 := by
      nlinarith [norm_nonneg (xIter f L θ x₀ i - xIter f L θ x₀ (i - 1))]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hx : ∀ i ≤ k, xIter f L θ x₀ i = x₀ := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih => rw [hstep _ hi]; exact ih (by omega)
  refine ⟨hx i hi, ?_⟩
  rw [yIter_eq, hstep i hi, sub_self, smul_zero, add_zero, ← hstep i hi, hx i hi]

/-! ### Averaging weights and the averaged iterate -/

/-- The **normalizer** $Z_k = \sum_{i=0}^{k-1} \prod_{j=i+1}^{k-1} \theta_j$ of (4.5) of
[marumo2024parameter]. It depends only on $\theta$, and $Z_0 = 0$. -/
noncomputable def avgNormalizer (θ : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, ∏ j ∈ Ioo i k, θ j

/-- The **averaging weight** $p_{k,i} = Z_k^{-1} \prod_{j=i+1}^{k-1} \theta_j$ of (4.5) of
[marumo2024parameter].

It is defined for all $i$, and meaningful for $i < k$. When $Z_k = 0$ (for instance $k = 0$),
the weight is $0$ by Lean's convention $a / 0 = 0$. -/
noncomputable def avgWeight (θ : ℕ → ℝ) (k i : ℕ) : ℝ :=
  (∏ j ∈ Ioo i k, θ j) / avgNormalizer θ k

/-- The **averaged iterate** $\bar y_k = \sum_{i=0}^{k-1} p_{k,i} y_i$ of (4.5) of
[marumo2024parameter]. In particular $\bar y_0 = 0$. -/
noncomputable def avgIter (k : ℕ) : E :=
  ∑ i ∈ range k, avgWeight θ k i • yIter f L θ x₀ i

/-- $Z_0 = 0$. -/
@[simp]
theorem avgNormalizer_zero : avgNormalizer θ 0 = 0 := by simp [avgNormalizer]

private lemma Ioo_self_succ (k : ℕ) : Ioo k (k + 1) = ∅ := by
  ext; simp

/-- For $i < k$, $\prod_{j=i+1}^{k} \theta_j = \theta_k \prod_{j=i+1}^{k-1} \theta_j$. -/
private lemma prod_Ioo_succ_right {i k : ℕ} (hik : i < k) :
    ∏ j ∈ Ioo i (k + 1), θ j = θ k * ∏ j ∈ Ioo i k, θ j := by
  rw [Ioo_add_one_right_eq_Ioc, ← Ioo_insert_right hik, prod_insert (by simp)]

/-- The recursion of the normalizer after (4.5) of [marumo2024parameter]: for every momentum
$\theta$ and every $k \in \mathbb{N}$,
$$Z_{k+1} = 1 + \theta_k Z_k.$$
In particular $Z_0 = 0$ (`AcceleratedGradient.avgNormalizer_zero`) and $Z_1 = 1$. -/
theorem avgNormalizer_succ (k : ℕ) : avgNormalizer θ (k + 1) = 1 + θ k * avgNormalizer θ k := by
  rw [avgNormalizer, sum_range_succ, Ioo_self_succ, prod_empty,
    add_comm, avgNormalizer, mul_sum]
  exact congrArg _ (sum_congr rfl fun i hi ↦ prod_Ioo_succ_right θ (mem_range.1 hi))

/-- $Z_1 = 1$. -/
@[simp]
theorem avgNormalizer_one : avgNormalizer θ 1 = 1 := by
  rw [← zero_add 1, avgNormalizer_succ]
  simp

/-- If $\theta_j \ge 0$ for all $j < k$, then $Z_k \ge 0$. -/
theorem avgNormalizer_nonneg {k : ℕ} (hθ : ∀ j < k, 0 ≤ θ j) : 0 ≤ avgNormalizer θ k :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun j hj ↦ hθ j (mem_Ioo.1 hj).2

/-- If $k \ge 1$ and $\theta_j \ge 0$ for all $j < k$, then $Z_k \ge 1$. -/
theorem one_le_avgNormalizer {k : ℕ} (hk : 1 ≤ k) (hθ : ∀ j < k, 0 ≤ θ j) :
    1 ≤ avgNormalizer θ k := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [avgNormalizer_succ]
  exact le_add_of_nonneg_right
    (mul_nonneg (hθ k k.lt_succ_self) (avgNormalizer_nonneg θ fun j hj ↦ hθ j (by omega)))

/-- If $k \ge 1$ and $\theta_j \ge 0$ for all $j < k$, then $Z_k > 0$. -/
theorem avgNormalizer_pos {k : ℕ} (hk : 1 ≤ k) (hθ : ∀ j < k, 0 ≤ θ j) :
    0 < avgNormalizer θ k :=
  one_pos.trans_le (one_le_avgNormalizer θ hk hθ)

/-- The weights are nonnegative: if $\theta_j \ge 0$ for all $j < k$, then $p_{k,i} \ge 0$ for every
$i$. This is part of (4.5) of [marumo2024parameter]. -/
theorem avgWeight_nonneg {k : ℕ} (hθ : ∀ j < k, 0 ≤ θ j) (i : ℕ) : 0 ≤ avgWeight θ k i :=
  div_nonneg (prod_nonneg fun j hj ↦ hθ j (mem_Ioo.1 hj).2) (avgNormalizer_nonneg θ hθ)

/-- The weights sum to one: if $k \ge 1$ and $\theta_j \ge 0$ for all $j < k$, then
$\sum_{i=0}^{k-1} p_{k,i} = 1$. -/
theorem sum_avgWeight {k : ℕ} (hk : 1 ≤ k) (hθ : ∀ j < k, 0 ≤ θ j) :
    ∑ i ∈ range k, avgWeight θ k i = 1 := by
  simp only [avgWeight]
  rw [← sum_div]
  exact div_self (avgNormalizer_pos θ hk hθ).ne'

/-- The last weight is $p_{k,k-1} = 1/Z_k$, for every $k$ and every $\theta$. For $k = 0$ both sides
are $0$. -/
theorem avgWeight_sub_one_self (k : ℕ) : avgWeight θ k (k - 1) = (avgNormalizer θ k)⁻¹ := by
  rw [avgWeight, show Ioo (k - 1) k = ∅ by ext; simp; omega, prod_empty, one_div]

/-- Consecutive weights: $p_{k,i-1} = \theta_i p_{k,i}$ for $1 \le i < k$, for every $\theta$. -/
theorem avgWeight_sub_one {k i : ℕ} (hi : 1 ≤ i) (hik : i < k) :
    avgWeight θ k (i - 1) = θ i * avgWeight θ k i := by
  rw [avgWeight, avgWeight, show Ioo (i - 1) k = insert i (Ioo i k) by ext; simp; omega,
    prod_insert (by simp), mul_div_assoc]

/-- If $0 \le \theta_j \le 1$ for all $j < k$, then $p_{k,i} \le 1/Z_k$ for every $i$. This is used
in the proof of (5.12) of [marumo2024parameter]. For $k = 0$ both sides are $0$. -/
theorem avgWeight_le_inv_avgNormalizer {k : ℕ} (hθ₀ : ∀ j < k, 0 ≤ θ j) (hθ₁ : ∀ j < k, θ j ≤ 1)
    (i : ℕ) : avgWeight θ k i ≤ (avgNormalizer θ k)⁻¹ := by
  rw [avgWeight, ← one_div]
  exact div_le_div_of_nonneg_right
    (prod_le_one₀ (fun j hj ↦ hθ₀ j (mem_Ioo.1 hj).2) fun j hj ↦ hθ₁ j (mem_Ioo.1 hj).2)
    (avgNormalizer_nonneg θ hθ₀)

/-- $\bar y_0 = 0$. -/
@[simp]
theorem avgIter_zero : avgIter f L θ x₀ 0 = 0 := by simp [avgIter]

/-- $\bar y_k = Z_k^{-1} \sum_{i=0}^{k-1} \bigl(\prod_{j=i+1}^{k-1} \theta_j\bigr) y_i$ for every
$k$. -/
theorem avgIter_eq_inv_smul (k : ℕ) :
    avgIter f L θ x₀ k =
      (avgNormalizer θ k)⁻¹ • ∑ i ∈ range k, (∏ j ∈ Ioo i k, θ j) • yIter f L θ x₀ i := by
  simp only [avgIter, avgWeight, smul_sum, smul_smul, div_eq_inv_mul]

/-- The recursion of the averaged iterate after (4.5) of [marumo2024parameter]: if $\theta_j \ge 0$
for all $j \le k$, then
$$\bar y_{k+1} = \frac{1}{Z_{k+1}} \bigl(y_k + \theta_k Z_k \bar y_k\bigr).$$

Under the hypothesis, $Z_{k+1} \ge 1$, so the inverse is a genuine one. -/
theorem avgIter_succ {k : ℕ} (hθ : ∀ j ≤ k, 0 ≤ θ j) :
    avgIter f L θ x₀ (k + 1) =
      (avgNormalizer θ (k + 1))⁻¹ •
        (yIter f L θ x₀ k + (θ k * avgNormalizer θ k) • avgIter f L θ x₀ k) := by
  rw [avgIter_eq_inv_smul, sum_range_succ, Ioo_self_succ, prod_empty, one_smul,
    add_comm (∑ i ∈ range k, _)]
  congr 2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [avgIter_eq_inv_smul, mul_smul,
    smul_inv_smul₀ (avgNormalizer_pos θ hk fun j hj ↦ hθ j hj.le).ne', smul_sum]
  exact sum_congr rfl fun i hi ↦ by rw [prod_Ioo_succ_right θ (mem_range.1 hi), mul_smul]

/-- $\bar y_1 = x_0$, for every momentum $\theta$. -/
@[simp]
theorem avgIter_one : avgIter f L θ x₀ 1 = x₀ := by
  simp [avgIter, avgWeight, Ioo_self_succ]

/-- If $L \ne 0$, then $L^2 S_1 = \|\nabla f(\bar y_1)\|^2$, since $\bar y_1 = x_0$ and
$x_1 - x_0 = -\nabla f(x_0)/L$. -/
theorem sq_mul_sqStepSum_one (hL : L ≠ 0) :
    L ^ 2 * sqStepSum f L θ x₀ 1 = ‖gradient f (avgIter f L θ x₀ 1)‖ ^ 2 := by
  rw [avgIter_one, ← zero_add 1, sqStepSum_succ, sqStepSum_zero, zero_add, xIter_succ, xIter_zero,
    yIter_zero, sub_sub_cancel_left, norm_neg, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs,
    inv_pow, sq_abs, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hL), one_mul]

/-! ### The momentum $\theta_k = k / (k + 1)$ -/

/-- The **momentum** $\theta_k = k/(k+1)$ of (4.2) of [marumo2024parameter] for $k \ge 1$, with
$\theta_0 = 1/4$.

The paper fixes $\theta_0 := \theta_1^2 = 1/4$ before (5.3), so that condition (5.3) also holds
at $k = 0$ (`AcceleratedGradient.sq_restartMomentum_succ_le`). -/
noncomputable def restartMomentum (k : ℕ) : ℝ := if k = 0 then 1 / 4 else k / (k + 1)

/-- $\theta_0 = 1/4$. -/
@[simp]
theorem restartMomentum_zero : restartMomentum 0 = 1 / 4 := by simp [restartMomentum]

/-- $\theta_k = k/(k+1)$ for $k \ne 0$. -/
theorem restartMomentum_of_ne_zero {k : ℕ} (hk : k ≠ 0) : restartMomentum k = k / (k + 1) := by
  simp [restartMomentum, hk]

/-- $\theta_{k+1} = (k+1)/(k+2)$ for every $k$. -/
theorem restartMomentum_succ (k : ℕ) : restartMomentum (k + 1) = (k + 1) / (k + 2) := by
  rw [restartMomentum_of_ne_zero k.succ_ne_zero]
  push_cast
  ring

/-- $\theta_1 = 1/2$. -/
@[simp]
theorem restartMomentum_one : restartMomentum 1 = 1 / 2 := by
  rw [restartMomentum_of_ne_zero one_ne_zero]
  norm_num

/-- The momentum lies in $[1/4, 1)$: $1/4 \le \theta_k < 1$ for every $k$. In particular
$0 \le \theta_k \le 1$, as (4.1) of [marumo2024parameter] assumes. -/
theorem restartMomentum_mem_Ico (k : ℕ) : restartMomentum k ∈ Set.Ico (1 / 4 : ℝ) 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  rw [restartMomentum_of_ne_zero hk]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_one (by positivity)]
    linarith

/-- $\theta_k \le 1$ for every $k$. -/
theorem restartMomentum_le_one (k : ℕ) : restartMomentum k ≤ 1 :=
  (restartMomentum_mem_Ico k).2.le

/-- $\theta_k > 0$ for every $k$. -/
theorem restartMomentum_pos (k : ℕ) : 0 < restartMomentum k :=
  lt_of_lt_of_le (by norm_num) (restartMomentum_mem_Ico k).1

/-- $\theta_k \ge 0$ for every $k$. -/
theorem restartMomentum_nonneg (k : ℕ) : 0 ≤ restartMomentum k :=
  (restartMomentum_pos k).le

/-- $1 - \theta_k = 1/(k+1)$ for $k \ne 0$. -/
theorem one_sub_restartMomentum {k : ℕ} (hk : k ≠ 0) : 1 - restartMomentum k = 1 / (k + 1) := by
  rw [restartMomentum_of_ne_zero hk]
  field_simp
  ring

/-- The momentum $k \mapsto \theta_k$ is nondecreasing: $\theta_k \le \theta_{k+1}$ for every $k$.
This is the right inequality of (5.3) of [marumo2024parameter]. -/
theorem restartMomentum_monotone : Monotone restartMomentum := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  rw [restartMomentum_of_ne_zero hk, restartMomentum_succ,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The left inequality of (5.3) of [marumo2024parameter]: $\theta_{k+1}^2 \le \theta_k$ for every
$k \in \mathbb{N}$, with equality for $k = 0$.

For $k \ge 1$ it is $(k+1)^3 \le k (k+2)^2$, that is, $k^2 + k \ge 1$. -/
theorem sq_restartMomentum_succ_le (k : ℕ) : restartMomentum (k + 1) ^ 2 ≤ restartMomentum k := by
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  rw [restartMomentum_of_ne_zero hk, restartMomentum_succ, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For $\theta_k = k/(k+1)$ and $i < k$, $\prod_{j=i+1}^{k-1} \theta_j = (i+1)/k$. -/
theorem prod_Ioo_restartMomentum {i k : ℕ} (hik : i < k) :
    ∏ j ∈ Ioo i k, restartMomentum j = (i + 1) / k := by
  induction k, (hik : i + 1 ≤ k) using Nat.le_induction with
  | base =>
    rw [Ioo_self_succ, prod_empty]
    push_cast
    exact (div_self (by positivity)).symm
  | succ k hik ih =>
    rw [prod_Ioo_succ_right _ (by omega), ih, restartMomentum_of_ne_zero (by omega)]
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp

/-- The normalizer of (4.6) of [marumo2024parameter]: for $\theta_k = k/(k+1)$ and $k \ge 1$,
$$Z_k = \frac{k+1}{2}.$$
-/
theorem avgNormalizer_restartMomentum {k : ℕ} (hk : 1 ≤ k) :
    avgNormalizer restartMomentum k = (k + 1) / 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [avgNormalizer_succ, ih, restartMomentum_of_ne_zero (by omega)]
    push_cast
    field_simp
    ring

/-- The weights of (4.6) of [marumo2024parameter]: for $\theta_k = k/(k+1)$ and $i < k$,
$$p_{k,i} = \frac{2(i+1)}{k(k+1)}.$$
-/
theorem avgWeight_restartMomentum {k i : ℕ} (hi : i < k) :
    avgWeight restartMomentum k i = 2 * (i + 1) / (k * (k + 1)) := by
  rw [avgWeight, prod_Ioo_restartMomentum hi, avgNormalizer_restartMomentum (by omega)]
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- The averaged iterate of (4.6) of [marumo2024parameter]: for $\theta_k = k/(k+1)$ and $k \ge 1$,
$$\bar y_k = \frac{2}{k(k+1)} \sum_{i=0}^{k-1} (i+1) y_i.$$

For $k = 0$ both sides are $0$. -/
theorem avgIter_restartMomentum (k : ℕ) :
    avgIter f L restartMomentum x₀ k =
      (2 / (k * (k + 1) : ℝ)) • ∑ i ∈ range k, ((i : ℝ) + 1) • yIter f L restartMomentum x₀ i := by
  rw [avgIter, smul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [avgWeight_restartMomentum (mem_range.1 hi), smul_smul]
  congr 1
  ring

/-! ### Telescoping and pairwise distances -/

/-- The telescoping identity (5.13) of [marumo2024parameter]. For every momentum $\theta$, every
$L \ne 0$ and every $k$,
$$\sum_{i=0}^{k-1} p_{k,i} \nabla f(y_i) = -\frac{L}{Z_k} (x_k - x_{k-1}).$$

No sign condition on $\theta$ is needed: when $Z_k = 0$ (for instance $k = 0$) both sides are $0$.
The proof writes
$\nabla f(y_i) = L(\theta_i(x_i - x_{i-1}) - (x_{i+1} - x_i))$ and uses
$p_{k,i} \theta_i = p_{k,i-1}$, so that the sum telescopes. -/
theorem sum_avgWeight_smul_gradient {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    ∑ i ∈ range k, avgWeight θ k i • gradient f (yIter f L θ x₀ i) =
      -(L / avgNormalizer θ k) • (xIter f L θ x₀ k - xIter f L θ x₀ (k - 1)) := by
  obtain _ | m := k
  · simp
  have hg (i : ℕ) : gradient f (yIter f L θ x₀ i) =
      L • (θ i • (xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)) -
        (xIter f L θ x₀ (i + 1) - xIter f L θ x₀ (i + 1 - 1))) := by
    rw [gradient_yIter f L θ x₀ hL, ← yIter_sub_xIter, add_tsub_cancel_right,
      sub_sub_sub_cancel_right]
  have h₁ : ∑ i ∈ range (m + 1),
        (avgWeight θ (m + 1) i * θ i) • (xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)) =
      ∑ i ∈ range m, avgWeight θ (m + 1) i •
        (xIter f L θ x₀ (i + 1) - xIter f L θ x₀ (i + 1 - 1)) := by
    rw [sum_range_succ', zero_tsub, sub_self, smul_zero, add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_comm, ← avgWeight_sub_one θ (by omega) (by simpa using hi), add_tsub_cancel_right]
  have h₂ := avgWeight_sub_one_self θ (m + 1)
  rw [add_tsub_cancel_right] at h₂
  calc ∑ i ∈ range (m + 1), avgWeight θ (m + 1) i • gradient f (yIter f L θ x₀ i)
      = L • (∑ i ∈ range (m + 1),
          (avgWeight θ (m + 1) i * θ i) • (xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)) -
        ∑ i ∈ range (m + 1), avgWeight θ (m + 1) i •
          (xIter f L θ x₀ (i + 1) - xIter f L θ x₀ (i + 1 - 1))) := by
        rw [← sum_sub_distrib, smul_sum]
        exact sum_congr rfl fun i _ ↦ by rw [hg, smul_comm, smul_sub, smul_smul]
    _ = -(L / avgNormalizer θ (m + 1)) •
          (xIter f L θ x₀ (m + 1) - xIter f L θ x₀ (m + 1 - 1)) := by
        rw [h₁, sum_range_succ, sub_add_cancel_left, h₂, smul_neg, smul_smul, neg_smul,
          div_eq_mul_inv]

/-- For $i \le j$, $x_j - x_i = \sum_{l=i+1}^{j} (x_l - x_{l-1})$. -/
theorem xIter_sub_xIter_eq_sum {i j : ℕ} (hij : i ≤ j) :
    xIter f L θ x₀ j - xIter f L θ x₀ i =
      ∑ l ∈ Ioc i j, (xIter f L θ x₀ l - xIter f L θ x₀ (l - 1)) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [sum_Ioc_succ_top hij, ← ih, add_tsub_cancel_right]
    abel

/-- If $i < j$ and $0 \le \theta_i, \theta_j \le 1$, then
$$\|y_i - y_j\| \le \sum_{l=i}^{j} \|x_l - x_{l-1}\| + \|x_j - x_{j-1}\|,$$
where $x_{-1} = x_0$. -/
theorem norm_yIter_sub_le {i j : ℕ} (hij : i < j) (hi₀ : 0 ≤ θ i) (hi₁ : θ i ≤ 1)
    (hj₀ : 0 ≤ θ j) (hj₁ : θ j ≤ 1) :
    ‖yIter f L θ x₀ i - yIter f L θ x₀ j‖ ≤
      ∑ l ∈ Icc i j, ‖xIter f L θ x₀ l - xIter f L θ x₀ (l - 1)‖ +
        ‖xIter f L θ x₀ j - xIter f L θ x₀ (j - 1)‖ := by
  have h : yIter f L θ x₀ i - yIter f L θ x₀ j =
      θ i • (xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)) -
        θ j • (xIter f L θ x₀ j - xIter f L θ x₀ (j - 1)) -
        (xIter f L θ x₀ j - xIter f L θ x₀ i) := by
    rw [yIter_eq, yIter_eq]
    abel
  have hsmul {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (v : E) : ‖t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg h₀]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁
  rw [h, Icc_eq_cons_Ioc hij.le, sum_cons, xIter_sub_xIter_eq_sum f L θ x₀ hij.le]
  have := norm_sum_le (Ioc i j) fun l ↦ xIter f L θ x₀ l - xIter f L θ x₀ (l - 1)
  have := norm_sub_le (θ i • (xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)))
    (θ j • (xIter f L θ x₀ j - xIter f L θ x₀ (j - 1)))
  have := norm_sub_le (θ i • (xIter f L θ x₀ i - xIter f L θ x₀ (i - 1)) -
    θ j • (xIter f L θ x₀ j - xIter f L θ x₀ (j - 1)))
    (∑ l ∈ Ioc i j, (xIter f L θ x₀ l - xIter f L θ x₀ (l - 1)))
  have := hsmul hi₀ hi₁ (xIter f L θ x₀ i - xIter f L θ x₀ (i - 1))
  have := hsmul hj₀ hj₁ (xIter f L θ x₀ j - xIter f L θ x₀ (j - 1))
  linarith

/-- If $i < j$ and $0 \le \theta_i, \theta_j \le 1$, then
$$\|y_i - y_j\|^2 \le (j - i + 4) \sum_{l=i}^{j} \|x_l - x_{l-1}\|^2,$$
where $x_{-1} = x_0$. This is a step of the proof of (5.12) of [marumo2024parameter]. -/
theorem sq_norm_yIter_sub_le {i j : ℕ} (hij : i < j) (hi₀ : 0 ≤ θ i) (hi₁ : θ i ≤ 1)
    (hj₀ : 0 ≤ θ j) (hj₁ : θ j ≤ 1) :
    ‖yIter f L θ x₀ i - yIter f L θ x₀ j‖ ^ 2 ≤
      ((j : ℝ) - i + 4) * ∑ l ∈ Icc i j, ‖xIter f L θ x₀ l - xIter f L θ x₀ (l - 1)‖ ^ 2 := by
  set d : ℕ → ℝ := fun l ↦ ‖xIter f L θ x₀ l - xIter f L θ x₀ (l - 1)‖ with hd
  have hj : j ∈ Icc i j := mem_Icc.2 ⟨hij.le, le_rfl⟩
  have h₁ : ∑ l ∈ Icc i j, d l + d j = ∑ l ∈ Icc i j, (if l = j then (2 : ℝ) else 1) * d l := by
    have (l : ℕ) : (if l = j then (2 : ℝ) else 1) * d l = d l + if l = j then d l else 0 := by
      split_ifs <;> ring
    simp_rw [this, sum_add_distrib]
    simp [hj]
  have h₂ : ∑ l ∈ Icc i j, (if l = j then (2 : ℝ) else 1) ^ 2 = (j : ℝ) - i + 4 := by
    have (l : ℕ) : (if l = j then (2 : ℝ) else 1) ^ 2 = 1 + if l = j then 3 else 0 := by
      split_ifs <;> norm_num
    simp_rw [this, sum_add_distrib]
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, sum_ite_eq', hj, ↓reduceIte,
      Nat.cast_sub (show i ≤ j + 1 by omega)]
    push_cast
    ring
  calc ‖yIter f L θ x₀ i - yIter f L θ x₀ j‖ ^ 2 ≤ (∑ l ∈ Icc i j, d l + d j) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_yIter_sub_le f L θ x₀ hij hi₀ hi₁ hj₀ hj₁) 2
    _ ≤ _ := by
        rw [h₁, ← h₂]
        exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- $\sum_{i=0}^{n-1} (c - i + 4) = n (c + 4) - n (n - 1) / 2$. -/
private lemma sum_range_sub_add_four (c : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (c - i + 4) = n * (c + 4) - n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- $\sum_{i=0}^{l} \sum_{j=l}^{k-1} (j - i + 4) = \frac{k+7}{2} (l+1)(k-l)$ for $l \le k$. -/
private lemma sum_range_sum_Ico_eq {k l : ℕ} (hl : l ≤ k) :
    ∑ i ∈ range (l + 1), ∑ j ∈ Ico l k, ((j : ℝ) - i + 4) =
      ((k : ℝ) + 7) / 2 * (l + 1) * (k - l) := by
  induction k, hl using Nat.le_induction with
  | base => simp
  | succ k hlk ih =>
    rw [sum_congr rfl fun i _ ↦ sum_Ico_succ_top hlk _, sum_add_distrib, ih,
      sum_range_sub_add_four]
    push_cast
    ring

/-- For $a_l \ge 0$,
$\sum_{0 \le i < j < k} (j - i + 4) \sum_{l=i}^{j} a_l \le \frac{(k-1)(k+5)^2}{8}
\sum_{l=0}^{k-1} a_l$. -/
private lemma sum_sum_mul_sum_Icc_le (a : ℕ → ℝ) (ha : ∀ l, 0 ≤ a l) (k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ Ioo i k, ((j : ℝ) - i + 4) * ∑ l ∈ Icc i j, a l ≤
      ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / 8 * ∑ l ∈ range k, a l := by
  have hfull : ∑ i ∈ range k, ∑ j ∈ Ico i k, ((j : ℝ) - i + 4) * ∑ l ∈ Icc i j, a l =
      ∑ i ∈ range k, ∑ j ∈ Ioo i k, ((j : ℝ) - i + 4) * ∑ l ∈ Icc i j, a l +
        4 * ∑ l ∈ range k, a l := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_eq_sum_Ico_succ_bot (mem_range.1 hi), Ico_add_one_left_eq_Ioo,
      Icc_self, sum_singleton, sub_self, zero_add, add_comm]
  have hswap : ∑ i ∈ range k, ∑ j ∈ Ico i k, ((j : ℝ) - i + 4) * ∑ l ∈ Icc i j, a l =
      ∑ l ∈ range k, (∑ i ∈ range (l + 1), ∑ j ∈ Ico l k, ((j : ℝ) - i + 4)) * a l := by
    simp_rw [mul_sum, sum_mul]
    rw [sum_congr rfl fun i _ ↦ sum_comm' (t' := Ico i k) (s' := fun l ↦ Ico l k)
      fun j l ↦ by simp only [mem_Ico, mem_Icc]; omega]
    exact sum_comm' fun i l ↦ by simp only [mem_range, mem_Ico]; omega
  have hle : ∑ l ∈ range k, (∑ i ∈ range (l + 1), ∑ j ∈ Ico l k, ((j : ℝ) - i + 4)) * a l ≤
      ∑ l ∈ range k, ((k : ℝ) + 7) * ((k : ℝ) + 1) ^ 2 / 8 * a l := by
    refine sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_right ?_ (ha l)
    rw [sum_range_sum_Ico_eq (mem_range.1 hl).le]
    nlinarith [sq_nonneg ((k : ℝ) - 2 * l - 1)]
  rw [← mul_sum] at hle
  rw [show ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / 8 = ((k : ℝ) + 7) * ((k : ℝ) + 1) ^ 2 / 8 - 4 by
    ring, sub_mul]
  linarith

/-- The bound on the pairwise distances of the extrapolated iterates in the proof of (5.12) of
[marumo2024parameter]. Let $0 \le \theta_j \le 1$ for all $j < k$. Then
$$\sum_{0 \le i < j < k} \|y_i - y_j\|^2 \le \frac{(k-1)(k+5)^2}{8} S_{k-1}.$$

The paper states the bound with $S_k$ in place of $S_{k-1}$; since $S_{k-1} \le S_k$, the form
here is sharper. For $k = 0$ both sides are $0$. The double sum is over `Finset.range k` and
`Finset.Ioo i k`. -/
theorem sum_sum_norm_yIter_sub_sq_le {k : ℕ} (hθ₀ : ∀ j < k, 0 ≤ θ j) (hθ₁ : ∀ j < k, θ j ≤ 1) :
    ∑ i ∈ range k, ∑ j ∈ Ioo i k, ‖yIter f L θ x₀ i - yIter f L θ x₀ j‖ ^ 2 ≤
      ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / 8 * sqStepSum f L θ x₀ (k - 1) := by
  obtain _ | k := k
  · simp
  rw [sqStepSum_eq_sum_range, Nat.add_sub_cancel]
  refine le_trans (sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_)
    (sum_sum_mul_sum_Icc_le _ (fun _ ↦ sq_nonneg _) (k + 1))
  rw [mem_range] at hi
  rw [mem_Ioo] at hj
  exact sq_norm_yIter_sub_le f L θ x₀ hj.1 (hθ₀ i hi) (hθ₁ i hi) (hθ₀ j hj.2) (hθ₁ j hj.2)

/-! ### Dependence on the gradient values -/

section Congr

variable {f L θ x₀} {g : E → ℝ}

/-- If $\nabla g(y_i) = \nabla f(y_i)$ at the iterates $y_i$ of $f$ for all $i < n$, then the AGD
iterates of $g$ and $f$ agree up to index $n$. -/
theorem iterates_congr {n : ℕ}
    (h : ∀ i < n, gradient g (yIter f L θ x₀ i) = gradient f (yIter f L θ x₀ i)) {i : ℕ}
    (hi : i ≤ n) : iterates g L θ x₀ i = iterates f L θ x₀ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h' : gradient g (iterates f L θ x₀ i).2 = gradient f (iterates f L θ x₀ i).2 :=
      h i (by omega)
    simp only [iterates, ih (by omega), h']

/-- If $\nabla g(y_i) = \nabla f(y_i)$ at the iterates $y_i$ of $f$ for all $i < n$, then the
iterates $x_i$ of $g$ and $f$ agree for $i \le n$. -/
theorem xIter_congr {n : ℕ}
    (h : ∀ i < n, gradient g (yIter f L θ x₀ i) = gradient f (yIter f L θ x₀ i)) {i : ℕ}
    (hi : i ≤ n) : xIter g L θ x₀ i = xIter f L θ x₀ i := by
  simp only [xIter, iterates_congr h hi]

/-- If $\nabla g(y_i) = \nabla f(y_i)$ at the iterates $y_i$ of $f$ for all $i < n$, then the
iterates $y_i$ of $g$ and $f$ agree for $i \le n$. -/
theorem yIter_congr {n : ℕ}
    (h : ∀ i < n, gradient g (yIter f L θ x₀ i) = gradient f (yIter f L θ x₀ i)) {i : ℕ}
    (hi : i ≤ n) : yIter g L θ x₀ i = yIter f L θ x₀ i := by
  simp only [yIter, iterates_congr h hi]

end Congr

end AcceleratedGradient
