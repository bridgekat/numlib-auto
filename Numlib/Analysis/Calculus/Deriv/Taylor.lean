/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor expansions with explicit remainder bounds

This module states Taylor's theorem in the forms that the numerical error estimates of this library
need. A remainder bound here is an inequality with a named constant on a named set, not an
asymptotic statement, and the coefficients of the expansion are the two-sided derivatives $f^{(k)}$
(`iteratedDeriv`), not derivatives within a set (`iteratedDerivWithin`). For
$f : \mathbb{R} \to \mathbb{R}$ with $|f^{(n+1)}| \le M$ the typical bound is
$$\Bigl| f(x) - \sum_{k=0}^{n} \frac{(x - x_0)^k}{k!} f^{(k)}(x_0) \Bigr|
  \le \frac{M |x - x_0|^{n+1}}{(n+1)!}.$$

The module treats real functions of a real variable, curves $y : \mathbb{R} \to E$ in a real normed
space $E$, and maps between normed spaces along a segment. For a curve, the hypotheses are a chain
of derivative functions $Y_0, Y_1, \dots$ on $[a, b]$, in which $Y_{k+1}(s)$ is the derivative of
$Y_k$ within $[a, b]$ at $s$. This is the form in which the truncation errors of one-step methods
and the order conditions of Runge–Kutta methods are given. One asymptotic statement is included: the
Peano remainder $o(\|y - x\|^2)$ of a second-order expansion, which a second-order sufficient
condition for a local minimum uses.

## Main results

* `exists_taylorWithinEval_add_iteratedDeriv_mul`: Taylor's theorem with the Lagrange remainder, the
  intermediate point in the open interval.
* `abs_sub_sum_taylor_le`: the uniform remainder bound for a function of class $C^{n+1}$ on an open
  ball.
* `abs_sub_sum_taylor_le_of_contDiff`: the uniform remainder bound for a function of class $C^{n+1}$
  on $\mathbb{R}$; `abs_taylor_one`, `abs_taylor_two` and `abs_taylor_three` are its first three
  orders.
* `abs_sub_taylor_three_le_of_lipschitz`: the order-three remainder is at most $M (y - x)^4 / 24$
  when the third derivative is Lipschitz at the expansion point with constant $M$.
* `exists_forall_norm_sub_sub_smul_le`: for a curve of class $C^1$ on a compact interval, the
  first-order remainder is at most $\varepsilon |s|$ for all steps $|s| \le \eta$.
* `norm_sub_sum_smul_le`: the remainder bound for a chain of derivatives, at an arbitrary expansion
  point and an arbitrary evaluation point of the interval.
* `norm_sub_taylorSum_le`: the remainder bound for a chain of derivatives, expanded at the left
  endpoint; `norm_sub_sub_smul_le_mul_sq_div_two` and
  `norm_sub_sub_smul_sub_smul_le_mul_pow_three_div_six` are its cases $n = 1$ and $n = 2$, and
  `norm_sub_sub_smul_le_mul_sq_div_two'` expands at the right endpoint.
* `norm_sub_sub_smul_add_le_mul_pow_three_div_twelve_of_lipschitz`: the bound $K (b - a)^3 / 12$
  of the trapezoidal rule when the second derivative is $K$-Lipschitz;
  `norm_sub_sub_smul_add_le_mul_pow_three_div_twelve` is the Peano-kernel bound $M (b - a)^3 / 12$
  for a third derivative bounded by $M$.
* `norm_sub_sub_smul_apply_le_of_hasFDerivAt` and `norm_sub_taylor_segment_le`: the remainder bounds
  of order two and four along a segment of a normed space.
* `isLittleO_taylor_two`: the second-order expansion of $L : E \to \mathbb{R}$ has the remainder
  $o(\|y - x\|^2)$.
* `norm_sub_firstOrder_le_of_lipschitzAt_segment`, `norm_sub_firstOrder_le_of_hessian_bound` and
  `abs_sub_secondOrder_le_of_lipschitzAt_segment`: quadratic and cubic remainder bounds from a
  Lipschitz bound on the first or second Fréchet derivative, or from a bound on the second
  derivative.

## Proof outline

For a real function, the remainder comes from Mathlib's `taylor_mean_remainder_lagrange`. Its
intermediate point lies in the open interval, where the derivative within the interval is the
two-sided derivative. For a chain of derivatives, the forward bound is proved by induction on the
order from the comparison lemma `image_norm_le_of_norm_deriv_right_le_deriv_boundary`, and the
backward bound is the forward bound for the reflected chain. The trapezoidal bound is obtained
without integrals. Along a segment, the bounds are read off the curve $s \mapsto G(p + s w)$, whose
$k$-th derivative is the $k$-th Fréchet derivative of $G$ applied to $w$ in every argument. The
Peano remainder is the mean value inequality along the segment $[x, y]$ and needs no integrability
of the derivative.

## Implementation notes

* `iteratedDeriv` is determined by $f$ only on an open set. So a `ContDiffOn` hypothesis on a closed
  interval does not determine the coefficients of the expansion at an endpoint, and a formulation on
  `uIcc` alone would not do. The uniform bound is therefore stated on an open ball
  (`abs_sub_sum_taylor_le`), or with the extra hypothesis that $f$ is $C^n$ at the expansion point
  (`abs_sub_sum_taylor_le_of_contDiffOn`). For a function of class $C^{n+1}$ on all of $\mathbb{R}$
  no ball is needed.
* The chain-of-derivatives hypotheses for curves avoid `iteratedDerivWithin` at the endpoints
  entirely. Mathlib's `taylor_mean_remainder_bound` expands at the left endpoint only.
* The statements follow Mathlib conventions, and their natural place in Mathlib is
  `Mathlib.Analysis.Calculus.Taylor`.
-/

open Set Topology
open Finset (range)
open scoped Nat

/-! ### Scalar expansions with two-sided iterated derivatives -/

section Scalar

variable {f : ℝ → ℝ} {x₀ x : ℝ} {n : ℕ}

/-- **Taylor's theorem with the Lagrange remainder**, with a two-sided derivative in the remainder.
Let $f : \mathbb{R} \to \mathbb{R}$, let $n \in \mathbb{N}$, let $x_0 \neq x$, and let $f$ be of
class $C^{n+1}$ on the closed interval $I$ between $x_0$ and $x$. Then there is a point $\xi$
strictly between $x_0$ and $x$ with
$$f(x) = P_n(x) + \frac{f^{(n+1)}(\xi) (x - x_0)^{n+1}}{(n+1)!},$$
where $P_n$ is the Taylor polynomial of degree $n$ of $f$ at $x_0$, formed with the derivatives
of $f$ within $I$.

$P_n(x)$ is Mathlib's `taylorWithinEval f n (uIcc x₀ x) x₀ x`, and $f^{(n+1)}(\xi)$ is the
two-sided `iteratedDeriv (n + 1) f ξ`. The two-sided derivative is possible because $\xi$ is an
interior point of $I$. The proof specializes Mathlib's `taylor_mean_remainder_lagrange`. -/
theorem exists_taylorWithinEval_add_iteratedDeriv_mul (hne : x₀ ≠ x)
    (hf : ContDiffOn ℝ (n + 1) f (uIcc x₀ x)) :
    ∃ ξ ∈ uIoo x₀ x, f x = taylorWithinEval f n (uIcc x₀ x) x₀ x
      + iteratedDeriv (n + 1) f ξ * (x - x₀) ^ (n + 1) / (n + 1)! := by
  have hs : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hne
  have hsub : uIoo x₀ x ⊆ uIcc x₀ x := Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange hne (hf.of_le (by exact_mod_cast n.le_succ))
    ((hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast n.lt_succ_self) hs).mono hsub)
  refine ⟨ξ, hξ, ?_⟩
  have hξ' : uIcc x₀ x ∈ 𝓝 ξ := mem_nhds_iff.2 ⟨uIoo x₀ x, hsub, isOpen_Ioo, hξ⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hs (hf.contDiffAt hξ') (hsub hξ)] at h
  linarith

/-- Let $f : \mathbb{R} \to \mathbb{R}$ be of class $C^n$ at $x_0$, and let $x \neq x_0$. Then the
Taylor polynomial of degree $n$ of $f$ at $x_0$, formed with the derivatives of $f$ within the
closed interval between $x_0$ and $x$, is the polynomial formed with the two-sided derivatives:
$$P_n(x) = \sum_{k=0}^{n} \frac{(x - x_0)^k}{k!} f^{(k)}(x_0).$$

The derivative $f^{(k)}$ is `iteratedDeriv k f`, and $P_n(x)$ is
`taylorWithinEval f n (uIcc x₀ x) x₀ x`. The point $x_0$ is an endpoint of the interval. The
hypothesis `ContDiffAt ℝ n f x₀` makes $f$ of class $C^n$ on a neighbourhood of $x_0$, so that the
derivatives within the interval at $x_0$ are the two-sided ones. -/
theorem taylorWithinEval_eq_sum_of_contDiffAt (hne : x₀ ≠ x) (hf : ContDiffAt ℝ n f x₀) :
    taylorWithinEval f n (uIcc x₀ x) x₀ x
      = ∑ k ∈ range (n + 1), (x - x₀) ^ k / k ! * iteratedDeriv k f x₀ := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
    (hf.of_le (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) left_mem_uIcc,
    smul_eq_mul]
  ring

/-- **Taylor's theorem with a uniform remainder bound between two points.** Let
$f : \mathbb{R} \to \mathbb{R}$, $n \in \mathbb{N}$ and $x_0, x, M \in \mathbb{R}$. Let $f$ be
of class $C^{n+1}$ on the closed interval $I$ between $x_0$ and $x$, let $f$ be of class $C^n$
at $x_0$, and let $|f^{(n+1)}(t)| \le M$ for all $t \in I$. Then
$$\Bigl| f(x) - \sum_{k=0}^{n} \frac{(x - x_0)^k}{k!} f^{(k)}(x_0) \Bigr|
  \le \frac{M |x - x_0|^{n+1}}{(n+1)!}.$$

The derivatives, also in the hypothesis on $f^{(n+1)}$, are the two-sided `iteratedDeriv`. The
hypothesis `ContDiffAt ℝ n f x₀` does not follow from the hypothesis on $I$ and cannot be
dropped: smoothness on a closed interval does not determine the two-sided derivatives at an
endpoint. `abs_sub_sum_taylor_le` and `abs_sub_sum_taylor_le_of_convex` supply it in the two
ways that occur in practice, from an open set around $x_0$ and from smoothness on all of
$\mathbb{R}$. -/
theorem abs_sub_sum_taylor_le_of_contDiffOn {M : ℝ}
    (hf : ContDiffOn ℝ (n + 1) f (uIcc x₀ x)) (hx₀ : ContDiffAt ℝ n f x₀)
    (hM : ∀ t ∈ uIcc x₀ x, |iteratedDeriv (n + 1) f t| ≤ M) :
    |f x - ∑ k ∈ range (n + 1), (x - x₀) ^ k / k ! * iteratedDeriv k f x₀|
      ≤ M * |x - x₀| ^ (n + 1) / (n + 1)! := by
  rcases eq_or_ne x₀ x with rfl | hne
  · rw [Finset.sum_range_succ', sub_self]
    simp
  obtain ⟨ξ, hξ, hT⟩ := exists_taylorWithinEval_add_iteratedDeriv_mul hne hf
  rw [taylorWithinEval_eq_sum_of_contDiffAt hne hx₀] at hT
  rw [hT, add_sub_cancel_left, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  gcongr
  exact hM ξ (Ioo_subset_Icc_self hξ)

/-- **Taylor's theorem with a uniform remainder bound on a ball.** Let
$f : \mathbb{R} \to \mathbb{R}$, $n \in \mathbb{N}$ and $x_0, \varepsilon, M \in \mathbb{R}$.
Let $f$ be of class $C^{n+1}$ on the open ball $B(x_0, \varepsilon)$, and let
$|f^{(n+1)}(t)| \le M$ for all $t$ in the ball. Then for every $y$ in the ball
$$\Bigl| f(y) - \sum_{k=0}^{n} \frac{(y - x_0)^k}{k!} f^{(k)}(x_0) \Bigr|
  \le \frac{M |y - x_0|^{n+1}}{(n+1)!}.$$

The derivatives are the two-sided `iteratedDeriv`. The ball is open because `iteratedDeriv` is
determined by $f$ only on an open set. -/
theorem abs_sub_sum_taylor_le {ε M : ℝ} (hf : ContDiffOn ℝ (n + 1) f (Metric.ball x₀ ε))
    (hM : ∀ t ∈ Metric.ball x₀ ε, |iteratedDeriv (n + 1) f t| ≤ M) {y : ℝ}
    (hy : y ∈ Metric.ball x₀ ε) :
    |f y - ∑ k ∈ range (n + 1), (y - x₀) ^ k / k ! * iteratedDeriv k f x₀|
      ≤ M * |y - x₀| ^ (n + 1) / (n + 1)! := by
  have hx₀ : x₀ ∈ Metric.ball x₀ ε := Metric.mem_ball_self (Metric.pos_of_mem_ball hy)
  have hsub : uIcc x₀ y ⊆ Metric.ball x₀ ε := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc ht).trans_lt (by rwa [Metric.mem_ball, Real.dist_eq] at hy)
  exact abs_sub_sum_taylor_le_of_contDiffOn (hf.mono hsub)
    ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds hx₀)).of_le (by exact_mod_cast n.le_succ))
    fun t ht => hM t (hsub ht)

/-- **Taylor's theorem with a uniform remainder bound on a convex set.** Let
$f : \mathbb{R} \to \mathbb{R}$ be of class $C^{n+1}$ on $\mathbb{R}$, let
$s \subseteq \mathbb{R}$ be convex, and let $|f^{(n+1)}(t)| \le M$ for all $t \in s$. Then for
all $x_0, x \in s$
$$\Bigl| f(x) - \sum_{k=0}^{n} \frac{(x - x_0)^k}{k!} f^{(k)}(x_0) \Bigr|
  \le \frac{M |x - x_0|^{n+1}}{(n+1)!}.$$

The set $s$ need not be open, unlike the ball of `abs_sub_sum_taylor_le`: the derivatives come
from the smoothness on $\mathbb{R}$, and only the bound is local. -/
theorem abs_sub_sum_taylor_le_of_convex {s : Set ℝ} {M : ℝ} (hs : Convex ℝ s)
    (hf : ContDiff ℝ (n + 1) f) (hx₀ : x₀ ∈ s) (hx : x ∈ s)
    (hM : ∀ t ∈ s, |iteratedDeriv (n + 1) f t| ≤ M) :
    |f x - ∑ k ∈ range (n + 1), (x - x₀) ^ k / k ! * iteratedDeriv k f x₀|
      ≤ M * |x - x₀| ^ (n + 1) / (n + 1)! :=
  abs_sub_sum_taylor_le_of_contDiffOn (hf.contDiffOn.mono (hs.ordConnected.uIcc_subset hx₀ hx))
    (hf.contDiffAt.of_le (by exact_mod_cast n.le_succ))
    fun t ht => hM t (hs.ordConnected.uIcc_subset hx₀ hx ht)

/-- **Taylor's theorem with a uniform remainder bound on the whole line.** Let
$g : \mathbb{R} \to \mathbb{R}$ be of class $C^{n+1}$, and let $|g^{(n+1)}(y)| \le M$ for all
$y \in \mathbb{R}$. Then for all $\xi, h \in \mathbb{R}$
$$\Bigl| g(\xi + h) - \sum_{k=0}^{n} \frac{h^k}{k!} g^{(k)}(\xi) \Bigr|
  \le \frac{M |h|^{n+1}}{(n+1)!}.$$
-/
theorem abs_sub_sum_taylor_le_of_contDiff {g : ℝ → ℝ} {n : ℕ} {M : ℝ}
    (hg : ContDiff ℝ (n + 1) g) (hM : ∀ y, |iteratedDeriv (n + 1) g y| ≤ M) (ξ h : ℝ) :
    |g (ξ + h) - ∑ k ∈ Finset.range (n + 1), h ^ k / k ! * iteratedDeriv k g ξ|
      ≤ M * |h| ^ (n + 1) / (n + 1)! := by
  have hmem : ξ + h ∈ Metric.ball ξ (|h| + 1) := by
    have hd : dist (ξ + h) ξ = |h| := by rw [Real.dist_eq]; ring_nf
    rw [Metric.mem_ball, hd]
    linarith
  have h1 := abs_sub_sum_taylor_le (f := g) (x₀ := ξ) (n := n) (ε := |h| + 1)
    hg.contDiffOn (fun t _ => hM t) hmem
  simpa using h1

/-- **First-order Taylor bound.** Let $g : \mathbb{R} \to \mathbb{R}$ be of class $C^2$, and let
$|g''(y)| \le M$ for all $y$. Then for all $\xi, h \in \mathbb{R}$
$$|g(\xi + h) - g(\xi) - h g'(\xi)| \le \frac{M h^2}{2}.$$

This is the case $n = 1$ of `abs_sub_sum_taylor_le_of_contDiff`. -/
theorem abs_taylor_one {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ 2 g)
    (hM : ∀ y, |iteratedDeriv 2 g y| ≤ M) (ξ h : ℝ) :
    |g (ξ + h) - g ξ - h * deriv g ξ| ≤ M * h ^ 2 / 2 := by
  have hg' : ContDiff ℝ ((1 : ℕ) + 1) g := by norm_num; exact hg
  have hM' : ∀ y, |iteratedDeriv ((1 : ℕ) + 1) g y| ≤ M := by norm_num; exact hM
  have h1 := abs_sub_sum_taylor_le_of_contDiff hg' hM' ξ h
  have hsum : ∑ k ∈ Finset.range ((1 : ℕ) + 1), h ^ k / k ! * iteratedDeriv k g ξ
      = g ξ + h * deriv g ξ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, iteratedDeriv_zero, iteratedDeriv_one]
    norm_num [Nat.factorial]
  rw [hsum, ← sub_sub] at h1
  calc |g (ξ + h) - g ξ - h * deriv g ξ| ≤ M * |h| ^ ((1 : ℕ) + 1) / ((1 : ℕ) + 1)! := h1
    _ = M * h ^ 2 / 2 := by norm_num [sq_abs]

/-- **Second-order Taylor bound.** Let $g : \mathbb{R} \to \mathbb{R}$ be of class $C^3$, and let
$|g'''(y)| \le M$ for all $y$. Then for all $\xi, h \in \mathbb{R}$
$$\Bigl| g(\xi + h) - g(\xi) - h g'(\xi) - \frac{h^2}{2} g''(\xi) \Bigr|
  \le \frac{M |h|^3}{6}.$$

This is the case $n = 2$ of `abs_sub_sum_taylor_le_of_contDiff`. -/
theorem abs_taylor_two {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ 3 g)
    (hM : ∀ y, |iteratedDeriv 3 g y| ≤ M) (ξ h : ℝ) :
    |g (ξ + h) - g ξ - h * deriv g ξ - h ^ 2 / 2 * iteratedDeriv 2 g ξ| ≤ M * |h| ^ 3 / 6 := by
  have hg' : ContDiff ℝ ((2 : ℕ) + 1) g := by norm_num; exact hg
  have hM' : ∀ y, |iteratedDeriv ((2 : ℕ) + 1) g y| ≤ M := by norm_num; exact hM
  have h1 := abs_sub_sum_taylor_le_of_contDiff hg' hM' ξ h
  have hsum : ∑ k ∈ Finset.range ((2 : ℕ) + 1), h ^ k / k ! * iteratedDeriv k g ξ
      = g ξ + h * deriv g ξ + h ^ 2 / 2 * iteratedDeriv 2 g ξ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, iteratedDeriv_zero,
      iteratedDeriv_one]
    norm_num [Nat.factorial]
  rw [hsum, ← sub_sub, ← sub_sub] at h1
  calc |g (ξ + h) - g ξ - h * deriv g ξ - h ^ 2 / 2 * iteratedDeriv 2 g ξ|
      ≤ M * |h| ^ ((2 : ℕ) + 1) / ((2 : ℕ) + 1)! := h1
    _ = M * |h| ^ 3 / 6 := by norm_num

/-- **Third-order Taylor bound.** Let $g : \mathbb{R} \to \mathbb{R}$ be of class $C^4$, and let
$|g^{(4)}(y)| \le M$ for all $y$. Then for all $\xi, h \in \mathbb{R}$
$$\Bigl| g(\xi + h) - g(\xi) - h g'(\xi) - \frac{h^2}{2} g''(\xi) - \frac{h^3}{6} g'''(\xi) \Bigr|
  \le \frac{M h^4}{24}.$$

This is the case $n = 3$ of `abs_sub_sum_taylor_le_of_contDiff`. -/
theorem abs_taylor_three {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ 4 g)
    (hM : ∀ y, |iteratedDeriv 4 g y| ≤ M) (ξ h : ℝ) :
    |g (ξ + h) - g ξ - h * deriv g ξ - h ^ 2 / 2 * iteratedDeriv 2 g ξ
      - h ^ 3 / 6 * iteratedDeriv 3 g ξ| ≤ M * h ^ 4 / 24 := by
  have hg' : ContDiff ℝ ((3 : ℕ) + 1) g := by norm_num; exact hg
  have hM' : ∀ y, |iteratedDeriv ((3 : ℕ) + 1) g y| ≤ M := by norm_num; exact hM
  have h1 := abs_sub_sum_taylor_le_of_contDiff hg' hM' ξ h
  have hsum : ∑ k ∈ Finset.range ((3 : ℕ) + 1), h ^ k / k ! * iteratedDeriv k g ξ
      = g ξ + h * deriv g ξ + h ^ 2 / 2 * iteratedDeriv 2 g ξ
        + h ^ 3 / 6 * iteratedDeriv 3 g ξ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      iteratedDeriv_zero, iteratedDeriv_one]
    norm_num [Nat.factorial]
  rw [hsum, ← sub_sub, ← sub_sub, ← sub_sub] at h1
  calc |g (ξ + h) - g ξ - h * deriv g ξ - h ^ 2 / 2 * iteratedDeriv 2 g ξ
        - h ^ 3 / 6 * iteratedDeriv 3 g ξ|
      ≤ M * |h| ^ ((3 : ℕ) + 1) / ((3 : ℕ) + 1)! := h1
    _ = M * h ^ 4 / 24 := by
        rw [show |h| ^ ((3 : ℕ) + 1) = h ^ 4 by
          rw [show (3 : ℕ) + 1 = 4 from rfl, ← abs_pow,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4)]]
        norm_num

/-- The order-two Taylor kernel integrates to $\int_x^y (y - t)^2 / 2 \, dt = (y - x)^3 / 6$, in
either orientation. -/
private theorem integral_sub_sq_div_two (x y : ℝ) :
    ∫ t in x..y, (y - t) ^ 2 / 2 = (y - x) ^ 3 / 6 := by
  have hF : ∀ t ∈ uIcc x y, HasDerivAt (fun s : ℝ => -((y - s) ^ 3 / 6)) ((y - t) ^ 2 / 2) t := by
    intro t _
    have h : HasDerivAt (fun s : ℝ => -((y - s) ^ 3 / 6)) (-(3 * (y - t) ^ 2 * (-1) / 6)) t :=
      ((((hasDerivAt_id t).const_sub y).pow 3).div_const 6).neg
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The first moment of the order-two Taylor kernel is $\int_x^y \frac{(y - t)^2}{2} (t - x) \, dt =
\frac{(y - x)^4}{24}$, in either orientation. -/
private theorem integral_sub_sq_div_two_mul_sub (x y : ℝ) :
    ∫ t in x..y, (y - t) ^ 2 / 2 * (t - x) = (y - x) ^ 4 / 24 := by
  have hF : ∀ t ∈ uIcc x y, HasDerivAt
      (fun s : ℝ => (y - x) ^ 2 * (s - x) ^ 2 / 4 - (y - x) * (s - x) ^ 3 / 3 + (s - x) ^ 4 / 8)
      ((y - t) ^ 2 / 2 * (t - x)) t := by
    intro t _
    have h : HasDerivAt
        (fun s : ℝ => (y - x) ^ 2 * (s - x) ^ 2 / 4 - (y - x) * (s - x) ^ 3 / 3 + (s - x) ^ 4 / 8)
        ((y - x) ^ 2 * (2 * (t - x) ^ 1 * 1) / 4 - (y - x) * (3 * (t - x) ^ 2 * 1) / 3
          + 4 * (t - x) ^ 3 * 1 / 8) t :=
      ((((((hasDerivAt_id t).sub_const x).pow 2).const_mul ((y - x) ^ 2)).div_const 4).sub
        (((((hasDerivAt_id t).sub_const x).pow 3).const_mul (y - x)).div_const 3)).add
        ((((hasDerivAt_id t).sub_const x).pow 4).div_const 8)
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- **Taylor's theorem of order three with a Lipschitz third derivative.** Let
$u : \mathbb{R} \to \mathbb{R}$, let $x \neq y$, and let $M \ge 0$. Let $u$ be of class $C^3$ on
the closed interval $I$ between $x$ and $y$ and of class $C^3$ at $x$, and let
$$|u_I'''(t) - u'''(x)| \le M |t - x|$$
for every $t$ strictly between $x$ and $y$, where $u_I'''$ is the third derivative of $u$ within
$I$. Then
$$\Bigl| u(y) - \Bigl( u(x) + (y - x) u'(x) + \frac{(y - x)^2}{2} u''(x)
  + \frac{(y - x)^3}{6} u'''(x) \Bigr) \Bigr| \le \frac{M (y - x)^4}{24}.$$

The derivatives at $x$ are the two-sided `iteratedDeriv`, and $u_I'''$ is
`iteratedDerivWithin 3 u (uIcc x y)`. The proof bounds the integral remainder (12.21) of Remark
12.2 of [quarteroni2000numerical] by $M \int_0^{|y - x|} s (|y - x| - s)^2 / 2 \, ds$. -/
theorem abs_sub_taylor_three_le_of_lipschitz {u : ℝ → ℝ} {M x y : ℝ} (hne : x ≠ y)
    (hM : 0 ≤ M) (hu : ContDiffOn ℝ 3 u (uIcc x y)) (hx : ContDiffAt ℝ 3 u x)
    (hlip : ∀ t ∈ uIoo x y,
      |iteratedDerivWithin 3 u (uIcc x y) t - iteratedDeriv 3 u x| ≤ M * |t - x|) :
    |u y - (u x + (y - x) * iteratedDeriv 1 u x + (y - x) ^ 2 / 2 * iteratedDeriv 2 u x
        + (y - x) ^ 3 / 6 * iteratedDeriv 3 u x)| ≤ M * (y - x) ^ 4 / 24 := by
  have hud : UniqueDiffOn ℝ (uIcc x y) := uniqueDiffOn_uIcc hne
  have hu' : ContDiffOn ℝ ((2 : ℕ) + 1 : ℕ) u (uIcc x y) := by exact_mod_cast hu
  have hDcont : ContinuousOn (iteratedDerivWithin 3 u (uIcc x y)) (uIcc x y) :=
    hu.continuousOn_iteratedDerivWithin (by norm_num) hud
  have hD1 : IntervalIntegrable
      (fun t => (y - t) ^ 2 / 2 * iteratedDerivWithin 3 u (uIcc x y) t)
      MeasureTheory.volume x y :=
    (ContinuousOn.mul (by fun_prop) hDcont).intervalIntegrable
  have hD2 : IntervalIntegrable
      (fun t : ℝ => (y - t) ^ 2 / 2 * iteratedDeriv 3 u x) MeasureTheory.volume x y :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hT : u y - taylorWithinEval u 2 (uIcc x y) x y
      = ∫ t in x..y, (y - t) ^ 2 / 2 * iteratedDerivWithin 3 u (uIcc x y) t := by
    rw [taylor_integral_remainder hu']
    exact intervalIntegral.integral_congr fun t _ => by norm_num
  have hP : taylorWithinEval u 2 (uIcc x y) x y
      = u x + (y - x) * iteratedDeriv 1 u x + (y - x) ^ 2 / 2 * iteratedDeriv 2 u x := by
    rw [taylorWithinEval_eq_sum_of_contDiffAt hne (hx.of_le (by norm_num)),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [iteratedDeriv_zero]
  have hsplit : u y - (u x + (y - x) * iteratedDeriv 1 u x + (y - x) ^ 2 / 2 * iteratedDeriv 2 u x
        + (y - x) ^ 3 / 6 * iteratedDeriv 3 u x)
      = ∫ t in x..y, (y - t) ^ 2 / 2 * (iteratedDerivWithin 3 u (uIcc x y) t
          - iteratedDeriv 3 u x) := by
    have h2 : ∫ t in x..y, (y - t) ^ 2 / 2 * iteratedDeriv 3 u x
        = (y - x) ^ 3 / 6 * iteratedDeriv 3 u x := by
      rw [intervalIntegral.integral_mul_const, integral_sub_sq_div_two]
    rw [show (fun t => (y - t) ^ 2 / 2 * (iteratedDerivWithin 3 u (uIcc x y) t
          - iteratedDeriv 3 u x))
        = (fun t => (y - t) ^ 2 / 2 * iteratedDerivWithin 3 u (uIcc x y) t
          - (y - t) ^ 2 / 2 * iteratedDeriv 3 u x) from funext fun t => by ring,
      intervalIntegral.integral_sub hD1 hD2, ← hT, h2, hP]
    ring
  rw [hsplit, ← Real.norm_eq_abs]
  have hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc x y), ‖(y - t) ^ 2 / 2
      * (iteratedDerivWithin 3 u (uIcc x y) t - iteratedDeriv 3 u x)‖
      ≤ (y - t) ^ 2 / 2 * (M * |t - x|) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae (MeasureTheory.volume.ae_ne (x ⊔ y))] with t ht htne
    have ht' : t ∈ uIoo x y := ⟨ht.1, lt_of_le_of_ne ht.2 htne⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y - t) ^ 2 / 2)]
    exact mul_le_mul_of_nonneg_left (hlip t ht') (by positivity)
  have hgint : IntervalIntegrable (fun t => (y - t) ^ 2 / 2 * (M * |t - x|))
      MeasureTheory.volume x y :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le hae hgint).trans_eq ?_
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · have he : EqOn (fun t : ℝ => (y - t) ^ 2 / 2 * (M * |t - x|))
        (fun t : ℝ => M * ((y - t) ^ 2 / 2 * (t - x))) (uIcc x y) := fun t ht => by
      rw [uIcc_of_le hxy.le] at ht
      simp only
      rw [abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t - x)]
      ring
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
      integral_sub_sq_div_two_mul_sub, abs_of_nonneg (mul_nonneg hM (by positivity))]
    ring
  · have he : EqOn (fun t : ℝ => (y - t) ^ 2 / 2 * (M * |t - x|))
        (fun t : ℝ => -M * ((y - t) ^ 2 / 2 * (t - x))) (uIcc x y) := fun t ht => by
      rw [uIcc_of_ge hxy.le] at ht
      simp only
      rw [abs_of_nonpos (by linarith [ht.2] : t - x ≤ (0 : ℝ))]
      ring
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul, abs_mul,
      integral_sub_sq_div_two_mul_sub, abs_neg, abs_of_nonneg hM,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y - x) ^ 4 / 24)]
    ring

/-- **Taylor's theorem with the Lagrange remainder on an open convex set.** Let
$U \subseteq \mathbb{R}$ be open and convex, let $f : \mathbb{R} \to \mathbb{R}$ be of class
$C^{k+1}$ on $U$, and let $x, x + \delta \in U$. Then there is $\xi \in U$ with
$$f(x + \delta)
  = \sum_{j=0}^{k} \frac{f^{(j)}(x)}{j!} \delta^j + \frac{f^{(k+1)}(\xi) \delta^{k+1}}{(k+1)!}.$$
The derivatives are the two-sided `iteratedDeriv`. -/
theorem exists_eq_sum_taylor_add {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {k : ℕ} (hf : ContDiffOn ℝ (k + 1) f U) {x δ : ℝ} (hx : x ∈ U) (hxδ : x + δ ∈ U) :
    ∃ ξ ∈ U, f (x + δ) = ∑ j ∈ range (k + 1), iteratedDeriv j f x / j ! * δ ^ j
      + iteratedDeriv (k + 1) f ξ * δ ^ (k + 1) / (k + 1)! := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · refine ⟨x, hx, ?_⟩
    rw [Finset.sum_range_succ']
    simp
  have hne : x ≠ x + δ := fun h => hδ (by linarith)
  have hsub : uIcc x (x + δ) ⊆ U := hUc.ordConnected.uIcc_subset hx hxδ
  obtain ⟨ξ, hξ, h⟩ := exists_taylorWithinEval_add_iteratedDeriv_mul hne (hf.mono hsub)
  rw [taylorWithinEval_eq_sum_of_contDiffAt hne
    ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast k.le_succ))] at h
  refine ⟨ξ, hsub (Ioo_subset_Icc_self hξ), ?_⟩
  rw [h, add_sub_cancel_left]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end Scalar

/-!
### Expansions of a curve given by a chain of derivative functions

In this part, $E$ is a real normed space and $y : \mathbb{R} \to E$ is a curve. The hypotheses give
the derivatives of $y$ within $[a, b]$ as functions $y', y'', \dots$, not through a smoothness
hypothesis.
-/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b M : ℝ} {y y' y'' y''' : ℝ → E}

/-- Let $E$ be a real normed space, let $y, y' : \mathbb{R} \to E$, and let $y'(s)$ be the
derivative of $y$ within $[a, b]$ at every $s \in [a, b]$. Then $-y'(a + b - s)$ is the
derivative of the reflected curve $s \mapsto y(a + b - s)$ within $[a, b]$ at every
$s \in [a, b]$. -/
theorem hasDerivWithinAt_comp_const_sub_Icc
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (y' s) (Icc a b) s) {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun s => y (a + b - s)) (-y' (a + b - s)) (Icc a b) s := by
  have hmem : a + b - s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 : HasDerivWithinAt (fun s : ℝ => a + b - s) (-1) (Icc a b) s :=
    (hasDerivWithinAt_id s (Icc a b)).const_sub (a + b)
  have hmaps : MapsTo (fun s : ℝ => a + b - s) (Icc a b) (Icc a b) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have := (hy _ hmem).scomp s h1 hmaps
  simpa [Function.comp_def, neg_one_smul] using this

/-- **The uniform first-order Taylor bound on a compact interval.** Let $E$ be a real normed space
and $y, y' : \mathbb{R} \to E$. Let $y'(s)$ be the derivative of $y$ within $[a, b]$ at every
$s \in [a, b]$, and let $y'$ be continuous on $[a, b]$. Then for every $\varepsilon > 0$ there
is $\eta > 0$ such that
$$\|y(t + s) - y(t) - s \, y'(t)\| \le \varepsilon |s|$$
whenever $t, t + s \in [a, b]$ and $|s| \le \eta$.

The proof combines the uniform continuity of $y'$ on the compact interval with the mean value
inequality for $u \mapsto y(u) - u \, y'(t)$ on the segment between $t$ and $t + s$. -/
theorem exists_forall_norm_sub_sub_smul_le
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (y' s) (Icc a b) s) (hy' : ContinuousOn y' (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t ∈ Icc a b, ∀ s : ℝ, t + s ∈ Icc a b → |s| ≤ η →
      ‖y (t + s) - y t - s • y' t‖ ≤ ε * |s| := by
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hy') ε hε
  refine ⟨η / 2, half_pos hη, fun t ht s hts hs => ?_⟩
  have hsub : uIcc t (t + s) ⊆ Icc a b := uIcc_subset_Icc ht hts
  have hg : ∀ u ∈ uIcc t (t + s), HasDerivWithinAt (fun u => y u - u • y' t) (y' u - y' t)
      (uIcc t (t + s)) u := fun u hu =>
    ((hy u (hsub hu)).mono hsub).sub
      (((hasDerivWithinAt_id u _).smul_const (y' t)).congr_deriv (one_smul ℝ _))
  have hbound : ∀ u ∈ uIcc t (t + s), ‖y' u - y' t‖ ≤ ε := fun u hu => by
    have hdist : dist u t < η := by
      rw [Real.dist_eq]
      have := abs_sub_left_of_mem_uIcc hu
      rw [add_sub_cancel_left] at this
      linarith
    have := hunif u (hsub hu) t ht hdist
    rw [dist_eq_norm] at this
    exact this.le
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound (convex_uIcc _ _)
    left_mem_uIcc right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs] at key
  have e : y (t + s) - (t + s) • y' t - (y t - t • y' t) = y (t + s) - y t - s • y' t := by
    rw [add_smul]; abel
  rwa [e] at key

/-!
### The expansion at an arbitrary point of the interval

This part bounds the Taylor remainder of a chain $y_0, y_1, \dots, y_n$ of curves in which
$y_{m+1}(s)$ is the derivative of $y_m$ within $[a, b]$ at $s$. The expansion point $c \in [a, b]$
is arbitrary, and the evaluation point $x \in [a, b]$ can lie on either side of it. The bound
extends the second- and third-order bounds below and is proved in the same way: by the comparison
lemma `image_norm_le_of_norm_deriv_right_le_deriv_boundary` and induction on the order. The backward
case is the forward case for the reflected chain $s \mapsto (-1)^m y_m(a + b - s)$. Mathlib's
`taylor_mean_remainder_bound` expands at the left endpoint of the interval only.
-/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b K : ℝ} {y : ℕ → ℝ → E}

/-- The Taylor bound in the forward direction. Let $E$ be a real normed space, let $a \le b$ and
$n \in \mathbb{N}$, and let $y_0, \dots, y_n : \mathbb{R} \to E$ be such that $y_{m+1}(s)$ is
the derivative of $y_m$ within $[a, b]$ at every $s \in [a, b]$, for $m < n$. If
$\|y_n(s)\| \le K$ for all $s \in [a, b]$, then
$$\Bigl\| y_0(b) - \sum_{m=0}^{n-1} \frac{(b - a)^m}{m!} y_m(a) \Bigr\|
  \le \frac{K (b - a)^n}{n!}.$$

The chain is a function `y : ℕ → ℝ → E`, of which only $y_0, \dots, y_n$ enter. -/
theorem norm_sub_sum_smul_le_of_le (hab : a ≤ b) (n : ℕ)
    (hy : ∀ m < n, ∀ s ∈ Icc a b, HasDerivWithinAt (y m) (y (m + 1) s) (Icc a b) s)
    (hK : ∀ s ∈ Icc a b, ‖y n s‖ ≤ K) :
    ‖y 0 b - ∑ m ∈ range n, ((b - a) ^ m / m.factorial) • y m a‖ ≤
      K * (b - a) ^ n / n.factorial := by
  induction n generalizing y b with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact hK b (right_mem_Icc.2 hab)
  | succ n ih =>
    -- the residual and its derivative
    set g : ℝ → E := fun s => y 0 s - ∑ m ∈ range (n + 1), ((s - a) ^ m / m.factorial) • y m a
    have hg : ∀ s ∈ Icc a b, HasDerivWithinAt g
        (y 1 s - ∑ m ∈ range n, ((s - a) ^ m / m.factorial) • y (m + 1) a) (Icc a b) s := by
      intro s hs
      have h1 : HasDerivWithinAt (fun s => ∑ m ∈ range (n + 1), ((s - a) ^ m / m.factorial) • y m a)
          (∑ m ∈ range n, ((s - a) ^ m / m.factorial) • y (m + 1) a) (Icc a b) s := by
        have e : (fun s => ∑ m ∈ range (n + 1), ((s - a) ^ m / m.factorial) • y m a) =
            fun s => (∑ m ∈ range n, ((s - a) ^ (m + 1) / (m + 1).factorial) • y (m + 1) a) +
              ((s - a) ^ 0 / (0 : ℕ).factorial) • y 0 a := by
          funext s
          rw [Finset.sum_range_succ']
        rw [e]
        have h0 : HasDerivWithinAt (fun s : ℝ => ((s - a) ^ 0 / (0 : ℕ).factorial) • y 0 a) 0
            (Icc a b) s := by
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
          exact hasDerivWithinAt_const _ _ _
        have hsum : HasDerivWithinAt
            (fun s => ∑ m ∈ range n, ((s - a) ^ (m + 1) / (m + 1).factorial) • y (m + 1) a)
            (∑ m ∈ range n, ((s - a) ^ m / m.factorial) • y (m + 1) a) (Icc a b) s := by
          refine HasDerivWithinAt.fun_sum
            (A := fun m s => ((s - a) ^ (m + 1) / (m + 1).factorial) • y (m + 1) a)
            (A' := fun m => ((s - a) ^ m / m.factorial) • y (m + 1) a) fun m _ => ?_
          have : HasDerivWithinAt (fun s : ℝ => (s - a) ^ (m + 1) / (m + 1).factorial)
              ((s - a) ^ m / m.factorial) (Icc a b) s := by
            have := (((hasDerivAt_id' s).hasDerivWithinAt (s := Icc a b)).sub_const a).pow (m + 1)
              |>.div_const ((m + 1).factorial : ℝ)
            refine this.congr_deriv ?_
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
            field_simp
          exact this.smul_const (y (m + 1) a)
        exact (hsum.add h0).congr_deriv (add_zero _)
      exact (hy 0 (Nat.succ_pos n) s hs).sub h1
    have hbound : ∀ s ∈ Icc a b,
        ‖y 1 s - ∑ m ∈ range n, ((s - a) ^ m / m.factorial) • y (m + 1) a‖ ≤
          K * (s - a) ^ n / n.factorial := by
      intro s hs
      have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
      exact ih (y := fun m => y (m + 1)) hs.1
        (fun m hm u hu => (hy (m + 1) (by omega) u (hsub hu)).mono hsub)
        (fun u hu => hK u (hsub hu))
    have hB : ∀ s, HasDerivAt (fun s => K * (s - a) ^ (n + 1) / (n + 1).factorial)
        (K * (s - a) ^ n / n.factorial) s := by
      intro s
      have := (((hasDerivAt_id' s).sub_const a).pow (n + 1)).const_mul K |>.div_const
        ((n + 1).factorial : ℝ)
      refine this.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      field_simp
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun s => y 1 s - ∑ m ∈ range n, ((s - a) ^ m / m.factorial) • y (m + 1) a)
      (HasDerivWithinAt.continuousOn hg)
      (fun s hs => (hg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (B := fun s => K * (s - a) ^ (n + 1) / (n + 1).factorial)
      (B' := fun s => K * (s - a) ^ n / n.factorial) (by simp [g, Finset.sum_range_succ', pow_succ])
      hB
      (fun s hs => hbound s (Ico_subset_Icc_self hs)) (right_mem_Icc.2 hab)
    simpa [g] using key

/-- Let $E$ be a real normed space and $y_m, y_{m+1} : \mathbb{R} \to E$, and let $y_{m+1}(s)$ be
the derivative of $y_m$ within $[a, b]$ at every $s \in [a, b]$. Then
$(-1)^{m+1} y_{m+1}(a + b - s)$ is the derivative of $s \mapsto (-1)^m y_m(a + b - s)$ within
$[a, b]$ at every $s \in [a, b]$. So the reflected chain is again a chain of derivatives on
$[a, b]$. -/
theorem hasDerivWithinAt_reflect (m : ℕ)
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt (y m) (y (m + 1) s) (Icc a b) s) {s : ℝ}
    (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun s => ((-1 : ℝ) ^ m) • y m (a + b - s))
      (((-1 : ℝ) ^ (m + 1)) • y (m + 1) (a + b - s)) (Icc a b) s := by
  have := (hasDerivWithinAt_comp_const_sub_Icc hy hs).const_smul ((-1 : ℝ) ^ m)
  refine this.congr_deriv ?_
  rw [pow_succ, smul_neg, mul_neg_one, neg_smul]

/-- **The Taylor bound at an arbitrary expansion point.** Let $E$ be a real normed space, let
$n \in \mathbb{N}$, and let $y_0, \dots, y_n : \mathbb{R} \to E$ be such that $y_{m+1}(s)$ is
the derivative of $y_m$ within $[a, b]$ at every $s \in [a, b]$, for $m < n$. Let
$\|y_n(s)\| \le K$ for all $s \in [a, b]$. Then for all $c, x \in [a, b]$
$$\Bigl\| y_0(x) - \sum_{m=0}^{n-1} \frac{(x - c)^m}{m!} y_m(c) \Bigr\|
  \le \frac{K |x - c|^n}{n!}.$$
For $n = 0$ the bound reads $\|y_0(x)\| \le K$, and for $n = 1$ it is the mean value inequality.

The chain is a function `y : ℕ → ℝ → E`. If $x$ lies to the right of $c$, the bound is
`norm_sub_sum_smul_le_of_le` on $[c, x]$. For $x < c$ it is the same bound on $[x, c]$ for the
chain reflected through the midpoint of $[x, c]$ (`hasDerivWithinAt_reflect`). -/
theorem norm_sub_sum_smul_le (n : ℕ)
    (hy : ∀ m < n, ∀ s ∈ Icc a b, HasDerivWithinAt (y m) (y (m + 1) s) (Icc a b) s)
    (hK : ∀ s ∈ Icc a b, ‖y n s‖ ≤ K) {c x : ℝ} (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) :
    ‖y 0 x - ∑ m ∈ range n, ((x - c) ^ m / m.factorial) • y m c‖ ≤
      K * |x - c| ^ n / n.factorial := by
  rcases le_total c x with hcx | hxc
  · have hsub : Icc c x ⊆ Icc a b := Icc_subset_Icc hc.1 hx.2
    have := norm_sub_sum_smul_le_of_le hcx n
      (fun m hm s hs => (hy m hm s (hsub hs)).mono hsub) (fun s hs => hK s (hsub hs))
    rwa [abs_of_nonneg (sub_nonneg.2 hcx)]
  · have hsub : Icc x c ⊆ Icc a b := Icc_subset_Icc hx.1 hc.2
    -- reflect through the midpoint of `[x, c]`
    have hy' : ∀ m < n, ∀ s ∈ Icc x c, HasDerivWithinAt (fun s => ((-1 : ℝ) ^ m) • y m (x + c - s))
        (((-1 : ℝ) ^ (m + 1)) • y (m + 1) (x + c - s)) (Icc x c) s := fun m hm s hs =>
      hasDerivWithinAt_reflect m (fun u hu => (hy m hm u (hsub hu)).mono hsub) hs
    have hK' : ∀ s ∈ Icc x c, ‖((-1 : ℝ) ^ n) • y n (x + c - s)‖ ≤ K := fun s hs => by
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hK _ (hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have key := norm_sub_sum_smul_le_of_le (y := fun m s => ((-1 : ℝ) ^ m) • y m (x + c - s)) hxc n
      hy' hK'
    simp only [pow_zero, one_smul, add_sub_cancel_right, add_sub_cancel_left] at key
    rw [abs_of_nonpos (sub_nonpos.2 hxc), neg_sub]
    convert key using 3
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul, ← neg_sub c x, neg_pow]
    congr 1
    ring

end Taylor

/-- **Taylor's theorem with a bound on the top derivative**, for a curve in a normed space. Let $X$
be a real normed space, let $a \le b$ and $n \in \mathbb{N}$, and let
$Y_0, \dots, Y_{n+1} : \mathbb{R} \to X$ be such that $Y_{k+1}(s)$ is the derivative of $Y_k$
within $[a, b]$ at every $s \in [a, b]$, for $k \le n$. If $\|Y_{n+1}(s)\| \le M$ for all
$s \in [a, b]$, then
$$\Bigl\| Y_0(b) - \sum_{k=0}^{n} \frac{(b - a)^k}{k!} Y_k(a) \Bigr\|
  \le \frac{M (b - a)^{n+1}}{(n+1)!}.$$

The chain is a function `Y : ℕ → ℝ → X`. This is `norm_sub_sum_smul_le_of_le` at order $n + 1$,
expanded at the left endpoint. Its cases $n = 1$ and $n = 2$ are
`norm_sub_sub_smul_le_mul_sq_div_two` and `norm_sub_sub_smul_sub_smul_le_mul_pow_three_div_six`. -/
theorem norm_sub_taylorSum_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M a b : ℝ} {Y : ℕ → ℝ → X} {n : ℕ} (hab : a ≤ b)
    (hY : ∀ k ≤ n, ∀ s ∈ Icc a b, HasDerivWithinAt (Y k) (Y (k + 1) s) (Icc a b) s)
    (hM : ∀ s ∈ Icc a b, ‖Y (n + 1) s‖ ≤ M) :
    ‖Y 0 b - ∑ k ∈ range (n + 1), ((b - a) ^ k / (Nat.factorial k : ℝ)) • Y k a‖ ≤
      M * (b - a) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) :=
  norm_sub_sum_smul_le_of_le hab (n + 1) (fun m hm => hY m (by omega)) hM

/-- **Second-order Taylor bound, forward form.** Let $E$ be a real normed space, let $a \le b$, and
let $y, y', y'' : \mathbb{R} \to E$. Let $y'(s)$ be the derivative of $y$ and $y''(s)$ the
derivative of $y'$ within $[a, b]$ at every $s \in [a, b]$, and let $\|y''(s)\| \le M$ for all
$s \in [a, b]$. Then
$$\|y(b) - y(a) - (b - a) y'(a)\| \le \frac{M (b - a)^2}{2}.$$

This is the case $n = 1$ of `norm_sub_taylorSum_le`. -/
theorem norm_sub_sub_smul_le_mul_sq_div_two (hab : a ≤ b)
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (y' s) (Icc a b) s)
    (hy' : ∀ s ∈ Icc a b, HasDerivWithinAt y' (y'' s) (Icc a b) s)
    (hM : ∀ s ∈ Icc a b, ‖y'' s‖ ≤ M) :
    ‖y b - y a - (b - a) • y' a‖ ≤ M * (b - a) ^ 2 / 2 := by
  obtain ⟨Y, e0, e1, e2⟩ : ∃ Y : ℕ → ℝ → E, Y 0 = y ∧ Y 1 = y' ∧ Y 2 = y'' :=
    ⟨fun k => match k with
      | 0 => y
      | 1 => y'
      | _ => y'', rfl, rfl, rfl⟩
  have hY : ∀ k ≤ 1, ∀ s ∈ Icc a b, HasDerivWithinAt (Y k) (Y (k + 1) s) (Icc a b) s := by
    intro k hk s hs
    rcases k with _ | _ | k
    · rw [e0, e1]; exact hy s hs
    · rw [e1, e2]; exact hy' s hs
    · omega
  have key := norm_sub_taylorSum_le (Y := Y) (n := 1) hab hY (by rw [e2]; exact hM)
  have hsum : ∑ k ∈ range (1 + 1), ((b - a) ^ k / (Nat.factorial k : ℝ)) • Y k a
      = y a + (b - a) • y' a := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, e0, e1]
    norm_num
  rw [e0, hsum] at key
  have he : y b - y a - (b - a) • y' a = y b - (y a + (b - a) • y' a) := by abel
  rw [he]
  refine key.trans (le_of_eq ?_)
  norm_num

/-- **Second-order Taylor bound, backward form.** Under the hypotheses of
`norm_sub_sub_smul_le_mul_sq_div_two`, the expansion at the right endpoint satisfies
$$\|y(a) - y(b) - (a - b) y'(b)\| \le \frac{M (b - a)^2}{2}.$$
-/
theorem norm_sub_sub_smul_le_mul_sq_div_two' (hab : a ≤ b)
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (y' s) (Icc a b) s)
    (hy' : ∀ s ∈ Icc a b, HasDerivWithinAt y' (y'' s) (Icc a b) s)
    (hM : ∀ s ∈ Icc a b, ‖y'' s‖ ≤ M) :
    ‖y a - y b - (a - b) • y' b‖ ≤ M * (b - a) ^ 2 / 2 := by
  have hy1 : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => y (a + b - s)) (-y' (a + b - s))
      (Icc a b) s := fun s hs => hasDerivWithinAt_comp_const_sub_Icc hy hs
  have hy2 : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => -y' (a + b - s)) (y'' (a + b - s))
      (Icc a b) s := fun s hs =>
    (hasDerivWithinAt_comp_const_sub_Icc hy' hs).neg.congr_deriv (neg_neg _)
  have hM2 : ∀ s ∈ Icc a b, ‖y'' (a + b - s)‖ ≤ M := fun s hs =>
    hM _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have := norm_sub_sub_smul_le_mul_sq_div_two hab hy1 hy2 hM2
  simp only [add_sub_cancel_right, add_sub_cancel_left, smul_neg, ← neg_smul, neg_sub] at this
  exact this

/-- The first-order remainder of $y'$ at the right endpoint, from a Lipschitz derivative. Let $E$ be
a real normed space, let $a \le s$, and let $y', y'' : \mathbb{R} \to E$ with $y''(u)$ the
derivative of $y'$ within $[a, s]$ at every $u \in [a, s]$ and
$\|y''(u) - y''(s)\| \le K (s - u)$ for $u \in [a, s]$. Then
$$\|y'(s) - y'(a) - (s - a) y''(s)\| \le \frac{K (s - a)^2}{2}.$$
-/
private theorem norm_sub_sub_smul_le_of_lipschitz_right {K s : ℝ} (has : a ≤ s)
    (hy' : ∀ u ∈ Icc a s, HasDerivWithinAt y' (y'' u) (Icc a s) u)
    (hK : ∀ u ∈ Icc a s, ‖y'' u - y'' s‖ ≤ K * (s - u)) :
    ‖y' s - y' a - (s - a) • y'' s‖ ≤ K * (s - a) ^ 2 / 2 := by
  have hχ : ∀ u ∈ Icc a s, HasDerivWithinAt (fun u => y' u - y' a - (u - a) • y'' s)
      (y'' u - y'' s) (Icc a s) u := fun u hu =>
    (((hy' u hu).sub_const (y' a)).sub
      (((hasDerivWithinAt_id u _).sub_const a).smul_const (y'' s))).congr_deriv (by simp)
  have hB : ∀ u, HasDerivAt (fun u => K * ((s - a) ^ 2 - (s - u) ^ 2) / 2) (K * (s - u)) u :=
    fun u => by
      have := (((hasDerivAt_id u).const_sub s).pow 2).const_sub ((s - a) ^ 2)
      exact ((this.const_mul K).div_const 2).congr_deriv (by simp; ring)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (HasDerivWithinAt.continuousOn hχ)
    (fun u hu => (hχ u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
    (B := fun u => K * ((s - a) ^ 2 - (s - u) ^ 2) / 2) (by simp) hB
    (fun u hu => hK u (Ico_subset_Icc_self hu)) (right_mem_Icc.2 has)
  simpa using key

/-- **Trapezoidal rule with a Lipschitz second derivative.** Let $E$ be a real normed space, let
$a \le b$ and $K \in \mathbb{R}$, and let $y, y', y'' : \mathbb{R} \to E$ be such that $y'(s)$ is
the derivative of $y$ and $y''(s)$ the derivative of $y'$ within $[a, b]$ at every
$s \in [a, b]$. If $\|y''(s) - y''(t)\| \le K |s - t|$ for all $s, t \in [a, b]$, then
$$\Bigl\| y(b) - y(a) - \frac{b - a}{2} \bigl( y'(a) + y'(b) \bigr) \Bigr\|
  \le \frac{K (b - a)^3}{12}.$$

No third derivative is needed. This is the one-dimensional case of Lemma 3.2 of
[marumo2024parameter]. The residual $g(s) = y(s) - y(a) - \frac{s - a}{2} (y'(a) + y'(s))$ has
the derivative $\frac12 (y'(s) - y'(a) - (s - a) y''(s))$, a first-order remainder of $y'$ at $s$
bounded by $K (s - a)^2 / 4$, and the comparison with $K (s - a)^3 / 12$ concludes. -/
theorem norm_sub_sub_smul_add_le_mul_pow_three_div_twelve_of_lipschitz {K : ℝ} (hab : a ≤ b)
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (y' s) (Icc a b) s)
    (hy' : ∀ s ∈ Icc a b, HasDerivWithinAt y' (y'' s) (Icc a b) s)
    (hK : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖y'' s - y'' t‖ ≤ K * |s - t|) :
    ‖y b - y a - ((b - a) / 2) • (y' a + y' b)‖ ≤ K * (b - a) ^ 3 / 12 := by
  have hg : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => y s - y a - ((s - a) / 2) • (y' a + y' s))
      ((1 / 2 : ℝ) • (y' s - y' a - (s - a) • y'' s)) (Icc a b) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s : ℝ => (s - a) / 2) (1 / 2) (Icc a b) s :=
      ((hasDerivWithinAt_id s (Icc a b)).sub_const a).div_const 2
    have := ((hy s hs).sub_const (y a)).sub (h1.smul ((hy' s hs).const_add (y' a)))
    refine this.congr_deriv ?_
    module
  have hbound : ∀ s ∈ Icc a b, ‖(1 / 2 : ℝ) • (y' s - y' a - (s - a) • y'' s)‖ ≤
      K * (s - a) ^ 2 / 4 := by
    intro s hs
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have := norm_sub_sub_smul_le_of_lipschitz_right hs.1
      (fun u hu => (hy' u (hsub hu)).mono hsub) fun u hu => by
        simpa [abs_of_nonpos (sub_nonpos.2 hu.2)] using hK u (hsub hu) s hs
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hB : ∀ s, HasDerivAt (fun s => K * (s - a) ^ 3 / 12) (K * (s - a) ^ 2 / 4) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (s - a) ^ 3) (3 * (s - a) ^ 2) s := by
      have := (hasDerivAt_pow 3 (s - a)).comp s ((hasDerivAt_id s).sub_const a)
      simpa [Function.comp_def] using this
    exact ((h1.const_mul K).div_const 12).congr_deriv (by ring)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f' := fun s => (1 / 2 : ℝ) • (y' s - y' a - (s - a) • y'' s))
    (HasDerivWithinAt.continuousOn hg)
    (fun s hs => (hg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (B := fun s => K * (s - a) ^ 3 / 12) (B' := fun s => K * (s - a) ^ 2 / 4) (by simp) hB
    (fun s hs => hbound s (Ico_subset_Icc_self hs)) (right_mem_Icc.2 hab)
  simpa using key

/-- **Third-order Taylor bound for the trapezoidal rule.** Let $E$ be a real normed space, let
$a \le b$, and let $y, y', y'', y''' : \mathbb{R} \to E$ be such that each of $y', y'', y'''$
gives the derivative of the preceding function within $[a, b]$ at every point of $[a, b]$. If
$\|y'''(s)\| \le M$ for all $s \in [a, b]$, then
$$\Bigl\| y(b) - y(a) - \frac{b - a}{2} \bigl( y'(a) + y'(b) \bigr) \Bigr\|
  \le \frac{M (b - a)^3}{12}.$$

This is the Peano-kernel bound of the trapezoidal rule for $\int_a^b y' = y(b) - y(a)$, obtained
here without integrals. By the mean value inequality, the bound on $y'''$ makes $y''$
$M$-Lipschitz on $[a, b]$, and `norm_sub_sub_smul_add_le_mul_pow_three_div_twelve_of_lipschitz`
applies. -/
theorem norm_sub_sub_smul_add_le_mul_pow_three_div_twelve (hab : a ≤ b)
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (y' s) (Icc a b) s)
    (hy' : ∀ s ∈ Icc a b, HasDerivWithinAt y' (y'' s) (Icc a b) s)
    (hy'' : ∀ s ∈ Icc a b, HasDerivWithinAt y'' (y''' s) (Icc a b) s)
    (hM : ∀ s ∈ Icc a b, ‖y''' s‖ ≤ M) :
    ‖y b - y a - ((b - a) / 2) • (y' a + y' b)‖ ≤ M * (b - a) ^ 3 / 12 :=
  norm_sub_sub_smul_add_le_mul_pow_three_div_twelve_of_lipschitz hab hy hy' fun s hs t ht => by
    simpa [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hy'' hM ht hs

/-- **Third-order Taylor bound.** Let $E$ be a real normed space, let $a \le b$, and let
$y, y', y'', y''' : \mathbb{R} \to E$ be such that each of $y', y'', y'''$ gives the derivative
of the preceding function within $[a, b]$ at every point of $[a, b]$. If $\|y'''(s)\| \le M$ for
all $s \in [a, b]$, then
$$\Bigl\| y(b) - y(a) - (b - a) y'(a) - \frac{(b - a)^2}{2} y''(a) \Bigr\|
  \le \frac{M (b - a)^3}{6}.$$

This is the case $n = 2$ of `norm_sub_taylorSum_le`. -/
theorem norm_sub_sub_smul_sub_smul_le_mul_pow_three_div_six (hab : a ≤ b)
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (y' s) (Icc a b) s)
    (hy' : ∀ s ∈ Icc a b, HasDerivWithinAt y' (y'' s) (Icc a b) s)
    (hy'' : ∀ s ∈ Icc a b, HasDerivWithinAt y'' (y''' s) (Icc a b) s)
    (hM : ∀ s ∈ Icc a b, ‖y''' s‖ ≤ M) :
    ‖y b - y a - (b - a) • y' a - ((b - a) ^ 2 / 2) • y'' a‖ ≤ M * (b - a) ^ 3 / 6 := by
  obtain ⟨Y, e0, e1, e2, e3⟩ : ∃ Y : ℕ → ℝ → E, Y 0 = y ∧ Y 1 = y' ∧ Y 2 = y'' ∧ Y 3 = y''' :=
    ⟨fun k => match k with
      | 0 => y
      | 1 => y'
      | 2 => y''
      | _ => y''', rfl, rfl, rfl, rfl⟩
  have hY : ∀ k ≤ 2, ∀ s ∈ Icc a b, HasDerivWithinAt (Y k) (Y (k + 1) s) (Icc a b) s := by
    intro k hk s hs
    rcases k with _ | _ | _ | k
    · rw [e0, e1]; exact hy s hs
    · rw [e1, e2]; exact hy' s hs
    · rw [e2, e3]; exact hy'' s hs
    · omega
  have key := norm_sub_taylorSum_le (Y := Y) (n := 2) hab hY (by rw [e3]; exact hM)
  have hsum : ∑ k ∈ range (2 + 1), ((b - a) ^ k / (Nat.factorial k : ℝ)) • Y k a
      = y a + (b - a) • y' a + ((b - a) ^ 2 / 2) • y'' a := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, e0, e1, e2]
    norm_num
  rw [e0, hsum] at key
  have he : y b - y a - (b - a) • y' a - ((b - a) ^ 2 / 2) • y'' a
      = y b - (y a + (b - a) • y' a + ((b - a) ^ 2 / 2) • y'' a) := by abel
  rw [he]
  refine key.trans (le_of_eq ?_)
  norm_num

/-- **Fourth-order Taylor bound along a segment.** Let $X$ be a real normed space and $G : X \to X$.
Let $G_1, G_2, G_3, G_4$ be maps on $X$ such that, with $G_0 = G$, $G_{k+1}(p)$ is the Fréchet
derivative of $G_k$ at $p$ for every $p \in X$ and $k = 0, 1, 2, 3$. If $\|G_4(p)\| \le M$ for
all $p$, then for all $p, w \in X$
$$\Bigl\| G(p + w) - G(p) - G_1(p) w - \frac12 G_2(p) w w - \frac16 G_3(p) w w w \Bigr\|
  \le \frac{M \|w\|^4}{24}.$$

$G_k(p)$ is a continuous $k$-linear map, written in curried form, and $G_2(p) w w$ is
`G₂ p w w`. The proof applies `norm_sub_taylorSum_le` on $[0, 1]$ to the curve
$s \mapsto G(p + s w)$, whose $k$-th derivative is $G_k(p + s w)$ applied to $w$ in all $k$
arguments (`HasFDerivAt.comp_hasDerivAt` and `HasFDerivAt.clm_apply`). It is the order-four
analogue of `norm_sub_sub_smul_apply_le_of_hasFDerivAt`. -/
theorem norm_sub_taylor_segment_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → X} {G₁ : X → X →L[ℝ] X} {G₂ : X → X →L[ℝ] X →L[ℝ] X}
    {G₃ : X → X →L[ℝ] X →L[ℝ] X →L[ℝ] X} {G₄ : X → X →L[ℝ] X →L[ℝ] X →L[ℝ] X →L[ℝ] X} {M : ℝ}
    (h1 : ∀ p, HasFDerivAt G (G₁ p) p) (h2 : ∀ p, HasFDerivAt G₁ (G₂ p) p)
    (h3 : ∀ p, HasFDerivAt G₂ (G₃ p) p) (h4 : ∀ p, HasFDerivAt G₃ (G₄ p) p)
    (hM : ∀ p, ‖G₄ p‖ ≤ M) (p w : X) :
    ‖G (p + w) - G p - G₁ p w - (2⁻¹ : ℝ) • G₂ p w w - (6⁻¹ : ℝ) • G₃ p w w w‖
      ≤ M * ‖w‖ ^ 4 / 24 := by
  have hseg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p + s • w) w s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const w).const_add p
  obtain ⟨Y, e0, e1, e2, e3, e4⟩ :
      ∃ Y : ℕ → ℝ → X, Y 0 = (fun s => G (p + s • w)) ∧ Y 1 = (fun s => G₁ (p + s • w) w) ∧
        Y 2 = (fun s => G₂ (p + s • w) w w) ∧ Y 3 = (fun s => G₃ (p + s • w) w w w) ∧
        Y 4 = (fun s => G₄ (p + s • w) w w w w) :=
    ⟨fun k => match k with
      | 0 => fun s => G (p + s • w)
      | 1 => fun s => G₁ (p + s • w) w
      | 2 => fun s => G₂ (p + s • w) w w
      | 3 => fun s => G₃ (p + s • w) w w w
      | _ => fun s => G₄ (p + s • w) w w w w,
     rfl, rfl, rfl, rfl, rfl⟩
  have hd0 : ∀ s : ℝ, HasDerivAt (Y 0) (Y 1 s) s := by
    intro s
    rw [e0, e1]
    exact (h1 _).comp_hasDerivAt s (hseg s)
  have hd1 : ∀ s : ℝ, HasDerivAt (Y 1) (Y 2 s) s := by
    intro s
    rw [e1, e2]
    have hc : HasDerivAt (fun s : ℝ => G₁ (p + s • w)) (G₂ (p + s • w) w) s :=
      (h2 _).comp_hasDerivAt s (hseg s)
    simpa using hc.clm_apply (hasDerivAt_const s w)
  have hd2 : ∀ s : ℝ, HasDerivAt (Y 2) (Y 3 s) s := by
    intro s
    rw [e2, e3]
    have hc : HasDerivAt (fun s : ℝ => G₂ (p + s • w)) (G₃ (p + s • w) w) s :=
      (h3 _).comp_hasDerivAt s (hseg s)
    have hc2 : HasDerivAt (fun s : ℝ => G₂ (p + s • w) w) (G₃ (p + s • w) w w) s := by
      simpa using hc.clm_apply (hasDerivAt_const s w)
    simpa using hc2.clm_apply (hasDerivAt_const s w)
  have hd3 : ∀ s : ℝ, HasDerivAt (Y 3) (Y 4 s) s := by
    intro s
    rw [e3, e4]
    have hc : HasDerivAt (fun s : ℝ => G₃ (p + s • w)) (G₄ (p + s • w) w) s :=
      (h4 _).comp_hasDerivAt s (hseg s)
    have hc2 : HasDerivAt (fun s : ℝ => G₃ (p + s • w) w) (G₄ (p + s • w) w w) s := by
      simpa using hc.clm_apply (hasDerivAt_const s w)
    have hc3 : HasDerivAt (fun s : ℝ => G₃ (p + s • w) w w) (G₄ (p + s • w) w w w) s := by
      simpa using hc2.clm_apply (hasDerivAt_const s w)
    simpa using hc3.clm_apply (hasDerivAt_const s w)
  have hY : ∀ k ≤ 3, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Y k) (Y (k + 1) s) (Icc 0 1) s := by
    intro k hk s _
    rcases k with _ | _ | _ | _ | k
    · exact (hd0 s).hasDerivWithinAt
    · exact (hd1 s).hasDerivWithinAt
    · exact (hd2 s).hasDerivWithinAt
    · exact (hd3 s).hasDerivWithinAt
    · omega
  have hMY : ∀ s ∈ Icc (0 : ℝ) 1, ‖Y 4 s‖ ≤ M * ‖w‖ ^ 4 := by
    intro s _
    rw [e4]
    calc ‖G₄ (p + s • w) w w w w‖ ≤ ‖G₄ (p + s • w) w w w‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖G₄ (p + s • w) w w‖ * ‖w‖ * ‖w‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖G₄ (p + s • w) w‖ * ‖w‖ * ‖w‖ * ‖w‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖G₄ (p + s • w)‖ * ‖w‖ * ‖w‖ * ‖w‖ * ‖w‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖w‖ * ‖w‖ * ‖w‖ * ‖w‖ := by gcongr; exact hM _
      _ = M * ‖w‖ ^ 4 := by ring
  have key := norm_sub_taylorSum_le (Y := Y) (n := 3) (M := M * ‖w‖ ^ 4) zero_le_one hY hMY
  have hgoal : G (p + w) - G p - G₁ p w - (2⁻¹ : ℝ) • G₂ p w w - (6⁻¹ : ℝ) • G₃ p w w w
      = Y 0 1 - ∑ k ∈ range 4, (((1 : ℝ) - 0) ^ k / (Nat.factorial k : ℝ)) • Y k 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, e0, e1, e2, e3]
    norm_num
    abel
  rw [hgoal]
  refine key.trans (le_of_eq ?_)
  norm_num

variable {F : ℝ × E → E} {F' : ℝ × E → ℝ × E →L[ℝ] E} {F'' : ℝ × E → ℝ × E →L[ℝ] ℝ × E →L[ℝ] E}

/-- The bound of `norm_sub_sub_smul_apply_le_of_hasFDerivAt` for $\sigma \ge 0$. Let $E$ be a real
normed space and $F : \mathbb{R} \times E \to E$. Let $F'(p)$ be the Fréchet derivative of $F$
and $F''(p)$ that of $F'$ at every $p$, and let $\|F''(p)\| \le M$ for all $p$. Then for all
$p, v \in \mathbb{R} \times E$ and $\sigma \ge 0$
$$\|F(p + \sigma v) - F(p) - \sigma F'(p) v\| \le \frac{M \|v\|^2 \sigma^2}{2}.$$
-/
theorem norm_sub_sub_smul_apply_le_of_hasFDerivAt_of_nonneg
    (hF : ∀ p, HasFDerivAt F (F' p) p) (hF' : ∀ p, HasFDerivAt F' (F'' p) p)
    (hM : ∀ p, ‖F'' p‖ ≤ M) (p v : ℝ × E) {σ : ℝ}
    (hσ : 0 ≤ σ) : ‖F (p + σ • v) - F p - σ • F' p v‖ ≤ M * ‖v‖ ^ 2 * σ ^ 2 / 2 := by
  have hseg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => p + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p
  have hφ : ∀ s : ℝ, HasDerivAt (fun s => F (p + s • v)) (F' (p + s • v) v) s := fun s =>
    (hF _).comp_hasDerivAt s (hseg s)
  have hφ' : ∀ s : ℝ, HasDerivAt (fun s => F' (p + s • v) v) (F'' (p + s • v) v v) s := by
    intro s
    have := ((hF' _).comp_hasDerivAt s (hseg s)).clm_apply (hasDerivAt_const s v)
    simpa using this
  have hbound : ∀ s ∈ Icc 0 σ, ‖F'' (p + s • v) v v‖ ≤ M * ‖v‖ ^ 2 := fun s _ => by
    calc ‖F'' (p + s • v) v v‖ ≤ ‖F'' (p + s • v) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖F'' (p + s • v)‖ * ‖v‖ * ‖v‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖v‖ * ‖v‖ := by gcongr; exact hM _
      _ = M * ‖v‖ ^ 2 := by ring
  have key := norm_sub_sub_smul_le_mul_sq_div_two (a := 0) (b := σ) hσ
    (fun s _ => (hφ s).hasDerivWithinAt) (fun s _ => (hφ' s).hasDerivWithinAt) hbound
  simpa using key

/-- **Second-order Taylor bound along a segment.** Let $E$ be a real normed space and
$F : \mathbb{R} \times E \to E$. Let $F'(p)$ be the Fréchet derivative of $F$ and $F''(p)$ that
of $F'$ at every $p \in \mathbb{R} \times E$, and let $\|F''(p)\| \le M$ for all $p$. Then for
all $p, v \in \mathbb{R} \times E$ and every real $\sigma$
$$\|F(p + \sigma v) - F(p) - \sigma F'(p) v\| \le \frac{M \|v\|^2 \sigma^2}{2}.$$

This is the one-variable bound `norm_sub_sub_smul_le_mul_sq_div_two` for the curve
$s \mapsto F(p + s v)$, whose second derivative is $F''(p + s v) v v$. A negative $\sigma$ is
the case of the direction $-v$. -/
theorem norm_sub_sub_smul_apply_le_of_hasFDerivAt (hF : ∀ p, HasFDerivAt F (F' p) p)
    (hF' : ∀ p, HasFDerivAt F' (F'' p) p) (hM : ∀ p, ‖F'' p‖ ≤ M) (p v : ℝ × E) (σ : ℝ) :
    ‖F (p + σ • v) - F p - σ • F' p v‖ ≤ M * ‖v‖ ^ 2 * σ ^ 2 / 2 := by
  rcases le_or_gt 0 σ with hσ | hσ
  · exact norm_sub_sub_smul_apply_le_of_hasFDerivAt_of_nonneg hF hF' hM p v hσ
  · have := norm_sub_sub_smul_apply_le_of_hasFDerivAt_of_nonneg hF hF' hM p (-v)
      (neg_nonneg.2 hσ.le)
    simpa [smul_neg, neg_smul] using this

end Curve

/-! ### The Peano remainder of a second-order expansion in a normed space -/

section Peano

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Second-order Taylor expansion with the Peano remainder.** Let $E$ be a real normed space,
$L : E \to \mathbb{R}$ and $x \in E$. Let $L'(y)$ be the Fréchet derivative of $L$ at every $y$
in a neighbourhood of $x$, and let $H$ be the Fréchet derivative of $L'$ at $x$. Then, as
$y \to x$,
$$L(y) - L(x) - L'(x)(y - x) - \frac12 H(y - x)(y - x) = o(\|y - x\|^2).$$

The little-o is `=o[𝓝 x]` against $y \mapsto \|y - x\|^2$. The proof applies the mean value
inequality on $[0, 1]$ to $t \mapsto L(x + t(y - x)) - t L'(x)(y - x) - \frac12 t^2 H(y - x)(y -
x)$, whose derivative is $(L'(x + t(y - x)) - L'(x) - H(t(y - x)))(y - x)$. No integrability of
$L'$ along the segment is needed. -/
theorem isLittleO_taylor_two {L : E → ℝ} {L' : E → E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hL : ∀ᶠ y in 𝓝 x, HasFDerivAt L (L' y) y) (hH : HasFDerivAt L' H x) :
    (fun y => L y - L x - L' x (y - x) - H (y - x) (y - x) / 2) =o[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hH' : ∀ᶠ y in 𝓝 x, ‖L' y - L' x - H (y - x)‖ ≤ ε * ‖y - x‖ :=
    Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hH) hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hL.and hH')
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun y hy => ?_⟩
  set w := y - x with hw
  have hwδ : ‖w‖ < δ := by rwa [hw, ← dist_eq_norm]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, dist (x + t • w) x < δ := by
    intro t ht
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < δ := by rwa [one_mul]
  set ψ : ℝ → ℝ := fun t => L (x + t • w) - t * L' x w - t ^ 2 / 2 * H w w with hψ
  set ψ' : ℝ → ℝ := fun t => (L' (x + t • w) - L' x - H (t • w)) w with hψ'
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    have h2 : HasDerivAt (fun t : ℝ => L (x + t • w)) (L' (x + t • w) w) t :=
      (hball (hmem t ht)).1.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ => t * L' x w) (L' x w) t := by
      simpa using (hasDerivAt_id t).mul_const (L' x w)
    have h4 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * H w w) (t * H w w) t :=
      (((hasDerivAt_pow 2 t).div_const 2).mul_const (H w w)).congr_deriv (by norm_num)
    refine ((h2.sub h3).sub h4).hasDerivWithinAt.congr_deriv ?_
    simp only [hψ', sub_apply, map_smul, smul_apply, smul_eq_mul]
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖ψ' t‖ ≤ ε * ‖w‖ ^ 2 := by
    intro t ht
    have h1 := (hball (hmem t (Ico_subset_Icc_self ht))).2
    rw [add_sub_cancel_left] at h1
    have h2 : ‖t • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    calc ‖ψ' t‖ ≤ ‖L' (x + t • w) - L' x - H (t • w)‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε * ‖t • w‖) * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (ε * ‖w‖) * ‖w‖ := by gcongr
      _ = ε * ‖w‖ ^ 2 := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have hψ1 : ψ 1 - ψ 0 = L y - L x - L' x (y - x) - H (y - x) (y - x) / 2 := by
    simp only [hψ, one_smul, zero_smul, add_zero, one_mul, zero_mul, one_pow, sub_zero, hw,
      add_sub_cancel]
    ring
  rw [hψ1] at hmv
  simpa [hw] using hmv

end Peano

/-! ### Remainder bounds from Lipschitz estimates at the expansion point -/

section LipschitzRemainder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let $E$ and $F$ be real normed spaces, $f : E \to F$, $x, s \in E$ and $t \in \mathbb{R}$, and
let $f$ be differentiable at $x + t s$. Then the function $u \mapsto f(x + u s)$ on $\mathbb{R}$
has the derivative $Df(x + t s) \, s$ at $t$.

$Df(z)$ is `fderiv ℝ f z`. -/
theorem DifferentiableAt.hasDerivAt_comp_add_smul {f : E → F} {x s : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • s)) :
    HasDerivAt (fun u : ℝ => f (x + u • s)) (fderiv ℝ f (x + t • s) s) t :=
  hf.hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const s).const_add x)

private theorem norm_le_mul_pow_succ_of_norm_deriv_le
    {g g' : ℝ → F} {n : ℕ} {C : ℝ}
    (hzero : g 0 = 0) (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ C * t ^ n) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ C * t ^ (n + 1) / (n + 1 : ℝ) := by
  have hB (t : ℝ) : HasDerivAt (fun u : ℝ => C * u ^ (n + 1) / (n + 1 : ℝ))
      (C * t ^ n) t := by
    refine ((((hasDerivAt_id t).fun_pow (n + 1)).const_mul C).div_const
      (n + 1 : ℝ)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, id_eq, mul_one]
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  intro t ht
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (by simp [hzero]) hB (fun u hu => hb u (Ico_subset_Icc_self hu)) ht

/-- Let $E$ and $F$ be real normed spaces, $f : E \to F$, $x, s \in E$ and $\gamma \in \mathbb{R}$.
Let $f$ be differentiable at $x + t s$ and
$$\|Df(x + t s) - Df(x)\| \le \gamma t \|s\|$$
for every $t \in [0, 1]$. Then
$$\|f(x + s) - (f(x) + Df(x) s)\| \le \frac12 \gamma \|s\|^2.$$

Differentiability and the estimate are required only on the segment. $Df(z)$ is `fderiv ℝ f z`. -/
theorem norm_sub_firstOrder_le_of_lipschitz_on_segment {f : E → F} {x s : E} {γ : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • s))
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ f (x + t • s) - fderiv ℝ f x‖ ≤ γ * (t * ‖s‖)) :
    ‖f (x + s) - (f x + fderiv ℝ f x s)‖ ≤ (1 / 2 : ℝ) * γ * ‖s‖ ^ 2 := by
  let d := fderiv ℝ f x s
  let g : ℝ → F := fun t => f (x + t • s) - (f x + t • d)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((fderiv ℝ f (x + t • s) - fderiv ℝ f x) s) t := by
    have h := (hd t ht).hasDerivAt_comp_add_smul
    simpa [g, d] using h.fun_sub (((hasDerivAt_id t).smul_const d).const_add (f x))
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(fderiv ℝ f (x + t • s) - fderiv ℝ f x) s‖ ≤ (γ * ‖s‖ ^ 2) * t ^ 1 := by
    calc
      _ ≤ ‖fderiv ℝ f (x + t • s) - fderiv ℝ f x‖ * ‖s‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (γ * (t * ‖s‖)) * ‖s‖ := mul_le_mul_of_nonneg_right (hlip t ht) (norm_nonneg _)
      _ = _ := by ring
  have h := norm_le_mul_pow_succ_of_norm_deriv_le (n := 1) (by simp [g]) hg hb 1
    (right_mem_Icc.2 zero_le_one)
  norm_num [g, d] at h
  convert h using 1; ring

/-- Let $E$ and $F$ be real normed spaces, let $S \subseteq E$ be open, and let $f : E \to F$ be of
class $C^1$ on $S$. Let $x, s \in E$ with $x + t s \in S$ for all $t \in [0, 1]$, and let
$\|Df(z) - Df(x)\| \le \gamma \|z - x\|$ for all $z \in S$. Then
$$\|f(x + s) - (f(x) + Df(x) s)\| \le \frac12 \gamma \|s\|^2.$$

$Df(z)$ is `fderiv ℝ f z`. -/
theorem norm_sub_firstOrder_le_of_lipschitzAt_segment {S : Set E} (hS : IsOpen S) {f : E → F}
    (hf : ContDiffOn ℝ 1 f S) {x s : E} {γ : ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • s ∈ S)
    (hlip : ∀ z ∈ S, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ γ * ‖z - x‖) :
    ‖f (x + s) - (f x + fderiv ℝ f x s)‖ ≤ (1 / 2 : ℝ) * γ * ‖s‖ ^ 2 := by
  apply norm_sub_firstOrder_le_of_lipschitz_on_segment
  · exact fun t ht ↦ (hf.contDiffAt (hS.mem_nhds (hseg t ht))).differentiableAt (by norm_num)
  · intro t ht
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] using
      hlip _ (hseg t ht)

/-- Let $E$ and $F$ be real normed spaces, let $S \subseteq E$ be convex, and let $x, x + s \in S$.
Let $f : E \to F$ be differentiable at every point of $S$, let $Df$ be differentiable at every
point of $S$, and let $\|D^2 f(z)\| \le B$ for all $z \in S$. Then
$$\|f(x + s) - (f(x) + Df(x) s)\| \le \frac12 B \|s\|^2.$$

$Df$ is `fderiv ℝ f`, and $D^2 f$ is `fderiv ℝ (fderiv ℝ f)`. -/
theorem norm_sub_firstOrder_le_of_hessian_bound {S : Set E} (hS : Convex ℝ S)
    {f : E → F} {x s : E} (hx : x ∈ S) (hs : x + s ∈ S)
    (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ f) z)
    {B : ℝ} (hB : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B) :
    ‖f (x + s) - (f x + fderiv ℝ f x s)‖ ≤ (1 / 2 : ℝ) * B * ‖s‖ ^ 2 := by
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • s ∈ S := by
    simpa only [add_sub_cancel_left] using hS.add_smul_sub_mem hx hs ht
  refine norm_sub_firstOrder_le_of_lipschitz_on_segment (fun t ht ↦ hf _ (hseg t ht)) ?_
  intro t ht
  simpa only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] using
    Convex.norm_image_sub_le_of_norm_fderiv_le hd hB hS hx (hseg t ht)

/-- Let $E$ be a real normed space, let $S \subseteq E$ be open, and let $f : E \to \mathbb{R}$ be
of class $C^2$ on $S$. Let $x, s \in E$ with $x + t s \in S$ for all $t \in [0, 1]$, and let
$\|D^2 f(z) - D^2 f(x)\| \le \gamma \|z - x\|$ for all $z \in S$. Then the second-order Taylor
model has a cubic remainder:
$$\Bigl| f(x + s) - \Bigl( f(x) + Df(x) s + \frac12 D^2 f(x) s s \Bigr) \Bigr|
  \le \frac16 \gamma \|s\|^3.$$

$Df$ is `fderiv ℝ f`, and $D^2 f$ is `fderiv ℝ (fderiv ℝ f)`. -/
theorem abs_sub_secondOrder_le_of_lipschitzAt_segment {S : Set E} (hS : IsOpen S) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f S) {x s : E} {γ : ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • s ∈ S)
    (hlip : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ γ * ‖z - x‖) :
    |f (x + s) - (f x + fderiv ℝ f x s + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x s s)| ≤
      (1 / 6 : ℝ) * γ * ‖s‖ ^ 3 := by
  let H := fderiv ℝ (fderiv ℝ f)
  let d := fderiv ℝ f x s
  let q := H x s s
  let g : ℝ → ℝ := fun t => f (x + t • s) - (f x + t * d + t ^ 2 / 2 * q)
  let g' : ℝ → ℝ := fun t => fderiv ℝ f (x + t • s) s - (d + t * q)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have h := DifferentiableAt.hasDerivAt_comp_add_smul
      ((hf.contDiffAt (hS.mem_nhds (hseg t ht))).differentiableAt (by norm_num))
    have hd := ((hasDerivAt_id t).mul_const d).const_add (f x)
    have hq := (((hasDerivAt_id t).fun_pow 2).div_const 2).mul_const q
    refine (h.fun_sub (hd.fun_add hq)).congr_deriv ?_
    dsimp [g']
    norm_num
  have hg' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g' ((H (x + t • s) - H x) s s) t := by
    have hF : ContDiffOn ℝ 1 (fderiv ℝ f) S := hf.fderiv_of_isOpen hS (by norm_num)
    have h := (DifferentiableAt.hasDerivAt_comp_add_smul
      ((hF.contDiffAt (hS.mem_nhds (hseg t ht))).differentiableAt (by norm_num))).clm_apply
        (hasDerivAt_const t s)
    simpa [H, g', q] using h.fun_sub (((hasDerivAt_id t).mul_const q).const_add d)
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(H (x + t • s) - H x) s s‖ ≤ (γ * ‖s‖ ^ 3) * t ^ 1 := by
    have h : ‖H (x + t • s) - H x‖ ≤ γ * ‖x + t • s - x‖ := hlip _ (hseg t ht)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h
    calc
      _ ≤ ‖(H (x + t • s) - H x) s‖ * ‖s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H (x + t • s) - H x‖ * ‖s‖) * ‖s‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (γ * (t * ‖s‖)) * ‖s‖ * ‖s‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖g' t‖ ≤ (γ * ‖s‖ ^ 3 / 2) * t ^ 2 := by
    have h := norm_le_mul_pow_succ_of_norm_deriv_le (n := 1) (by simp [g', d]) hg' hb t ht
    convert h using 1
    norm_num; ring
  have h := norm_le_mul_pow_succ_of_norm_deriv_le (n := 2) (by simp [g]) hg h1 1
    (right_mem_Icc.2 zero_le_one)
  simp only [g, d, q, H, one_smul, one_mul, one_pow, Real.norm_eq_abs] at h
  convert h using 1; ring

end LipschitzRemainder
