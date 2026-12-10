/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.AcceleratedGradient.AdaptiveRestart
import NumlibSurface.Papers.MarumoTakeda.Section03

/-!
# Marumo and Takeda, Section 4: Algorithm

This module formalizes Section 4 of [marumo2024parameter]: Algorithm 4.1, an accelerated gradient
descent (AGD) with two restart mechanisms, and the displayed formulas (4.1)–(4.11) that define and
describe it. An epoch with the estimate $L$ of $L_f$ and the start $x_0$ runs the AGD iteration
$$x_k = y_{k-1} - \frac1L \nabla f(y_{k-1}), \qquad y_k = x_k + \theta_k (x_k - x_{k-1}),
  \qquad \theta_k = \frac{k}{k+1},$$
from $y_0 = x_0$. It ends with an unsuccessful restart when the descent condition (4.3) fails,
and with a successful restart when the condition (4.4) on $S_k = \sum_{i=1}^k \|x_i - x_{i-1}\|^2$
fails; condition (4.4) contains the estimate $M_k$ of $M_f$ of (4.9) or (4.10). The output is the
averaged solution $\bar y_k$ of (4.5).

Each object is an abbreviation of its counterpart in
`Numlib.Optimization.AcceleratedGradient.Basic` and
`Numlib.Optimization.AcceleratedGradient.AdaptiveRestart`, and each result specializes a backbone
theorem.

## Main definitions

* Algorithm 4.1, `MarumoTakeda.algorithm_4_1`: the state of the algorithm after $K$ iterations.
* Algorithm 4.1, `MarumoTakeda.z`: the averaged solution $z_K$ at the total iteration $K$.
* (4.1), `MarumoTakeda.x` and `MarumoTakeda.y`: the solution sequences $x_k$ and $y_k$ of an
  epoch.
* (4.2), `MarumoTakeda.theta`: the acceleration parameter $\theta_k = k/(k+1)$, with
  $\theta_0 = 1/4$.
* (4.3), `MarumoTakeda.S`: the sum $S_k = \sum_{i=1}^k \|x_i - x_{i-1}\|^2$.
* (4.5), `MarumoTakeda.Z`, `MarumoTakeda.p` and `MarumoTakeda.ybar`: the normalizer $Z_k$, the
  weights $p_{k,i}$ and the averaged solution $\bar y_k$.
* (4.9), (4.10), `MarumoTakeda.M`: the estimate $M_k$ of the Lipschitz constant of the Hessian.

## Main results

* Algorithm 4.1, `MarumoTakeda.algorithm_4_1_zero`: the initialization of Line 1.
* Algorithm 4.1, `MarumoTakeda.algorithm_4_1_step`: one pass of Lines 3–9, and the output of
  Line 11.
* (4.1), `MarumoTakeda.equation_4_1`: the AGD recursion.
* (4.2), `MarumoTakeda.equation_4_2`: $\theta_k = k/(k+1)$ for $k \ge 1$ and
  $0 \le \theta_k \le 1$.
* (4.3), `MarumoTakeda.equation_4_3`: the two forms of the descent condition.
* (4.4), `MarumoTakeda.equation_4_4`: the two forms of the condition on $S_k$.
* (4.5), `MarumoTakeda.equation_4_5`: the recursion for $Z_k$ and $\bar y_k$.
* (4.6), `MarumoTakeda.equation_4_6`: $\bar y_k = \frac{2}{k(k+1)}\sum_{i=0}^{k-1}(i+1)y_i$ and
  $Z_k = (k+1)/2$.
* (4.7), `MarumoTakeda.equation_4_7`: $M_{k-1} \le M_k$ and the trapezoidal inequality with $M_k$.
* (4.8), `MarumoTakeda.equation_4_8`: the extrapolation inequality with $M_k$.
* (4.9), `MarumoTakeda.equation_4_9`: $M_k$ of (4.9) is the least $M \ge M_{k-1}$ with (4.7) and
  (4.8).
* (4.11), `MarumoTakeda.equation_4_11`: the bound on $\|\nabla f(\bar y_k)\|$ under (4.10).

## Conventions

* In the paper the symbols $x_k$, $y_k$, $S_k$, $M_k$, $\bar y_k$ refer to the current epoch. Here
  they carry the epoch data explicitly: $x_k$ is `MarumoTakeda.x f L x₀ k` for the epoch with the
  estimate $L$ and the start $x_0$, and $M_k$ is `MarumoTakeda.M rule M₀ f L x₀ k`, where `rule`
  selects (4.9) (`basic`) or (4.10) (`averaged`).
* The convention $x_{-1} = x_0$ is `MarumoTakeda.x f L x₀ (k - 1)` at $k = 0$, with truncated
  subtraction of natural numbers.
* The state of the algorithm is a triple $(x_0, L, k)$: the start of the current epoch, the
  current estimate, and the number of iterations of the current epoch. The iteration run from the
  state $(x_0, L, k')$ computes $x_k$, $y_k$ with $k = k' + 1$ (Line 3).
* The estimate $M_k$ starts from the input $M_0$ in every epoch: a restart sets $k \leftarrow 0$,
  and $M_k$ of (4.9) or (4.10) is computed from $M_0$ within the epoch. The paper leaves this
  implicit; its Section 6.3.1 describes $M_k$ as returning to $M_0$ at each restart.
* The input $L_{\rm init}, M_0 > 0$, $\alpha > 1$, $0 < \beta \le 1$ is
  `p : AcceleratedGradient.AdaptiveRestart.Params`.

## Implementation notes

* A ratio in (4.9) or (4.10) with zero denominator is $0$ in Lean. Since
  $M_{k-1} \ge M_0 > 0$, it never attains the maximum.

## Deviations from the source

* **(4.9), (4.10), zero denominators** (reading). A ratio with zero denominator is omitted from
  the maximum. See `MarumoTakeda.M`.
* **$M_k$ after a restart** (reading). The estimate $M_k$ restarts from $M_0$ in every epoch, as
  the reset $k \leftarrow 0$ of Lines 7 and 9 and Section 6.3.1 indicate. See `MarumoTakeda.M`.
* **$\theta_0$** (reading). $\theta_0 = \theta_1^2 = 1/4$, the value fixed before (5.3). See
  `MarumoTakeda.theta`.
* **(4.7), (4.8)** (generalization). They are stated for every $k \ge 0$ and every $M_0$. See
  `MarumoTakeda.equation_4_7` and `MarumoTakeda.equation_4_8`.

## Not formalized

* **Remark 4.1.** It motivates the restart condition and contains no mathematical claim.
-/

open Finset

open scoped RealInnerProductSpace

namespace MarumoTakeda

open AcceleratedGradient AcceleratedGradient.AdaptiveRestart

variable {d : ℕ}

/-! ### The AGD iteration -/

/-- **(4.2)** of [marumo2024parameter]. The **acceleration parameter**
$$\theta_k = \frac{k}{k+1} \quad (k \ge 1), \qquad \theta_0 = \theta_1^2 = \frac14.$$

**Reading.** The paper defines $\theta_k$ by (4.2) for $k \ge 1$ and fixes $\theta_0 = \theta_1^2$
before (5.3). The value $\theta_0$ enters only $\Phi_0$ of (5.1) and the condition (5.3).

This is `AcceleratedGradient.restartMomentum`. -/
noncomputable abbrev theta (k : ℕ) : ℝ := restartMomentum k

/-- **(4.2)** of [marumo2024parameter]. The acceleration parameter satisfies
$\theta_k = k/(k+1)$ for every $k \ge 1$, and $0 \le \theta_k \le 1$ for every $k \ge 0$. -/
theorem equation_4_2 :
    (∀ k : ℕ, 1 ≤ k → theta k = k / (k + 1)) ∧ ∀ k, 0 ≤ theta k ∧ theta k ≤ 1 :=
  ⟨fun _ hk => restartMomentum_of_ne_zero (by omega), fun k =>
    ⟨restartMomentum_nonneg k, restartMomentum_le_one k⟩⟩

/-- **(4.1)** of [marumo2024parameter]. The **solution sequence** $x_k$ of the epoch with the
estimate $L$ of $L_f$ and the start $x_0$: $x_0$ is the start, and
$x_k = y_{k-1} - \frac1L \nabla f(y_{k-1})$ for $k \ge 1$.

This is `AcceleratedGradient.xIter` with $\theta_k$ of (4.2). -/
noncomputable abbrev x (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  xIter f L restartMomentum x₀ k

/-- **(4.1)** of [marumo2024parameter]. The **extrapolated sequence** $y_k$ of the epoch with the
estimate $L$ of $L_f$ and the start $x_0$: $y_0 = x_0$, and $y_k = x_k + \theta_k(x_k - x_{k-1})$
for $k \ge 1$.

This is `AcceleratedGradient.yIter` with $\theta_k$ of (4.2). -/
noncomputable abbrev y (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  yIter f L restartMomentum x₀ k

section Iteration

variable (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))

/-- **(4.1)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$,
$L \in \mathbb{R}$ and $x_0 \in \mathbb{R}^d$. The sequences of the epoch with the estimate $L$
and the start $x_0$ begin with $y_0 = x_0$ and satisfy
$$x_k = y_{k-1} - \frac1L \nabla f(y_{k-1}) \quad (k \ge 1), \qquad
  y_k = x_k + \theta_k (x_k - x_{k-1}) \quad (k \ge 0),$$
where the sequence $(x_k)$ starts at the given $x_0$, and $x_{-1} = x_0$.

The index $k - 1$ is truncated subtraction, so that $x_{-1}$ is `x f L x₀ 0`. -/
theorem equation_4_1 :
    x f L x₀ 0 = x₀ ∧ y f L x₀ 0 = x₀ ∧
      (∀ k, 1 ≤ k → x f L x₀ k = y f L x₀ (k - 1) - (1 / L) • gradient f (y f L x₀ (k - 1))) ∧
      ∀ k, y f L x₀ k = x f L x₀ k + theta k • (x f L x₀ k - x f L x₀ (k - 1)) := by
  refine ⟨xIter_zero f L _ x₀, yIter_zero f L _ x₀, fun k hk => ?_, yIter_eq f L _ x₀⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [one_div]
  exact xIter_succ f L _ x₀ j

/-- **(4.3)** of [marumo2024parameter]. The sum
$$S_k = \sum_{i=1}^k \|x_i - x_{i-1}\|^2$$
of the epoch with the estimate $L$ and the start $x_0$, with $S_0 = 0$.

This is `AcceleratedGradient.sqStepSum` with $\theta_k$ of (4.2). -/
noncomputable abbrev S (k : ℕ) : ℝ := sqStepSum f L restartMomentum x₀ k

/-- **(4.3)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$,
$L \in \mathbb{R}$, $x_0 \in \mathbb{R}^d$ and $k \ge 1$. The descent condition of Line 6,
`AcceleratedGradient.AdaptiveRestart.DescentCondition f L x₀ k`, holds if and only if
$$f(x_k) - f(x_0) \le -\frac{1 - \theta_k}{2} L S_k,$$
and if and only if $f(x_k) \le f(x_0) - \frac{L S_k}{2(k+1)}$. -/
theorem equation_4_3 {k : ℕ} (hk : 1 ≤ k) :
    (DescentCondition f L x₀ k ↔
      f (x f L x₀ k) - f x₀ ≤ -((1 - theta k) / 2) * L * S f L x₀ k) ∧
    (DescentCondition f L x₀ k ↔ f (x f L x₀ k) ≤ f x₀ - L * S f L x₀ k / (2 * (k + 1))) :=
  ⟨descentCondition_iff hk, Iff.rfl⟩

end Iteration

/-! ### The estimate of the Hessian-Lipschitz constant -/

/-- **(4.9)** and **(4.10)** of [marumo2024parameter]. The **estimate** $M_k$ of the Lipschitz
constant $M_f$ of the Hessian, in the epoch with the estimate $L$ and the start $x_0$, from the
input $M_0$. For $k \ge 1$, rule (4.9) (`rule = basic`) is
$$M_k = \max\Bigl\{M_{k-1},
  \frac{12\bigl(f(y_k) - f(x_k) - \frac12\langle \nabla f(y_k) + \nabla f(x_k),
    y_k - x_k\rangle\bigr)}{\|y_k - x_k\|^3},
  \frac{\|\nabla f(y_k) + \theta_k \nabla f(x_{k-1}) - (1 + \theta_k)\nabla f(x_k)\|}
    {\theta_k \|x_k - x_{k-1}\|^2}\Bigr\},$$
and rule (4.10) (`rule = averaged`) adds the entry
$$\frac{16\bigl(Z_k^2 \|\nabla f(\bar y_k)\| - Z_k L \|x_k - x_{k-1}\|\bigr)}
  {(k - 1)(k + 5)^2 S_k}$$
to the maximum.

**Reading.** A ratio with zero denominator is read as absent from the maximum. Footnote 4 of the
paper says so for the last entry of (4.10) at $k = 1$. In Lean such a ratio is $0$, which never
exceeds $M_{k-1} \ge M_0$ when $M_0 \ge 0$; at such an index the inequality (4.7), (4.8) or (4.11)
that the ratio enforces holds for every $M \ge 0$.

**Reading.** The paper does not say what $M_k$ is after a restart. Here $M_k$ depends only on the
epoch $(x_0, L)$ and restarts from the input $M_0$ in every epoch, as the reset $k \leftarrow 0$
of Lines 7 and 9 and the description of $M_k$ in Section 6.3.1 indicate.

This is `AcceleratedGradient.AdaptiveRestart.hessEst`. -/
noncomputable abbrev M (rule : HessianRule) (M₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  hessEst rule M₀ f L x₀ k

/-- **(4.4)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$,
$L, M_0 \in \mathbb{R}$, $x_0 \in \mathbb{R}^d$, a rule (4.9) or (4.10), and $k \ge 1$. The
condition of Line 8, `AcceleratedGradient.AdaptiveRestart.DisplacementCondition rule M₀ f L x₀ k`,
which is $(k+1)^5 M_k^2 S_k \le L^2$, holds if and only if
$$M_k^2 S_k \le L^2 (1 - \theta_k)^5,$$
and if and only if $M_k^2 S_k \le L^2 / (k+1)^5$. -/
theorem equation_4_4 (rule : HessianRule) (M₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    (DisplacementCondition rule M₀ f L x₀ k ↔
      M rule M₀ f L x₀ k ^ 2 * S f L x₀ k ≤ L ^ 2 * (1 - theta k) ^ 5) ∧
    (DisplacementCondition rule M₀ f L x₀ k ↔
      M rule M₀ f L x₀ k ^ 2 * S f L x₀ k ≤ L ^ 2 / (k + 1) ^ 5) := by
  refine ⟨displacementCondition_iff hk, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact iff_of_eq (congrArg (· ≤ L ^ 2) (by ring))

/-! ### The averaged solution -/

/-- **(4.5)** of [marumo2024parameter]. The **normalizer**
$$Z_k = \sum_{i=0}^{k-1} \prod_{j=i+1}^{k-1} \theta_j,$$
with $Z_0 = 0$. This is `AcceleratedGradient.avgNormalizer` with $\theta_k$ of (4.2). -/
noncomputable abbrev Z (k : ℕ) : ℝ := avgNormalizer restartMomentum k

/-- **(4.5)** of [marumo2024parameter]. The **weights**
$$p_{k,i} = \frac{1}{Z_k} \prod_{j=i+1}^{k-1} \theta_j.$$

This is `AcceleratedGradient.avgWeight` with $\theta_k$ of (4.2). -/
noncomputable abbrev p (k i : ℕ) : ℝ := avgWeight restartMomentum k i

/-- **(4.5)** of [marumo2024parameter]. The **averaged solution**
$$\bar y_k = \sum_{i=0}^{k-1} p_{k,i} y_i$$
of the epoch with the estimate $L$ and the start $x_0$, with $\bar y_0 = 0$.

This is `AcceleratedGradient.avgIter` with $\theta_k$ of (4.2). -/
noncomputable abbrev ybar (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  avgIter f L restartMomentum x₀ k

section Average

variable (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))

/-- **(4.5)** of [marumo2024parameter], the recursion after it. For every $k \ge 0$,
$$Z_{k+1} = 1 + \theta_k Z_k, \qquad
  \bar y_{k+1} = \frac{1}{Z_{k+1}}\bigl(y_k + \theta_k Z_k \bar y_k\bigr).$$ -/
theorem equation_4_5 (k : ℕ) :
    Z (k + 1) = 1 + theta k * Z k ∧
      ybar f L x₀ (k + 1) = (Z (k + 1))⁻¹ • (y f L x₀ k + (theta k * Z k) • ybar f L x₀ k) :=
  ⟨avgNormalizer_succ _ k, avgIter_succ f L _ x₀ fun j _ => restartMomentum_nonneg j⟩

/-- **(4.6)** of [marumo2024parameter]. For every $k \ge 1$,
$$\bar y_k = \frac{2}{k(k+1)} \sum_{i=0}^{k-1} (i+1) y_i, \qquad Z_k = \frac{k+1}{2}.$$ -/
theorem equation_4_6 {k : ℕ} (hk : 1 ≤ k) :
    ybar f L x₀ k = (2 / (k * (k + 1) : ℝ)) • ∑ i ∈ range k, ((i : ℝ) + 1) • y f L x₀ i ∧
      Z k = (k + 1) / 2 :=
  ⟨avgIter_restartMomentum f L x₀ k, avgNormalizer_restartMomentum hk⟩

end Average

/-! ### Properties of the estimate -/

section Estimate

variable (rule : HessianRule) {M₀ : ℝ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
  (x₀ : EuclideanSpace ℝ (Fin d))

/-- **(4.7)** of [marumo2024parameter], with the monotonicity of $M_k$. Let
$f : \mathbb{R}^d \to \mathbb{R}$, $L \in \mathbb{R}$, $x_0 \in \mathbb{R}^d$, $M_0 \in \mathbb{R}$
and a rule (4.9) or (4.10). For every $k \ge 0$, $M_{k-1} \le M_k$ and
$$f(y_k) - f(x_k) \le \frac12 \langle \nabla f(y_k) + \nabla f(x_k), y_k - x_k \rangle
  + \frac{M_k}{12}\|y_k - x_k\|^3.$$

**Generalization.** The paper requires the inequalities for $k \ge 1$ and has $M_0 > 0$. At
$k = 0$ they hold because $x_0 = y_0$ and $M_{-1} = M_0$ by truncated subtraction, and no sign
condition on $M_0$ is needed. -/
theorem equation_4_7 (k : ℕ) :
    M rule M₀ f L x₀ (k - 1) ≤ M rule M₀ f L x₀ k ∧
      f (y f L x₀ k) - f (x f L x₀ k) ≤
        1 / 2 * ⟪gradient f (y f L x₀ k) + gradient f (x f L x₀ k), y f L x₀ k - x f L x₀ k⟫ +
          M rule M₀ f L x₀ k / 12 * ‖y f L x₀ k - x f L x₀ k‖ ^ 3 :=
  ⟨hessEst_mono (Nat.sub_le k 1), trapezoid_le_hessEst k⟩

/-- **(4.8)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$, $L \in \mathbb{R}$,
$x_0 \in \mathbb{R}^d$, $M_0 \in \mathbb{R}$ and a rule (4.9) or (4.10). For every $k \ge 0$,
$$\|\nabla f(y_k) + \theta_k \nabla f(x_{k-1}) - (1 + \theta_k)\nabla f(x_k)\|
  \le \theta_k M_k \|x_k - x_{k-1}\|^2.$$

**Generalization.** The paper requires the inequality for $k \ge 1$ and has $M_0 > 0$. At $k = 0$
both sides vanish because $x_{-1} = x_0 = y_0$, and no sign condition on $M_0$ is needed. -/
theorem equation_4_8 (k : ℕ) :
    ‖gradient f (y f L x₀ k) + theta k • gradient f (x f L x₀ (k - 1)) -
        (1 + theta k) • gradient f (x f L x₀ k)‖ ≤
      theta k * M rule M₀ f L x₀ k * ‖x f L x₀ k - x f L x₀ (k - 1)‖ ^ 2 :=
  extrapolation_le_hessEst k

/-- **(4.9)** of [marumo2024parameter] and the sentence before it. Let
$f : \mathbb{R}^d \to \mathbb{R}$, $L \in \mathbb{R}$, $x_0 \in \mathbb{R}^d$, $M_0 \ge 0$ and
$k \ge 1$. Under rule (4.9), $M_k$ is the smallest $M \ge M_{k-1}$ that satisfies (4.7) and (4.8)
at $k$ with $M$ in place of $M_k$.

The inequalities (4.7) and (4.8) with the constant $M$, together with $M \ge 0$, are
`AcceleratedGradient.HessianFreeBounds f L theta x₀ M k`; the condition $M \ge 0$ follows from
$M \ge M_{k-1} \ge M_0 \ge 0$. -/
theorem equation_4_9 (hM₀ : 0 ≤ M₀) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {M' | M .basic M₀ f L x₀ (k - 1) ≤ M' ∧ HessianFreeBounds f L theta x₀ M' k}
      (M .basic M₀ f L x₀ k) :=
  hessEst_isLeast hM₀ hk

/-- **(4.11)** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$, $L > 0$,
$x_0 \in \mathbb{R}^d$, $M_0 \ge 0$ and $k \ge 1$. Under rule (4.10),
$$\|\nabla f(\bar y_k)\| \le \frac{L}{Z_k}\|x_k - x_{k-1}\|
  + \frac{(k-1)(k+5)^2}{16 Z_k^2} M_k S_k.$$ -/
theorem equation_4_11 (hM₀ : 0 ≤ M₀) {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    ‖gradient f (ybar f L x₀ k)‖ ≤
      L / Z k * ‖x f L x₀ k - x f L x₀ (k - 1)‖ +
        ((k : ℝ) - 1) * ((k : ℝ) + 5) ^ 2 / (16 * Z k ^ 2) * M .averaged M₀ f L x₀ k *
          S f L x₀ k :=
  norm_gradient_avgIter_le_hessEst hM₀ hL hk

end Estimate

/-! ### Algorithm 4.1 -/

/-- **Algorithm 4.1** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$, the input
$L_{\rm init}, M_0 > 0$, $\alpha > 1$, $0 < \beta \le 1$ and $x_{\rm init} \in \mathbb{R}^d$, and
a rule (4.9) or (4.10) for $M_k$. The **state** of the algorithm after $K$ passes of the `repeat`
loop is the triple $(x_0, L, k)$ of the start of the current epoch, the current estimate of $L_f$
and the iteration counter of the epoch. The total iteration counter is $K$.

The input is `p : AcceleratedGradient.AdaptiveRestart.Params`, and the state is
`AcceleratedGradient.AdaptiveRestart.state`, the $K$-th iterate of
`AcceleratedGradient.AdaptiveRestart.step` from the initial state. The loop has no stopping test:
`until convergence` is left to the user, and the results of Section 5 state when the gradient norm
is small. See `MarumoTakeda.algorithm_4_1_step` for the lines of the algorithm. -/
noncomputable abbrev algorithm_4_1 (p : Params) (rule : HessianRule)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xinit : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    State (EuclideanSpace ℝ (Fin d)) :=
  state p rule f xinit K

/-- **Algorithm 4.1** of [marumo2024parameter], Line 11, and Corollary 5.8. The **averaged
solution** $z_K$ at the total iteration $K \ge 1$: the point $\bar y_k$ of (4.5) computed in the
current epoch at the iteration $K$, where $k$ is the epoch counter after Line 3.

This is `AcceleratedGradient.AdaptiveRestart.output`. At $K = 0$ no iteration has run; the value
is $\bar y_1 = x_{\rm init}$. -/
noncomputable abbrev z (p : Params) (rule : HessianRule) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xinit : EuclideanSpace ℝ (Fin d)) (K : ℕ) : EuclideanSpace ℝ (Fin d) :=
  output p rule f xinit K

section Algorithm

variable (p : Params) (rule : HessianRule) (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (xinit : EuclideanSpace ℝ (Fin d))

/-- **Algorithm 4.1** of [marumo2024parameter], Line 1. The initial state is
$(x_0, L, k) = (x_{\rm init}, L_{\rm init}, 0)$. -/
theorem algorithm_4_1_zero : algorithm_4_1 p rule f xinit 0 = ⟨xinit, p.Linit, 0⟩ :=
  state_zero p rule f xinit

/-- **Algorithm 4.1** of [marumo2024parameter], Lines 3–9 and Line 11. Let the state after $K$
iterations be $s = (x_0, L, k - 1)$; Line 3 sets the counter to $k$, and Lines 4–5 compute $x_k$
and $y_k$ by (4.1) in the epoch with the estimate $L$ and the start $x_0$. The state after
$K + 1$ iterations is
* $(x_{k-1}, \alpha L, 0)$ if $f(x_k) > f(x_0) - \frac{L S_k}{2(k+1)}$ (Lines 6–7);
* otherwise $(x_k, \beta L, 0)$ if $(k+1)^5 M_k^2 S_k > L^2$ (Lines 8–9);
* otherwise $(x_0, L, k)$.

Moreover the averaged solution at the total iteration $K + 1$ is $z_{K+1} = \bar y_k$ (Line 11).

In Lean $k - 1$ is `s.k` and $k$ is `s.k + 1`. -/
theorem algorithm_4_1_step {K : ℕ} {s : State (EuclideanSpace ℝ (Fin d))}
    (hs : algorithm_4_1 p rule f xinit K = s) :
    algorithm_4_1 p rule f xinit (K + 1) =
      (if f (x f s.L s.start (s.k + 1)) >
          f s.start - s.L * S f s.L s.start (s.k + 1) / (2 * (((s.k + 1 : ℕ) : ℝ) + 1)) then
        ⟨x f s.L s.start s.k, p.α * s.L, 0⟩
      else if (((s.k + 1 : ℕ) : ℝ) + 1) ^ 5 * M rule p.M₀ f s.L s.start (s.k + 1) ^ 2 *
          S f s.L s.start (s.k + 1) > s.L ^ 2 then
        ⟨x f s.L s.start (s.k + 1), p.β * s.L, 0⟩
      else ⟨s.start, s.L, s.k + 1⟩) ∧
    z p rule f xinit (K + 1) = ybar f s.L s.start (s.k + 1) := by
  refine ⟨?_, hs ▸ output_eq_avgIter p rule f xinit K⟩
  rw [algorithm_4_1, state_succ, ← algorithm_4_1, hs]
  split_ifs with h₁ h₂
  · exact step_of_unsuccessful p rule f (not_le.2 h₁)
  · exact step_of_successful p rule f (not_lt.1 h₁) (not_le.2 h₂)
  · exact step_of_continue p rule f (not_lt.1 h₁) (not_lt.1 h₂)

end Algorithm

end MarumoTakeda
