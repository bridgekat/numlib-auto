/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LipschitzIterated
import NumlibSurface.Papers.WelzelLiuHauserCartis.Section03

/-!
# Welzel, Liu, Hauser and Cartis, Section 4: sharpness of local convergence results

Section 4 of [welzel2025local] shows that the local convergence rates of Section 3 are attained.
Section 4.1 is Example 4.1: for $f(x) = \frac1q x^q + \frac{1}{p+1}x^{p+1}$ on $\mathbb{R}$ with
even $q \ge 2$ and $p \ge q$, the ARp method with the approximate model minimizers
$y_k = -|x_k|^{p/(q-1)} x_k/|x_k|$ produces iterates with $|x_k| = |x_0|^{(p/(q-1))^k}$, so $x_k$,
$f'(x_k)$ and $f(x_k)$ converge with Q-order exactly $p/(q-1)$, and Theorems 3.5 and 3.13 are
sharp. Section 4.2 assumes that each $y_k$ is a global model minimizer and that $x_*$ is a global
minimizer of $f$ but not of its Taylor expansion $t^p_{x_*}$. Lemma 4.2 compares models at nearby
expansion points, Theorem 4.3 shows that a threshold $\sigma_*$ separates unsuccessful from
successful iterations near $x_*$, and Theorem 4.4 deduces that, for $\gamma_1 = \gamma_2^{-a/b}$,
the weights $\sigma_k$ eventually cycle with $a$ unsuccessful iterations for every $b$ successful
ones, so Theorem 3.6 is sharp.

Section 4.2 specializes `Numlib.Optimization.ModelBased.LocalConvergence.Oscillation`. Example 4.1
uses Lemma 3.11 in its backbone form `Optimization.exists_radii_isLocalMin_regularizedModel`.

## Main definitions

* Example 4.1, `WelzelLiuHauserCartis.example_4_1_f`: the function
  $f(x) = \frac1q x^q + \frac{1}{p+1}x^{p+1}$.
* Example 4.1, `WelzelLiuHauserCartis.example_4_1_step`: the tentative iterate
  $y = -|x|^{p/(q-1)} x/|x|$.
* Proof of Theorem 4.3, `WelzelLiuHauserCartis.sigmaStar`: the threshold
  $\sigma_* = \inf\{\sigma > 0 \mid \min_y m_{x_*,\sigma}(y) = f(x_*)\}$.

## Main results

* Example 4.1, `WelzelLiuHauserCartis.example_4_1_properties`: $0$ is a local minimizer of $f$,
  $f$ satisfies Definition 2.1 with $L_p = p!$, $0 \in M^q(f)$, and (4.1a)–(4.1c) hold.
* Example 4.1, `WelzelLiuHauserCartis.example_4_1_isApproximateMinimizer`: for small $x \ne 0$
  and $0 \le \sigma \le \frac{1}{p+1}$, the tentative iterate satisfies (2.1) with $\theta = 3$.
* Example 4.1, `WelzelLiuHauserCartis.example_4_1`: the sequences form a run of Algorithm 2.1
  with only very successful iterations, and $x_k$, $f'(x_k)$, $f(x_k)$ converge with Q-order
  $p/(q-1)$ and no higher Q-order.
* Lemma 4.2, `WelzelLiuHauserCartis.lemma_4_2`: (4.2a) and (4.2b), the difference of the models
  at $x$ and $x'$ is $O(\|x - x'\|\,\|y - x\|^p)$ for $y$ far from $x$.
* `WelzelLiuHauserCartis.sigmaStar_eq`: $\sigma_*$ is the backbone threshold
  `Optimization.regularizationThreshold` divided by $(p+1)!$.
* Theorem 4.3, `WelzelLiuHauserCartis.theorem_4_3`: $\sigma_* > 0$, and near $x_*$ an iteration
  with a global model minimizer is unsuccessful if $\sigma_k < \sigma_* - \varepsilon$ and
  successful if $\sigma_k > \sigma_* + \varepsilon$.
* Theorem 4.4, `WelzelLiuHauserCartis.theorem_4_4`: for $\gamma_1 = \gamma_2^{-a/b}$, the weights
  are eventually periodic with period $a + b$ and $a$ unsuccessful iterations per period.

## Conventions

* In Example 4.1 the orders $p$ and $q$ are natural numbers; in Section 4.2 the order $q$ of
  $M^q(f)$ is real, as in Section 3. Balls $B(x, r)$ are closed (`Metric.closedBall`).
* The Q-order of convergence is `ConvergesWithOrder`; "the order is not higher than $r$" is the
  negation of `ConvergesWithOrder` for every $r' > r$.

## Implementation notes

* The model `WelzelLiuHauserCartis.model` has the weight $\sigma$ on $\|y - x\|^{p+1}$, while the
  backbone model `Optimization.regularizedModel` has $\sigma/(p+1)!$. The results of Section 4.2
  transfer between the two scalings through `WelzelLiuHauserCartis.model_eq_regularizedModel` and
  `WelzelLiuHauserCartis.sigmaStar_eq`.
* The general facts `WelzelLiuHauserCartis.sub_pow_le_two_pow_mul_pow_sub_pow` and
  `WelzelLiuHauserCartis.convergesWithOrder_of_abs_sub_comparable` are stated here because only
  Example 4.1 uses them.

## Deviations from the source

* **Example 4.1** (reading). The tentative iterates are approximate minimizers (2.1) but not local
  minimizers of $m_k$, so the run is one of `WelzelLiuHauserCartis.algorithm_2_1_approx`; "the
  other parameters arbitrarily" is any $\eta_1 \le \eta_2$, $\gamma_1$, $\gamma_2$ and
  $0 < \sigma_0 < \frac{1}{p+1}$. See `WelzelLiuHauserCartis.example_4_1`.
* **Theorem 4.3** (reading). "The global minimizer $y_k$" is any global minimizer of $m_k$, and
  $x_k \ne x_*$. See `WelzelLiuHauserCartis.theorem_4_3`.
* **Theorem 4.4** (correction). The hypothesis $\sigma_0 \ne \sigma_*$ is replaced by
  $\gamma_2^{c/b}\sigma_0 \ne \sigma_*$ for all $c \in \mathbb{Z}$, which the proof needs. The
  printed proof does not establish the printed form, and no counterexample to it is known. See
  `WelzelLiuHauserCartis.theorem_4_4`.
* **Theorem 4.4** (generalization). $a$ and $b$ in $\alpha = a/b$ need not be coprime; the period
  is $a + b$ with exactly $a$ unsuccessful iterations. See `WelzelLiuHauserCartis.theorem_4_4`.
* **Theorem 4.4** (reading). "$x_0$ close enough to $x_*$" is $\|x_0 - x_*\| \le \delta$ for some
  $\delta > 0$, and $\eta_1 = \eta_2$ as in Section 3. See `WelzelLiuHauserCartis.theorem_4_4`.
-/

open Set Metric Filter Topology
open scoped Nat Pointwise

namespace WelzelLiuHauserCartis

/-! ### Auxiliary inequalities -/

/-- Let $m$ be odd and $y \le x$ be real. Then $(x - y)^m \le 2^{m-1}(x^m - y^m)$. -/
theorem sub_pow_le_two_pow_mul_pow_sub_pow {m : ℕ} (hm : Odd m) {x y : ℝ} (hxy : y ≤ x) :
    (x - y) ^ m ≤ 2 ^ (m - 1) * (x ^ m - y ^ m) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h0 : ∀ a b : ℝ, 0 ≤ b → b ≤ a → (a - b) ^ m ≤ 2 ^ (m - 1) * (a ^ m - b ^ m) := by
    intro a b hb hba
    have h1 : (a - b) ^ m + b ^ m ≤ a ^ m := by
      simpa using pow_add_pow_le (sub_nonneg.2 hba) hb hm0
    have h2 : 0 ≤ a ^ m - b ^ m := sub_nonneg.2 (pow_le_pow_left₀ hb hba m)
    have h3 : (1 : ℝ) ≤ 2 ^ (m - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  rcases le_or_gt 0 y with hy | hy
  · exact h0 x y hy hxy
  rcases le_or_gt x 0 with hx | hx
  · have := h0 (-y) (-x) (neg_nonneg.2 hx) (neg_le_neg hxy)
    rw [hm.neg_pow, hm.neg_pow] at this
    convert this using 2 <;> ring
  · have := add_pow_le hx.le (neg_nonneg.2 hy.le) m
    rw [hm.neg_pow] at this
    convert this using 2

/-- For $r > 1$ there is $\varepsilon \in (0, 1]$ with $a^r \le a/2$ for all
$0 \le a \le \varepsilon$. -/
theorem exists_rpow_le_half {r : ℝ} (hr : 1 < r) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ a : ℝ, 0 ≤ a → a ≤ ε → a ^ r ≤ a / 2 := by
  have hr1 : r - 1 ≠ 0 := by linarith
  refine ⟨(1 / 2 : ℝ) ^ (r - 1)⁻¹, by positivity,
    Real.rpow_le_one (by norm_num) (by norm_num) (inv_nonneg.2 (by linarith)), fun a ha haε => ?_⟩
  have h1 : a ^ r = a * a ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [Real.rpow_add' ha (by linarith), Real.rpow_one]
  have h2 : a ^ (r - 1) ≤ 1 / 2 := by
    calc a ^ (r - 1) ≤ ((1 / 2 : ℝ) ^ (r - 1)⁻¹) ^ (r - 1) :=
          Real.rpow_le_rpow ha haε (by linarith)
      _ = 1 / 2 := Real.rpow_inv_rpow (by norm_num) hr1
  rw [h1]
  nlinarith

/-- If $c > 0$ and $|t| \le c/2$, then $\frac{c}{2}|a| \le |a(c + t)| \le \frac{3c}{2}|a|$ for
every real $a$. -/
theorem abs_mul_add_bounds {a c t : ℝ} (hc : 0 < c) (ht : |t| ≤ c / 2) :
    c / 2 * |a| ≤ |a * (c + t)| ∧ |a * (c + t)| ≤ 3 * c / 2 * |a| := by
  rw [abs_le] at ht
  rw [abs_mul, abs_of_pos (by linarith : 0 < c + t)]
  constructor <;> nlinarith [abs_nonneg a]

/-- **Exact Q-order of a sequence comparable to a power of a model sequence.** Let $(x_k)$ be a
real sequence with $x_k \to 0$, $x_k \ne 0$ and $|x_{k+1}| = |x_k|^r$ for all $k$, where $r > 0$.
Let $m, c_1, c_2 > 0$ and let $(u_k)$ be a real sequence with
$$c_1 |x_k|^m \le |u_k - u_*| \le c_2 |x_k|^m$$
for all sufficiently large $k$. Then $(u_k)$ converges to $u_*$ with Q-order $r$
(`ConvergesWithOrder`), and for no $r' > r$ does it converge to $u_*$ with Q-order $r'$. -/
theorem convergesWithOrder_of_abs_sub_comparable {x u : ℕ → ℝ} {u₀ r m c₁ c₂ : ℝ} (hr : 0 < r)
    (hm : 0 < m) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hx : Tendsto x atTop (𝓝 0))
    (hx0 : ∀ k, x k ≠ 0) (hstep : ∀ k, |x (k + 1)| = |x k| ^ r)
    (hu : ∀ᶠ k in atTop, c₁ * |x k| ^ m ≤ |u k - u₀| ∧ |u k - u₀| ≤ c₂ * |x k| ^ m) :
    ConvergesWithOrder u u₀ r ∧ ∀ r' > r, ¬ ConvergesWithOrder u u₀ r' := by
  have hxm : Tendsto (fun k => |x k| ^ m) atTop (𝓝 0) := by
    have := (hx.abs.rpow_const (Or.inr hm.le))
    simpa [Real.zero_rpow hm.ne'] using this
  have hu1 : ∀ᶠ k in atTop, c₁ * |x (k + 1)| ^ m ≤ |u (k + 1) - u₀| ∧
      |u (k + 1) - u₀| ≤ c₂ * |x (k + 1)| ^ m := (tendsto_add_atTop_nat 1).eventually hu
  have hpow : ∀ k, |x (k + 1)| ^ m = (|x k| ^ m) ^ r := fun k => by
    rw [hstep, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _), mul_comm]
  have htend : Tendsto u atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _)
      (hu.mono fun k hk => ?_) (by simpa using hxm.const_mul c₂)
    rw [Real.norm_eq_abs]
    exact hk.2
  refine ⟨⟨htend, c₂ * c₁⁻¹ ^ r, by positivity, ?_⟩, fun r' hr' ⟨_, C, hC, hCu⟩ => ?_⟩
  · filter_upwards [hu, hu1] with k hk hk1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |u (k + 1) - u₀| ≤ c₂ * |x (k + 1)| ^ m := hk1.2
      _ = c₂ * (|x k| ^ m) ^ r := by rw [hpow]
      _ ≤ c₂ * (c₁⁻¹ * |u k - u₀|) ^ r := by
          gcongr
          rw [← div_eq_inv_mul, le_div_iff₀ hc₁, mul_comm]
          exact hk.1
      _ = c₂ * c₁⁻¹ ^ r * |u k - u₀| ^ r := by
          rw [Real.mul_rpow (by positivity) (abs_nonneg _), mul_assoc]
  · have hlim : Tendsto (fun k => C * c₂ ^ r' * (|x k| ^ m) ^ (r' - r)) atTop (𝓝 0) := by
      have := (hxm.rpow_const (Or.inr (by linarith : 0 ≤ r' - r))).const_mul (C * c₂ ^ r')
      simpa [Real.zero_rpow (by linarith : r' - r ≠ 0)] using this
    obtain ⟨k, hk, hk1, hkC, hlt⟩ :=
      (hu.and (hu1.and (hCu.and (hlim.eventually (gt_mem_nhds hc₁))))).exists
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hkC
    have hxk : 0 < |x k| ^ m := Real.rpow_pos_of_pos (abs_pos.2 (hx0 k)) _
    have h1 : c₁ * (|x k| ^ m) ^ r ≤ C * c₂ ^ r' * (|x k| ^ m) ^ r' := by
      calc c₁ * (|x k| ^ m) ^ r = c₁ * |x (k + 1)| ^ m := by rw [hpow]
        _ ≤ |u (k + 1) - u₀| := hk1.1
        _ ≤ C * |u k - u₀| ^ r' := hkC
        _ ≤ C * (c₂ * |x k| ^ m) ^ r' := by
            gcongr
            · linarith
            · exact hk.2
        _ = C * c₂ ^ r' * (|x k| ^ m) ^ r' := by
            rw [Real.mul_rpow hc₂.le hxk.le, mul_assoc]
    have h2 : (|x k| ^ m) ^ r' = (|x k| ^ m) ^ r * (|x k| ^ m) ^ (r' - r) := by
      rw [← Real.rpow_add hxk]
      ring_nf
    have hA : 0 < (|x k| ^ m) ^ r := Real.rpow_pos_of_pos hxk r
    have h3 : (|x k| ^ m) ^ r * c₁ ≤ (|x k| ^ m) ^ r * (C * c₂ ^ r' * (|x k| ^ m) ^ (r' - r)) := by
      rw [h2] at h1
      linarith
    linarith [le_of_mul_le_mul_left h3 hA]

/-- Let $E$ be an additive group, $g : E \to \mathbb{R}$ and $x, y \in E$. Then $y$ is a global
minimizer of $z \mapsto g(z - x)$ if and only if $y - x$ is a global minimizer of $g$. -/
theorem isMinOn_univ_comp_sub_iff {E : Type*} [AddGroup E] {g : E → ℝ} {x y : E} :
    IsMinOn (fun z => g (z - x)) univ y ↔ IsMinOn g univ (y - x) := by
  simp only [isMinOn_univ_iff]
  exact ⟨fun h s => by simpa using h (s + x), fun h z => h (z - x)⟩

/-! ### Section 4.1: Example 4.1 -/

section Example41

/-- **Example 4.1** of [welzel2025local], the function. For $p, q \in \mathbb{N}$,
$$f(x) = \frac{1}{q} x^q + \frac{1}{p+1} x^{p+1}, \qquad x \in \mathbb{R}.$$

For $q = 0$ the first term is $0$, by the Lean convention $1/0 = 0$; the results below assume
$q \ge 2$. -/
noncomputable def example_4_1_f (p q : ℕ) (x : ℝ) : ℝ :=
  x ^ q / q + x ^ (p + 1) / ((p : ℝ) + 1)

variable {p q : ℕ}

/-- The defining formula $f(x) = \frac1q x^q + \frac{1}{p+1}x^{p+1}$ of
`WelzelLiuHauserCartis.example_4_1_f`. -/
theorem example_4_1_f_apply (x : ℝ) :
    example_4_1_f p q x = x ^ q / q + x ^ (p + 1) / ((p : ℝ) + 1) := rfl

/-- For $q \ne 0$, the function of Example 4.1 vanishes at $0$: $f(0) = 0$. -/
@[simp]
theorem example_4_1_f_zero (hq : q ≠ 0) : example_4_1_f p q 0 = 0 := by
  simp [example_4_1_f, hq]

/-- The function of Example 4.1 is smooth. -/
theorem contDiff_example_4_1_f {n : WithTop ℕ∞} : ContDiff ℝ n (example_4_1_f p q) := by
  unfold example_4_1_f
  fun_prop

/-- For $q \ne 0$, the function of Example 4.1 has the derivative $f'(x) = x^{q-1} + x^p$. -/
theorem hasDerivAt_example_4_1_f (hq : q ≠ 0) (x : ℝ) :
    HasDerivAt (example_4_1_f p q) (x ^ (q - 1) + x ^ p) x := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h1 := ((hasDerivAt_pow q x).div_const (q : ℝ)).add
    ((hasDerivAt_pow (p + 1) x).div_const ((p : ℝ) + 1))
  refine h1.congr_deriv ?_
  rw [Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

/-- For $q \ne 0$, $f'(x) = x^{q-1} + x^p$ for the function of Example 4.1. -/
theorem deriv_example_4_1_f (hq : q ≠ 0) (x : ℝ) :
    deriv (example_4_1_f p q) x = x ^ (q - 1) + x ^ p :=
  (hasDerivAt_example_4_1_f hq x).deriv

/-- For $q \ne 0$, the Fréchet derivative of the function of Example 4.1 acts by
$f'(x)[v] = (x^{q-1} + x^p)\,v$. -/
theorem example_4_1_fderiv_apply (hq : q ≠ 0) (x v : ℝ) :
    fderiv ℝ (example_4_1_f p q) x v = (x ^ (q - 1) + x ^ p) * v := by
  rw [(hasDerivAt_example_4_1_f hq x).hasFDerivAt.fderiv]
  simp [mul_comm]

/-- The $k$th derivative of the function of Example 4.1 is
$$f^{(k)}(x) = \frac{q^{\underline{k}}\, x^{q-k}}{q} + \frac{(p+1)^{\underline{k}}\,
x^{p+1-k}}{p+1},$$
with the falling factorials $n^{\underline{k}} = n(n-1)\cdots(n-k+1)$ (`Nat.descFactorial`) and
truncated subtraction in the exponents. -/
theorem iteratedDeriv_example_4_1_f (k : ℕ) (x : ℝ) :
    iteratedDeriv k (example_4_1_f p q) x =
      q.descFactorial k * x ^ (q - k) / q +
        (p + 1).descFactorial k * x ^ (p + 1 - k) / ((p : ℝ) + 1) := by
  have h : example_4_1_f p q = fun x => (fun y : ℝ => y ^ q) x / q +
      (fun y : ℝ => y ^ (p + 1)) x / ((p : ℝ) + 1) := rfl
  rw [h, iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_div_const,
    iteratedDeriv_div_const, iteratedDeriv_pow, iteratedDeriv_pow]

/-- For $q \le p$, the Taylor polynomial of degree $p$ of the function of Example 4.1 at $x$ misses
only the term of order $p + 1$:
$$T_{f,p}(x, s) = f(x + s) - \frac{1}{p+1} s^{p+1}.$$ -/
theorem example_4_1_taylorPolynomial (hqp : q ≤ p) (x s : ℝ) :
    taylorPolynomial (example_4_1_f p q) p x s =
      example_4_1_f p q (x + s) - s ^ (p + 1) / ((p : ℝ) + 1) := by
  rw [taylorPolynomial_apply]
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_example_4_1_f,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hq : (x + s) ^ q = ∑ i ∈ Finset.range (p + 1), s ^ i * x ^ (q - i) * q.choose i := by
    rw [add_comm, add_pow]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]
    simp
  have hp : (x + s) ^ (p + 1) =
      ∑ i ∈ Finset.range (p + 1), s ^ i * x ^ (p + 1 - i) * (p + 1).choose i + s ^ (p + 1) := by
    rw [add_comm, add_pow, Finset.sum_range_succ]
    simp
  rw [example_4_1_f_apply, hq, hp, Finset.sum_div, add_div, Finset.sum_div, ← add_assoc,
    add_sub_cancel_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have : (i ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Equation (4.1a)** of [welzel2025local]. For $q \le p$, the Taylor expansion of the function
of Example 4.1 at $x$ is
$$t_x(y) = f(y) - \frac{1}{p+1}(y - x)^{p+1}.$$ -/
theorem example_4_1_taylorExpansion (hqp : q ≤ p) (x y : ℝ) :
    taylorExpansion (example_4_1_f p q) p x y =
      example_4_1_f p q y - (y - x) ^ (p + 1) / ((p : ℝ) + 1) := by
  rw [taylorExpansion, example_4_1_taylorPolynomial hqp, add_sub_cancel]

/-- **Equation (4.1b)** of [welzel2025local]. For $1 \le q \le p$, the Taylor expansion of the
function of Example 4.1 at $x$ has the derivative
$$t_x'(y) = y^{q-1} + y^p - (y - x)^p.$$ -/
theorem example_4_1_hasDerivAt_taylorExpansion (hq : q ≠ 0) (hqp : q ≤ p) (x y : ℝ) :
    HasDerivAt (taylorExpansion (example_4_1_f p q) p x)
      (y ^ (q - 1) + y ^ p - (y - x) ^ p) y := by
  have h : taylorExpansion (example_4_1_f p q) p x =
      fun y => example_4_1_f p q y - (y - x) ^ (p + 1) / ((p : ℝ) + 1) :=
    funext (example_4_1_taylorExpansion hqp x)
  rw [h]
  have h1 := (hasDerivAt_example_4_1_f (p := p) hq y).sub
    ((((hasDerivAt_id y).sub_const x).pow (p + 1)).div_const ((p : ℝ) + 1))
  refine h1.congr_deriv ?_
  have : (p : ℝ) + 1 ≠ 0 := by positivity
  simp only [id_eq, Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

/-- **Equation (4.1c)** of [welzel2025local]. For $1 \le q \le p$ and $\sigma \in \mathbb{R}$, the
model $m_{x,\sigma}$ of the function of Example 4.1 has the derivative
$$m_{x,\sigma}'(y) = y^{q-1} + y^p - (y - x)^p + (p+1)\sigma|y - x|^{p-1}(y - x).$$ -/
theorem example_4_1_hasDerivAt_model (hq : q ≠ 0) (hqp : q ≤ p) (x σ y : ℝ) :
    HasDerivAt (model (example_4_1_f p q) p x σ)
      (y ^ (q - 1) + y ^ p - (y - x) ^ p + (p + 1) * σ * |y - x| ^ (p - 1) * (y - x)) y := by
  have hp : 1 ≤ p := le_trans (Nat.one_le_iff_ne_zero.2 hq) hqp
  have h : model (example_4_1_f p q) p x σ =
      fun y => taylorExpansion (example_4_1_f p q) p x y + σ * |y - x| ^ ((p : ℝ) + 1) := by
    funext y
    rw [model, Real.norm_eq_abs, ← Real.rpow_natCast]
    push_cast
    rfl
  rw [h]
  have hr : (1 : ℝ) < (p : ℝ) + 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h1 := (example_4_1_hasDerivAt_taylorExpansion hq hqp x y).add
    (((hasDerivAt_abs_rpow (y - x) hr).comp y ((hasDerivAt_id y).sub_const x)).const_mul σ)
  refine h1.congr_deriv ?_
  have h2 : (p : ℝ) + 1 - 2 = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp]; push_cast; ring
  simp only [mul_one, h2, Real.rpow_natCast]
  ring

/-- **Example 4.1** of [welzel2025local], Lipschitz continuity. For $2 \le q \le p$, the function
of Example 4.1 satisfies Definition 2.1 with $L_p = p!$: its $p$th derivative is $p!$-Lipschitz
continuous, since $f^{(p+1)} = p!$ is constant. -/
theorem example_4_1_definition_2_1 (hq : 2 ≤ q) (hqp : q ≤ p) :
    definition_2_1 p (p ! : ℝ) (example_4_1_f p q) where
  two_le := hq.trans hqp
  contDiff := contDiff_example_4_1_f
  pos := by positivity
  lipschitz := by
    refine (iteratedFDerivLipschitzOn_iff_norm_le isOpen_univ convex_univ (by positivity)
      fun y _ => contDiff_example_4_1_f.contDiffAt).2 fun x _ => ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_example_4_1_f,
      Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.descFactorial_self, Nat.sub_self,
      Nat.factorial_succ]
    have : |(p : ℝ) + 1| ≠ 0 := by positivity
    push_cast
    simp [mul_div_cancel_left₀ _ this]

/-- The radius $r_q = \frac{q-1}{2p}$ of the ball around $0$ on which the function of Example 4.1
is uniformly convex of order $q$ (`WelzelLiuHauserCartis.example_4_1_definition_3_1`). -/
noncomputable def example_4_1_radius (p q : ℕ) : ℝ := ((q : ℝ) - 1) / (2 * p)

/-- For even $q \ge 2$ and $p \ge q$, the function $t \mapsto \frac12 t^{q-1} + t^p$ is monotone on
$[-r_q, r_q]$ with $r_q = $ `WelzelLiuHauserCartis.example_4_1_radius p q`: its derivative
$t^{q-2}(\frac{q-1}{2} + p\,t^{p-q+1})$ is nonnegative there. -/
theorem example_4_1_monotoneOn (hq : 2 ≤ q) (hqp : q ≤ p) (hq2 : Even q) :
    MonotoneOn (fun t : ℝ => t ^ (q - 1) / 2 + t ^ p)
      (Icc (-example_4_1_radius p q) (example_4_1_radius p q)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop)
    (f' := fun t => ((q - 1 : ℕ) : ℝ) * t ^ (q - 1 - 1) / 2 + p * t ^ (p - 1))
    (fun t _ => (((hasDerivAt_pow (q - 1) t).div_const 2).add
      (hasDerivAt_pow p t)).hasDerivWithinAt) fun t ht => ?_
  rw [interior_Icc, mem_Ioo, ← abs_lt] at ht
  have hr : example_4_1_radius p q ≤ 1 / 2 := by
    rw [example_4_1_radius, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (q : ℝ) ≤ p := by exact_mod_cast hqp
    linarith
  have ht1 : |t| ≤ 1 := by linarith
  have hev : Even (q - 1 - 1) := by
    obtain ⟨k, hk⟩ := hq2
    exact ⟨k - 1, by omega⟩
  have h1 : 0 ≤ t ^ (q - 1 - 1) := hev.pow_nonneg t
  have h2 : t ^ (p - 1) = t ^ (q - 1 - 1) * t ^ (p - q + 1) := by
    rw [← pow_add]; congr 1; omega
  have h3 : |t ^ (p - q + 1)| ≤ |t| := by
    rw [abs_pow]; exact pow_le_of_le_one (abs_nonneg t) ht1 (by omega)
  have h4 : (p : ℝ) * |t| ≤ ((q - 1 : ℕ) : ℝ) / 2 := by
    have : (p : ℝ) * example_4_1_radius p q = ((q : ℝ) - 1) / 2 := by
      rw [example_4_1_radius]; field_simp
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, ← this]
    exact mul_le_mul_of_nonneg_left ht.le hp0.le
  have h5 : -|t| ≤ t ^ (p - q + 1) := (neg_le_neg h3).trans (neg_abs_le _)
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h5 (mul_nonneg hp0.le h1), mul_le_mul_of_nonneg_left h4 h1]

/-- For even $q \ge 2$, $p \ge q$ and $y \le x$ in $[-r_q, r_q]$ with
$r_q = $ `WelzelLiuHauserCartis.example_4_1_radius p q`, the derivative of the function of
Example 4.1 satisfies
$$\frac{(x - y)^q}{2^{q-1}} \le (f'(x) - f'(y))(x - y).$$
The proof combines $f'(x) - f'(y) \ge \frac12(x^{q-1} - y^{q-1})$
(`WelzelLiuHauserCartis.example_4_1_monotoneOn`) with
`WelzelLiuHauserCartis.sub_pow_le_two_pow_mul_pow_sub_pow` for the odd exponent $q - 1$. -/
theorem example_4_1_le_mul_of_le (hq : 2 ≤ q) (hqp : q ≤ p) (hq2 : Even q) {x y : ℝ}
    (hx : |x| ≤ example_4_1_radius p q) (hy : |y| ≤ example_4_1_radius p q) (hxy : y ≤ x) :
    (x - y) ^ q / 2 ^ (q - 1) ≤ ((x ^ (q - 1) + x ^ p) - (y ^ (q - 1) + y ^ p)) * (x - y) := by
  have hmono := example_4_1_monotoneOn hq hqp hq2 (abs_le.1 hy) (abs_le.1 hx) hxy
  simp only at hmono
  have hodd : Odd (q - 1) := by
    obtain ⟨k, hk⟩ := hq2
    exact ⟨k - 1, by omega⟩
  have h1 := sub_pow_le_two_pow_mul_pow_sub_pow hodd hxy
  have h2 : (x - y) ^ q = (x - y) ^ (q - 1) * (x - y) := by
    rw [← pow_succ]; congr 1; omega
  have h3 : (0 : ℝ) < 2 ^ (q - 1) := by positivity
  have h4 : (2 : ℝ) ^ (q - 1) = 2 * 2 ^ (q - 1 - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [div_le_iff₀ h3, h2]
  have h5 : 0 ≤ x - y := sub_nonneg.2 hxy
  have h6 : (x - y) ^ (q - 1) ≤ 2 ^ (q - 1) * ((x ^ (q - 1) + x ^ p) - (y ^ (q - 1) + y ^ p)) := by
    rw [h4]
    have : (0 : ℝ) ≤ 2 ^ (q - 1 - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmono this]
  nlinarith [mul_le_mul_of_nonneg_right h6 h5]

/-- **Example 4.1** of [welzel2025local]: for even $q \ge 2$ and $p \ge q$, the point $x_* = 0$ is a
local minimizer of the function of Example 4.1. -/
theorem example_4_1_isLocalMin (hq : 2 ≤ q) (hqp : q ≤ p) (hq2 : Even q) :
    IsLocalMin (example_4_1_f p q) 0 := by
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  rw [example_4_1_f_zero (by omega), example_4_1_f_apply]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqp' : (q : ℝ) ≤ p + 1 := by exact_mod_cast (show q ≤ p + 1 by omega)
  have h1 : x ^ q = |x| ^ q := (hq2.pow_abs x).symm
  have h2 : |x ^ (p + 1)| ≤ |x| ^ q := by
    rw [abs_pow]; exact pow_le_pow_of_le_one (abs_nonneg x) hx (by omega)
  have h3 : -|x| ^ q ≤ x ^ (p + 1) := (neg_le_neg h2).trans (neg_abs_le _)
  have h4 : 0 ≤ |x| ^ q := by positivity
  rw [h1]
  have h5 : |x| ^ q / ((p : ℝ) + 1) ≤ |x| ^ q / q := div_le_div_of_nonneg_left h4 hq0 hqp'
  have h6 : -|x| ^ q / ((p : ℝ) + 1) ≤ x ^ (p + 1) / ((p : ℝ) + 1) :=
    div_le_div_of_nonneg_right h3 (by positivity)
  rw [neg_div] at h6
  linarith

/-- **Example 4.1** of [welzel2025local], uniform convexity. For even $q \ge 2$ and $p \ge q$, the
function of Example 4.1 is locally uniformly convex of order $q$ around $x_* = 0$ in the sense of
Definition 3.1, with $\mu_q = 2^{1-q}$ and $r_q = \frac{q-1}{2p}$:
$$2^{1-q}|x - y|^q \le (f'(x) - f'(y))(x - y) \qquad \text{for } |x|, |y| \le r_q.$$

The source asserts this property without proof. -/
theorem example_4_1_definition_3_1 (hq : 2 ≤ q) (hqp : q ≤ p) (hq2 : Even q) :
    definition_3_1 (example_4_1_f p q) q 0 (1 / 2 ^ (q - 1)) (example_4_1_radius p q) where
  two_le := by exact_mod_cast hq
  isLocalMin := example_4_1_isLocalMin hq hqp hq2
  pos := by positivity
  radius_pos := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    unfold example_4_1_radius
    apply div_pos <;> linarith
  differentiableAt x _ := (contDiff_example_4_1_f (n := 1)).differentiable (by simp) x
  uniformMonotone := by
    have key : ∀ x y : ℝ, |x| ≤ example_4_1_radius p q → |y| ≤ example_4_1_radius p q →
        y ≤ x → 1 / 2 ^ (q - 1) * ‖x - y‖ ^ (q : ℝ) ≤
          (fderiv ℝ (example_4_1_f p q) x - fderiv ℝ (example_4_1_f p q) y) (x - y) := by
      intro x y hx hy hxy
      rw [sub_apply, example_4_1_fderiv_apply (by omega),
        example_4_1_fderiv_apply (by omega), ← sub_mul, Real.rpow_natCast, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hxy), one_div_mul_eq_div]
      exact example_4_1_le_mul_of_le hq hqp hq2 hx hy hxy
    intro x hx y hy
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx hy
    rcases le_total y x with hxy | hxy
    · exact key x y hx hy hxy
    · have := key y x hy hx hxy
      rw [norm_sub_rev, ← neg_sub x y, map_neg, ← neg_sub (fderiv ℝ _ x),
        neg_apply, neg_neg] at this
      exact this

/-- **Example 4.1** of [welzel2025local]: for even $q \ge 2$ and $p \ge q$, $0 \in M^q(f)$ for the
function $f$ of Example 4.1. -/
theorem example_4_1_mem_Mq (hq : 2 ≤ q) (hqp : q ≤ p) (hq2 : Even q) :
    (0 : ℝ) ∈ Mq (example_4_1_f p q) q :=
  ⟨_, _, example_4_1_definition_3_1 hq hqp hq2⟩

/-- **Example 4.1** of [welzel2025local], the properties of $f$ and (4.1). Let $q \ge 2$ be even,
$p \ge q$, and $f(x) = \frac1q x^q + \frac{1}{p+1}x^{p+1}$. Then $x_* = 0$ is a local minimizer of
$f$, $f$ satisfies Definition 2.1 with $L_p = p!$, $0 \in M^q(f)$, and for all $x, y, \sigma$:
$$\begin{aligned}
t_x(y) &= f(y) - \tfrac{1}{p+1}(y - x)^{p+1}, &\text{(4.1a)}\\
t_x'(y) &= y^{q-1} + y^p - (y - x)^p, &\text{(4.1b)}\\
m_{x,\sigma}'(y) &= y^{q-1} + y^p - (y - x)^p + (p+1)\sigma|y - x|^{p-1}(y - x). &\text{(4.1c)}
\end{aligned}$$

The Taylor expansion $t_x$ is `WelzelLiuHauserCartis.taylorExpansion` and the model
$m_{x,\sigma}$ is `WelzelLiuHauserCartis.model`; the derivatives are stated with `HasDerivAt`. -/
theorem example_4_1_properties (hq : 2 ≤ q) (hqp : q ≤ p) (hq2 : Even q) :
    IsLocalMin (example_4_1_f p q) 0 ∧ definition_2_1 p (p ! : ℝ) (example_4_1_f p q) ∧
      (0 : ℝ) ∈ Mq (example_4_1_f p q) q ∧
      (∀ x y : ℝ, taylorExpansion (example_4_1_f p q) p x y =
        example_4_1_f p q y - (y - x) ^ (p + 1) / ((p : ℝ) + 1)) ∧
      (∀ x y : ℝ, HasDerivAt (taylorExpansion (example_4_1_f p q) p x)
        (y ^ (q - 1) + y ^ p - (y - x) ^ p) y) ∧
      ∀ x σ y : ℝ, HasDerivAt (model (example_4_1_f p q) p x σ)
        (y ^ (q - 1) + y ^ p - (y - x) ^ p + (p + 1) * σ * |y - x| ^ (p - 1) * (y - x)) y :=
  ⟨example_4_1_isLocalMin hq hqp hq2, example_4_1_definition_2_1 hq hqp,
    example_4_1_mem_Mq hq hqp hq2, example_4_1_taylorExpansion hqp,
    example_4_1_hasDerivAt_taylorExpansion (by omega) hqp,
    example_4_1_hasDerivAt_model (by omega) hqp⟩

/-! ### Example 4.1: the tentative iterates -/

/-- **Example 4.1** of [welzel2025local], the tentative iterate
$$y = -|x|^{\frac{p}{q-1}} \frac{x}{|x|}.$$
Its sign is opposite to that of $x$, and $|y| = |x|^{p/(q-1)}$. At $x = 0$ the value is $0$,
because $0/0 = 0$ in Lean. -/
noncomputable def example_4_1_step (p q : ℕ) (x : ℝ) : ℝ :=
  -(|x| ^ ((p : ℝ) / ((q : ℝ) - 1)) * (x / |x|))

/-- For $2 \le q \le p$, the order of Example 4.1 satisfies $\frac{p}{q-1} > 1$. -/
theorem example_4_1_one_lt_order (hq : 2 ≤ q) (hqp : q ≤ p) : 1 < (p : ℝ) / ((q : ℝ) - 1) := by
  have h1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (q : ℝ) ≤ p := by exact_mod_cast hqp
  rw [one_lt_div (by linarith)]
  linarith

/-- For $x \ne 0$, the tentative iterate of Example 4.1 has $|y| = |x|^{p/(q-1)}$. -/
theorem abs_example_4_1_step {x : ℝ} (hx : x ≠ 0) :
    |example_4_1_step p q x| = |x| ^ ((p : ℝ) / ((q : ℝ) - 1)) := by
  rw [example_4_1_step, abs_neg, abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 hx), mul_one,
    abs_of_nonneg (by positivity)]

/-- For $x \ne 0$, the tentative iterate $y$ of Example 4.1 has the opposite sign of $x$, so
$|y - x| = |y| + |x|$. -/
theorem abs_example_4_1_step_sub {x : ℝ} (hx : x ≠ 0) :
    |example_4_1_step p q x - x| = |example_4_1_step p q x| + |x| := by
  have hx' : |x| ≠ 0 := abs_ne_zero.2 hx
  have h : example_4_1_step p q x - x =
      -((|x| ^ ((p : ℝ) / ((q : ℝ) - 1)) + |x|) * (x / |x|)) := by
    rw [example_4_1_step]
    field_simp
    ring
  rw [h, abs_neg, abs_mul, abs_div, abs_abs, div_self hx', mul_one, abs_example_4_1_step hx,
    abs_of_nonneg (by positivity)]

/-- For $x \ne 0$, the tentative iterate $y$ of Example 4.1 has the opposite sign of $x$:
$y x < 0$. -/
theorem example_4_1_step_mul_neg {x : ℝ} (hx : x ≠ 0) : example_4_1_step p q x * x < 0 := by
  have hx' : 0 < |x| := abs_pos.2 hx
  have h : example_4_1_step p q x * x = -(|x| ^ ((p : ℝ) / ((q : ℝ) - 1)) * |x|) := by
    rw [example_4_1_step]
    field_simp
    rw [sq_abs]
  rw [h, neg_lt_zero]
  positivity

/-- For $q \ge 2$ and $x \ne 0$, the tentative iterate $y$ of Example 4.1 has
$|y|^{q-1} = |x|^p$. -/
theorem abs_example_4_1_step_pow (hq : 2 ≤ q) {x : ℝ} (hx : x ≠ 0) :
    |example_4_1_step p q x| ^ (q - 1) = |x| ^ p := by
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [abs_example_4_1_step hx, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x),
    Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, div_mul_cancel₀ _ hq1, Real.rpow_natCast]

/-- **Example 4.1** of [welzel2025local], the gradient bound. Let $2 \le q \le p$, $x \ne 0$,
$\sigma \ge 0$ and $y$ the tentative iterate. Then
$$|m_{x,\sigma}'(y)| \le (2 + (p+1)\sigma)|x - y|^p.$$ -/
theorem example_4_1_norm_fderiv_model_le (hq : 2 ≤ q) (hqp : q ≤ p) {x : ℝ} (hx : x ≠ 0)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖fderiv ℝ (model (example_4_1_f p q) p x σ) (example_4_1_step p q x)‖ ≤
      (2 + (p + 1) * σ) * ‖x - example_4_1_step p q x‖ ^ p := by
  rw [← norm_deriv_eq_norm_fderiv, (example_4_1_hasDerivAt_model (by omega) hqp x σ _).deriv,
    norm_sub_rev x, Real.norm_eq_abs, Real.norm_eq_abs]
  set y := example_4_1_step p q x
  have hp : p - 1 + 1 = p := by omega
  have e1 : |y ^ (q - 1)| = |x| ^ p := by rw [abs_pow, abs_example_4_1_step_pow hq hx]
  have e2 : |x| ^ p + |y ^ p| ≤ |y - x| ^ p := by
    rw [abs_example_4_1_step_sub hx, abs_pow, add_comm (|x| ^ p)]
    exact pow_add_pow_le (abs_nonneg _) (abs_nonneg _) (by omega)
  have e3 : |((p : ℝ) + 1) * σ * |y - x| ^ (p - 1) * (y - x)| = (p + 1) * σ * |y - x| ^ p := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ p + 1),
      abs_of_nonneg hσ, mul_assoc _ (|y - x| ^ (p - 1)), ← pow_succ, hp]
  have e4 := abs_add_le (y ^ (q - 1) + y ^ p - (y - x) ^ p)
    (((p : ℝ) + 1) * σ * |y - x| ^ (p - 1) * (y - x))
  have e5 := abs_sub (y ^ (q - 1) + y ^ p) ((y - x) ^ p)
  have e6 := abs_add_le (y ^ (q - 1)) (y ^ p)
  rw [abs_pow (y - x)] at e5
  linarith

/-- **Example 4.1** of [welzel2025local], the model decrease. Let $q \ge 2$ be even and $p \ge q$.
There is $\varepsilon > 0$ such that for every $x \ne 0$ with $|x| \le \varepsilon$ and every
$\sigma \le \frac{1}{p+1}$, the tentative iterate $y$ satisfies $m_{x,\sigma}(y) <
m_{x,\sigma}(x)$. -/
theorem example_4_1_model_step_lt (hq : 2 ≤ q) (hqp : q ≤ p) (hq2 : Even q) :
    ∃ ε > 0, ∀ x : ℝ, x ≠ 0 → |x| ≤ ε → ∀ σ : ℝ, σ ≤ 1 / ((p : ℝ) + 1) →
      model (example_4_1_f p q) p x σ (example_4_1_step p q x) <
        model (example_4_1_f p q) p x σ x := by
  obtain ⟨ε₀, hε₀, hε₀1, hhalf⟩ := exists_rpow_le_half (example_4_1_one_lt_order hq hqp)
  set K : ℝ := 2 ^ (p + 1) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min ε₀ (1 / (4 * (1 + K))), by positivity, fun x hx hxε σ hσ => ?_⟩
  set y := example_4_1_step p q x
  have ha : 0 < |x| := abs_pos.2 hx
  have ha1 : |x| ≤ 1 := (hxε.trans (min_le_left _ _)).trans hε₀1
  have haK : |x| ≤ 1 / (4 * (1 + K)) := hxε.trans (min_le_right _ _)
  have hb : |y| ≤ |x| / 2 := by
    rw [abs_example_4_1_step hx]
    exact hhalf _ ha.le (hxε.trans (min_le_left _ _))
  have hb0 : 0 ≤ |y| := abs_nonneg _
  have hd : |y - x| = |y| + |x| := abs_example_4_1_step_sub hx
  rw [model_self, model, example_4_1_taylorExpansion hqp, Real.norm_eq_abs,
    example_4_1_f_apply, example_4_1_f_apply]
  simp only [div_eq_mul_inv]
  set u : ℝ := (q : ℝ)⁻¹
  set v : ℝ := ((p : ℝ) + 1)⁻¹
  have hu : 0 < u := inv_pos.2 (by exact_mod_cast (show 0 < q by omega))
  have hv : 0 < v := by positivity
  have hvu : v ≤ u := inv_anti₀ (by exact_mod_cast (show 0 < q by omega))
    (by exact_mod_cast (show q ≤ p + 1 by omega))
  rw [one_div] at hσ
  have hA : 0 < |x| ^ q := by positivity
  have F1 : x ^ q = |x| ^ q := (hq2.pow_abs x).symm
  have F1' : y ^ q = |y| ^ q := (hq2.pow_abs y).symm
  have F2 : -(|x| ^ (p + 1)) ≤ x ^ (p + 1) := by rw [← abs_pow]; exact neg_abs_le _
  have F3 : y ^ (p + 1) ≤ |y| ^ (p + 1) := by rw [← abs_pow]; exact le_abs_self _
  have F4 : -(y - x) ^ (p + 1) ≤ |y - x| ^ (p + 1) := by
    rw [← abs_pow]; exact neg_le_abs _
  have hD0 : 0 ≤ |y - x| ^ (p + 1) := by positivity
  have F5 : σ * |y - x| ^ (p + 1) ≤ v * |y - x| ^ (p + 1) :=
    mul_le_mul_of_nonneg_right hσ hD0
  have F6 : |y - x| ^ (p + 1) ≤ K * |x| ^ (p + 1) := by
    rw [hK, ← mul_pow, hd]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have F7 : |y| ^ q ≤ |x| ^ q / 4 := by
    calc |y| ^ q ≤ (|x| / 2) ^ q := pow_le_pow_left₀ hb0 hb _
      _ = |x| ^ q / 2 ^ q := div_pow _ _ _
      _ ≤ |x| ^ q / 4 := by
        gcongr
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  have F8 : |y| ^ (p + 1) ≤ |x| ^ (p + 1) :=
    pow_le_pow_left₀ hb0 (by linarith) _
  have F9 : |x| ^ (p + 1) ≤ |x| * |x| ^ q := by
    rw [show p + 1 = (p + 1 - q) + q by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one ha.le ha1 (by omega)) hA.le
  have F10 : (1 + K) * |x| ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at haK
    linarith
  have G : (1 + K) * |x| ^ (p + 1) ≤ |x| ^ q / 4 := by
    calc (1 + K) * |x| ^ (p + 1) ≤ (1 + K) * (|x| * |x| ^ q) :=
          mul_le_mul_of_nonneg_left F9 (by positivity)
      _ = ((1 + K) * |x|) * |x| ^ q := by ring
      _ ≤ 1 / 4 * |x| ^ q := mul_le_mul_of_nonneg_right F10 hA.le
      _ = |x| ^ q / 4 := by ring
  rw [F1, F1']
  nlinarith [mul_le_mul_of_nonneg_right F2 hv.le, mul_le_mul_of_nonneg_right F3 hv.le,
    mul_le_mul_of_nonneg_right F4 hv.le, mul_le_mul_of_nonneg_right F6 hv.le,
    mul_le_mul_of_nonneg_right F7 hu.le, mul_le_mul_of_nonneg_right F8 hv.le,
    mul_le_mul_of_nonneg_right G hv.le, mul_le_mul_of_nonneg_left hvu hA.le, mul_pos hA hu]

/-- **Example 4.1** of [welzel2025local], the approximate minimizers. Let $q \ge 2$ be even and
$p \ge q$. There is $\varepsilon > 0$ such that for every $x \ne 0$ with $|x| \le \varepsilon$ and
every $0 \le \sigma \le \frac{1}{p+1}$, the point $y = -|x|^{p/(q-1)} x/|x|$ is an approximate
minimizer (2.1) of $m_{x,\sigma}$ with $\theta = 3$:
$$m_{x,\sigma}(y) < m_{x,\sigma}(x), \qquad |m_{x,\sigma}'(y)| \le (2 + (p+1)\sigma)|y - x|^p
\le 3|y - x|^p.$$ -/
theorem example_4_1_isApproximateMinimizer (hq : 2 ≤ q) (hqp : q ≤ p) (hq2 : Even q) :
    ∃ ε > 0, ∀ x : ℝ, x ≠ 0 → |x| ≤ ε → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / ((p : ℝ) + 1) →
      IsApproximateMinimizer (example_4_1_f p q) p 3 x σ (example_4_1_step p q x) := by
  obtain ⟨ε, hε, h⟩ := example_4_1_model_step_lt hq hqp hq2
  refine ⟨ε, hε, fun x hx hxε σ hσ0 hσ => ⟨h x hx hxε σ hσ, ?_⟩⟩
  refine (example_4_1_norm_fderiv_model_le hq hqp hx hσ0).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [le_div_iff₀ (by positivity)] at hσ
  linarith

/-! ### Example 4.1: the run and its order of convergence -/

/-- For $2 \le q \le p$ and $|x| \le \frac12$, the derivative of the function of Example 4.1
satisfies $\frac12|x|^{q-1} \le |f'(x)| \le \frac32|x|^{q-1}$. -/
theorem example_4_1_abs_deriv_bounds (hq : 2 ≤ q) (hqp : q ≤ p) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    1 / 2 * |x| ^ (((q - 1 : ℕ) : ℝ)) ≤ |deriv (example_4_1_f p q) x - 0| ∧
      |deriv (example_4_1_f p q) x - 0| ≤ 3 / 2 * |x| ^ (((q - 1 : ℕ) : ℝ)) := by
  have h : deriv (example_4_1_f p q) x - 0 = x ^ (q - 1) * (1 + x ^ (p - q + 1)) := by
    rw [deriv_example_4_1_f (by omega), sub_zero, mul_add, mul_one, ← pow_add]
    congr 2
    omega
  have ht : |x ^ (p - q + 1)| ≤ 1 / 2 := by
    rw [abs_pow]
    exact (pow_le_of_le_one (abs_nonneg x) (by linarith) (by omega)).trans hx
  rw [h, Real.rpow_natCast, ← abs_pow]
  simpa using abs_mul_add_bounds (a := x ^ (q - 1)) one_pos (by simpa using ht)

/-- For $2 \le q \le p$ and $|x| \le \frac12$, the function of Example 4.1 satisfies
$\frac{1}{2q}|x|^q \le |f(x) - f(0)| \le \frac{3}{2q}|x|^q$. -/
theorem example_4_1_abs_bounds (hq : 2 ≤ q) (hqp : q ≤ p) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    1 / (2 * q) * |x| ^ (q : ℝ) ≤ |example_4_1_f p q x - example_4_1_f p q 0| ∧
      |example_4_1_f p q x - example_4_1_f p q 0| ≤ 3 / (2 * q) * |x| ^ (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp1 : (q : ℝ) ≤ p + 1 := by exact_mod_cast (show q ≤ p + 1 by omega)
  have h : example_4_1_f p q x - example_4_1_f p q 0 =
      x ^ q * (1 / q + x ^ (p + 1 - q) / ((p : ℝ) + 1)) := by
    rw [example_4_1_f_zero (by omega), sub_zero, example_4_1_f_apply, mul_add, mul_div_assoc',
      mul_div_assoc', ← pow_add, Nat.add_sub_cancel' (by omega)]
    ring
  have ht : |x ^ (p + 1 - q) / ((p : ℝ) + 1)| ≤ 1 / q / 2 := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < p + 1), div_le_iff₀ (by positivity)]
    have h1 : |x| ^ (p + 1 - q) ≤ 1 / 2 :=
      (pow_le_of_le_one (abs_nonneg x) (by linarith) (by omega)).trans hx
    have h2 : (1 : ℝ) ≤ 1 / q / 2 * (p + 1) * 2 := by
      have : 1 / (q : ℝ) / 2 * (p + 1) * 2 = (p + 1) / q := by field_simp
      rw [this, le_div_iff₀ hq0]
      linarith
    linarith
  rw [h, Real.rpow_natCast, ← abs_pow]
  have := abs_mul_add_bounds (a := x ^ q) (by positivity : (0 : ℝ) < 1 / q) ht
  constructor
  · convert this.1 using 2; ring
  · convert this.2 using 2; ring

/-- **Example 4.1** of [welzel2025local], the conclusion. Let $q \ge 2$ be even, $p \ge q$,
$r = \frac{p}{q-1}$ and $f(x) = \frac1q x^q + \frac{1}{p+1}x^{p+1}$. Let the parameters of
Algorithm 2.1 have $\theta = 3$, and let $0 < \sigma_0 < \frac{1}{p+1}$. There is
$\varepsilon > 0$ such that for every sequence $(x_k)$ with $0 < |x_0| \le \varepsilon$ and
$$x_{k+1} = -|x_k|^{r} \frac{x_k}{|x_k|},$$
the iterates $x_k$, the tentative iterates $y_k = x_{k+1}$ and the weights
$\sigma_k = \gamma_1^k \sigma_0$ form a run of Algorithm 2.1 with approximate minimizers in which
every iteration is very successful ($\rho_k \ge \eta_2$); moreover $|x_k| = |x_0|^{r^k}$, the signs
of $x_k$ alternate, and each of $x_k \to 0$, $f'(x_k) \to 0$ and $f(x_k) \to f(0)$ converges with
Q-order $r$ and with no Q-order $r' > r$.

**Reading.** The tentative iterates satisfy (2.1) but are not local minimizers of $m_k$, so the run
is one of `WelzelLiuHauserCartis.algorithm_2_1_approx`, not of
`WelzelLiuHauserCartis.algorithm_2_1`. "The other parameters arbitrarily" is read as: any
$\eta_1 \le \eta_2$, $\gamma_1$, $\gamma_2$, and $0 < \sigma_0 < \frac{1}{p+1}$. "Not higher" is
read as: no Q-order $r' > r$ in the sense of `ConvergesWithOrder`.

The run is `WelzelLiuHauserCartis.algorithm_2_1_approx` with the sequences `xs`,
`fun k => xs (k + 1)` and `fun k => P.γ₁ ^ k * σ₀`. That every iteration is very successful
follows from Lemma 3.11, used as `Optimization.exists_radii_isLocalMin_regularizedModel`. -/
theorem example_4_1 (hq : 2 ≤ q) (hqp : q ≤ p) (hq2 : Even q) (P : Parameters) (hθ : P.θ = 3)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀p : σ₀ < 1 / ((p : ℝ) + 1)) :
    ∃ ε > 0, ∀ xs : ℕ → ℝ, xs 0 ≠ 0 → |xs 0| ≤ ε →
      (∀ k, xs (k + 1) = example_4_1_step p q (xs k)) →
      algorithm_2_1_approx (example_4_1_f p q) p P σ₀ xs (fun k => xs (k + 1))
          (fun k => P.γ₁ ^ k * σ₀) ∧
        (∀ k, P.η₂ ≤ ratio (example_4_1_f p q) p (xs k) (xs (k + 1))) ∧
        (∀ k, |xs k| = |xs 0| ^ (((p : ℝ) / ((q : ℝ) - 1)) ^ k)) ∧
        (∀ k, xs (k + 1) * xs k < 0) ∧
        (ConvergesWithOrder xs 0 ((p : ℝ) / ((q : ℝ) - 1)) ∧
          ∀ r' > (p : ℝ) / ((q : ℝ) - 1), ¬ ConvergesWithOrder xs 0 r') ∧
        (ConvergesWithOrder (fun k => deriv (example_4_1_f p q) (xs k)) 0
            ((p : ℝ) / ((q : ℝ) - 1)) ∧
          ∀ r' > (p : ℝ) / ((q : ℝ) - 1),
            ¬ ConvergesWithOrder (fun k => deriv (example_4_1_f p q) (xs k)) 0 r') ∧
        (ConvergesWithOrder (fun k => example_4_1_f p q (xs k)) (example_4_1_f p q 0)
            ((p : ℝ) / ((q : ℝ) - 1)) ∧
          ∀ r' > (p : ℝ) / ((q : ℝ) - 1),
            ¬ ConvergesWithOrder (fun k => example_4_1_f p q (xs k)) (example_4_1_f p q 0) r') := by
  set r : ℝ := (p : ℝ) / ((q : ℝ) - 1) with hr_def
  set f := example_4_1_f p q
  have hr1 : 1 < r := example_4_1_one_lt_order hq hqp
  have hr0 : 0 < r := by linarith
  have hqp' : (q : ℝ) - 1 < p := by
    have : (q : ℝ) ≤ p := by exact_mod_cast hqp
    linarith
  obtain ⟨ε₁, hε₁, hAM⟩ := example_4_1_isApproximateMinimizer hq hqp hq2
  obtain ⟨ε₀, hε₀, -, hhalf⟩ := exists_rpow_le_half hr1
  have hdef2 := example_4_1_definition_2_1 hq hqp
  have hdef3 := example_4_1_definition_3_1 hq hqp hq2
  obtain ⟨rx, ry, hrx, hrxy, -, hloc⟩ :=
    Optimization.exists_radii_isLocalMin_regularizedModel hdef2.contDiff (by omega)
      hdef2.lipschitz hdef3.isUniformConvexMinOn hdef3.radius_pos hqp' (θ := 3) (η := P.η₂)
      (by norm_num) P.η₂_lt_one
  refine ⟨min (min ε₁ ε₀) (min rx (1 / 2)), by positivity, fun xs h0 hε hxs => ?_⟩
  set ε := min (min ε₁ ε₀) (min rx (1 / 2))
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hεrx : ε ≤ rx := (min_le_right _ _).trans (min_le_left _ _)
  have hεhalf : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hinv : ∀ k, xs k ≠ 0 ∧ |xs k| ≤ ε := by
    intro k
    induction k with
    | zero => exact ⟨h0, hε⟩
    | succ k ih =>
      rw [hxs]
      refine ⟨fun h => (example_4_1_step_mul_neg (p := p) (q := q) ih.1).ne ?_, ?_⟩
      · rw [h, zero_mul]
      · rw [abs_example_4_1_step ih.1]
        exact (hhalf _ (abs_nonneg _) (ih.2.trans hεε₀)).trans
          (by linarith [ih.2, abs_nonneg (xs k)])
  have habs : ∀ k, |xs (k + 1)| = |xs k| ^ r := fun k => by
    rw [hxs, abs_example_4_1_step (hinv k).1]
  have hhalf' : ∀ k, |xs (k + 1)| ≤ |xs k| / 2 := fun k => by
    rw [habs]
    exact hhalf _ (abs_nonneg _) ((hinv k).2.trans hεε₀)
  have hσ0 : ∀ k, 0 ≤ P.γ₁ ^ k * σ₀ := fun k => by
    have := P.γ₁_pos
    positivity
  have hσle : ∀ k, P.γ₁ ^ k * σ₀ ≤ 1 / ((p : ℝ) + 1) := fun k =>
    (mul_le_of_le_one_left hσ₀.le (pow_le_one₀ P.γ₁_pos.le P.γ₁_le_one)).trans hσ₀p.le
  have hAMk : ∀ k, IsApproximateMinimizer f p P.θ (xs k) (P.γ₁ ^ k * σ₀) (xs (k + 1)) :=
    fun k => by
      rw [hθ, hxs]
      exact hAM _ (hinv k).1 ((hinv k).2.trans hεε₁) _ (hσ0 k) (hσle k)
  have hsucc : ∀ k, P.η₂ ≤ ratio f p (xs k) (xs (k + 1)) := fun k => by
    rw [ratio_eq_reductionRatio]
    have hstep := isApproximateMinimizer_iff.1 (hAMk k)
    rw [hθ] at hstep
    refine (hloc (xs k) ?_ _ (mul_nonneg (by positivity) (hσ0 k))).2 _ hstep ?_
    · rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (hinv k).2.trans hεrx
    · rw [add_sub_cancel, mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      linarith [hhalf' k, (hinv k).2, abs_nonneg (xs k)]
  have hderiv : ∀ k, 1 / 2 * |xs k| ^ (((q - 1 : ℕ) : ℝ)) ≤ |deriv f (xs k) - 0| ∧
      |deriv f (xs k) - 0| ≤ 3 / 2 * |xs k| ^ (((q - 1 : ℕ) : ℝ)) := fun k =>
    example_4_1_abs_deriv_bounds hq hqp ((hinv k).2.trans hεhalf)
  have hpos : ∀ k, 0 < |xs k| ^ (((q - 1 : ℕ) : ℝ)) := fun k =>
    Real.rpow_pos_of_pos (abs_pos.2 (hinv k).1) _
  refine ⟨⟨hσ₀, by simp, fun k h => ?_, hAMk, fun k _ => ⟨rfl, by ring⟩,
    fun k _ h2 => absurd (hsucc k) (not_le.2 h2),
    fun k h => absurd ((hsucc k).trans' P.η₁_le_η₂) (not_le.2 h)⟩, hsucc, fun k => ?_,
    fun k => by rw [hxs]; exact example_4_1_step_mul_neg (hinv k).1, ?_⟩
  · have h1 : deriv f (xs k) = 0 := by rw [← fderiv_apply_one_eq_deriv, h]; rfl
    have := (hderiv k).1
    rw [h1, sub_zero, abs_zero] at this
    linarith [hpos k]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [habs, ih, ← Real.rpow_mul (abs_nonneg _), pow_succ]
  have htend : Tendsto xs atTop (𝓝 0) :=
    tendsto_of_eventually_norm_sub_succ_le (C := 1 / 2) (by norm_num)
      (Eventually.of_forall fun k => by
        simpa [Real.norm_eq_abs, div_eq_inv_mul] using hhalf' k)
  have hx0 : ∀ k, xs k ≠ 0 := fun k => (hinv k).1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨convergesWithOrder_of_abs_sub_comparable (m := 1) (c₁ := 1) (c₂ := 1) hr0 one_pos
      one_pos one_pos htend hx0 habs (Eventually.of_forall fun k => by simp),
    convergesWithOrder_of_abs_sub_comparable hr0 (by exact_mod_cast (show 0 < q - 1 by omega))
      (by norm_num) (by norm_num) htend hx0 habs (Eventually.of_forall hderiv),
    convergesWithOrder_of_abs_sub_comparable hr0 (by positivity) (by positivity) (by positivity)
      htend hx0 habs
      (Eventually.of_forall fun k => example_4_1_abs_bounds hq hqp ((hinv k).2.trans hεhalf))⟩

end Example41

/-! ### Section 4.2: unsuccessful iterations -/

section Unsuccessful

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {p : ℕ}
  {L q : ℝ} {xs : E}

/-- The point $y$ is a global minimizer of the model $m_{x,\sigma}$ if and only if the step $y - x$
is a global minimizer of the backbone model `Optimization.regularizedModel` with weight
$(p+1)!\,\sigma$. -/
theorem isMinOn_model_iff {x : E} {σ : ℝ} {y : E} :
    IsMinOn (model f p x σ) univ y ↔
      IsMinOn (Optimization.regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ)) univ
        (y - x) := by
  have : model f p x σ = fun z =>
      Optimization.regularizedModel (ftaylorSeries ℝ f x) p ((p + 1)! * σ) (z - x) :=
    funext fun z => model_eq_regularizedModel
  rw [this, isMinOn_univ_comp_sub_iff]

/-- The point $x_*$ is a global minimizer of the Taylor expansion $t^p_{x_*}$ if and only if $0$ is
a global minimizer of the Taylor polynomial $s \mapsto T_{f,p}(x_*, s)$. -/
theorem isMinOn_taylorExpansion_iff :
    IsMinOn (taylorExpansion f p xs) univ xs ↔ IsMinOn (taylorPolynomial f p xs) univ 0 := by
  have : taylorExpansion f p xs = fun z => taylorPolynomial f p xs (z - xs) := rfl
  rw [this, isMinOn_univ_comp_sub_iff, sub_self]

/-- **Lemma 4.2** of [welzel2025local]. Let $E$ be a finite-dimensional real inner product space and
let $f : E \to \mathbb{R}$ satisfy Definition 2.1 with constant $L$. For every $x \in E$ and
$r > 0$ there is $C_{x,r} > 0$ such that for all $\sigma \ge 0$, all $x' \in B(x, r)$ and all
$y \notin B(x, 2r)$:
$$\begin{aligned}
|m_{x,\sigma}(y) - m_{x',\sigma}(y)| &\le (C_{x,r} + 2^p(p+1)\sigma)\|x - x'\|\,\|y - x\|^p,
&\text{(4.2a)}\\
|m_{x,\sigma}(y) - m_{x',\sigma}(y)| &\le (C_{x,r} + 2^p(p+1)\sigma)\|x - x'\|\,\|y - x'\|^p.
&\text{(4.2b)}
\end{aligned}$$

The balls are closed. The proof specializes `Optimization.abs_regularizedModel_sub_le`, whose
weight $\sigma' = (p+1)!\,\sigma$ turns $2^p\sigma'/p!$ into $2^p(p+1)\sigma$. -/
theorem lemma_4_2 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f) (x : E) {r : ℝ}
    (hr : 0 < r) :
    ∃ C > 0, ∀ σ : ℝ, 0 ≤ σ → ∀ x' ∈ closedBall x r, ∀ y ∉ closedBall x (2 * r),
      |model f p x σ y - model f p x' σ y| ≤
          (C + 2 ^ p * (p + 1) * σ) * ‖x - x'‖ * ‖y - x‖ ^ p ∧
        |model f p x σ y - model f p x' σ y| ≤
          (C + 2 ^ p * (p + 1) * σ) * ‖x - x'‖ * ‖y - x'‖ ^ p := by
  obtain ⟨C, hC, h⟩ := Optimization.abs_regularizedModel_sub_le hf.contDiff hf.lipschitz x hr
  refine ⟨C + 1, by positivity, fun σ hσ x' hx' y hy => ?_⟩
  rw [mem_closedBall, not_le, dist_eq_norm] at hy
  obtain ⟨h1, h2⟩ := h ((p + 1)! * σ) (by positivity) x' hx' y hy
  have hc : (2 : ℝ) ^ p * ((p + 1)! * σ) / p ! = 2 ^ p * (p + 1) * σ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [hc] at h1 h2
  rw [model_eq_regularizedModel, model_eq_regularizedModel]
  constructor
  · refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (by positivity))
    linarith
  · refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (by positivity))
    linarith

/-- The threshold of the proof of **Theorem 4.3** of [welzel2025local]:
$$\sigma_* = \inf\{\sigma > 0 \mid \min_{y} m_{x_*,\sigma}(y) = f(x_*)\}.$$
Since $m_{x_*,\sigma}(x_*) = f(x_*)$, the condition $\min_y m_{x_*,\sigma}(y) = f(x_*)$ is
$f(x_*) \le m_{x_*,\sigma}(y)$ for all $y$, which is the form used here. The infimum is
`sInf`, which is $0$ for an empty or unbounded-below set; under the hypotheses of
`WelzelLiuHauserCartis.theorem_4_3` the set is nonempty and $\sigma_* > 0$. -/
noncomputable def sigmaStar (f : E → ℝ) (p : ℕ) (xs : E) : ℝ :=
  sInf {σ : ℝ | 0 < σ ∧ ∀ y, f xs ≤ model f p xs σ y}

/-- The threshold $\sigma_*$ of Theorem 4.3 is the backbone threshold
`Optimization.regularizationThreshold f p xs`, which uses the weight $(p+1)!\,\sigma$, divided by
$(p+1)!$. -/
theorem sigmaStar_eq (f : E → ℝ) (p : ℕ) (xs : E) :
    sigmaStar f p xs = Optimization.regularizationThreshold f p xs / (p + 1)! := by
  have hc : (0 : ℝ) < (p + 1)! := by positivity
  have hset : {σ : ℝ | 0 < σ ∧ ∀ s, f xs ≤
      Optimization.regularizedModel (ftaylorSeries ℝ f xs) p σ s} =
      ((p + 1)! : ℝ) • {σ : ℝ | 0 < σ ∧ ∀ y, f xs ≤ model f p xs σ y} := by
    ext σ
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_ofPred_eq, mem_ofPred_eq, smul_eq_mul]
    simp only [model_eq_regularizedModel, mul_inv_cancel_left₀ hc.ne']
    refine and_congr (mul_pos_iff_of_pos_left (inv_pos.2 hc)).symm ⟨fun h y => h _, fun h s => ?_⟩
    simpa using h (s + xs)
  rw [Optimization.regularizationThreshold, hset, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul,
    mul_div_cancel_left₀ _ hc.ne', sigmaStar]

/-- **Theorem 4.3** of [welzel2025local]. Let $E$ be a finite-dimensional real inner product space,
$f : E \to \mathbb{R}$ satisfy Definition 2.1 with constant $L$, $x_* \in M^q(f)$ and
$p > q - 1$. Assume that $x_*$ is a global minimizer of $f$ but not a global minimizer of the
Taylor expansion $t^p_{x_*}$, and let $\eta \in (0, 1)$. Then $\sigma_* > 0$ for the threshold
$\sigma_*$ of `WelzelLiuHauserCartis.sigmaStar`, and for every $\varepsilon > 0$ there is
$r_\varepsilon > 0$ such that for every $x_k \in B(x_*, r_\varepsilon)$ with $x_k \ne x_*$, every
$\sigma_k > 0$ and every global minimizer $y_k$ of $m_k = m_{x_k,\sigma_k}$:
if $\sigma_k < \sigma_* - \varepsilon$ then $\rho_k < \eta$ (the iteration is unsuccessful), and
if $\sigma_k > \sigma_* + \varepsilon$ then $\rho_k \ge \eta$ (it is successful).

**Reading.** "$y_k$ is the global minimizer of $m_k$" is read as "$y_k$ is any global minimizer of
$m_k$". The case $x_k = x_*$ is excluded, as by the standing assumption $\nabla f(x_k) \ne 0$ of
the algorithm.

The value $\sigma_*$ is a function of $f$, $p$ and $x_*$ only, so it depends on neither $\eta$ nor
$\gamma_1, \gamma_2$. The ball is closed and $\rho_k$ is `WelzelLiuHauserCartis.ratio`. The proof
specializes `Optimization.exists_radius_reductionRatio_of_regularizationThreshold` through
`WelzelLiuHauserCartis.sigmaStar_eq`. -/
theorem theorem_4_3 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f) (hxs : xs ∈ Mq f q)
    (hqp : q - 1 < p) (hmin : IsMinOn f univ xs)
    (hT : ¬ IsMinOn (taylorExpansion f p xs) univ xs) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    0 < sigmaStar f p xs ∧ ∀ ε > 0, ∃ r > 0, ∀ x ∈ closedBall xs r, x ≠ xs → ∀ σ : ℝ, 0 < σ →
      ∀ y : E, IsMinOn (model f p x σ) univ y →
        (σ < sigmaStar f p xs - ε → ratio f p x y < η) ∧
          (sigmaStar f p xs + ε < σ → η ≤ ratio f p x y) := by
  obtain ⟨μ, rq, hd⟩ := hxs
  rw [isMinOn_taylorExpansion_iff] at hT
  have hc : (0 : ℝ) < (p + 1)! := by positivity
  have hp : 1 ≤ p := by have := hf.two_le; omega
  refine ⟨by
    rw [sigmaStar_eq]
    exact div_pos (Optimization.regularizationThreshold_spec hf.contDiff hf.lipschitz hmin hT).1
      hc, fun ε hε => ?_⟩
  obtain ⟨r, hr, h⟩ := Optimization.exists_radius_reductionRatio_of_regularizationThreshold
    hf.contDiff hp hf.lipschitz hd.isUniformConvexMinOn hd.radius_pos hqp hmin hT hη0 hη1
    (ε := (p + 1)! * ε) (by positivity)
  refine ⟨r / 2, by positivity, fun x hx hne σ hσ y hy => ?_⟩
  obtain ⟨h1, h2⟩ := h x (closedBall_subset_ball (half_lt_self hr) hx) hne ((p + 1)! * σ)
    (by positivity) (y - x) (isMinOn_model_iff.1 hy)
  rw [ratio_eq_reductionRatio, sigmaStar_eq]
  refine ⟨fun hlt => h1 ?_, fun hlt => h2 ?_⟩
  · have := mul_lt_mul_of_pos_left hlt hc
    rwa [mul_sub, mul_div_cancel₀ _ hc.ne'] at this
  · have := mul_lt_mul_of_pos_left hlt hc
    rwa [mul_add, mul_div_cancel₀ _ hc.ne'] at this

/-- **Theorem 4.4** of [welzel2025local], with the corrected hypothesis on $\sigma_0$. Let $E$ be a
finite-dimensional real inner product space, $f : E \to \mathbb{R}$ satisfy Definition 2.1 with
constant $L$, $x_* \in M^q(f)$ and $p > q - 1$. Assume that $x_*$ is a global minimizer of $f$ but
not of $t^p_{x_*}$. Let the parameters of Algorithm 2.1 have $\eta_1 = \eta_2$ and
$\gamma_1 = \gamma_2^{-a/b}$ with $a, b \in \mathbb{N}$, $b > 0$, and let $\sigma_0 > 0$ satisfy
$\gamma_2^{c/b}\sigma_0 \ne \sigma_*$ for every $c \in \mathbb{Z}$. Then there is $\delta > 0$ such
that every run $(x_k, y_k, \sigma_k)$ of Algorithm 2.1 with approximate minimizers, initial weight
$\sigma_0$ and $\|x_0 - x_*\| \le \delta$ in which every $y_k$ is a global minimizer of $m_k$ has
an index $K$ such that for all $k \ge K$:
$$\sigma_{k+a+b} = \sigma_k,$$
and exactly $a$ of the iterations $k, \dots, k + a + b - 1$ are unsuccessful ($\rho_j < \eta_1$).
So $\sigma_k$ eventually cycles through finitely many values, with $a$ unsuccessful iterations
for every $b$ successful ones, and the ratio of unsuccessful to successful iterations is
$\alpha = a/b$.

**Correction.** The source assumes only $\sigma_0 \ne \sigma_*$. Its proof chooses
$0 < \varepsilon < \min_{c \in \mathbb{Z}} |\gamma_2^{c/b}\sigma_0 - \sigma_*|$, which needs
$\gamma_2^{c/b}\sigma_0 \ne \sigma_*$ for all $c$: with $\sigma_k = \gamma_2^{c_k/b}\sigma_0$
equal to $\sigma_*$, Theorem 4.3 says nothing about the iteration. So the printed proof does not
establish the printed form. No counterexample to it is known: every cycle of the weights has $a$
unsuccessful iterations for every $b$ successful ones, since $c_k$ returns to its value, so the
printed conclusion could fail only if the outcomes at $\sigma_k = \sigma_*$ kept the weights
from becoming periodic.

**Generalization.** The integers $a$ and $b$ in $\alpha = a/b$ need not be coprime; the period
is $a + b$ (a multiple of the minimal period).

**Reading.** "$x_0$ close enough to $x_*$" is: there is $\delta > 0$, depending on the data and on
$\sigma_0$, such that the conclusion holds for every run with $\|x_0 - x_*\| \le \delta$. The
thresholds satisfy $\eta_1 = \eta_2$, the standing assumption of Section 3.

The run is `WelzelLiuHauserCartis.algorithm_2_1_approx`. The proof specializes
`Optimization.IsFirstOrderARpRun.eventually_periodic_sigma` through
`WelzelLiuHauserCartis.algorithm_2_1_approx.isFirstOrderARpRun`. -/
theorem theorem_4_4 [FiniteDimensional ℝ E] (hf : definition_2_1 p L f) (hxs : xs ∈ Mq f q)
    (hqp : q - 1 < p) (hmin : IsMinOn f univ xs)
    (hT : ¬ IsMinOn (taylorExpansion f p xs) univ xs) (P : Parameters) (hη : P.η₁ = P.η₂)
    {a b : ℕ} (hb : 0 < b) (hγ : P.γ₁ = P.γ₂ ^ (-(a : ℝ) / b)) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hσ₀' : ∀ c : ℤ, P.γ₂ ^ ((c : ℝ) / b) * σ₀ ≠ sigmaStar f p xs) :
    ∃ δ > 0, ∀ (x y : ℕ → E) (σ : ℕ → ℝ), algorithm_2_1_approx f p P σ₀ x y σ →
      ‖x 0 - xs‖ ≤ δ → (∀ k, IsMinOn (model f p (x k) (σ k)) univ (y k)) →
      ∃ K, ∀ k ≥ K, σ (k + a + b) = σ k ∧
        ((Finset.Ico k (k + a + b)).filter (fun j => ratio f p (x j) (y j) < P.η₁)).card = a := by
  obtain ⟨μ, rq, hd⟩ := hxs
  rw [isMinOn_taylorExpansion_iff] at hT
  have hc : (0 : ℝ) < (p + 1)! := by positivity
  have hp : 1 ≤ p := by have := hf.two_le; omega
  have hσ' : ∀ c : ℤ, (P.toARParams p σ₀ hσ₀).γ₂ ^ ((c : ℝ) / b) * (P.toARParams p σ₀ hσ₀).σ₀ ≠
      Optimization.regularizationThreshold f p xs := fun c h => by
    refine hσ₀' c ?_
    rw [sigmaStar_eq, eq_div_iff hc.ne', ← h]
    simp only [Parameters.toARParams]
    ring
  obtain ⟨δ, hδ, H⟩ := Optimization.IsFirstOrderARpRun.eventually_periodic_sigma hf.contDiff hp
    hf.lipschitz hd.isUniformConvexMinOn hd.radius_pos hqp hmin hT hb P.θ
    (P.toARParams p σ₀ hσ₀) hγ hσ'
  refine ⟨δ, hδ, fun x y σ hrun hx0 hmin' => ?_⟩
  have hρ : ∀ k, Optimization.taylorRatio f p x (fun k => y k - x k) k = ratio f p (x k) (y k) :=
    fun k => by rw [Optimization.taylorRatio_def, ratio_eq_reductionRatio]
  have hupd : ∀ k, (p + 1)! * σ (k + 1) =
      if (P.toARParams p σ₀ hσ₀).η₁ ≤ Optimization.taylorRatio f p x (fun k => y k - x k) k then
        (P.toARParams p σ₀ hσ₀).γ₁ * ((p + 1)! * σ k)
      else (P.toARParams p σ₀ hσ₀).γ₂ * ((p + 1)! * σ k) := fun k => by
    simp only [Parameters.toARParams, hρ]
    split_ifs with h
    · rw [(hrun.very_successful k (hη ▸ h)).2]
      ring
    · rw [(hrun.unsuccessful k (not_le.1 h)).2]
      ring
  obtain ⟨K, hK⟩ := H x (fun k => y k - x k) (fun k => (p + 1)! * σ k) hrun.isFirstOrderARpRun
    hx0 hupd fun k => isMinOn_model_iff.1 (hmin' k)
  refine ⟨K, fun k hk => ⟨mul_left_cancel₀ hc.ne' (hK k hk).1, ?_⟩⟩
  refine Eq.trans ?_ (hK k hk).2
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  rw [hρ]
  rfl

end Unsuccessful

end WelzelLiuHauserCartis
