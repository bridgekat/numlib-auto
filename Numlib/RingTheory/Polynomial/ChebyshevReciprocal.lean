/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.RingTheory.Polynomial.Chebyshev`.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.ComputeDegree

/-!
# Polynomial approximation of the reciprocal on an interval

Let $0 < a \le b$, $\kappa = b / a$ and $q = (\sqrt\kappa - 1)/(\sqrt\kappa + 1)$. This module
constructs, for every $n$, a real polynomial $P_n^{[a,b]}$ of degree at most $n$ with
$$\Bigl| \frac1x - P_n^{[a,b]}(x) \Bigr| \le \frac{(\sqrt\kappa + 1)^2}{2b} \, q^{n+1}
  \qquad \text{for all } x \in [a, b].$$
By a classical result of Chebyshev this is the error of best uniform approximation of $1/x$ on
$[a, b]$ by polynomials of degree at most $n$; only the upper bound is proved here. It is the
polynomial ingredient of the decay bound for the inverse of a banded positive definite matrix with
the sharp constant (Proposition 2.1 and Theorem 2.4 of [demko1984decay]).

The construction works on $[-1, 1]$ first. For $0 < q < 1$ put $\sigma = (1 + q^2)/(2q) > 1$, so
that $1 + 2qt + q^2 = 2q(t + \sigma)$. The polynomials $P_n = P_n^{(q)}$ are defined by
$$P_0 = \frac{2q(1 + q^2)}{(1 - q^2)^2}, \qquad P_1 = \frac{2q}{1 - q^2} -
  \Bigl(\frac{2q}{1 - q^2}\Bigr)^2 X, \qquad P_{n+2} = 2q - 2q X P_{n+1} - q^2 P_n.$$
They satisfy the **unit-circle identity**: for $|z| = 1$ and $t = \operatorname{Re} z$,
$$\frac{1}{t + \sigma} = P_n(t) + c_n \operatorname{Re}\Bigl(z^n \frac{z + q}{1 + qz}\Bigr),
  \qquad c_n = -\Bigl(\frac{2q}{1 - q^2}\Bigr)^2 (-q)^n.$$
The Blaschke factor $(z + q)/(1 + qz)$ has modulus $1$ on the unit circle, so the error of $P_n$ on
$[-1, 1]$ is at most $|c_n|$. The affine change of variables $x = \frac{b - a}{2}(t + \sigma)$ with
$\sigma = (b + a)/(b - a)$ carries this bound to $[a, b]$.

## Main definitions

* `Polynomial.Chebyshev.reciprocalApproxUnit`: the polynomial $P_n^{(q)}$ that approximates
  $1/(t + \sigma)$ on $[-1, 1]$.
* `Polynomial.Chebyshev.reciprocalApprox`: the polynomial $P_n^{[a,b]}$ that approximates $1/x$ on
  $[a, b]$.

## Main results

* `Polynomial.Chebyshev.natDegree_reciprocalApprox_le`: $P_n^{[a,b]}$ has degree at most $n$.
* `Polynomial.Chebyshev.inv_add_eq_eval_add_re`: the unit-circle identity.
* `Polynomial.Chebyshev.abs_inv_sub_eval_reciprocalApprox_le`: the uniform error bound on $[a, b]$.
* `Polynomial.Chebyshev.exists_natDegree_le_abs_inv_sub_eval_le`: the existence form of the bound.

## Proof outline

The real parts $u_n = \operatorname{Re}(z^n w)$ of the sequence $z^n w$ satisfy the Chebyshev
recurrence $u_{n+2} = 2t u_{n+1} - u_n$ when $|z| = 1$, because $z + \bar z = 2t$ and
$z \bar z = 1$. The recurrence of $P_n$ is chosen so that the errors $1/(t + \sigma) - P_n(t)$
satisfy the same recurrence after division by $c_n$; the two initial cases are direct computations
of $\operatorname{Re}\frac{z + q}{1 + qz}$ and $\operatorname{Re}\frac{z(z + q)}{1 + qz}$.

## Implementation notes

* Up to the factor $c_n$ and an additive constant, $P_n^{(q)}(t)$ is $\operatorname{Re} Q_n(z)$ for
  the polynomial part $Q_n$ of the partial fraction decomposition of $z^n (z + q)/(1 + qz)$, which
  can be expanded with $\operatorname{Re} z^j = T_j(t)$. The three-term recurrence avoids the
  Chebyshev polynomials $T_j$ altogether.
* For $a \ge b$, `Polynomial.Chebyshev.reciprocalApprox` is the constant $1/a$, which is exact on
  $[a, b] = \{a\}$ when $a = b$.
-/

open Polynomial

namespace Polynomial.Chebyshev

/-! ### The approximation on the unit interval -/

/-- The **approximation of the reciprocal on $[-1, 1]$.** For $q \in \mathbb{R}$, the real
polynomials $P_n = P_n^{(q)}$ are defined by
$$P_0 = \frac{2q(1 + q^2)}{(1 - q^2)^2}, \qquad P_1 = \frac{2q}{1 - q^2} -
  \Bigl(\frac{2q}{1 - q^2}\Bigr)^2 X, \qquad P_{n+2} = 2q - 2q X P_{n+1} - q^2 P_n.$$
For $0 < q < 1$ and $\sigma = (1 + q^2)/(2q)$, $P_n$ approximates $1/(t + \sigma)$ on $[-1, 1]$
with error at most $4q^{n+2}/(1 - q^2)^2$; see `Polynomial.Chebyshev.inv_add_eq_eval_add_re`.

The value at $q = \pm 1$ is that of the formulas with the Lean convention $x / 0 = 0$, and is not
used. -/
noncomputable def reciprocalApproxUnit : ℕ → ℝ → ℝ[X]
  | 0, q => C (2 * q * (1 + q ^ 2) / (1 - q ^ 2) ^ 2)
  | 1, q => C (2 * q / (1 - q ^ 2)) - C ((2 * q / (1 - q ^ 2)) ^ 2) * X
  | n + 2, q => C (2 * q) - C (2 * q) * X * reciprocalApproxUnit (n + 1) q -
      C (q ^ 2) * reciprocalApproxUnit n q

/-- The initial value $P_0^{(q)} = 2q(1 + q^2)/(1 - q^2)^2$. -/
@[simp]
theorem reciprocalApproxUnit_zero (q : ℝ) :
    reciprocalApproxUnit 0 q = C (2 * q * (1 + q ^ 2) / (1 - q ^ 2) ^ 2) := rfl

/-- The initial value $P_1^{(q)} = 2q/(1 - q^2) - (2q/(1 - q^2))^2 X$. -/
@[simp]
theorem reciprocalApproxUnit_one (q : ℝ) :
    reciprocalApproxUnit 1 q = C (2 * q / (1 - q ^ 2)) - C ((2 * q / (1 - q ^ 2)) ^ 2) * X := rfl

/-- The recurrence $P_{n+2}^{(q)} = 2q - 2q X P_{n+1}^{(q)} - q^2 P_n^{(q)}$. -/
theorem reciprocalApproxUnit_add_two (n : ℕ) (q : ℝ) :
    reciprocalApproxUnit (n + 2) q = C (2 * q) - C (2 * q) * X * reciprocalApproxUnit (n + 1) q -
      C (q ^ 2) * reciprocalApproxUnit n q := rfl

/-- The polynomial $P_n^{(q)}$ has degree at most $n$. -/
theorem natDegree_reciprocalApproxUnit_le (n : ℕ) (q : ℝ) :
    (reciprocalApproxUnit n q).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp only [reciprocalApproxUnit_one]; compute_degree
  | more n ih0 ih1 =>
    rw [reciprocalApproxUnit_add_two]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · simp only [natDegree_C, zero_le]
    · refine (natDegree_mul_le (p := C (2 * q) * X)).trans ?_
      have : (C (2 * q) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      omega
    · exact (natDegree_C_mul_le _ _).trans (by omega)

section UnitCircle

variable {q : ℝ} {z : ℂ}

/-- If $|z| = 1$, then $(\operatorname{Re} z)^2 + (\operatorname{Im} z)^2 = 1$. -/
private theorem re_sq_add_im_sq_of_norm_eq_one (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have := Complex.normSq_eq_norm_sq z
  rw [hz, Complex.normSq_apply] at this
  linear_combination this

/-- For $|z| = 1$ and $t = \operatorname{Re} z$: $|1 + qz|^2 = 1 + 2qt + q^2$. -/
private theorem normSq_one_add_mul (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    Complex.normSq (1 + q * z) = 1 + 2 * q * z.re + q ^ 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination q ^ 2 * hz

/-- For $|z| = 1$ and $t = \operatorname{Re} z$: $|z + q|^2 = 1 + 2qt + q^2$. -/
private theorem normSq_add (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    Complex.normSq (z + q) = 1 + 2 * q * z.re + q ^ 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination hz

/-- For $|q| < 1$ and $|z| = 1$: $1 + 2q \operatorname{Re} z + q^2 > 0$. -/
private theorem one_add_pos (hq1 : |q| < 1) (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    0 < 1 + 2 * q * z.re + q ^ 2 := by
  have h1 : |z.re| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg z.im]
  have : |2 * q * z.re| < 1 + q ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg q, abs_nonneg z.re, sq_abs q, sq_nonneg (|q| - 1)]
  linarith [neg_abs_le (2 * q * z.re)]

/-- For $|q| < 1$, $|z| = 1$ and $t = \operatorname{Re} z$:
$\operatorname{Re}\frac{z + q}{1 + qz} = \frac{(1 + q^2) t + 2q}{1 + 2qt + q^2}$. -/
private theorem re_blaschke (hq1 : |q| < 1) (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    ((z + q) / (1 + q * z)).re =
      ((1 + q ^ 2) * z.re + 2 * q) / (1 + 2 * q * z.re + q ^ 2) := by
  have hd := (one_add_pos hq1 hz).ne'
  rw [Complex.div_re, normSq_one_add_mul hz]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [← add_div]
  congr 1
  linear_combination q * hz

/-- For $|z| = 1$ and $t = \operatorname{Re} z$:
$\operatorname{Re}\frac{z(z + q)}{1 + qz} = \frac{2t^2 + 2qt + q^2 - 1}{1 + 2qt + q^2}$. -/
private theorem re_mul_blaschke (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    (z * ((z + q) / (1 + q * z))).re =
      (2 * z.re ^ 2 + 2 * q * z.re + q ^ 2 - 1) / (1 + 2 * q * z.re + q ^ 2) := by
  rw [← mul_div_assoc, Complex.div_re, normSq_one_add_mul hz, ← add_div]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  congr 1
  linear_combination (z.re * q + q ^ 2 - 1) * hz

/-- The real parts $u_n = \operatorname{Re}(z^n w)$ satisfy the Chebyshev recurrence
$u_{n+2} = 2 t u_{n+1} - u_n$ for $|z| = 1$ and $t = \operatorname{Re} z$. -/
private theorem re_pow_add_two_mul (hz : z.re ^ 2 + z.im ^ 2 = 1) (n : ℕ) (w : ℂ) :
    (z ^ (n + 2) * w).re = 2 * z.re * (z ^ (n + 1) * w).re - (z ^ n * w).re := by
  have hconj : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_apply]; norm_cast; linear_combination hz
  have : z ^ (n + 2) * w = (2 * z.re : ℝ) * (z ^ (n + 1) * w) - z ^ n * w := by
    have h2 : ((2 * z.re : ℝ) : ℂ) = z + (starRingEnd ℂ) z := by
      rw [Complex.add_conj]
    rw [h2]
    linear_combination (-(z ^ n * w)) * hconj
  rw [this, Complex.sub_re, Complex.re_ofReal_mul]

/-- For real $q$ and $|z| = 1$, the Blaschke factor $(z + q)/(1 + qz)$ has modulus at most $1$, so
$$\Bigl|\operatorname{Re}\Bigl(z^n \frac{z + q}{1 + qz}\Bigr)\Bigr| \le 1.$$ -/
theorem abs_re_pow_mul_blaschke_le_one (hz : ‖z‖ = 1) (n : ℕ) :
    |(z ^ n * ((z + q) / (1 + q * z))).re| ≤ 1 := by
  have hz2 := re_sq_add_im_sq_of_norm_eq_one hz
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, hz, one_pow, one_mul, norm_div]
  have : ‖z + q‖ = ‖1 + q * z‖ := by
    rw [Complex.norm_def, Complex.norm_def, normSq_add hz2, normSq_one_add_mul hz2]
  rw [this]
  exact div_self_le_one _

end UnitCircle

/-- The **unit-circle identity.** Let $0 < q < 1$, $\sigma = (1 + q^2)/(2q)$, $n \in \mathbb{N}$,
and let $z \in \mathbb{C}$ with $|z| = 1$ and $t = \operatorname{Re} z$. Then
$$\frac{1}{t + \sigma} = P_n^{(q)}(t) + c_n \operatorname{Re}\Bigl(z^n \frac{z + q}{1 + qz}\Bigr),
  \qquad c_n = -\Bigl(\frac{2q}{1 - q^2}\Bigr)^2 (-q)^n.$$

The polynomial $P_n^{(q)}$ is `Polynomial.Chebyshev.reciprocalApproxUnit n q`. The proof is by
induction on $n$, using the Chebyshev recurrence of the real parts on the unit circle. -/
theorem inv_add_eq_eval_add_re {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (z.re + (1 + q ^ 2) / (2 * q))⁻¹ = (reciprocalApproxUnit n q).eval z.re +
      -(2 * q / (1 - q ^ 2)) ^ 2 * (-q) ^ n * (z ^ n * ((z + q) / (1 + q * z))).re := by
  have hz' := re_sq_add_im_sq_of_norm_eq_one hz
  have hq : |q| < 1 := by rwa [abs_of_pos hq0]
  have hd := one_add_pos hq hz'
  have hq2 : 1 - q ^ 2 ≠ 0 := by nlinarith
  have hd' := hd.ne'
  -- `1/(t + σ) = 2q / (1 + 2qt + q²)`
  have hf : (z.re + (1 + q ^ 2) / (2 * q))⁻¹ = 2 * q / (1 + 2 * q * z.re + q ^ 2) := by
    field_simp
    ring
  rw [hf]
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    rw [re_blaschke hq hz']
    simp
    field_simp
    ring
  | one =>
    simp only [pow_one]
    rw [re_mul_blaschke hz']
    simp
    field_simp
    ring
  | more n ih0 ih1 =>
    rw [re_pow_add_two_mul hz', reciprocalApproxUnit_add_two]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    have hF : 2 * q / (1 + 2 * q * z.re + q ^ 2) * (1 + 2 * q * z.re + q ^ 2) = 2 * q := by
      field_simp
    linear_combination (-(q ^ 2)) * ih0 - 2 * q * z.re * ih1 + hF

/-! ### The approximation on an interval -/

/-- The **approximation of the reciprocal on $[a, b]$.** For $a < b$, put $\kappa = b/a$ and
$q = (\sqrt\kappa - 1)/(\sqrt\kappa + 1)$, and define
$$P_n^{[a,b]}(x) = \frac{2}{b - a} \, P_n^{(q)}\Bigl(\frac{2x - (a + b)}{b - a}\Bigr),$$
with $P_n^{(q)}$ = `Polynomial.Chebyshev.reciprocalApproxUnit n q`. For $a \ge b$, $P_n^{[a,b]}$
is the constant $1/a$.

For $0 < a \le b$ it approximates $1/x$ on $[a, b]$ with error at most
$\frac{(\sqrt\kappa + 1)^2}{2b} q^{n+1}$; see
`Polynomial.Chebyshev.abs_inv_sub_eval_reciprocalApprox_le`. -/
noncomputable def reciprocalApprox (n : ℕ) (a b : ℝ) : ℝ[X] :=
  if a < b then
    C (2 / (b - a)) * (reciprocalApproxUnit n ((√(b / a) - 1) / (√(b / a) + 1))).comp
      (C (2 / (b - a)) * X - C ((a + b) / (b - a)))
  else C a⁻¹

/-- For $a < b$, $P_n^{[a,b]}(x) = \frac{2}{b - a} P_n^{(q)}\bigl(\frac{2x - (a + b)}{b - a}\bigr)$
with $q = (\sqrt{b/a} - 1)/(\sqrt{b/a} + 1)$. -/
theorem eval_reciprocalApprox_of_lt (n : ℕ) {a b : ℝ} (hab : a < b) (x : ℝ) :
    (reciprocalApprox n a b).eval x = 2 / (b - a) *
      (reciprocalApproxUnit n ((√(b / a) - 1) / (√(b / a) + 1))).eval
        ((2 * x - (a + b)) / (b - a)) := by
  simp only [reciprocalApprox, hab, ↓reduceIte, eval_mul, eval_C, eval_comp]
  congr 2
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  ring

/-- For $b \le a$, $P_n^{[a,b]}$ is the constant polynomial $1/a$. -/
theorem reciprocalApprox_of_le (n : ℕ) {a b : ℝ} (hba : b ≤ a) :
    reciprocalApprox n a b = C a⁻¹ := by
  simp [reciprocalApprox, not_lt.2 hba]

/-- For all $n \in \mathbb{N}$ and $a, b \in \mathbb{R}$, the polynomial $P_n^{[a,b]}$
(`Polynomial.Chebyshev.reciprocalApprox n a b`) has degree at most $n$. -/
theorem natDegree_reciprocalApprox_le (n : ℕ) (a b : ℝ) :
    (reciprocalApprox n a b).natDegree ≤ n := by
  rcases lt_or_ge a b with hab | hba
  · simp only [reciprocalApprox, hab, ↓reduceIte]
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    have h1 : (C (2 / (b - a)) * X - C ((a + b) / (b - a)) : ℝ[X]).natDegree ≤ 1 := by
      compute_degree
    calc _ ≤ n * 1 := Nat.mul_le_mul (natDegree_reciprocalApproxUnit_le n _) h1
      _ = n := mul_one n
  · simp [reciprocalApprox_of_le n hba]

/-- For $t \in [-1, 1]$, the point $t + i\sqrt{1 - t^2}$ lies on the unit circle. -/
private theorem norm_mk_sqrt {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(⟨t, √(1 - t ^ 2)⟩ : ℂ)‖ = 1 := by
  have h : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt h]
  simp [← sq]

/-- With $b = a s^2$, $s > 1$ and $q = (s - 1)/(s + 1)$, the error constant on $[a, b]$ is
$$\frac{2}{b - a} \Bigl(\frac{2q}{1 - q^2}\Bigr)^2 q^n = \frac{(s + 1)^2}{2b} q^{n+1}.$$ -/
private theorem two_div_mul_sq_mul_pow {a s : ℝ} (ha : 0 < a) (hs : 1 < s) (n : ℕ) :
    2 / (a * s ^ 2 - a) * (2 * ((s - 1) / (s + 1)) / (1 - ((s - 1) / (s + 1)) ^ 2)) ^ 2 *
      ((s - 1) / (s + 1)) ^ n =
        (s + 1) ^ 2 / (2 * (a * s ^ 2)) * ((s - 1) / (s + 1)) ^ (n + 1) := by
  have : s ^ 2 - 1 ≠ 0 := by nlinarith
  have : s ≠ 0 := by positivity
  have : s + 1 ≠ 0 := by positivity
  set q := (s - 1) / (s + 1) with hq
  have hK : 2 / (a * s ^ 2 - a) * (2 * q / (1 - q ^ 2)) ^ 2 =
      (s + 1) ^ 2 / (2 * (a * s ^ 2)) * q := by
    have h1 : a * s ^ 2 - a = a * (s ^ 2 - 1) := by ring
    have h1q : 1 - q ^ 2 = 4 * s / (s + 1) ^ 2 := by rw [hq]; field_simp; ring
    rw [h1, h1q, hq]
    field_simp
    ring
  rw [hK, pow_succ]
  ring

/-- **Uniform approximation of the reciprocal.** Let $0 < a$, $b \in \mathbb{R}$, $\kappa = b/a$,
$q = (\sqrt\kappa - 1)/(\sqrt\kappa + 1)$ and $n \in \mathbb{N}$. Then for every $x \in [a, b]$,
$$\Bigl| \frac1x - P_n^{[a,b]}(x) \Bigr| \le \frac{(\sqrt\kappa + 1)^2}{2b} \, q^{n+1}.$$

The polynomial $P_n^{[a,b]}$ is `Polynomial.Chebyshev.reciprocalApprox n a b`. This is the upper
bound in Chebyshev's formula for the error of best approximation of $1/x$, Proposition 2.1 of
[demko1984decay]. For $a < b$ the proof writes $x = \frac{b - a}{2}(t + \sigma)$ with
$t = \operatorname{Re} z$, $|z| = 1$, and applies `Polynomial.Chebyshev.inv_add_eq_eval_add_re`;
for $a = b$ the error is $0$. -/
theorem abs_inv_sub_eval_reciprocalApprox_le {a b : ℝ} (ha : 0 < a) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    |x⁻¹ - (reciprocalApprox n a b).eval x| ≤
      (√(b / a) + 1) ^ 2 / (2 * b) * ((√(b / a) - 1) / (√(b / a) + 1)) ^ (n + 1) := by
  rcases (hx.1.trans hx.2).lt_or_eq with hab | rfl
  swap
  · have hx : x = a := le_antisymm hx.2 hx.1
    subst hx
    rw [reciprocalApprox_of_le n le_rfl]
    simp [div_self ha.ne']
  rw [eval_reciprocalApprox_of_lt n hab]
  have hs2 : √(b / a) ^ 2 = b / a := Real.sq_sqrt (div_pos (ha.trans hab) ha).le
  have hs1 : 1 < √(b / a) := Real.lt_sqrt_of_sq_lt (by rw [one_pow]; exact (one_lt_div ha).2 hab)
  generalize √(b / a) = s at hs2 hs1 ⊢
  have hb : b = a * s ^ 2 := by rw [hs2]; field_simp
  subst hb
  set q := (s - 1) / (s + 1) with hq
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hba : 0 < a * s ^ 2 - a := by nlinarith
  set t := (2 * x - (a + a * s ^ 2)) / (a * s ^ 2 - a) with ht
  have htI : t ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · rw [ht, le_div_iff₀ hba]; linarith [hx.1]
    · rw [ht, div_le_iff₀ hba]; linarith [hx.2]
  set z : ℂ := ⟨t, √(1 - t ^ 2)⟩ with hz_def
  have hz : ‖z‖ = 1 := norm_mk_sqrt htI
  have key := inv_add_eq_eval_add_re hq0 hq1 n hz
  have hzre : z.re = t := rfl
  rw [hzre] at key
  have hσ : (1 + q ^ 2) / (2 * q) = (a + a * s ^ 2) / (a * s ^ 2 - a) := by
    have : s - 1 ≠ 0 := by linarith
    have : a * s ^ 2 - a ≠ 0 := hba.ne'
    have : s ^ 2 - 1 ≠ 0 := by nlinarith
    rw [hq]
    field_simp
    ring
  have hx' : x⁻¹ = 2 / (a * s ^ 2 - a) * (t + (1 + q ^ 2) / (2 * q))⁻¹ := by
    have hx0 : x ≠ 0 := (ha.trans_le hx.1).ne'
    have : s ^ 2 - 1 ≠ 0 := by nlinarith
    rw [hσ, ht, ← add_div, show 2 * x - (a + a * s ^ 2) + (a + a * s ^ 2) = 2 * x by ring,
      inv_div]
    field_simp
  set u := (z ^ n * ((z + q) / (1 + q * z))).re
  rw [hx', key, show ∀ c p w : ℝ, c * (p + w) - c * p = c * w by intros; ring, abs_mul, abs_mul,
    abs_mul, abs_neg, abs_pow, abs_pow, abs_neg, abs_of_pos hq0, sq_abs,
    abs_of_pos (by positivity), ← two_div_mul_sq_mul_pow ha hs1 n, ← hq]
  calc 2 / (a * s ^ 2 - a) * ((2 * q / (1 - q ^ 2)) ^ 2 * q ^ n * |u|)
      ≤ 2 / (a * s ^ 2 - a) * ((2 * q / (1 - q ^ 2)) ^ 2 * q ^ n * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (abs_re_pow_mul_blaschke_le_one hz n) (by positivity)) (by positivity)
    _ = _ := by ring

/-- Let $0 < a$, $b \in \mathbb{R}$, $\kappa = b/a$, $q = (\sqrt\kappa - 1)/(\sqrt\kappa + 1)$
and $n \in \mathbb{N}$. There is a real polynomial $p$ of degree at most $n$ with
$$\Bigl| \frac1x - p(x) \Bigr| \le \frac{(\sqrt\kappa + 1)^2}{2b} \, q^{n+1}
  \qquad \text{for all } x \in [a, b].$$

For $b < a$ the interval is empty and the statement holds trivially. The polynomial is
`Polynomial.Chebyshev.reciprocalApprox n a b`. -/
theorem exists_natDegree_le_abs_inv_sub_eval_le {a b : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x ∈ Set.Icc a b, |x⁻¹ - p.eval x| ≤
      (√(b / a) + 1) ^ 2 / (2 * b) * ((√(b / a) - 1) / (√(b / a) + 1)) ^ (n + 1) :=
  ⟨reciprocalApprox n a b, natDegree_reciprocalApprox_le n a b,
    fun _ hx => abs_inv_sub_eval_reciprocalApprox_le ha n hx⟩

end Polynomial.Chebyshev
