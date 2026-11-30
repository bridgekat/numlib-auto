/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Numlib.Approximation.Quadrature.CompositeQuadrature
import Numlib.NumericalAnalysis.Conditioning.Method
import Numlib.NumericalAnalysis.FiniteDifference.LaxEquivalence
import NumlibSurface.QuarteroniSaccoSaleri.Chapter02.Section01

/-!
# Quarteroni, Sacco and Saleri, Section 2.2: Stability of Numerical Methods

This module formalizes Section 2.2 of [quarteroni2000numerical], with Section 2.2.1 on the relations
between stability and convergence. A numerical method for the problem $F(x, d) = 0$ is a sequence of
approximate problems $F_n(x_n, d_n) = 0$ with resolvents $G_n$. The section defines consistency
(2.13), strong consistency and its multistep form (2.14), the condition numbers $K_n$ and
$K_{abs,n}$ of the approximate problems (2.17) with their first-order formulas (2.19), and
convergence (Definition 2.2, equation (2.20)). Section 2.2.1 gives a sufficient condition for
convergence (2.21), shows that a convergent method is stable (2.24) and that a consistent method
with a uniform inverse bound has $x_n(d) \to x(d)$ (2.25), and states that for a consistent method
stability is equivalent to convergence. The examples are Newton's method and the composite midpoint
rule (Example 2.5), the sum of two numbers (Example 2.6), and Newton's method for
$x^2 - 2px + 1 = 0$ (Example 2.7).

The definitions are those of the backbone modules `Numlib.NumericalAnalysis.Conditioning.Method` and
`Numlib.NumericalAnalysis.Conditioning.Problem`, here over $\mathbb{R}$. The theorem of Lax and
Richtmyer for initial value problems comes from
`Numlib.NumericalAnalysis.FiniteDifference.LaxEquivalence`, and the midpoint rule uses
`Numlib.Approximation.Quadrature.CompositeQuadrature`.

## Main definitions

* Example 2.5, `QuarteroniSaccoSaleri.Chapter02.example_2_5_newtonResidual`: Newton's method (2.15)
  in the two-step form (2.14).
* Example 2.5, `QuarteroniSaccoSaleri.Chapter02.example_2_5_midpointRule`: the composite midpoint
  rule with $n$ panels.
* Example 2.7, `QuarteroniSaccoSaleri.Chapter02.example_2_7_newtonStep`: one Newton step for
  $x^2 - 2px + 1 = 0$ as a function of $p$.
* Definition 2.2, `QuarteroniSaccoSaleri.Chapter02.definition_2_2`: convergence (2.20) of a
  numerical method at a datum.

## Main results

* Example 2.5, `QuarteroniSaccoSaleri.Chapter02.example_2_5_newton`: Newton's method is strongly
  consistent.
* Example 2.5, `QuarteroniSaccoSaleri.Chapter02.example_2_5_midpoint_consistent`: the composite
  midpoint rule is consistent for every continuous integrand.
* Example 2.5, `QuarteroniSaccoSaleri.Chapter02.example_2_5_midpoint_stronglyConsistent`: the
  composite midpoint rule is strongly consistent for affine integrands.
* Equation (2.19), `QuarteroniSaccoSaleri.Chapter02.equation_2_19` and
  `QuarteroniSaccoSaleri.Chapter02.equation_2_19_abs`: the first-order formulas for $K_n$ and
  $K_{abs,n}$, which are (2.7) for $G_n$.
* Example 2.6, `QuarteroniSaccoSaleri.Chapter02.example_2_6`: the condition number of $a + b$ in the
  norm $\|\cdot\|_1$ is $(|a| + |b|) / |a + b|$.
* Example 2.6, `QuarteroniSaccoSaleri.Chapter02.example_2_6_same_sign`: it is $1$ when $a$ and $b$
  have the same sign.
* Example 2.7, `QuarteroniSaccoSaleri.Chapter02.example_2_7_prod`: $x_+ x_- = 1$, the stable formula
  for the smaller root.
* Example 2.7, `QuarteroniSaccoSaleri.Chapter02.example_2_7`: the asymptotic condition number of
  Newton's method is $|p| / \sqrt{p^2 - 1}$, the value (2.8).
* Definition 2.2, `QuarteroniSaccoSaleri.Chapter02.definition_2_2_iff`: Definition 2.2 is the
  backbone's `Conditioning.IsConvergent`.
* Equation (2.21), `QuarteroniSaccoSaleri.Chapter02.equation_2_21`: (2.3) and uniform closeness of
  $x_n$ to $x$ imply convergence.
* Equation (2.24), `QuarteroniSaccoSaleri.Chapter02.equation_2_24`: a convergent method is stable.
* Equation (2.25), `QuarteroniSaccoSaleri.Chapter02.equation_2_25`: a consistent method with a
  uniform inverse bound has $x_n(d) \to x(d)$.
* Section 2.2.1, `QuarteroniSaccoSaleri.Chapter02.laxRichtmyerEquivalence`: for a consistent method
  with a uniform inverse bound, stability is equivalent to convergence.
* Section 2.2.1, `QuarteroniSaccoSaleri.Chapter02.laxRichtmyerEquivalence_ivp`: the theorem of Lax
  and Richtmyer for linear initial value problems.

## Conventions

* The datum does not vary with $n$: the book's $d_n$ is $d$, as in the backbone.
* Consistency (2.13), strong consistency, its multistep form (2.14) and stability are the backbone's
  `Conditioning.IsConsistent`, `Conditioning.IsStronglyConsistent`,
  `Conditioning.IsStronglyConsistentMultistep` and `Conditioning.IsStable`.

## Implementation notes

* The book's composite midpoint rule has $n \ge 1$ panels. The $n$-th approximate problem here uses
  $n + 1$ panels, so that the method is indexed by $\mathbb{N}$, as the methods of the backbone are.
* Stability is the equicontinuity `Conditioning.IsStable`, not the Lipschitz form (2.16)
  (`Conditioning.IsLipschitzStable`), because only equicontinuity follows from convergence.

## Deviations from the source

* **Equation (2.19) and Example 2.6** (reading). The book writes $\simeq$. The statements are
  equalities for the first-order condition numbers, as for (2.7). See
  `QuarteroniSaccoSaleri.Chapter02.equation_2_19`.
* **Example 2.5, strong consistency of the midpoint rule** (correction). The book assumes $f$
  piecewise linear, which is not sufficient. The statement assumes $f$ affine. See
  `QuarteroniSaccoSaleri.Chapter02.example_2_5_midpoint_stronglyConsistent`.
* **Example 2.5, Newton's method** (reading). The residual is total, so it vanishes at multiple
  roots as well as the simple roots considered in the book.
* **Definition 2.2** (reading). The admissible set is an explicit parameter. The predicate restricts
  perturbed data to that set and can be evaluated at any baseline datum.
* **Example 2.7** (reading). The asymptotic condition number $K^{num}(p)$ is computed with the
  previous iterate fixed at a root. See `QuarteroniSaccoSaleri.Chapter02.example_2_7`.
* **Equation (2.24)** (correction). The book concludes a Lipschitz bound of the order of
  $K(\delta, d)$, which does not follow from (2.20). The statement concludes equicontinuity. See
  `QuarteroniSaccoSaleri.Chapter02.equation_2_24`.
* **Equation (2.25)** (reading). The book's bounded inverse of $\partial F_n / \partial x$ is stated
  as a uniform inverse Lipschitz bound, because the mean-value identity (2.25) holds only for scalar
  $F_n$. See `QuarteroniSaccoSaleri.Chapter02.equation_2_25`.

## Not formalized

* **Example 2.7, the intermediate estimate $K_n(p) \simeq |p| / |x_n - p|$.** It is exact at a root
  and heuristic away from it.
-/

open Conditioning Filter Set Topology
open scoped ENNReal

namespace QuarteroniSaccoSaleri.Chapter02

/-! ### Example 2.5: Newton's method, and the composite midpoint rule -/

/-- **Example 2.5** of [quarteroni2000numerical], Newton's method (2.15) in the two-step form
(2.14). The datum is a function $f : \mathbb{R} \to \mathbb{R}$ whose simple root is sought, and
the residual of the $n$-th problem at the iterates $x_n, x_{n-1}$ is
$$F_n(x_n, x_{n-1}, f) = x_n - x_{n-1} + \frac{f(x_{n-1})}{f'(x_{n-1})}.$$

`x 0` is $x_n$ and `x 1` is $x_{n-1}$. The index $n$ plays no role. The derivative $f'$ is
`deriv f`, and a division by $0$ gives $0$.

**Reading.** Lean's derivative and division are total. The residual agrees with the printed
Newton step wherever the derivative is nonzero. -/
noncomputable def example_2_5_newtonResidual (_n : ℕ) (x : Fin 2 → ℝ) (f : ℝ → ℝ) : ℝ :=
  x 0 - x 1 + f (x 1) / deriv f (x 1)

/-- **Example 2.5** of [quarteroni2000numerical], Newton's method is strongly consistent. For the
problem $f(x) = 0$ with datum $f$, every root $\alpha$ of $f$ satisfies
$F_n(\alpha, \alpha, f) = 0$ for all $n$, because $f(\alpha) = 0$.

This is `Conditioning.IsStronglyConsistentMultistep` with two consecutive iterates ($q = 1$),
with every function $f$ admissible. Since a division by $0$ gives $0$, no hypothesis on
$f'(\alpha)$ is needed.

**Generalization.** The residual vanishes at every root under Lean's total division, including
multiple roots. The numerical Newton step in the source is used at simple roots. -/
theorem example_2_5_newton :
    IsStronglyConsistentMultistep (q := 1) (fun x (f : ℝ → ℝ) => f x) example_2_5_newtonResidual
      univ := by
  intro f _ x hx n
  simp [example_2_5_newtonResidual, hx]

/-- **Example 2.5** of [quarteroni2000numerical], the composite midpoint rule. For $a \le b$, a
number $n$ of panels and a continuous $f : [a, b] \to \mathbb{R}$,
$$M_n f = H \sum_{k=1}^{n} f\Bigl(\frac{t_k + t_{k+1}}{2}\Bigr), \qquad H = \frac{b - a}{n},
  \quad t_k = a + (k - 1) H.$$

The datum space is `C(Icc a b, ℝ)`. The midpoints are placed in $[a, b]$ by `Set.projIcc`, which
is the identity there. For $n = 0$ the sum is empty and $M_0 f = 0$.

**Reading.** The rule extends to zero panels as the empty sum of value zero. -/
noncomputable def example_2_5_midpointRule {a b : ℝ} (hab : a ≤ b) (n : ℕ) (f : C(Icc a b, ℝ)) :
    ℝ :=
  (b - a) / n * ∑ k ∈ Finset.range n, f (projIcc a b hab (a + (k + 1 / 2) * ((b - a) / n)))

/-- **Example 2.5** of [quarteroni2000numerical], the composite midpoint rule is consistent. Let
$a \le b$. Consider the problem $x - \int_a^b f(t) \, dt = 0$ with datum $f \in C([a, b])$, and
the approximate problems $x - M_{n+1} f = 0$ for $n \in \mathbb{N}$. This method is consistent:
at the exact solution the residual $\int_a^b f - M_{n+1} f$ tends to $0$, that is, the midpoint
sums converge to the integral for every continuous $f$.

Consistency is `Conditioning.IsConsistent`, with every continuous integrand admissible. The
proof is the Riemann sum theorem `Quadrature.tendsto_compositeSum` on the uniform mesh with one
node per panel, the midpoint, of weight $1$. -/
theorem example_2_5_midpoint_consistent {a b : ℝ} (hab : a ≤ b) :
    IsConsistent (fun (x : ℝ) (f : C(Icc a b, ℝ)) => x - ∫ t in a..b, f (projIcc a b hab t))
      (fun n x f => x - example_2_5_midpointRule hab (n + 1) f) univ := by
  intro f _ x hx
  rw [sub_eq_zero] at hx
  subst hx
  have hg : ContinuousOn (fun t => f (projIcc a b hab t)) (Icc a b) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  have hH : ∀ n : ℕ, 0 ≤ (b - a) / ((n : ℝ) + 1) := fun n => by
    have : 0 ≤ b - a := by linarith
    positivity
  have hlim : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp
  have hmain := Quadrature.tendsto_compositeSum (a := a) (b := b) hab hg (N := fun n => n + 1)
    (t := fun n j => a + j * ((b - a) / ((n : ℝ) + 1))) (hs := fun n => (b - a) / ((n : ℝ) + 1))
    (fun n => by simp)
    (fun n => by
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring)
    (fun n j _ => by push_cast; nlinarith [hH n])
    (fun n j _ => by push_cast; nlinarith [hH n]) hlim (ω := fun _ : Fin 1 => 1)
    (fun _ => zero_le_one) (by simp)
    (y := fun n j _ => a + (j + 1 / 2) * ((b - a) / ((n : ℝ) + 1)))
    (fun n j _ i => by
      constructor
      · nlinarith [hH n]
      · push_cast
        nlinarith [hH n])
  have hM : Tendsto (fun n => example_2_5_midpointRule hab (n + 1) f) atTop
      (𝓝 (∫ t in a..b, f (projIcc a b hab t))) := by
    refine hmain.congr fun n => ?_
    rw [example_2_5_midpointRule, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.sum_univ_one, one_mul]
    push_cast
    ring_nf
  have := (tendsto_const_nhds (x := ∫ t in a..b, f (projIcc a b hab t))).sub hM
  rwa [sub_self] at this

/-- **Example 2.5** of [quarteroni2000numerical], strong consistency of the midpoint rule for affine
integrands. Let $a \le b$. On the admissible data $\{f : f(t) = c_0 + c_1 t \text{ for some }
c_0, c_1 \in \mathbb{R}\}$, the method $x - M_{n+1} f = 0$ is strongly consistent:
$M_{n+1} f = \int_a^b f$ for every $n$, because the midpoint rule integrates affine functions
exactly on every panel.

**Correction.** The book says "provided that $f$ is a piecewise linear polynomial". This is
false when a kink of $f$ is not a mesh point: for $f(t) = |t|$ on $[-1, 1]$ with one panel,
$M_1 f = 2 f(0) = 0$, but $\int_{-1}^1 f = 1$. The statement assumes $f$ affine, which is the
same as linear on every panel of every mesh. -/
theorem example_2_5_midpoint_stronglyConsistent {a b : ℝ} (hab : a ≤ b) :
    IsStronglyConsistent
      (fun (x : ℝ) (f : C(Icc a b, ℝ)) => x - ∫ t in a..b, f (projIcc a b hab t))
      (fun n x f => x - example_2_5_midpointRule hab (n + 1) f)
      {f | ∃ c₀ c₁ : ℝ, ∀ t : Icc a b, f t = c₀ + c₁ * t} := by
  rintro f ⟨c₀, c₁, hf⟩ x hx n
  rw [sub_eq_zero] at hx
  subst hx
  rw [sub_eq_zero]
  have hint : ∫ t in a..b, f (projIcc a b hab t) = c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) := by
    rw [intervalIntegral.integral_congr (g := fun t => c₀ + c₁ * t) fun t ht => ?_]
    · rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun x : ℝ => c₁ * x).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        smul_eq_mul, mul_comm (b - a)]
    · rw [uIcc_of_le hab] at ht
      simp only
      rw [projIcc_of_mem hab ht, hf]
  have key : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((k : ℝ) + 1 / 2) = (m : ℝ) ^ 2 / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  set H : ℝ := (b - a) / ((n : ℝ) + 1) with hH
  have hH0 : 0 ≤ H := by
    have : 0 ≤ b - a := by linarith
    positivity
  have hmem : ∀ k ∈ Finset.range (n + 1), a + (k + 1 / 2) * H ∈ Icc a b := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have := Finset.mem_range.1 hk
      exact_mod_cast this
    have hHn : ((n : ℝ) + 1) * H = b - a := by
      rw [hH]; field_simp
    constructor
    · nlinarith
    · nlinarith
  rw [example_2_5_midpointRule, hint]
  push_cast
  rw [← hH, Finset.sum_congr rfl (g := fun k : ℕ => (c₀ + c₁ * a) + (c₁ * H) * ((k : ℝ) + 1 / 2))
    fun k hk => by rw [projIcc_of_mem hab (hmem k hk), hf]; simp only; ring,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, key,
    nsmul_eq_mul]
  push_cast
  rw [hH]
  field_simp
  ring

/-! ### (2.19): the condition numbers of the approximate problems -/

section Equation219

variable {D X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup X]
  [NormedSpace ℝ X] {Gn : ℕ → D → X} {n : ℕ} {G' : D →L[ℝ] X} {d : D} {S : Set D}

/-- **Equation (2.19)** of [quarteroni2000numerical], relative form. Let $D$ and $X$ be real normed
spaces and let $G_n : D \to X$ be the resolvent of the $n$-th approximate problem (2.18). Let
the admissible data $S \subseteq D$ be a neighbourhood of $d$, and assume $d \neq 0$ and
$G_n(d) \neq 0$. If $G_n$ has the derivative $G_n'(d)$ at $d$, then the first-order relative
condition number of the approximate problem is
$$K_n(d) = \|G_n'(d)\| \, \frac{\|d\|}{\|G_n(d)\|}.$$

**Reading.** The book writes $\simeq$; the statement is an equality for the first-order
condition number `Conditioning.relCondNumber`.

This is (2.7) applied to $G_n$, `QuarteroniSaccoSaleri.Chapter02.equation_2_7_rel`. -/
theorem equation_2_19 (hG : HasFDerivAt (Gn n) G' d) (hS : S ∈ 𝓝 d) (hd : d ≠ 0)
    (hx : Gn n d ≠ 0) : relCondNumber (Gn n) S d = ‖G'‖ₑ * (‖d‖ₑ / ‖Gn n d‖ₑ) :=
  equation_2_7_rel hG hS hd hx

/-- **Equation (2.19)** of [quarteroni2000numerical], absolute form. Let $G_n : D \to X$ have the
derivative $G_n'(d)$ at $d$, and let the admissible data $S$ be a neighbourhood of $d$. Then the
first-order absolute condition number of the $n$-th approximate problem is
$K_{abs,n}(d) = \|G_n'(d)\|$.

**Reading.** The book writes $\simeq$; the statement is an equality for the first-order
condition number `Conditioning.absCondNumber`. -/
theorem equation_2_19_abs (hG : HasFDerivAt (Gn n) G' d) (hS : S ∈ 𝓝 d) :
    absCondNumber (Gn n) S d = ‖G'‖ₑ :=
  equation_2_7_abs hG hS

end Equation219

/-! ### Example 2.6: sum and subtraction -/

/-- **Example 2.6** of [quarteroni2000numerical] (sum and subtraction). The sum $f(a, b) = a + b$ is
a linear map with gradient $(1, 1)^T$. In the vector norm $\|\cdot\|_1$ of (1.13) on
$\mathbb{R}^2$ and for $a + b \neq 0$, its first-order relative condition number at $(a, b)$ is
$$K(a, b) = \frac{|a| + |b|}{|a + b|}.$$
"Subtracting two numbers almost equal is ill conditioned, since $|a + b| \ll |a| + |b|$."

**Reading.** The book writes $\simeq$. The equality is exact, because the operator norm of $f$
from $\ell^1$ to $\mathbb{R}$ is $1$.

The space $\mathbb{R}^2$ with the norm $\|\cdot\|_1$ is `WithLp 1 (ℝ × ℝ)`, and all of it is
admissible. -/
theorem example_2_6 {a b : ℝ} (hab : a + b ≠ 0) :
    relCondNumber (fun x : WithLp 1 (ℝ × ℝ) => x.fst + x.snd) univ (WithLp.toLp 1 (a, b)) =
      ENNReal.ofReal ((|a| + |b|) / |a + b|) := by
  set L : WithLp 1 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 1 ℝ ℝ ℝ + WithLp.sndL 1 ℝ ℝ ℝ with hL
  have hL1 : ‖L‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_) ?_
    · rw [one_mul, WithLp.prod_norm_eq_of_L1]
      simpa [hL] using abs_add_le x.fst x.snd
    · have := L.le_opNorm (WithLp.toLp 1 ((1 : ℝ), (0 : ℝ)))
      simpa [hL, WithLp.prod_norm_eq_of_L1] using this
  have hd : WithLp.toLp 1 (a, b) ≠ (0 : WithLp 1 (ℝ × ℝ)) := by
    intro h
    apply hab
    have := congrArg (fun x : WithLp 1 (ℝ × ℝ) => x.fst + x.snd) h
    simpa using this
  have hx : (fun x : WithLp 1 (ℝ × ℝ) => x.fst + x.snd) (WithLp.toLp 1 (a, b)) ≠ 0 := by
    simpa using hab
  have hderiv : HasFDerivAt (fun x : WithLp 1 (ℝ × ℝ) => x.fst + x.snd) L
      (WithLp.toLp 1 (a, b)) :=
    L.hasFDerivAt
  rw [equation_2_7_rel hderiv univ_mem hd hx, ← ofReal_norm, hL1, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_div_of_pos (norm_pos_iff.2 hx), ← ENNReal.ofReal_mul zero_le_one, one_mul,
    WithLp.prod_norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- **Example 2.6** of [quarteroni2000numerical], numbers of the same sign. If $ab \ge 0$ and
$(a, b) \neq (0, 0)$, then $|a + b| = |a| + |b|$, and the first-order relative condition number
of the sum at $(a, b)$ in the norm $\|\cdot\|_1$ is $K(a, b) = 1$. In the words of the book,
"summing two numbers of the same sign is a well conditioned operation".

**Reading.** The book writes $K(a, b) \simeq 1$; the statement is an equality. -/
theorem example_2_6_same_sign {a b : ℝ} (hab : 0 ≤ a * b) (h0 : (a, b) ≠ (0 : ℝ × ℝ)) :
    relCondNumber (fun x : WithLp 1 (ℝ × ℝ) => x.fst + x.snd) univ (WithLp.toLp 1 (a, b)) =
      1 := by
  have habs : |a + b| = |a| + |b| := (abs_add_eq_add_abs_iff a b).2 (mul_nonneg_iff.1 hab)
  have hne : a + b ≠ 0 := by
    intro h
    rw [h, abs_zero] at habs
    have ha : a = 0 := abs_eq_zero.1 (by linarith [abs_nonneg a, abs_nonneg b])
    have hb : b = 0 := abs_eq_zero.1 (by linarith [abs_nonneg a, abs_nonneg b])
    exact h0 (by rw [ha, hb]; rfl)
  rw [example_2_6 hne, habs, div_self (by rw [← habs]; exact abs_ne_zero.2 hne),
    ENNReal.ofReal_one]

/-! ### Example 2.7: the roots of $x^2 - 2px + 1$ by Newton's method -/

/-- **Example 2.7** of [quarteroni2000numerical], the stable formula for $x_-$. For $p \ge 1$,
$$\bigl(p + \sqrt{p^2 - 1}\bigr) \bigl(p - \sqrt{p^2 - 1}\bigr) = 1,$$
so the smaller root can be computed as $x_- = 1 / x_+$ from $x_+ = p + \sqrt{p^2 - 1}$. This
avoids the cancellation in $p - \sqrt{p^2 - 1}$. -/
theorem example_2_7_prod {p : ℝ} (hp : 1 ≤ p) :
    (p + √(p ^ 2 - 1)) * (p - √(p ^ 2 - 1)) = 1 := by
  have hs : √(p ^ 2 - 1) * √(p ^ 2 - 1) = p ^ 2 - 1 := Real.mul_self_sqrt (by nlinarith)
  linear_combination (-1 : ℝ) * hs

/-- **Example 2.7** of [quarteroni2000numerical], one step of Newton's method. For the datum $p$ and
the previous iterate $x$, this is
$$f_n(p) = x - \frac{x^2 - 2px + 1}{2x - 2p},$$
the iterate $x_n$ of Newton's method for $x^2 - 2px + 1 = 0$ with $x_{n-1} = x$ held fixed.

For $x = p$ the division by $0$ gives $0$, and the value is $x$. -/
noncomputable def example_2_7_newtonStep (p x : ℝ) : ℝ :=
  x - (x ^ 2 - 2 * p * x + 1) / (2 * x - 2 * p)

/-- **Example 2.7** of [quarteroni2000numerical], the asymptotic condition number of Newton's method
for $x^2 - 2px + 1 = 0$. Let $p > 1$ and let $x = p + \sqrt{p^2 - 1}$ or
$x = p - \sqrt{p^2 - 1}$ be one of the roots. Then the Newton step $q \mapsto f_n(q)$ with
previous iterate $x$ has, at $q = p$, the first-order relative condition number
$$\frac{|p|}{\sqrt{p^2 - 1}},$$
"in perfect agreement with the value (2.8) of the condition number of the exact problem".
Newton's method for this equation "is ill conditioned if $|p|$ is very close to $1$, well
conditioned in the other cases".

**Reading.** The book computes the limit $K^{num}(p)$ of $K_n(p)$, "since in the case when the
algorithm converges the solution $x_n$ would converge to one of the roots". The statement fixes
the previous iterate at a root, which gives this limit.

By (2.19), $\partial f_n / \partial p = (x^2 - 1) / (2 (x - p)^2)$. At a root,
$x^2 - 1 = 2(px - 1)$, $(x - p)^2 = p^2 - 1$ and $f_n(p) = x$. All of $\mathbb{R}$ is
admissible. -/
theorem example_2_7 {p x : ℝ} (hp : 1 < p) (hx : x = p + √(p ^ 2 - 1) ∨ x = p - √(p ^ 2 - 1)) :
    relCondNumber (fun q => example_2_7_newtonStep q x) univ p =
      ENNReal.ofReal (|p| / √(p ^ 2 - 1)) := by
  have h1 : 0 < p ^ 2 - 1 := by nlinarith
  set s := √(p ^ 2 - 1) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 h1
  have hs2 : s ^ 2 = p ^ 2 - 1 := Real.sq_sqrt h1.le
  have hxp : (x - p) ^ 2 = s ^ 2 := by rcases hx with rfl | rfl <;> ring
  have hroot : x ^ 2 - 2 * p * x + 1 = 0 := by nlinarith
  have hxp0 : x - p ≠ 0 := by
    intro h; rw [h] at hxp; nlinarith
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at hroot; norm_num at hroot
  have hp0 : 0 < p := by linarith
  have hden0 : 2 * x - 2 * p ≠ 0 := by
    intro h; apply hxp0; linarith
  have hd : HasDerivAt (fun q => example_2_7_newtonStep q x) ((x ^ 2 - 1) / (2 * (x - p) ^ 2))
      p := by
    have hnum : HasDerivAt (fun q : ℝ => x ^ 2 - 2 * q * x + 1) (0 - 2 * 1 * x) p :=
      ((hasDerivAt_const p (x ^ 2)).sub (((hasDerivAt_id' p).const_mul 2).mul_const x)).add_const 1
    have hden : HasDerivAt (fun q : ℝ => 2 * x - 2 * q) (0 - 2 * 1) p :=
      (hasDerivAt_const p (2 * x)).sub ((hasDerivAt_id' p).const_mul 2)
    refine ((hasDerivAt_const p x).sub (hnum.div hden hden0)).congr_deriv ?_
    field_simp
    ring
  have hG : example_2_7_newtonStep p x ≠ 0 := by
    simp only [example_2_7_newtonStep, hroot, zero_div, sub_zero]; exact hx0
  rw [equation_2_7_rel_deriv hd hp0.ne' hG]
  congr 1
  have hGp : example_2_7_newtonStep p x = x := by simp [example_2_7_newtonStep, hroot]
  have hx21 : x ^ 2 - 1 = 2 * (p * x - 1) := by linarith
  have habs : |p * x - 1| = s * |x| := by
    rw [← abs_of_pos hs, ← abs_mul, ← sq_eq_sq_iff_abs_eq_abs]
    nlinarith
  rw [hGp, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, hx21, abs_mul, abs_two, habs, hxp,
    abs_of_pos (by positivity : 0 < 2 * s ^ 2)]
  field_simp

/-! ### Definition 2.2 and §2.2.1: stability and convergence -/

section Convergence

variable {D X : Type*} [NormedAddCommGroup D] [NormedAddCommGroup X] {G : D → X}
  {Gn : ℕ → D → X} {S : Set D} {d : D}

/-- **Definition 2.2** of [quarteroni2000numerical], equation (2.20). Let $D$ and $X$ be normed
abelian groups, let $G : D \to X$ be the resolvent of the problem, let $G_n : D \to X$ be the
resolvents of the approximate problems of the method (2.12), let $S \subseteq D$ be the
admissible data, and let $d \in D$. The method is **convergent** at $d$ if for every
$\varepsilon > 0$ there are $n_0$ and $\delta > 0$ such that
$$\|x(d) - x_n(d + \delta d_n)\| \le \varepsilon$$
for every $n > n_0$ and every $\delta d_n$ with $\|\delta d_n\| < \delta$ and
$d + \delta d_n \in S$. Here $x(d) = G(d)$ is the exact solution and
$x_n(d + \delta d_n) = G_n(d + \delta d_n)$ is the numerical solution with the perturbed datum.

The book writes the witnesses as $n_0(\varepsilon)$ and $\delta(n_0, \varepsilon)$. This is the
backbone's `Conditioning.IsConvergent` (`QuarteroniSaccoSaleri.Chapter02.definition_2_2_iff`).

**Reading.** The book fixes an admissible datum. The predicate is defined at every datum,
while explicitly restricting perturbed data to $S$. -/
def definition_2_2 (G : D → X) (Gn : ℕ → D → X) (S : Set D) (d : D) : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∃ δ > (0 : ℝ), ∀ n > n₀, ∀ δd, ‖δd‖ < δ → d + δd ∈ S →
    ‖G d - Gn n (d + δd)‖ ≤ ε

/-- Convergence in the sense of Definition 2.2 of [quarteroni2000numerical] is the backbone's
convergence: `QuarteroniSaccoSaleri.Chapter02.definition_2_2 G Gn S d` holds if and only if
`Conditioning.IsConvergent G Gn S d` holds. -/
theorem definition_2_2_iff : definition_2_2 G Gn S d ↔ IsConvergent G Gn S d :=
  Iff.rfl

/-- **Equation (2.21)** of [quarteroni2000numerical], a sufficient condition for convergence. Let
$G$, $G_n$, $S$ and $d$ be as in Definition 2.2. Assume that the problem satisfies (2.3) at $d$:
for some $\eta > 0$ the absolute condition number of $G$ at $d$ over the admissible
perturbations of size less than $\eta$ is finite. Assume also that for every $\varepsilon > 0$
there are $n_0$ and $\delta > 0$ such that
$$\|x(d + \delta d) - x_n(d + \delta d)\| \le \varepsilon / 2$$
for every $n > n_0$ and every $\delta d$ with $\|\delta d\| < \delta$ and $d + \delta d \in S$.
Then the method is convergent at $d$.

The proof bounds $\|x(d) - x_n(d + \delta d_n)\| \le K(\delta, d) \|\delta d_n\| + \varepsilon /
2$ and makes the first term less than $\varepsilon / 2$ by a choice of small $\delta d_n$. The
form of (2.3) used here is `QuarteroniSaccoSaleri.Chapter02.equation_2_3_iff`. -/
theorem equation_2_21 (hK : ∃ η > (0 : ℝ), absCondNumberWithin G S d η ≠ ⊤)
    (h : ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∃ δ > (0 : ℝ), ∀ n > n₀, ∀ δd, ‖δd‖ < δ → d + δd ∈ S →
      ‖G (d + δd) - Gn n (d + δd)‖ ≤ ε / 2) :
    definition_2_2 G Gn S d := by
  obtain ⟨η, hη, hK⟩ := hK
  refine isConvergent_of_forall_norm_sub_le (continuousWithinAt_of_absCondNumberWithin_ne_top hη hK)
    fun ε hε => ?_
  obtain ⟨n₀, δ, hδ, h⟩ := h ε hε
  exact ⟨n₀, δ, hδ, fun n hn δd hδd hS => (h n hn δd hδd hS).trans (by linarith)⟩

/-- **Equation (2.24)** of [quarteroni2000numerical], stability is necessary for convergence. Let
$G$, $G_n$, $S$ and $d \in S$ be as in Definition 2.2. If the method is convergent at $d$, then
it is stable at $d$: for every $\varepsilon > 0$ there are $n_0$ and $\delta > 0$ such that
$$\|x_n(d + \delta d) - x_n(d)\| \le \varepsilon$$
for every $n \ge n_0$ and every $\delta d$ with $\|\delta d\| < \delta$ and
$d + \delta d \in S$. Thus for large $n$ the numerical solutions depend continuously on the
data, uniformly in $n$.

**Correction.** The book concludes a Lipschitz bound "of the order of $K(\delta, d)$" for
$\|\delta x_n\|$. This does not follow from (2.20). What follows is the equicontinuity stated
here, the backbone's `Conditioning.IsStable`.

The proof uses (2.24) with (2.20) applied twice: $\|\delta x_n\| \le \|x_n(d) - x(d)\| +
\|x(d) - x_n(d + \delta d_n)\| \le 2 \varepsilon$. -/
theorem equation_2_24 (hd : d ∈ S) (h : definition_2_2 G Gn S d) : IsStable Gn S d :=
  ((definition_2_2_iff).1 h).isStable hd

end Convergence

section Consistency

variable {D X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] {F : X → D → Y}
  {Fn : ℕ → X → D → Y} {G : D → X} {Gn : ℕ → D → X} {S : Set D} {d : D}

/-- **Equation (2.25)** of [quarteroni2000numerical], consistency gives $x_n(d) \to x(d)$. Let $X$
and $Y$ be normed abelian groups, let $F : X \times D \to Y$ define the problem and
$F_n : X \times D \to Y$ the approximate problems, and let $d \in S$. Let $x(d) = G(d)$ satisfy
$F(x(d), d) = 0$, and let $x_n(d) = G_n(d)$ satisfy $F_n(x_n(d), d) = 0$ for every $n$. Assume
that the method is consistent (2.13) and that there is $M \ge 0$ with
$$\|x - y\| \le M \, \|F_n(x, d) - F_n(y, d)\| \qquad \text{for all } n, x, y.$$
Then $x_n(d) \to x(d)$ as $n \to \infty$.

**Reading.** The book assumes that $\partial F_n / \partial x$ is invertible with
$\|(\partial F_n / \partial x)^{-1}\| \le M$, and uses the mean-value identity (2.25), which
holds only for scalar $F_n$. The uniform inverse bound above is the hypothesis that the argument
needs in general.

The proof gives $\|x(d) - x_n(d)\| \le M \|F_n(x(d), d) - F(x(d), d)\|$, which tends to $0$ by
(2.13). The uniform bound is `AntilipschitzWith M` for each map $x \mapsto F_n(x, d)$. -/
theorem equation_2_25 (hd : d ∈ S) (hF : F (G d) d = 0) (hFn : ∀ n, Fn n (Gn n d) d = 0)
    (hcons : IsConsistent F Fn S) {M : NNReal}
    (hanti : ∀ n, AntilipschitzWith M fun x => Fn n x d) :
    Tendsto (fun n => Gn n d) atTop (𝓝 (G d)) :=
  tendsto_of_isConsistent hd hF hFn hcons hanti

variable [NormedAddCommGroup D]

/-- **Section 2.2.1** of [quarteroni2000numerical], the equivalence theorem in the abstract setting
of the book: "for a consistent numerical method, stability is equivalent to convergence". Let
$F$, $F_n$, $G$, $G_n$, $S$ and $d \in S$ be as in
`QuarteroniSaccoSaleri.Chapter02.equation_2_25`, with $D$ a normed abelian group: $G(d)$ and
$G_n(d)$ solve the exact and the approximate problems, the method is consistent, and the
approximate problems have a uniform inverse bound $M$ at $d$. Then the method is stable at $d$
if and only if it is convergent at $d$ (Definition 2.2).

Stability is `Conditioning.IsStable`. The two directions are
`QuarteroniSaccoSaleri.Chapter02.equation_2_24`, and the sufficient condition of Section 2.2.1,
stability together with `QuarteroniSaccoSaleri.Chapter02.equation_2_25`.

**Reading.** The book states a qualitative equivalence. This version uses the equicontinuity
notion of stability and a uniform inverse Lipschitz bound for the approximation residuals. -/
theorem laxRichtmyerEquivalence (hd : d ∈ S) (hF : F (G d) d = 0)
    (hFn : ∀ n, Fn n (Gn n d) d = 0) (hcons : IsConsistent F Fn S) {M : NNReal}
    (hanti : ∀ n, AntilipschitzWith M fun x => Fn n x d) :
    IsStable Gn S d ↔ definition_2_2 G Gn S d :=
  isStable_iff_isConvergent hd hF hFn hcons hanti

end Consistency

/-- **Section 2.2.1** of [quarteroni2000numerical], the theorem of Lax and Richtmyer for linear
well-posed initial value problems, whose rigorous proof the book attributes to Lax and to
Richtmyer and Morton. Let $V$ be a real Banach space and $T \ge 0$. Let
$S : \mathbb{R} \to \mathcal{L}(V)$ be an evolution family with $S(0) = I$ and
$t \mapsto S(t) u$ continuous on $[0, T]$ for every $u \in V$. Let
$C : \mathbb{R} \to \mathcal{L}(V)$ be a one-step scheme with $\|C(\Delta t)\| \le c_1$ for
$\Delta t \in (0, \Delta_0]$, and assume that it is consistent with $S$ on a dense set of
initial values. Then the scheme is stable, that is, the powers $C(\Delta t)^m$ with
$m \Delta t \le T$ are bounded uniformly in $\Delta t \in (0, \Delta_0]$ and $m$, if and only if
it is convergent.

Consistency (`FiniteDifference.IsConsistent`) means that $\|C(\Delta t) S(t) u_0 - S(t + \Delta
t) u_0\| \le \varepsilon \Delta t$ for all small $\Delta t$, uniformly in $t \in [0, T]$, for
every $u_0$ in a dense set and every $\varepsilon > 0$. Convergence
(`FiniteDifference.IsConvergent`) means that $C(\Delta t_i)^{m_i} u_0 \to S(t) u_0$ along every
sequence with $\Delta t_i \to 0$ and $m_i \Delta t_i \to t$, for every $u_0$ and every
$t \in [0, T]$. Stability is `FiniteDifference.IsStable`. This is a different formal statement
from `QuarteroniSaccoSaleri.Chapter02.laxRichtmyerEquivalence`, recorded under the same
paragraph of the book. It is the backbone's `FiniteDifference.isStable_iff_isConvergent` over
$\mathbb{R}$.

**Reading.** The book cites the rigorous equivalence for linear initial value problems.
This version specifies the evolution operators, dense consistency domain and uniform bound
on one-step operators. -/
theorem laxRichtmyerEquivalence_ivp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {S C : ℝ → V →L[ℝ] V} {T Δ₀ c₁ : ℝ} {D : Set V} (hT : 0 ≤ T)
    (hS0 : S 0 = 1) (hScont : ∀ u : V, ContinuousOn (fun t => S t u) (Icc 0 T))
    (hC : ∀ Δt ∈ Ioc (0 : ℝ) Δ₀, ‖C Δt‖ ≤ c₁)
    (hcons : FiniteDifference.IsConsistent S C T Δ₀ D) :
    FiniteDifference.IsStable C T Δ₀ ↔ FiniteDifference.IsConvergent S C T Δ₀ :=
  FiniteDifference.isStable_iff_isConvergent hT hS0 hScont hC hcons

end QuarteroniSaccoSaleri.Chapter02
