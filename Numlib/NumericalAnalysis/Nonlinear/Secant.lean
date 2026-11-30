/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Real.GoldenRatio
import Numlib.Analysis.Calculus.Deriv.MeanValue
import Numlib.Analysis.SpecialFunctions.Tribonacci
import Numlib.Approximation.Interpolation.DividedDifference
import Numlib.NumericalAnalysis.Nonlinear.Bisection
import Numlib.NumericalAnalysis.Nonlinear.ScalarNewton

/-!
# The chord, secant, regula falsi and Muller methods

This module studies four derivative-free methods for a root $\alpha$ of a function
$f \colon \mathbb{R} \to \mathbb{R}$. Each method replaces the derivative $f'(x_k)$ in Newton's step
by a slope $q_k$ and sets $x_{k+1} = x_k - f(x_k)/q_k$. The **chord method** uses a fixed slope $q$.
The **secant method** uses the difference quotient over the last two iterates. **Regula falsi** uses
the difference quotient over $x_k$ and the latest earlier iterate $x_{k'}$ with
$f(x_{k'}) f(x_k) < 0$. **Muller's method** takes the zero nearest to $x_k$ of the quadratic
interpolant of $f$ at the last three iterates. The presentation follows [quarteroni2000numerical],
§6.2.2, §6.3.1 and §6.4.3, together with [kress1998numerical], §6.2, and [isaacson1994analysis],
§3.3. Below, $e_k = x_k - \alpha$ is the error, $f[x_0, \dots, x_m]$ is the Newton divided
difference `DividedDifference.newton`, and $I$ is the closed interval with the endpoints $x_{-1}$
and $x_0$. "Order $p$" is `ConvergesWithOrder`: $x_k \to \alpha$, and $|e_{k+1}| \le C |e_k|^p$ for
some $C > 0$ and all large $k$.

The chord method converges locally when $0 < f'(\alpha)/q < 2$. Near a simple root of a function
that is $C^2$ at the root, the secant method converges, and it has the order
$\varphi = (1 + \sqrt 5)/2$ when also $f''(\alpha) \neq 0$. This is Property 6.2 of
[quarteroni2000numerical], which omits the hypothesis $f'(\alpha) \neq 0$; this hypothesis is
necessary, because at a multiple root the secant method converges only linearly. Regula falsi
converges for every continuous $f$ with a bracketing pair of starting values and a unique zero
between them, and it converges linearly when in addition $f$ is $C^2$ at the root and
$f'(\alpha) \neq 0$. Near a simple root of a $C^3$ function with $f'''(\alpha) \neq 0$, Muller's
method has the order $\tau \approx 1.8393$, the real root of $\tau^3 = \tau^2 + \tau + 1$.

## Main definitions

* `Chord.step`: the chord step $x \mapsto x - f(x)/q$.
* `Secant.step` and `Secant.iterate`: the secant step on the pair $(x_{k-1}, x_k)$, and the secant
  iterates $x_k$.
* `Secant.LocalBounds`: two-sided bounds on $|f[x, y]|$ and $|f[x, y, \alpha]|$ on a ball around
  $\alpha$.
* `RegulaFalsi.step` and `RegulaFalsi.iterate`: the regula falsi step on the state $(x_k, x_{k'})$,
  and the regula falsi iterates.
* `Muller.interp`: the quadratic interpolant $p_2(t) = f(x_k) + w (t - x_k) + d (t - x_k)^2$ at the
  last three iterates, with the coefficients $w$ (`Muller.linCoeff`) and $d$ (`Muller.quadCoeff`).
* `Muller.next`, `Muller.step` and `Muller.iterate`: the new point $x_{k+1} = x_k - 2 f(x_k) / (w
  \pm \sqrt{w^2 - 4 f(x_k) d})$, the step on triples, and the Muller iterates.
* `Muller.LocalData` and `Muller.Small`: the local bounds on the divided differences of $f$, and the
  smallness conditions on the radius and the tolerance, that the Muller step estimates use.

## Main results

* `Chord.tendsto_iterate`: if $f(\alpha) = 0$ and $0 < f'(\alpha)/q < 2$, the chord iterates from
  every start near $\alpha$ converge to $\alpha$.
* `Chord.tendsto_sub_div_sub`: along a convergent chord orbit, $e_{k+1}/e_k \to 1 - f'(\alpha)/q$.
* `Secant.sub_root_eq_mul_newton`: the secant error identity $e_{k+1} = e_k e_{k-1} f[x_{k-1}, x_k,
  \alpha] / f[x_{k-1}, x_k]$.
* `Secant.exists_ball_tendsto_iterate`: local convergence of the secant method at a simple root of a
  function that is $C^2$ at the root.
* `Secant.exists_le_mul_rpow_goldenRatio`: a positive sequence with
  $c e_{k+1} e_k \le e_{k+2} \le C e_{k+1} e_k$ satisfies $e_{k+1} \le B e_k^\varphi$.
* `Secant.exists_ball_convergesWithOrder_goldenRatio`: the secant method has the order $\varphi$
  when also $f''(\alpha) \neq 0$.
* `RegulaFalsi.iterate_mem_uIcc`: the regula falsi iterates stay in the starting interval $I$.
* `RegulaFalsi.tendsto_iterate`: regula falsi converges for a continuous $f$ with a bracketing start
  and a unique zero in $I$.
* `RegulaFalsi.convergesWithOrder_one_iterate`: regula falsi converges with order $1$ when also $f$
  is $C^2$ at the root and $f'(\alpha) \neq 0$.
* `Muller.interp_next_eq_zero`: the Muller step lands on a zero of the quadratic interpolant.
* `Muller.sub_next_mul_eq`: Muller's error identity.
* `Muller.exists_le_mul_rpow_tribonacci`: a positive sequence with $c e_{k+2} e_{k+1} e_k \le
  e_{k+3} \le C e_{k+2} e_{k+1} e_k$ satisfies $e_{k+1} \le B e_k^\tau$.
* `Muller.exists_ball_convergesWithOrder`: Muller's method has the order $\tau$ at a simple root of
  a $C^3$ function with $f'''(\alpha) \neq 0$.

## Proof outline

The convergence of the chord method is Ostrowski's theorem `tendsto_iterate_of_abs_deriv_lt_one` of
`Numlib.NumericalAnalysis.Nonlinear.FixedPoint` for the iteration function $x \mapsto x - f(x)/q$,
whose derivative at $\alpha$ is $1 - f'(\alpha)/q$.

The secant analysis rests on the divided-difference identity
$$x_{k+1} - \alpha = (x_k - \alpha)(x_{k-1} - \alpha) \frac{f[x_{k-1}, x_k, \alpha]}{f[x_{k-1},
  x_k]},$$
which is the interpolation-error formula `DividedDifference.sub_eval_interpolate_eq_newton` for the
secant line at the node $\alpha$, and an algebraic identity in the values of $f$. Near a simple root
of a function that is $C^2$ at the root, the first divided difference is bounded away from $0$ and
the second one is bounded, both by the mean value inequality `exists_ball_abs_slope_sub_deriv_le`.
For the second one, the proof uses $f[x, y, \alpha] = g[x, y]$ with
$g = \operatorname{dslope} f \alpha$, which is $C^1$ by Hadamard's lemma in
`Numlib.Analysis.Calculus.Deriv.RootMultiplicity`. The two-sided bound $c |e_k| |e_{k-1}| \le
|e_{k+1}| \le C |e_k| |e_{k-1}|$ then gives local convergence, through the Fibonacci decay
$E_k \le \theta^{F_{k+1}}$, and, when $f''(\alpha) \neq 0$, the order $\varphi$. In the logarithmic
variables $s_k = \log(|e_{k+1}| / |e_k|^\varphi)$ the two bounds combine into the linear recursion
$s_{k+2} \le \log A + \theta s_k$ with $\theta = 1 - 1/\varphi < 1$, whose solutions are bounded
above.

Regula falsi needs no differentiability for convergence. The brackets are nested, so their two ends
converge to limits $l \le r$. The iterates, written symmetrically as chord zeros, converge to the
chord zero of $(l, f(l))$ and $(r, f(r))$. This point is a convex combination of $l$ and $r$ and
also an end of the limiting bracket, hence $l$ or $r$, and the corresponding value of $f$ is $0$.
For the linear order, the two divided differences of the secant error identity are bounded uniformly
over the bracket: from below by the minimum of $|\operatorname{dslope} f \alpha|$ on $I$, and from
above by a case split on whether the two points of the bracket are close together or far apart.

Muller's error analysis follows the secant one with one more factor. The expansion of the
interpolant about the new point gives Muller's error identity $e_{k+1} (w + d (\alpha + x_{k+1} - 2
x_k)) = -f[x_{k-2}, x_{k-1}, x_k, \alpha]\, e_{k-2} e_{k-1} e_k$ (with $e_j = \alpha - x_j$), whose
left factor tends to $f'(\alpha) \neq 0$. The sign rule of (6.30) of [quarteroni2000numerical]
enters only through $|w| \le |w \pm \sqrt{w^2 - 4 f(x_k) d}|$, which keeps the step $x_{k+1} - x_k$
short and so excludes the far zero of the parabola. The bounds on the divided differences need
second divided differences at three arbitrary nodes, where no node can play the role that $\alpha$
plays for the secant method. They come from the mean value form $f[x, y, z] = f''(\xi)/2$ of
`DividedDifference.exists_newton_three_eq` (Rolle's theorem twice for $f$ minus its interpolant).
The resulting two-sided bound $c |e_{k-2} e_{k-1} e_k| \le |e_{k+1}| \le C |e_{k-2} e_{k-1} e_k|$
gives convergence and, when $f'''(\alpha) \neq 0$, the order $\tau$. In logarithmic variables the
two bounds combine into $s_{k+3} \le L + (2 - \tau) s_{k+1} + ((\tau - 1)/\tau) s_k$. The two
coefficients are positive with sum $1 - (\tau - 1)^2/\tau < 1$, so the monotone induction of the
golden-ratio case bounds the solutions, and the companion matrix of the recursion is never
diagonalized.

## Implementation notes

* The secant, regula falsi and Muller iterations carry a state: a pair of points, or a triple for
  Muller's method. Each `step` acts on `ℝ × ℝ` or on `ℝ × ℝ × ℝ`, and `iterate f x₋₁ x₀ k` reads off
  the $k$-th point, as `Numlib.NumericalAnalysis.Nonlinear.Bisection` does with brackets.
* Lean defines $a / 0 = 0$. A secant step with $f(x_k) = f(x_{k-1})$ therefore stalls at $x_k$, and
  the theorems assume what excludes it. A chord step with $q = 0$ is the identity, and a Muller step
  with a zero denominator stalls at $x_k$.
* The chord step is the case $\mathbb{K} = \mathbb{R}$ of the Banach-space chord step
  `Newton.chordStep` (`Chord.step_eq_chordStep`).
* Muller's method is formalized only in the real regime near a simple real root, by design. There
  the radicand $w^2 - 4 f(x_k) d$ is nonnegative (`Muller.LocalData.nonneg_radicand`), so
  `Real.sqrt` is the right square root and `Muller.next` is a zero of the interpolant
  (`Muller.interp_next_eq_zero`). The complex regime, in which Muller's method started from real
  data finds the complex roots of a polynomial, is out of scope: a negative radicand is exactly a
  pair of complex-conjugate zeros of the parabola, and this regime needs the whole iteration over
  `ℂ`.
* The order theorems have the bound form of `ConvergesWithOrder`. [isaacson1994analysis], pp.
  99–101, gives the golden-ratio order of the secant method in a limit form.
  [quarteroni2000numerical], §6.4.3, prints the order of Muller's method as $p \simeq 1.84$, quotes
  it from Hildebrand without proof, and states the limit form $|e_{k+1}| / |e_k|^p \to
  |f'''(\alpha)/f'(\alpha)|/6$; the bound form proved here does not claim this limit.
* The tribonacci constant $\tau$ is not in Mathlib. It is `Real.tribonacci` of
  `Numlib.Analysis.SpecialFunctions.Tribonacci`.
-/

open Filter Topology Set

/-! ### The chord method -/

namespace Chord

variable {f : ℝ → ℝ} {q : ℝ}

/-- One step of the **chord method** with the fixed slope $q$:
$$x \mapsto x - \frac{f(x)}{q}.$$

This is (6.12) of [quarteroni2000numerical], where the slope is $q = (f(b) - f(a))/(b - a)$. For
$q = 0$ the step is the identity, since Lean defines $a / 0 = 0$. -/
noncomputable def step (f : ℝ → ℝ) (q : ℝ) (x : ℝ) : ℝ := x - f x / q

/-- Let $q \in \mathbb{R}$ and let $A \colon \mathbb{R} \to \mathbb{R}$ be a continuous linear
equivalence with $A(1) = q$. Then the chord step with slope $q$ equals the Banach-space chord
step with the frozen derivative $A$: $x - f(x)/q = x - A^{-1}(f(x))$ for every $x$.

The map $A$ is multiplication by $q$, so $A^{-1}(y) = y/q$. Through this identity the
convergence theorem `Newton.tendsto_chordIterate` applies to the scalar chord method. -/
theorem step_eq_chordStep (A : ℝ ≃L[ℝ] ℝ) (hA : A 1 = q) (x : ℝ) :
    step f q x = Newton.chordStep f A x := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hA
  have hAy : ∀ y : ℝ, A y = y * q := fun y => by
    conv_lhs => rw [← mul_one y, ← smul_eq_mul, A.map_smul, hA, smul_eq_mul]
  unfold step Newton.chordStep
  congr 1
  symm
  rw [A.symm_apply_eq, hAy, div_mul_cancel₀ _ hq]

/-- Let $f$ have the derivative $f'$ at $x$. Then the chord step $\phi(x) = x - f(x)/q$ has the
derivative $1 - f'/q$ at $x$.

At a root $\alpha$ this gives $\phi'(\alpha) = 1 - f'(\alpha)/q$, which is $1$ when
$f'(\alpha) = 0$ ([quarteroni2000numerical], §6.3.1). For $q = 0$ the step is the identity and
both sides equal $1$, since Lean defines $f'/0 = 0$. -/
theorem hasDerivAt_step {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (step f q) (1 - f' / q) x :=
  (hasDerivAt_id x).sub (hf.div_const q)

/-- For real numbers $f'$ and $q$,
$$\left|1 - \frac{f'}{q}\right| < 1 \iff 0 < \frac{f'}{q} < 2.$$

This is the local convergence condition of the chord method in the form of
[quarteroni2000numerical], §6.3.1: $q$ has the sign of $f'$ and $|q| > |f'|/2$. -/
theorem abs_one_sub_div_lt_one_iff {f' q : ℝ} : |1 - f' / q| < 1 ↔ 0 < f' / q ∧ f' / q < 2 := by
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- **Local convergence of the chord method.** Let $f(\alpha) = 0$, let $f$ have the derivative
$f'(\alpha)$ at $\alpha$, and let $0 < f'(\alpha)/q < 2$. Then there is $\delta > 0$ such that
for every $x_0$ with $|x_0 - \alpha| < \delta$ the chord iterates $x_{k+1} = x_k - f(x_k)/q$
converge to $\alpha$.

This is the local convergence result of [quarteroni2000numerical], §6.3.1. The proof applies
Ostrowski's theorem `tendsto_iterate_of_abs_deriv_lt_one` to the chord step, whose derivative at
$\alpha$ is $1 - f'(\alpha)/q$. -/
theorem tendsto_iterate {α f' : ℝ} (hα : f α = 0) (hf : HasDerivAt f f' α) (h0 : 0 < f' / q)
    (h2 : f' / q < 2) :
    ∃ δ > 0, ∀ x₀, |x₀ - α| < δ → Tendsto (fun k => (step f q)^[k] x₀) atTop (𝓝 α) :=
  tendsto_iterate_of_abs_deriv_lt_one (by simp [step, hα]) (hasDerivAt_step hf)
    (abs_one_sub_div_lt_one_iff.2 ⟨h0, h2⟩)

/-- **The error ratios of the chord method.** Let $f(\alpha) = 0$ and let $f$ have the derivative
$f'(\alpha)$ at $\alpha$. Let $(x_k)$ be a sequence of chord iterates,
$x_{k+1} = x_k - f(x_k)/q$, with $x_k \neq \alpha$ for all $k$ and $x_k \to \alpha$. Then
$$\frac{x_{k+1} - \alpha}{x_k - \alpha} \to 1 - \frac{f'(\alpha)}{q}.$$

This is (6.18) of Theorem 6.1 of [quarteroni2000numerical] for the chord step. It gives linear
convergence with the factor $|1 - f'(\alpha)/q|$, and superlinear convergence in the case
$f'(\alpha) = q$. -/
theorem tendsto_sub_div_sub {α f' : ℝ} (hα : f α = 0) (hf : HasDerivAt f f' α) {x : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = step f q (x k)) (hne : ∀ k, x k ≠ α) (hlim : Tendsto x atTop (𝓝 α)) :
    Tendsto (fun k => (x (k + 1) - α) / (x k - α)) atTop (𝓝 (1 - f' / q)) :=
  tendsto_sub_div_sub_of_hasDerivAt (hasDerivAt_step hf) (by simp [step, hα]) hx hne hlim

end Chord

/-!
### The secant method

The secant iteration acts on the pair $(x_{k-1}, x_k)$ of the last two iterates.
-/

namespace Secant

variable {f : ℝ → ℝ} {α : ℝ}

/-- One **secant step** on the pair $(x_{k-1}, x_k)$. The new pair is $(x_k, x_{k+1})$ with
$$x_{k+1} = x_k - \frac{x_k - x_{k-1}}{f(x_k) - f(x_{k-1})} f(x_k).$$

This is (6.14) of [quarteroni2000numerical]. When $f(x_k) = f(x_{k-1})$, the convention
$a / 0 = 0$ of Lean makes the step stall at $x_k$. -/
noncomputable def step (f : ℝ → ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.2, s.2 - (s.2 - s.1) / (f s.2 - f s.1) * f s.2)

/-- The **secant iterates** $x_k$ from the two initial values $x_{-1}$ and $x_0$: the second
component of the $k$-th iterate of `Secant.step` from the pair $(x_{-1}, x_0)$.

The value `iterate f xm1 x₀ k` is $x_k$; here `xm1` is the initial value $x_{-1}$. -/
noncomputable def iterate (f : ℝ → ℝ) (xm1 x₀ : ℝ) (k : ℕ) : ℝ :=
  ((step f)^[k] (xm1, x₀)).2

/-- The secant iterate of index $0$ is the initial value $x_0$. -/
@[simp]
theorem iterate_zero (f : ℝ → ℝ) (xm1 x₀ : ℝ) : iterate f xm1 x₀ 0 = x₀ := rfl

/-- The first component of the $(k+1)$-st pair of the secant iteration is the $k$-th iterate $x_k$.
So the pairs are $(x_{k-1}, x_k)$. -/
theorem fst_iterate_succ (f : ℝ → ℝ) (xm1 x₀ : ℝ) (k : ℕ) :
    ((step f)^[k + 1] (xm1, x₀)).1 = iterate f xm1 x₀ k := by
  rw [Function.iterate_succ_apply']
  rfl

/-- **The secant recurrence** (6.14) of [quarteroni2000numerical], in terms of the pair
$(u, v) = (x_{k-1}, x_k)$ after $k$ steps:
$$x_{k+1} = v - \frac{v - u}{f(v) - f(u)} f(v).$$
-/
theorem iterate_succ (f : ℝ → ℝ) (xm1 x₀ : ℝ) (k : ℕ) :
    iterate f xm1 x₀ (k + 1) = ((step f)^[k] (xm1, x₀)).2 -
      (((step f)^[k] (xm1, x₀)).2 - ((step f)^[k] (xm1, x₀)).1) /
        (f ((step f)^[k] (xm1, x₀)).2 - f ((step f)^[k] (xm1, x₀)).1) *
        f ((step f)^[k] (xm1, x₀)).2 := by
  simp [iterate, Function.iterate_succ_apply', step]

/-- The first secant iterate is
$$x_1 = x_0 - \frac{x_0 - x_{-1}}{f(x_0) - f(x_{-1})} f(x_0).$$
-/
theorem iterate_one (f : ℝ → ℝ) (xm1 x₀ : ℝ) :
    iterate f xm1 x₀ 1 = x₀ - (x₀ - xm1) / (f x₀ - f xm1) * f x₀ :=
  iterate_succ f xm1 x₀ 0

/-- **The secant recurrence** (6.14) of [quarteroni2000numerical] in terms of the iterates: for
every $k \ge 0$,
$$x_{k+2} = x_{k+1} - \frac{x_{k+1} - x_k}{f(x_{k+1}) - f(x_k)} f(x_{k+1}).$$
-/
theorem iterate_add_two (f : ℝ → ℝ) (xm1 x₀ : ℝ) (k : ℕ) :
    iterate f xm1 x₀ (k + 2) = iterate f xm1 x₀ (k + 1) -
      (iterate f xm1 x₀ (k + 1) - iterate f xm1 x₀ k) /
        (f (iterate f xm1 x₀ (k + 1)) - f (iterate f xm1 x₀ k)) * f (iterate f xm1 x₀ (k + 1)) := by
  rw [iterate_succ f xm1 x₀ (k + 1), fst_iterate_succ]
  rfl

/-- **The secant error identity.** Let $f(\alpha) = 0$, and let $x \neq y$ be real numbers, both
different from $\alpha$, with $f(x) \neq f(y)$. Then the new secant point
$z = y - \frac{y - x}{f(y) - f(x)} f(y)$ satisfies
$$z - \alpha = (y - \alpha)(x - \alpha) \frac{f[x, y, \alpha]}{f[x, y]}.$$

This is the divided-difference form of the error of the secant line, the interpolant of $f$ at
$x$ and $y$, at the node $\alpha$. It needs no smoothness: it is an algebraic identity in the
values $f(x)$, $f(y)$ and $f(\alpha) = 0$. -/
theorem sub_root_eq_mul_newton (hα : f α = 0) {x y : ℝ} (hxy : x ≠ y) (hxα : x ≠ α)
    (hyα : y ≠ α) (hf : f x ≠ f y) :
    (y - (y - x) / (f y - f x) * f y) - α =
      (y - α) * (x - α) * DividedDifference.newton f ![x, y, α] /
        DividedDifference.newton f ![x, y] := by
  rw [DividedDifference.newton_three_eq, DividedDifference.newton_two_eq _ hxy, hα]
  have h1 : x - y ≠ 0 := sub_ne_zero.2 hxy
  have h2 : x - α ≠ 0 := sub_ne_zero.2 hxα
  have h3 : y - α ≠ 0 := sub_ne_zero.2 hyα
  have h4 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have h5 : f y - f x ≠ 0 := sub_ne_zero.2 hf.symm
  field_simp
  ring

/-- **The upper error bound of a secant step.** Let $f(\alpha) = 0$, and let $x \neq y$ be real
numbers, both different from $\alpha$. Let $0 < m_1 \le |f[x, y]|$ and
$|f[x, y, \alpha]| \le M_2$. Then the new secant point $z = y - \frac{y - x}{f(y) - f(x)} f(y)$
satisfies
$$|z - \alpha| \le \frac{M_2}{m_1} |y - \alpha| |x - \alpha|.$$
-/
theorem abs_sub_root_le (hα : f α = 0) {x y m₁ M₂ : ℝ} (hxy : x ≠ y) (hxα : x ≠ α) (hyα : y ≠ α)
    (hm : 0 < m₁) (h1 : m₁ ≤ |DividedDifference.newton f ![x, y]|)
    (h2 : |DividedDifference.newton f ![x, y, α]| ≤ M₂) :
    |(y - (y - x) / (f y - f x) * f y) - α| ≤ M₂ / m₁ * (|y - α| * |x - α|) := by
  have hf : f x ≠ f y := by
    intro h
    rw [DividedDifference.newton_two_eq _ hxy, h, sub_self, zero_div, abs_zero] at h1
    exact absurd h1 (not_le.2 hm)
  rw [sub_root_eq_mul_newton hα hxy hxα hyα hf, abs_div, abs_mul, abs_mul,
    div_le_iff₀ (lt_of_lt_of_le hm h1)]
  calc |y - α| * |x - α| * |DividedDifference.newton f ![x, y, α]|
      ≤ |y - α| * |x - α| * M₂ := by gcongr
    _ = M₂ / m₁ * (|y - α| * |x - α|) * m₁ := by field_simp
    _ ≤ M₂ / m₁ * (|y - α| * |x - α|) * |DividedDifference.newton f ![x, y]| := by
        gcongr
        have : 0 ≤ M₂ := le_trans (abs_nonneg _) h2
        positivity

/-- **The lower error bound of a secant step.** Let $f(\alpha) = 0$, and let $x \neq y$ be real
numbers, both different from $\alpha$, with $f(x) \neq f(y)$. Let $|f[x, y]| \le M_1$ with
$0 < M_1$, and let $m_2 \le |f[x, y, \alpha]|$. Then the new secant point
$z = y - \frac{y - x}{f(y) - f(x)} f(y)$ satisfies
$$\frac{m_2}{M_1} |y - \alpha| |x - \alpha| \le |z - \alpha|.$$

With $0 < m_2$ this gives $z \neq \alpha$. -/
theorem le_abs_sub_root (hα : f α = 0) {x y M₁ m₂ : ℝ} (hxy : x ≠ y) (hxα : x ≠ α) (hyα : y ≠ α)
    (hf : f x ≠ f y) (hM : 0 < M₁) (h1 : |DividedDifference.newton f ![x, y]| ≤ M₁)
    (h2 : m₂ ≤ |DividedDifference.newton f ![x, y, α]|) :
    m₂ / M₁ * (|y - α| * |x - α|) ≤ |(y - (y - x) / (f y - f x) * f y) - α| := by
  have hN : DividedDifference.newton f ![x, y] ≠ 0 := by
    rw [DividedDifference.newton_two_eq _ hxy]
    exact div_ne_zero (sub_ne_zero.2 hf.symm) (sub_ne_zero.2 hxy.symm)
  rw [sub_root_eq_mul_newton hα hxy hxα hyα hf, abs_div, abs_mul, abs_mul,
    le_div_iff₀ (abs_pos.2 hN)]
  rcases le_or_gt m₂ 0 with hm₂ | hm₂
  · calc m₂ / M₁ * (|y - α| * |x - α|) * |DividedDifference.newton f ![x, y]| ≤ 0 := by
          have : m₂ / M₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hm₂ hM.le
          have : 0 ≤ |y - α| * |x - α| * |DividedDifference.newton f ![x, y]| := by positivity
          nlinarith
      _ ≤ _ := by positivity
  · calc m₂ / M₁ * (|y - α| * |x - α|) * |DividedDifference.newton f ![x, y]|
        ≤ m₂ / M₁ * (|y - α| * |x - α|) * M₁ := by gcongr
      _ = |y - α| * |x - α| * m₂ := by field_simp
      _ ≤ |y - α| * |x - α| * |DividedDifference.newton f ![x, y, α]| := by gcongr

/-! ### Local bounds on the divided differences -/

section Local

open DividedDifference

variable {ε m₁ M₁ m₂ M₂ : ℝ}

/-- **Local bounds on the divided differences near a simple root.** Let $f$ be $C^2$ at $\alpha$
with $f'(\alpha) \neq 0$, and let $\eta > 0$. Then there is $\delta > 0$ such that for all
distinct $x, y$ in the ball $(\alpha - \delta, \alpha + \delta)$
$$\frac{|f'(\alpha)|}{2} \le |f[x, y]| \le \frac{3 |f'(\alpha)|}{2},$$
and if moreover $x \neq \alpha$ and $y \neq \alpha$, then
$$\left| f[x, y, \alpha] - \frac{f''(\alpha)}{2} \right| \le \eta.$$

The hypothesis $f(\alpha) = 0$ is not needed. The first bound is
`exists_ball_abs_slope_sub_deriv_le` for $f$. The second is the same lemma for
$g = \operatorname{dslope} f \alpha$, which is $C^1$ at $\alpha$ with
$g'(\alpha) = f''(\alpha)/2$ by Hadamard's lemma, through the identity
$f[x, y, \alpha] = g[x, y]$. -/
theorem exists_ball_bounds (hf : ContDiffAt ℝ 2 f α) (hf' : deriv f α ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ Metric.ball α δ, ∀ y ∈ Metric.ball α δ, x ≠ y →
      (|deriv f α| / 2 ≤ |newton f ![x, y]| ∧ |newton f ![x, y]| ≤ 3 * |deriv f α| / 2) ∧
      (x ≠ α → y ≠ α → |newton f ![x, y, α] - iteratedDeriv 2 f α / 2| ≤ η) := by
  have hf1 : ContDiffAt ℝ 1 f α := hf.of_le (by norm_num)
  have hf2 : ContDiffAt ℝ (1 + 1 : ℕ) f α := by simpa using hf
  have hg : ContDiffAt ℝ 1 (dslope f α) α := ContDiffAt.dslope_same (n := 1) hf2
  have hg' : deriv (dslope f α) α = iteratedDeriv 2 f α / 2 := by
    rw [← iteratedDeriv_one, iteratedDeriv_dslope_same hf2,
      show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num]
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_ball_abs_slope_sub_deriv_le hf1 (half_pos (abs_pos.2 hf'))
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_ball_abs_slope_sub_deriv_le hg hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy => ⟨?_, fun hxα hyα => ?_⟩⟩
  · have hx' := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hx
    have hy' := Metric.ball_subset_ball (min_le_left δ₁ δ₂) hy
    have := h₁ x hx' y hy' hxy
    rw [newton_two_eq _ hxy]
    have h1 := abs_sub_abs_le_abs_sub ((f y - f x) / (y - x)) (deriv f α)
    have h2 := abs_sub_abs_le_abs_sub (deriv f α) ((f y - f x) / (y - x))
    rw [abs_sub_comm] at h2
    constructor <;> linarith
  · have hx' := Metric.ball_subset_ball (min_le_right δ₁ δ₂) hx
    have hy' := Metric.ball_subset_ball (min_le_right δ₁ δ₂) hy
    have := h₂ x hx' y hy' hxy
    rwa [newton_three_eq_newton_two_dslope _ α hxy hxα hyα, newton_two_eq _ hxy, ← hg']

/-- **Local bounds for the secant analysis** on the ball $B = (\alpha - \varepsilon, \alpha +
\varepsilon)$. They hold if, for all distinct $x, y \in B$,
$$m_1 \le |f[x, y]| \le M_1,$$
and, for all distinct $x, y \in B$ that are both different from $\alpha$,
$$m_2 \le |f[x, y, \alpha]| \le M_2.$$

The theorem `Secant.exists_localBounds` gives such bounds near a simple root of a function that
is $C^2$ at the root. -/
structure LocalBounds (f : ℝ → ℝ) (α ε m₁ M₁ m₂ M₂ : ℝ) : Prop where
  /-- For distinct $x, y$ in the ball, $m_1 \le |f[x, y]| \le M_1$. -/
  two : ∀ x ∈ Metric.ball α ε, ∀ y ∈ Metric.ball α ε, x ≠ y →
    m₁ ≤ |newton f ![x, y]| ∧ |newton f ![x, y]| ≤ M₁
  /-- For distinct $x, y$ in the ball, both different from $\alpha$,
  $m_2 \le |f[x, y, \alpha]| \le M_2$. -/
  three : ∀ x ∈ Metric.ball α ε, ∀ y ∈ Metric.ball α ε, x ≠ y → x ≠ α → y ≠ α →
    m₂ ≤ |newton f ![x, y, α]| ∧ |newton f ![x, y, α]| ≤ M₂

/-- If local bounds hold on a ball of radius $\varepsilon$ and $\varepsilon' \le \varepsilon$, then
the same bounds hold on the ball of radius $\varepsilon'$. -/
theorem LocalBounds.mono (hb : LocalBounds f α ε m₁ M₁ m₂ M₂) {ε' : ℝ} (h : ε' ≤ ε) :
    LocalBounds f α ε' m₁ M₁ m₂ M₂ :=
  ⟨fun x hx y hy => hb.two x (Metric.ball_subset_ball h hx) y (Metric.ball_subset_ball h hy),
    fun x hx y hy => hb.three x (Metric.ball_subset_ball h hx) y (Metric.ball_subset_ball h hy)⟩

/-- Let $f$ be $C^2$ at $\alpha$ with $f'(\alpha) \neq 0$, and let $\eta > 0$. Then there is
$\varepsilon > 0$ such that the local bounds `Secant.LocalBounds` hold on
$(\alpha - \varepsilon, \alpha + \varepsilon)$ with
$$m_1 = \frac{|f'(\alpha)|}{2}, \quad M_1 = \frac{3 |f'(\alpha)|}{2}, \quad m_2 =
  \frac{|f''(\alpha)|}{2} - \eta, \quad M_2 = \frac{|f''(\alpha)|}{2} + \eta.$$

The lower bound $m_2$ is positive when $f''(\alpha) \neq 0$ and $\eta < |f''(\alpha)|/2$. -/
theorem exists_localBounds (hf : ContDiffAt ℝ 2 f α) (hf' : deriv f α ≠ 0) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε > 0, LocalBounds f α ε (|deriv f α| / 2) (3 * |deriv f α| / 2)
      (|iteratedDeriv 2 f α| / 2 - η) (|iteratedDeriv 2 f α| / 2 + η) := by
  obtain ⟨δ, hδ, h⟩ := exists_ball_bounds hf hf' hη
  refine ⟨δ, hδ, fun x hx y hy hxy => (h x hx y hy hxy).1, fun x hx y hy hxy hxα hyα => ?_⟩
  have := (h x hx y hy hxy).2 hxα hyα
  have h1 := abs_sub_abs_le_abs_sub (newton f ![x, y, α]) (iteratedDeriv 2 f α / 2)
  have h2 := abs_sub_abs_le_abs_sub (iteratedDeriv 2 f α / 2) (newton f ![x, y, α])
  rw [abs_sub_comm] at h2
  rw [abs_div, abs_two] at h1 h2
  constructor <;> linarith

/-- A pair $(u, v) = (x_{k-1}, x_k)$ of consecutive secant iterates is **admissible** in the ball
$(\alpha - \varepsilon, \alpha + \varepsilon)$ if both points lie in the ball, $u \neq v$,
$u \neq \alpha$ and $v \neq \alpha$.

These are exactly the hypotheses of the error identity `Secant.sub_root_eq_mul_newton` apart
from $f(u) \neq f(v)$. A start equal to $\alpha$ stops the method at once, and two equal
starting values make the step stall. -/
structure IsAdmissible (α ε : ℝ) (s : ℝ × ℝ) : Prop where
  /-- The older point $u$ lies in the ball. -/
  fst_mem : s.1 ∈ Metric.ball α ε
  /-- The newer point $v$ lies in the ball. -/
  snd_mem : s.2 ∈ Metric.ball α ε
  /-- The two points are distinct. -/
  ne : s.1 ≠ s.2
  /-- The older point is not the root $\alpha$. -/
  fst_ne : s.1 ≠ α
  /-- The newer point is not the root $\alpha$. -/
  snd_ne : s.2 ≠ α

/-- Let $f(\alpha) = 0$, let local bounds hold on the ball $B$ of radius $\varepsilon > 0$ around
$\alpha$, and let $0 < m_1$. Then $f(v) \neq 0$ for every $v \in B$ with $v \neq \alpha$.

The proof uses $f(v) = (v - \alpha) f[\alpha, v]$ and the lower bound
$0 < m_1 \le |f[\alpha, v]|$. -/
theorem LocalBounds.apply_ne_zero (hα : f α = 0) (hb : LocalBounds f α ε m₁ M₁ m₂ M₂)
    (hε : 0 < ε) (hm₁ : 0 < m₁) {v : ℝ} (hv : v ∈ Metric.ball α ε) (hvα : v ≠ α) : f v ≠ 0 := by
  intro h0
  have := (hb.two α (Metric.mem_ball_self hε) v hv hvα.symm).1
  rw [newton_two_eq _ hvα.symm, h0, hα, sub_self, zero_div, abs_zero] at this
  exact absurd this (not_le.2 hm₁)

/-- **One secant step from an admissible pair.** Let $f(\alpha) = 0$, and let local bounds hold on
the ball $B$ of radius $\varepsilon > 0$ around $\alpha$, with $0 < m_1$, $0 < M_1$ and
$(M_2/m_1) \varepsilon \le 1$. Let $(u, v)$ be an admissible pair, and let $w$ be the new point
of the secant step from $(u, v)$. Then
$$\frac{m_2}{M_1} |v - \alpha| |u - \alpha| \le |w - \alpha| \le \frac{M_2}{m_1} |v - \alpha|
  |u - \alpha|,$$
$w \in B$, and $w \neq v$.

When $0 < m_2$, the new point also differs from $\alpha$
(`Secant.LocalBounds.isAdmissible_step`). -/
theorem LocalBounds.step_bounds (hα : f α = 0) (hb : LocalBounds f α ε m₁ M₁ m₂ M₂) (hε : 0 < ε)
    (hm₁ : 0 < m₁) (hM₁ : 0 < M₁) (hCε : M₂ / m₁ * ε ≤ 1) {s : ℝ × ℝ}
    (hs : IsAdmissible α ε s) :
    m₂ / M₁ * (|s.2 - α| * |s.1 - α|) ≤ |(step f s).2 - α| ∧
      |(step f s).2 - α| ≤ M₂ / m₁ * (|s.2 - α| * |s.1 - α|) ∧
      (step f s).2 ∈ Metric.ball α ε ∧ (step f s).2 ≠ s.2 := by
  obtain ⟨hu, hv, huv, huα, hvα⟩ := hs
  obtain ⟨h1, h1'⟩ := hb.two _ hu _ hv huv
  obtain ⟨h2, h2'⟩ := hb.three _ hu _ hv huv huα hvα
  have hf : f s.1 ≠ f s.2 := by
    intro h
    rw [newton_two_eq _ huv, h, sub_self, zero_div, abs_zero] at h1
    exact absurd h1 (not_le.2 hm₁)
  have hupper := abs_sub_root_le hα huv huα hvα hm₁ h1 h2'
  have hlower := le_abs_sub_root hα huv huα hvα hf hM₁ h1' h2
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans h2'
  refine ⟨hlower, hupper, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    have hv' : |s.2 - α| ≤ ε := by rw [← Real.dist_eq]; exact (Metric.mem_ball.1 hv).le
    have hu' : |s.1 - α| < ε := by rw [← Real.dist_eq]; exact Metric.mem_ball.1 hu
    calc |(step f s).2 - α| ≤ M₂ / m₁ * (|s.2 - α| * |s.1 - α|) := hupper
      _ ≤ M₂ / m₁ * (ε * |s.1 - α|) := by gcongr
      _ = M₂ / m₁ * ε * |s.1 - α| := by ring
      _ ≤ 1 * |s.1 - α| := by gcongr
      _ < ε := by rw [one_mul]; exact hu'
  · have hfv : f s.2 ≠ 0 := hb.apply_ne_zero hα hε hm₁ hv hvα
    simp only [step]
    intro h
    rw [sub_eq_self, mul_eq_zero, div_eq_zero_iff, sub_eq_zero, sub_eq_zero] at h
    rcases h with (h | h) | h
    · exact huv h.symm
    · exact hf h.symm
    · exact hfv h

/-- Under the hypotheses of `Secant.LocalBounds.step_bounds`, the pair $(v, w)$ after a secant step
from an admissible pair $(u, v)$ is admissible if and only if the new point $w$ is different
from $\alpha$. -/
theorem LocalBounds.isAdmissible_step_iff (hα : f α = 0) (hb : LocalBounds f α ε m₁ M₁ m₂ M₂)
    (hε : 0 < ε) (hm₁ : 0 < m₁) (hM₁ : 0 < M₁) (hCε : M₂ / m₁ * ε ≤ 1) {s : ℝ × ℝ}
    (hs : IsAdmissible α ε s) : IsAdmissible α ε (step f s) ↔ (step f s).2 ≠ α := by
  obtain ⟨-, -, hmem, hne⟩ := hb.step_bounds hα hε hm₁ hM₁ hCε hs
  exact ⟨fun h => h.snd_ne, fun h => ⟨hs.snd_mem, hmem, hne.symm, hs.snd_ne, h⟩⟩

/-- Under the hypotheses of `Secant.LocalBounds.step_bounds` and with $0 < m_2$, the secant step
maps an admissible pair to an admissible pair.

The condition $0 < m_2$ says that the second divided difference is bounded away from $0$, as it
is near a root with $f''(\alpha) \neq 0$. -/
theorem LocalBounds.isAdmissible_step (hα : f α = 0) (hb : LocalBounds f α ε m₁ M₁ m₂ M₂)
    (hε : 0 < ε) (hm₁ : 0 < m₁) (hM₁ : 0 < M₁) (hm₂ : 0 < m₂) (hCε : M₂ / m₁ * ε ≤ 1)
    {s : ℝ × ℝ} (hs : IsAdmissible α ε s) : IsAdmissible α ε (step f s) := by
  rw [hb.isAdmissible_step_iff hα hε hm₁ hM₁ hCε hs]
  obtain ⟨hlower, -, -, -⟩ := hb.step_bounds hα hε hm₁ hM₁ hCε hs
  intro h
  rw [h, sub_self, abs_zero] at hlower
  have : 0 < m₂ / M₁ * (|s.2 - α| * |s.1 - α|) := by
    have := abs_pos.2 (sub_ne_zero.2 hs.snd_ne)
    have := abs_pos.2 (sub_ne_zero.2 hs.fst_ne)
    positivity
  linarith

/-- If $f(\alpha) = 0$ and the newer point of a pair is $\alpha$, then the new point of the secant
step is $\alpha$ again. So once an iterate is the root, all later iterates are the root. -/
theorem snd_step_eq_of_snd_eq (hα : f α = 0) {s : ℝ × ℝ} (h : s.2 = α) : (step f s).2 = α := by
  simp [step, h, hα]

end Local

/-! ### Two recursive inequalities -/

section Sequences

/-- **Fibonacci decay.** Let $(E_k)$ be a sequence of nonnegative real numbers, and let $\theta < 1$
with $E_0 \le \theta$ and $E_1 \le \theta$. If $E_{k+2} \le E_{k+1} E_k$ for all $k$, then
$E_k \to 0$.

The proof shows $E_k \le \theta^{F_{k+1}}$, with $F_k$ the Fibonacci numbers. This is how the
upper bound $|e_{k+1}| \le C |e_k| |e_{k-1}|$ alone gives the convergence of the secant method:
an R-order, which is weaker than the order of `ConvergesWithOrder`. -/
theorem tendsto_zero_of_le_mul {E : ℕ → ℝ} {θ : ℝ} (hE : ∀ k, 0 ≤ E k) (hθ : θ < 1)
    (h0 : E 0 ≤ θ) (h1 : E 1 ≤ θ) (hrec : ∀ k, E (k + 2) ≤ E (k + 1) * E k) :
    Tendsto E atTop (𝓝 0) := by
  have hθ0 : 0 ≤ θ := (hE 0).trans h0
  have hfib : ∀ k, E k ≤ θ ^ Nat.fib (k + 1) ∧ E (k + 1) ≤ θ ^ Nat.fib (k + 2) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      calc E (k + 1 + 1) ≤ E (k + 1) * E k := hrec k
        _ ≤ θ ^ Nat.fib (k + 2) * θ ^ Nat.fib (k + 1) :=
            mul_le_mul ih.2 ih.1 (hE k) (by positivity)
        _ = θ ^ Nat.fib (k + 1 + 2) := by
            rw [← pow_add, Nat.fib_add_two (n := k + 1), add_comm]
  have hlim : Tendsto (fun k => θ ^ Nat.fib (k + 1)) atTop (𝓝 0) := by
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ).comp ?_
    refine tendsto_atTop_atTop.2 fun b => ⟨b + 4, fun n hn => ?_⟩
    exact (by omega : b ≤ n + 1).trans (Nat.le_fib_self (by omega))
  exact squeeze_zero hE (fun k => (hfib k).1) hlim

/-- **The golden-ratio order from a two-sided product recursion.** Let $(e_k)$ be a sequence of
positive real numbers, and let $0 < c$ and $C$ be real numbers with
$$c\, e_{k+1} e_k \le e_{k+2} \le C\, e_{k+1} e_k$$
for all $k$. Then there is $B > 0$ with $e_{k+1} \le B e_k^\varphi$ for all $k$, where
$\varphi = (1 + \sqrt 5)/2$ is `Real.goldenRatio`.

In the logarithmic variables $u_k = \log e_k$ and $s_k = u_{k+1} - \varphi u_k$, the upper bound
gives $s_{k+2} \le \log C + u_{k+1} - \varphi^{-1} u_{k+2}$, since
$1 - \varphi = -\varphi^{-1}$. The lower bound turns this into $s_{k+2} \le L + \theta s_k$ with
$\theta = 1 - \varphi^{-1} \in (0, 1)$, since $\varphi \theta = \varphi^{-1}$. The solutions of
this recursion stay below $\max(L / (1 - \theta), s_0, s_1)$, where $1 - \theta = \varphi^{-1}$.
[isaacson1994analysis], pp. 99–101, gives the limit form; this is the bound form that
`ConvergesWithOrder` needs. -/
theorem exists_le_mul_rpow_goldenRatio {e : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hpos : ∀ k, 0 < e k)
    (hupper : ∀ k, e (k + 2) ≤ C * (e (k + 1) * e k))
    (hlower : ∀ k, c * (e (k + 1) * e k) ≤ e (k + 2)) :
    ∃ B > 0, ∀ k, e (k + 1) ≤ B * e k ^ Real.goldenRatio := by
  have hC : 0 < C := by
    by_contra hC
    push Not at hC
    have := mul_nonpos_of_nonpos_of_nonneg hC (mul_pos (hpos 1) (hpos 0)).le
    linarith [hupper 0, hpos 2]
  set φ := Real.goldenRatio with hφ
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hφinv : φ⁻¹ = φ - 1 := by
    have h := Real.goldenRatio_sq
    field_simp
    nlinarith
  have hθ0 : 0 < 1 - φ⁻¹ := by rw [hφinv]; linarith [Real.goldenRatio_lt_two]
  have hθ1 : 1 - φ⁻¹ < 1 := by rw [hφinv]; linarith
  have hφθ : φ * (1 - φ⁻¹) = φ⁻¹ := by rw [hφinv]; nlinarith [Real.goldenRatio_sq]
  set u : ℕ → ℝ := fun k => Real.log (e k) with hu
  have hu_up : ∀ k, u (k + 2) ≤ Real.log C + (u (k + 1) + u k) := fun k => by
    have := Real.log_le_log (hpos _) (hupper k)
    rwa [Real.log_mul hC.ne' (mul_pos (hpos _) (hpos _)).ne',
      Real.log_mul (hpos _).ne' (hpos _).ne'] at this
  have hu_lo : ∀ k, Real.log c + (u (k + 1) + u k) ≤ u (k + 2) := fun k => by
    have := Real.log_le_log (mul_pos hc (mul_pos (hpos _) (hpos _))) (hlower k)
    rwa [Real.log_mul hc.ne' (mul_pos (hpos _) (hpos _)).ne',
      Real.log_mul (hpos _).ne' (hpos _).ne'] at this
  set s : ℕ → ℝ := fun k => u (k + 1) - φ * u k with hs
  set L : ℝ := Real.log C - φ⁻¹ * Real.log c with hL
  have hrec : ∀ k, s (k + 2) ≤ L + (1 - φ⁻¹) * s k := fun k => by
    have h1 := hu_up (k + 1)
    have h2 := mul_le_mul_of_nonneg_left (hu_lo k) (inv_pos.2 (zero_lt_one.trans hφ1)).le
    have h3 : φ * u (k + 2) = u (k + 2) + φ⁻¹ * u (k + 2) := by rw [hφinv]; ring
    have h4 : (1 - φ⁻¹) * (u (k + 1) - φ * u k) = u (k + 1) - φ⁻¹ * u (k + 1) - φ⁻¹ * u k := by
      rw [show (1 - φ⁻¹) * (u (k + 1) - φ * u k) = (1 - φ⁻¹) * u (k + 1) - φ * (1 - φ⁻¹) * u k
        by ring, hφθ]
      ring
    simp only [hs, hL]
    rw [h4]
    linarith
  set S : ℝ := max (L / φ⁻¹) (max (s 0) (s 1)) with hS
  have hbound : ∀ k, s k ≤ S ∧ s (k + 1) ≤ S := by
    intro k
    induction k with
    | zero => exact ⟨(le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hLS : L ≤ φ⁻¹ * S := by
        have := le_max_left (L / φ⁻¹) (max (s 0) (s 1))
        rwa [div_le_iff₀ (inv_pos.2 (zero_lt_one.trans hφ1)), mul_comm] at this
      calc s (k + 1 + 1) ≤ L + (1 - φ⁻¹) * s k := hrec k
        _ ≤ L + (1 - φ⁻¹) * S := by gcongr; exact ih.1
        _ ≤ φ⁻¹ * S + (1 - φ⁻¹) * S := by gcongr
        _ = S := by ring
  refine ⟨Real.exp S, Real.exp_pos S, fun k => ?_⟩
  have hk : u (k + 1) ≤ S + φ * u k := by
    have := (hbound k).1
    simp only [hs] at this
    linarith
  calc e (k + 1) = Real.exp (u (k + 1)) := (Real.exp_log (hpos _)).symm
    _ ≤ Real.exp (S + φ * u k) := Real.exp_le_exp.2 hk
    _ = Real.exp S * e k ^ φ := by
        rw [Real.exp_add, Real.rpow_def_of_pos (hpos k), mul_comm (Real.log _)]

end Sequences

/-! ### Local convergence and order of the secant method -/

section Convergence

open DividedDifference

variable {ε m₁ M₁ m₂ M₂ xm1 x₀ : ℝ}

/-- For every $k$, the first component of the $(k+1)$-st pair of the secant iteration from
$(x_{-1}, x_0)$ has the error $|x_k - \alpha|$.

So the errors $E_k$ of the first components of the pairs satisfy $E_0 = |x_{-1} - \alpha|$ and
$E_{k+1} = |x_k - \alpha|$. -/
theorem abs_fst_iterate_succ_sub (f : ℝ → ℝ) (xm1 x₀ α : ℝ) (k : ℕ) :
    |((step f)^[k + 1] (xm1, x₀)).1 - α| = |iterate f xm1 x₀ k - α| := by
  rw [fst_iterate_succ]

/-- **Convergence of the secant method under local bounds.** Let $f(\alpha) = 0$, and let local
bounds hold on the ball $B$ of radius $\varepsilon > 0$ around $\alpha$, with $0 < m_1$,
$0 < M_1$, $0 < M_2$ and $(M_2/m_1) \varepsilon \le 1/2$. Let the starting pair $(x_{-1}, x_0)$
be admissible. Then all secant iterates $x_k$ lie in $B$, and $x_k \to \alpha$.

Either every pair stays admissible, and the Fibonacci decay of $E_k = (M_2/m_1) |e_{k-1}|$
(`Secant.tendsto_zero_of_le_mul`) gives the convergence, or some iterate equals the root and the
method stays there. -/
theorem LocalBounds.tendsto_iterate (hα : f α = 0) (hb : LocalBounds f α ε m₁ M₁ m₂ M₂)
    (hε : 0 < ε) (hm₁ : 0 < m₁) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hCε : M₂ / m₁ * ε ≤ 1 / 2)
    (hs : IsAdmissible α ε (xm1, x₀)) :
    (∀ k, iterate f xm1 x₀ k ∈ Metric.ball α ε) ∧ Tendsto (iterate f xm1 x₀) atTop (𝓝 α) := by
  have hCε' : M₂ / m₁ * ε ≤ 1 := hCε.trans (by norm_num)
  by_cases hall : ∀ k, IsAdmissible α ε ((step f)^[k] (xm1, x₀))
  · -- every pair admissible: Fibonacci decay
    set E : ℕ → ℝ := fun k => M₂ / m₁ * |((step f)^[k] (xm1, x₀)).1 - α| with hE
    have hE0 : ∀ k, 0 ≤ E k := fun k => by positivity
    have hEθ : ∀ k, E k ≤ 1 / 2 := fun k => by
      have hmem := (hall k).fst_mem
      rw [Metric.mem_ball, Real.dist_eq] at hmem
      calc E k ≤ M₂ / m₁ * ε := by simp only [hE]; gcongr
        _ ≤ 1 / 2 := hCε
    have hrec : ∀ k, E (k + 2) ≤ E (k + 1) * E k := fun k => by
      obtain ⟨-, hup, -, -⟩ := hb.step_bounds hα hε hm₁ hM₁ hCε' (hall k)
      simp only [hE, Function.iterate_succ_apply']
      calc M₂ / m₁ * |(step f (step f ((step f)^[k] (xm1, x₀)))).1 - α|
          = M₂ / m₁ * |(step f ((step f)^[k] (xm1, x₀))).2 - α| := rfl
        _ ≤ M₂ / m₁ * (M₂ / m₁ * (|((step f)^[k] (xm1, x₀)).2 - α| *
            |((step f)^[k] (xm1, x₀)).1 - α|)) := by gcongr
        _ = M₂ / m₁ * |(step f ((step f)^[k] (xm1, x₀))).1 - α| *
            (M₂ / m₁ * |((step f)^[k] (xm1, x₀)).1 - α|) := by
            simp only [step]; ring
    have hlim := tendsto_zero_of_le_mul hE0 (by norm_num) (hEθ 0) (hEθ 1) hrec
    refine ⟨fun k => (hall k).snd_mem, ?_⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have := (hlim.comp (tendsto_add_atTop_nat 1)).const_mul (M₂ / m₁)⁻¹
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    simp only [Function.comp, hE, Real.norm_eq_abs, ← abs_fst_iterate_succ_sub f xm1 x₀ α k]
    field_simp
  · -- some pair is not admissible: the method has landed on the root
    classical
    push Not at hall
    have hk := Nat.find_spec hall
    have hmin : ∀ j < Nat.find hall, IsAdmissible α ε ((step f)^[j] (xm1, x₀)) := fun j hj =>
      not_not.1 (Nat.find_min hall hj)
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hall = j + 1 := by
      refine ⟨Nat.find hall - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 fun h => ?_)).symm⟩
      rw [h] at hk
      exact hk hs
    have hadm : IsAdmissible α ε ((step f)^[j] (xm1, x₀)) := hmin j (by omega)
    have hroot : ((step f)^[j + 1] (xm1, x₀)).2 = α := by
      rw [Function.iterate_succ_apply']
      by_contra h
      exact hk (by
        rw [hj, Function.iterate_succ_apply']
        exact (hb.isAdmissible_step_iff hα hε hm₁ hM₁ hCε' hadm).2 h)
    have hconst : ∀ i ≥ j + 1, iterate f xm1 x₀ i = α := by
      intro i hi
      obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - (j + 1), by omega⟩
      induction d with
      | zero => exact hroot
      | succ d ih =>
        rw [iterate, show j + 1 + (d + 1) = j + 1 + d + 1 by omega, Function.iterate_succ_apply']
        exact snd_step_eq_of_snd_eq hα (ih (by omega))
    refine ⟨fun i => ?_, tendsto_atTop_of_eventually_const hconst⟩
    rcases lt_or_ge i (j + 1) with hi | hi
    · exact (hmin i (by rw [hj]; omega)).snd_mem
    · rw [hconst i hi]
      exact Metric.mem_ball_self hε

/-- **Local convergence of the secant method.** Let $f(\alpha) = 0$, let $f$ be $C^2$ at $\alpha$,
and let $f'(\alpha) \neq 0$. Then there is $\varepsilon > 0$ with the following property. For
all starting values $x_{-1}, x_0 \in (\alpha - \varepsilon, \alpha + \varepsilon)$ with
$x_{-1} \neq x_0$, $x_{-1} \neq \alpha$ and $x_0 \neq \alpha$, all secant iterates lie in
$(\alpha - \varepsilon, \alpha + \varepsilon)$, and they converge to $\alpha$.

This is the local convergence result of [quarteroni2000numerical], §6.2.2. The two hypotheses
$x_{-1} \neq \alpha$ and $x_0 \neq \alpha$ exclude the trivial case in which the method stops at
the root at once; the iterates converge in that case too, but the starting pair is not
admissible. -/
theorem exists_ball_tendsto_iterate (hα : f α = 0) (hf : ContDiffAt ℝ 2 f α)
    (hf' : deriv f α ≠ 0) :
    ∃ ε > 0, ∀ xm1 ∈ Metric.ball α ε, ∀ x₀ ∈ Metric.ball α ε, xm1 ≠ x₀ → xm1 ≠ α → x₀ ≠ α →
      (∀ k, iterate f xm1 x₀ k ∈ Metric.ball α ε) ∧ Tendsto (iterate f xm1 x₀) atTop (𝓝 α) := by
  obtain ⟨δ, hδ, hb⟩ := exists_localBounds hf hf' one_pos
  set m₁ := |deriv f α| / 2 with hm₁def
  set M₂ := |iteratedDeriv 2 f α| / 2 + 1 with hM₂def
  have hm₁ : 0 < m₁ := half_pos (abs_pos.2 hf')
  have hM₁ : 0 < 3 * |deriv f α| / 2 := by positivity
  have hM₂ : 0 < M₂ := by rw [hM₂def]; positivity
  have hC : 0 < M₂ / m₁ := by positivity
  set ε := min δ (1 / (2 * (M₂ / m₁))) with hεdef
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hCε : M₂ / m₁ * ε ≤ 1 / 2 := by
    calc M₂ / m₁ * ε ≤ M₂ / m₁ * (1 / (2 * (M₂ / m₁))) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by rw [mul_one_div, mul_comm 2, ← div_div, div_self hC.ne']
  refine ⟨ε, hε, fun xm1 hxm1 x₀ hx₀ hne h1 h2 => ?_⟩
  exact (hb.mono (min_le_left _ _)).tendsto_iterate hα hε hm₁ hM₁ hM₂ hCε
    ⟨hxm1, hx₀, hne, h1, h2⟩

/-- **The secant method has the order $(1 + \sqrt 5)/2$.** Let $f(\alpha) = 0$, let $f$ be $C^2$ at
$\alpha$, and let $f'(\alpha) \neq 0$ and $f''(\alpha) \neq 0$. Then there is $\varepsilon > 0$
with the following property. For all starting values $x_{-1}, x_0 \in (\alpha - \varepsilon,
\alpha + \varepsilon)$ with $x_{-1} \neq x_0$, $x_{-1} \neq \alpha$ and $x_0 \neq \alpha$, the
secant iterates converge to $\alpha$ with the order $\varphi = (1 + \sqrt 5)/2$ in the sense of
`ConvergesWithOrder`. This is Property 6.2 of [quarteroni2000numerical].

The source cites [isaacson1994analysis], pp. 99–101, without proof, and omits the hypothesis
$f'(\alpha) \neq 0$. This hypothesis is needed: at a multiple root the secant method converges
only linearly. With $f''(\alpha) \neq 0$ every pair of iterates stays admissible
(`Secant.LocalBounds.isAdmissible_step`), so the two-sided error bound holds at every step, and
`Secant.exists_le_mul_rpow_goldenRatio` turns it into the order bound. -/
theorem exists_ball_convergesWithOrder_goldenRatio (hα : f α = 0) (hf : ContDiffAt ℝ 2 f α)
    (hf' : deriv f α ≠ 0) (hf'' : iteratedDeriv 2 f α ≠ 0) :
    ∃ ε > 0, ∀ xm1 ∈ Metric.ball α ε, ∀ x₀ ∈ Metric.ball α ε, xm1 ≠ x₀ → xm1 ≠ α → x₀ ≠ α →
      ConvergesWithOrder (iterate f xm1 x₀) α Real.goldenRatio := by
  have hη : 0 < |iteratedDeriv 2 f α| / 4 := by positivity
  obtain ⟨δ, hδ, hb⟩ := exists_localBounds hf hf' hη
  set m₁ := |deriv f α| / 2 with hm₁def
  set M₁ := 3 * |deriv f α| / 2 with hM₁def
  set m₂ := |iteratedDeriv 2 f α| / 2 - |iteratedDeriv 2 f α| / 4 with hm₂def
  set M₂ := |iteratedDeriv 2 f α| / 2 + |iteratedDeriv 2 f α| / 4 with hM₂def
  have hm₁ : 0 < m₁ := half_pos (abs_pos.2 hf')
  have hM₁ : 0 < M₁ := by positivity
  have hm₂ : 0 < m₂ := by simp only [hm₂def]; linarith
  have hM₂ : 0 < M₂ := by rw [hM₂def]; positivity
  have hC : 0 < M₂ / m₁ := by positivity
  set ε := min δ (1 / (2 * (M₂ / m₁))) with hεdef
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hCε : M₂ / m₁ * ε ≤ 1 / 2 := by
    calc M₂ / m₁ * ε ≤ M₂ / m₁ * (1 / (2 * (M₂ / m₁))) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by rw [mul_one_div, mul_comm 2, ← div_div, div_self hC.ne']
  have hCε' : M₂ / m₁ * ε ≤ 1 := hCε.trans (by norm_num)
  have hb' : LocalBounds f α ε m₁ M₁ m₂ M₂ := hb.mono (min_le_left _ _)
  refine ⟨ε, hε, fun xm1 hxm1 x₀ hx₀ hne h1 h2 => ?_⟩
  have hs : IsAdmissible α ε (xm1, x₀) := ⟨hxm1, hx₀, hne, h1, h2⟩
  refine ⟨(hb'.tendsto_iterate hα hε hm₁ hM₁ hM₂ hCε hs).2, ?_⟩
  have hall : ∀ k, IsAdmissible α ε ((step f)^[k] (xm1, x₀)) := fun k => by
    induction k with
    | zero => exact hs
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hb'.isAdmissible_step hα hε hm₁ hM₁ hm₂ hCε' ih
  set e : ℕ → ℝ := fun k => |((step f)^[k] (xm1, x₀)).1 - α| with he
  have hpos : ∀ k, 0 < e k := fun k => abs_pos.2 (sub_ne_zero.2 (hall k).fst_ne)
  have hstep : ∀ k, m₂ / M₁ * (e (k + 1) * e k) ≤ e (k + 2) ∧
      e (k + 2) ≤ M₂ / m₁ * (e (k + 1) * e k) := fun k => by
    obtain ⟨hlo, hup, -, -⟩ := hb'.step_bounds hα hε hm₁ hM₁ hCε' (hall k)
    simp only [he, Function.iterate_succ_apply']
    exact ⟨hlo, hup⟩
  obtain ⟨B, hB, hbound⟩ := exists_le_mul_rpow_goldenRatio (by positivity) hpos
    (fun k => (hstep k).2) (fun k => (hstep k).1)
  refine ⟨B, hB, Eventually.of_forall fun k => ?_⟩
  have := hbound (k + 1)
  simp only [he, abs_fst_iterate_succ_sub] at this
  simpa [Real.norm_eq_abs] using this

end Convergence

end Secant

/-!
### Regula falsi

The regula falsi iteration acts on the state $(x_k, x_{k'})$, where $x_{k'}$ is the latest earlier
iterate with $f(x_{k'}) f(x_k) < 0$.
-/

namespace RegulaFalsi

variable {f : ℝ → ℝ} {xm1 x₀ : ℝ}

/-- The **secant point** of a pair $(x, x')$: the zero
$$x - \frac{x - x'}{f(x) - f(x')} f(x)$$
of the secant line through $(x, f(x))$ and $(x', f(x'))$. For $f(x) = f(x')$ it is $x$, since
Lean defines $a / 0 = 0$. -/
noncomputable def secantPoint (f : ℝ → ℝ) (s : ℝ × ℝ) : ℝ :=
  s.1 - (s.1 - s.2) / (f s.1 - f s.2) * f s.1

/-- One **regula falsi step** on the state $(x_k, x_{k'})$. The new iterate is the secant point $z$
of the state. The new state is $(z, x_k)$ if $f(z) f(x_k) < 0$, and $(z, x_{k'})$ otherwise.

This is (6.15) of [quarteroni2000numerical]. The source takes as partner the iterate $x_{k'}$
with the maximum index $k' < k + 1$ such that $f(x_{k'}) f(x_{k+1}) < 0$. The step agrees with
this rule, because when $f(x_{k'}) f(x_k) < 0$, the inequality $f(z) f(x_{k'}) < 0$ holds
exactly when $f(z) f(x_k) \ge 0$ and $f(z) \neq 0$. -/
noncomputable def step (f : ℝ → ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  if f (secantPoint f s) * f s.1 < 0 then (secantPoint f s, s.1) else (secantPoint f s, s.2)

/-- The **regula falsi iterates** $x_k$ from the bracketing pair $x_{-1}$, $x_0$: the first
component of the $k$-th iterate of `RegulaFalsi.step` from the state $(x_0, x_{-1})$.

The value `iterate f xm1 x₀ k` is $x_k$; here `xm1` is the initial value $x_{-1}$. -/
noncomputable def iterate (f : ℝ → ℝ) (xm1 x₀ : ℝ) (k : ℕ) : ℝ :=
  ((step f)^[k] (x₀, xm1)).1

/-- The regula falsi iterate of index $0$ is the initial value $x_0$. -/
@[simp]
theorem iterate_zero (f : ℝ → ℝ) (xm1 x₀ : ℝ) : iterate f xm1 x₀ 0 = x₀ := rfl

/-- The new iterate of a regula falsi step is the secant point of the state, whichever partner the
step keeps. -/
theorem fst_step (f : ℝ → ℝ) (s : ℝ × ℝ) : (step f s).1 = secantPoint f s := by
  unfold step
  split_ifs <;> rfl

/-- The regula falsi recurrence: the iterate $x_{k+1}$ is the secant point of the $k$-th state. -/
theorem iterate_succ (f : ℝ → ℝ) (xm1 x₀ : ℝ) (k : ℕ) :
    iterate f xm1 x₀ (k + 1) = secantPoint f ((step f)^[k] (x₀, xm1)) := by
  rw [iterate, Function.iterate_succ_apply', fst_step]

/-- **The secant point of a bracketing pair lies between its points.** If $f(x) f(x') < 0$, then the
secant point of $(x, x')$ lies in the closed interval with the endpoints $x$ and $x'$.

The secant point is $x + t (x' - x)$ with the weight $t = f(x) / (f(x) - f(x')) \in [0, 1]$. -/
theorem secantPoint_mem_uIcc {s : ℝ × ℝ} (h : f s.1 * f s.2 < 0) :
    secantPoint f s ∈ uIcc s.1 s.2 := by
  have heq : secantPoint f s = s.1 + (f s.1 / (f s.1 - f s.2)) • (s.2 - s.1) := by
    simp only [secantPoint, smul_eq_mul]
    ring
  rw [heq]
  refine (convex_uIcc s.1 s.2).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ⟨?_, ?_⟩
  · rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg h1.le (by linarith)
    · exact div_nonneg_of_nonpos h1.le (by linarith)
  · rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_le_one (by linarith)]; linarith
    · rw [div_le_one_of_neg (by linarith)]; linarith

/-- **One step preserves the bracketing.** If $f(x) f(x') < 0$ for the state $(x, x')$, and the
secant point $z$ of the state satisfies $f(z) \neq 0$, then the new state $(z, x'')$ satisfies
$f(z) f(x'') < 0$. -/
theorem mul_neg_step {s : ℝ × ℝ} (h : f s.1 * f s.2 < 0) (hz : f (secantPoint f s) ≠ 0) :
    f (step f s).1 * f (step f s).2 < 0 := by
  unfold step
  split_ifs with hlt
  · exact hlt
  · simp only
    have h1 : f s.1 ≠ 0 := fun h0 => by simp [h0] at h
    have hpos : 0 < f (secantPoint f s) * f s.1 :=
      lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm (mul_ne_zero hz h1))
    nlinarith [mul_pos hpos (neg_pos.2 h), sq_nonneg (f s.1)]

/-- **The bracketing is preserved.** If $f(x_0) f(x_{-1}) < 0$ and no iterate is a zero of $f$, then
every state $(x_k, x_{k'})$ satisfies $f(x_k) f(x_{k'}) < 0$.

This is stated in [quarteroni2000numerical], §6.2.2. -/
theorem mul_neg_iterate (h : f x₀ * f xm1 < 0) (hroot : ∀ k, f (iterate f xm1 x₀ k) ≠ 0) (k : ℕ) :
    f ((step f)^[k] (x₀, xm1)).1 * f ((step f)^[k] (x₀, xm1)).2 < 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hz := hroot (k + 1)
    rw [iterate_succ] at hz
    exact mul_neg_step ih hz

/-- **The zero of the chord** through $(u, f(u))$ and $(v, f(v))$, written as
$$u - f(u) \frac{v - u}{f(v) - f(u)}.$$
This is the secant point, written so that its symmetry in $u$ and $v$ can be stated. -/
noncomputable def chord (f : ℝ → ℝ) (u v : ℝ) : ℝ := u - f u * ((v - u) / (f v - f u))

/-- The secant point of a state $(u, v)$ is the chord zero of $u$ and $v$. -/
theorem secantPoint_eq_chord (f : ℝ → ℝ) (s : ℝ × ℝ) : secantPoint f s = chord f s.1 s.2 := by
  rw [secantPoint, chord, ← neg_sub (f s.2) (f s.1), ← neg_sub s.2 s.1, neg_div_neg_eq]
  ring

/-- **The chord zero is symmetric** in its two points: if $f(u) \neq f(v)$, the chord zero of $u$
and $v$ equals the chord zero of $v$ and $u$. -/
theorem chord_comm {u v : ℝ} (hne : f u ≠ f v) : chord f u v = chord f v u := by
  have h : f v - f u ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h' : f u - f v ≠ 0 := sub_ne_zero.mpr hne
  rw [chord, chord]
  field_simp
  ring

/-- **The step stalls at an exact root.** If the iterate $x$ of the state $(x, x')$ satisfies
$f(x) = 0$, then the regula falsi step maps the state to itself. -/
theorem step_eq_self {s : ℝ × ℝ} (hz : f s.1 = 0) : step f s = s := by
  have hp : secantPoint f s = s.1 := by simp [secantPoint, hz]
  unfold step
  rw [hp, hz, zero_mul]
  simp

/-- The bracket partner of the next state is one of the two points of the present state. -/
theorem snd_step_eq (f : ℝ → ℝ) (s : ℝ × ℝ) : (step f s).2 = s.1 ∨ (step f s).2 = s.2 := by
  unfold step
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The states stay in the starting interval.** Let $f(x_0) f(x_{-1}) < 0$, and let $I$ be the
closed interval with the endpoints $x_{-1}$ and $x_0$. Then for every $k$, both points of the
$k$-th state $(x_k, x_{k'})$ lie in $I$, and either $f(x_k) = 0$ or $f(x_k) f(x_{k'}) < 0$.

This is stated in [quarteroni2000numerical], §6.2.2. When $f(x_k) = 0$, the method stays at
$x_k$. -/
theorem state_mem_uIcc (h : f x₀ * f xm1 < 0) (k : ℕ) :
    ((step f)^[k] (x₀, xm1)).1 ∈ uIcc xm1 x₀ ∧ ((step f)^[k] (x₀, xm1)).2 ∈ uIcc xm1 x₀ ∧
      (f ((step f)^[k] (x₀, xm1)).1 = 0 ∨
        f ((step f)^[k] (x₀, xm1)).1 * f ((step f)^[k] (x₀, xm1)).2 < 0) := by
  induction k with
  | zero => exact ⟨right_mem_uIcc, left_mem_uIcc, Or.inr h⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    set s := (step f)^[k] (x₀, xm1) with hs
    rcases h3 with h3 | h3
    · rw [step_eq_self h3]
      exact ⟨h1, h2, Or.inl h3⟩
    · have hz : secantPoint f s ∈ uIcc xm1 x₀ :=
        uIcc_subset_uIcc h1 h2 (secantPoint_mem_uIcc h3)
      refine ⟨by rw [fst_step]; exact hz, ?_, ?_⟩
      · unfold step
        split_ifs
        · exact h1
        · exact h2
      · by_cases hfz : f (secantPoint f s) = 0
        · exact Or.inl (by rw [fst_step]; exact hfz)
        · exact Or.inr (mul_neg_step h3 hfz)

/-- **The iterates stay in the starting interval.** If $f(x_0) f(x_{-1}) < 0$, then every regula
falsi iterate $x_k$ lies in the closed interval with the endpoints $x_{-1}$ and $x_0$.

[quarteroni2000numerical], §6.2.2, states: "unlike the secant method, the iterates generated by
(6.15) are all contained within the starting interval $[x^{(-1)}, x^{(0)}]$". -/
theorem iterate_mem_uIcc (h : f x₀ * f xm1 < 0) (k : ℕ) :
    iterate f xm1 x₀ k ∈ uIcc xm1 x₀ :=
  (state_mem_uIcc h k).1

/-- **Convergence of regula falsi.** Let $I$ be the closed interval with the endpoints $x_{-1}$ and
$x_0$, let $f$ be continuous on $I$ with $f(x_0) f(x_{-1}) < 0$, and let $\alpha$ be the only
zero of $f$ in $I$: every $y \in I$ with $f(y) = 0$ equals $\alpha$. Then the regula falsi
iterates converge to $\alpha$.

This is the convergence result of [quarteroni2000numerical], §6.2.2. The two ends of the bracket
are monotone and bounded, so they converge to limits $l \le r$. When $f(l) \neq f(r)$, the
iterates, which are chord zeros, converge to the chord zero $z$ of $(l, f(l))$ and $(r, f(r))$.
Every chord zero becomes an end of the next bracket, so it lies outside $(l, r)$, and so does
$z$. As a convex combination of $l$ and $r$, the point $z$ is then $l$ or $r$, the corresponding
value of $f$ is $0$, and $z = \alpha$ by uniqueness. When $f(l) = f(r)$, the inequality
$f(l) f(r) \le 0$ gives $f(l) = f(r) = 0$, so $l = r = \alpha$ and the iterates are squeezed. An
iterate that is an exact root is a fixed point of the step (`RegulaFalsi.step_eq_self`), so that
case is separate. -/
theorem tendsto_iterate (hf : ContinuousOn f (uIcc xm1 x₀)) (h : f x₀ * f xm1 < 0) {α : ℝ}
    (huniq : ∀ y ∈ uIcc xm1 x₀, f y = 0 → y = α) :
    Tendsto (iterate f xm1 x₀) atTop (𝓝 α) := by
  by_cases hroot : ∃ k, f (iterate f xm1 x₀ k) = 0
  · -- an iterate is an exact root: the iteration stalls there
    obtain ⟨k, hk⟩ := hroot
    have hstall : ∀ j, k ≤ j → (step f)^[j] (x₀, xm1) = (step f)^[k] (x₀, xm1) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => rw [Function.iterate_succ_apply', ih, step_eq_self hk]
    have hαk : iterate f xm1 x₀ k = α := huniq _ (iterate_mem_uIcc h k) hk
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop k] with j hj
    rw [iterate, hstall j hj, ← iterate, hαk]
  · simp only [not_exists] at hroot
    obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ × ℝ, ∀ k, S k = (step f)^[k] (x₀, xm1) := ⟨_, fun _ => rfl⟩
    obtain ⟨L, hLdef⟩ : ∃ L : ℕ → ℝ, ∀ k, L k = min (S k).1 (S k).2 := ⟨_, fun _ => rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R : ℕ → ℝ, ∀ k, R k = max (S k).1 (S k).2 := ⟨_, fun _ => rfl⟩
    have hx : ∀ k, iterate f xm1 x₀ k = (S k).1 := fun k => by rw [hS]; rfl
    have hbr : ∀ k, f (S k).1 * f (S k).2 < 0 := fun k => by
      rw [hS]; exact mul_neg_iterate h hroot k
    have hfne : ∀ k, f (S k).1 ≠ f (S k).2 := fun k hEq => by
      have := hbr k; rw [hEq] at this; nlinarith [sq_nonneg (f (S k).2)]
    have hmem : ∀ k, (S k).1 ∈ uIcc xm1 x₀ ∧ (S k).2 ∈ uIcc xm1 x₀ := fun k => by
      rw [hS]; exact ⟨(state_mem_uIcc h k).1, (state_mem_uIcc h k).2.1⟩
    have hLmem : ∀ k, L k ∈ uIcc xm1 x₀ := fun k => by
      rw [hLdef]
      rcases le_total (S k).1 (S k).2 with hle | hle
      · rw [min_eq_left hle]; exact (hmem k).1
      · rw [min_eq_right hle]; exact (hmem k).2
    have hRmem : ∀ k, R k ∈ uIcc xm1 x₀ := fun k => by
      rw [hRdef]
      rcases le_total (S k).1 (S k).2 with hle | hle
      · rw [max_eq_right hle]; exact (hmem k).2
      · rw [max_eq_left hle]; exact (hmem k).1
    have hLR : ∀ k, L k ≤ R k := fun k => by rw [hLdef, hRdef]; exact min_le_max
    have hfLR : ∀ k, f (L k) * f (R k) < 0 := fun k => by
      rw [hLdef, hRdef]
      rcases le_total (S k).1 (S k).2 with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact hbr k
      · rw [min_eq_right hle, max_eq_left hle, mul_comm]; exact hbr k
    -- the brackets are nested
    have huI : ∀ k, uIcc (S k).1 (S k).2 = Icc (L k) (R k) := fun k => by
      rw [hLdef, hRdef]; rfl
    have hnext : ∀ k, (S (k + 1)).1 ∈ Icc (L k) (R k) ∧ (S (k + 1)).2 ∈ Icc (L k) (R k) := by
      intro k
      have hsucc : S (k + 1) = step f (S k) := by rw [hS, hS, Function.iterate_succ_apply']
      constructor
      · rw [hsucc, fst_step, ← huI k]
        exact secantPoint_mem_uIcc (hbr k)
      · rw [hsucc]
        rcases snd_step_eq f (S k) with he | he <;> rw [he, ← huI k]
        · exact left_mem_uIcc
        · exact right_mem_uIcc
    have hLmono : Monotone L := monotone_nat_of_le_succ fun k => by
      rw [hLdef (k + 1)]
      exact le_min (hnext k).1.1 (hnext k).2.1
    have hRanti : Antitone R := antitone_nat_of_succ_le fun k => by
      rw [hRdef (k + 1)]
      exact max_le (hnext k).1.2 (hnext k).2.2
    have hbddL : BddAbove (range L) :=
      ⟨R 0, by rintro _ ⟨k, rfl⟩; exact (hLR k).trans (hRanti (Nat.zero_le k))⟩
    have hbddR : BddBelow (range R) :=
      ⟨L 0, by rintro _ ⟨k, rfl⟩; exact (hLmono (Nat.zero_le k)).trans (hLR k)⟩
    obtain ⟨l, htL⟩ : ∃ l, Tendsto L atTop (𝓝 l) := ⟨_, tendsto_atTop_ciSup hLmono hbddL⟩
    obtain ⟨r, htR⟩ : ∃ r, Tendsto R atTop (𝓝 r) := ⟨_, tendsto_atTop_ciInf hRanti hbddR⟩
    have hLle : ∀ k, L k ≤ l := fun k => hLmono.ge_of_tendsto htL k
    have hRge : ∀ k, r ≤ R k := fun k => hRanti.le_of_tendsto htR k
    have hlr : l ≤ r := le_of_tendsto_of_tendsto' htL htR hLR
    have hclosed : IsClosed (uIcc xm1 x₀) := isClosed_Icc
    have hlmem : l ∈ uIcc xm1 x₀ := hclosed.mem_of_tendsto htL (Eventually.of_forall hLmem)
    have hrmem : r ∈ uIcc xm1 x₀ := hclosed.mem_of_tendsto htR (Eventually.of_forall hRmem)
    have hfL : Tendsto (fun k => f (L k)) atTop (𝓝 (f l)) :=
      (hf l hlmem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within L htL
        (Eventually.of_forall hLmem))
    have hfR : Tendsto (fun k => f (R k)) atTop (𝓝 (f r)) :=
      (hf r hrmem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within R htR
        (Eventually.of_forall hRmem))
    have hflr : f l * f r ≤ 0 :=
      le_of_tendsto (hfL.mul hfR) (Eventually.of_forall fun k => (hfLR k).le)
    by_cases hne : f l = f r
    · -- the bracket collapses to the root
      have hfl0 : f l = 0 := by nlinarith [hflr, sq_nonneg (f l)]
      have hl : l = α := huniq l hlmem hfl0
      have hr : r = α := huniq r hrmem (by rw [← hne]; exact hfl0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hl ▸ htL) (hr ▸ htR) (fun k => ?_)
        (fun k => ?_)
      · rw [hx, hLdef]; exact min_le_left _ _
      · rw [hx, hRdef]; exact le_max_left _ _
    · -- the chord zeros converge to an end of the limiting bracket
      have hden : f r - f l ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hchord : ∀ k, (S (k + 1)).1 = chord f (L k) (R k) := by
        intro k
        have hsucc : S (k + 1) = step f (S k) := by rw [hS, hS, Function.iterate_succ_apply']
        rw [hsucc, fst_step, secantPoint_eq_chord, hLdef, hRdef]
        rcases le_total (S k).1 (S k).2 with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
        · rw [min_eq_right hle, max_eq_left hle]
          exact chord_comm (hfne k)
      have htc : Tendsto (fun k => chord f (L k) (R k)) atTop (𝓝 (chord f l r)) := by
        simp only [chord]
        exact htL.sub (hfL.mul ((htR.sub htL).div (hfR.sub hfL) hden))
      have hout : ∀ k, chord f (L k) (R k) ∈ Iic l ∪ Ici r := by
        intro k
        rw [← hchord k]
        rcases le_total (S (k + 1)).1 (S (k + 1)).2 with hle | hle
        · refine Or.inl ?_
          have hh := hLle (k + 1)
          rw [hLdef (k + 1), min_eq_left hle] at hh
          exact hh
        · refine Or.inr ?_
          have hh := hRge (k + 1)
          rw [hRdef (k + 1), max_eq_left hle] at hh
          exact hh
      have hzmem : chord f l r ∈ Iic l ∪ Ici r :=
        (isClosed_Iic.union isClosed_Ici).mem_of_tendsto htc (Eventually.of_forall hout)
      -- the chord zero is a convex combination of the two ends
      have ht01 : 0 ≤ -f l / (f r - f l) ∧ -f l / (f r - f l) ≤ 1 := by
        rcases mul_nonpos_iff.1 hflr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hd : f r - f l < 0 := by
            rcases lt_or_eq_of_le (by linarith : f r - f l ≤ 0) with hh | hh
            · exact hh
            · exact absurd (by linarith : f l = f r) hne
          exact ⟨div_nonneg_of_nonpos (by linarith) hd.le, by rw [div_le_one_of_neg hd]; linarith⟩
        · have hd : 0 < f r - f l := by
            rcases lt_or_eq_of_le (by linarith : (0 : ℝ) ≤ f r - f l) with hh | hh
            · exact hh
            · exact absurd (by linarith : f l = f r) hne
          exact ⟨div_nonneg (by linarith) hd.le, by rw [div_le_one hd]; linarith⟩
      have hzform : chord f l r = l + (-f l / (f r - f l)) * (r - l) := by
        rw [chord]; field_simp; ring
      have hzl : l ≤ chord f l r := by
        rw [hzform]; nlinarith [ht01.1, sub_nonneg.2 hlr]
      have hzr : chord f l r ≤ r := by
        rw [hzform]; nlinarith [ht01.2, sub_nonneg.2 hlr, ht01.1]
      have hz : chord f l r = l ∨ chord f l r = r := by
        rcases hzmem with h1 | h1
        · exact Or.inl (le_antisymm h1 hzl)
        · exact Or.inr (le_antisymm hzr h1)
      have hlt : l < r := lt_of_le_of_ne hlr fun heq => hne (by rw [heq])
      have hzα : chord f l r = α := by
        rcases hz with hz | hz
        · have hfl : f l = 0 := by
            rw [hzform] at hz
            have hrl : r - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlt.ne)
            have h0 : -f l / (f r - f l) * (r - l) = 0 := by linarith
            rcases mul_eq_zero.1 h0 with h1 | h1
            · rcases div_eq_zero_iff.1 h1 with h2 | h2
              · linarith
              · exact absurd h2 hden
            · exact absurd h1 hrl
          rw [hz]
          exact huniq l hlmem hfl
        · have hfr : f r = 0 := by
            rw [hzform] at hz
            have hrl : r - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlt.ne)
            have h0 : -f l / (f r - f l) * (r - l) = r - l := by linarith
            have h1 : (-f l / (f r - f l) - 1) * (r - l) = 0 := by
              have he : (-f l / (f r - f l) - 1) * (r - l)
                  = -f l / (f r - f l) * (r - l) - (r - l) := by ring
              rw [he, h0, sub_self]
            rcases mul_eq_zero.1 h1 with h2 | h2
            · have h3 : -f l / (f r - f l) = 1 := by linarith
              field_simp at h3
              linarith
            · exact absurd h2 hrl
          rw [hz]
          exact huniq r hrmem hfr
      rw [← tendsto_add_atTop_iff_nat 1]
      refine Tendsto.congr ?_ (hzα ▸ htc)
      intro k
      rw [hx, hchord k]

/-!
### The linear order of convergence of regula falsi

The order statement applies the secant error bound `Secant.abs_sub_root_le` to the bracketing pair
$(x_k, x_{k'})$: $|e_{k+1}| \le (M_2/m_1) |e_k| |e_{k'}|$, with $m_1$ a lower bound for the first
divided difference $f[x_{k'}, x_k]$ and $M_2$ an upper bound for the second one,
$f[x_{k'}, x_k, \alpha]$. Since $|e_{k'}|$ is at most the length of the starting interval $I$, this
is linear convergence. The two bounds are uniform over the bracket rather than local, and so the
proof does not need to know which endpoint is eventually frozen. Let
$g = \operatorname{dslope} f \alpha$.

* The lower bound is $|f[u, v]| \ge \min_I |g|$. Indeed $f(u) = (u - \alpha) g(u)$ and
  $f(v) = (v - \alpha) g(v)$ with $(u - \alpha)(v - \alpha) < 0$, because the root separates a
  bracketing pair. So $g(u)$ and $g(v)$ have the same sign, and the numerator of $f[u, v] = ((v -
  \alpha) g(v) - (u - \alpha) g(u)) / (v - u)$ is a sum of two terms of the same sign. The function
  $g$ is continuous and has no zero on the compact interval $I$, because $\alpha$ is the only root
  and $g(\alpha) = f'(\alpha) \neq 0$; so $|g|$ is bounded away from $0$ on $I$.
* The upper bound uses $f[u, v, \alpha] = g[u, v]$. This is at most $|g'(\alpha)| + 1$ when $u$ and
  $v$ both lie in a small ball around $\alpha$, by the mean value inequality
  `exists_ball_abs_slope_sub_deriv_le` for the $C^1$ function $g$, and at most
  $4 \sup_I |g| / \delta$ when $u$ and $v$ are at least $\delta/2$ apart. The iterates converge to
  $\alpha$, so eventually $x_k$ lies in the small ball and one of the two cases applies.

No convexity and no hypothesis on $f''(\alpha)$ enter. The hypothesis that $f$ is $C^2$ at $\alpha$
is used only to make $g$ continuously differentiable at $\alpha$, by Hadamard's lemma.
-/

/-- **The method stalls at an exact root.** If the $k$-th regula falsi iterate is a zero of $f$,
then the $j$-th state equals the $k$-th state for every $j \ge k$. -/
theorem state_eq_of_apply_eq_zero {k : ℕ} (hk : f ((step f)^[k] (x₀, xm1)).1 = 0) {j : ℕ}
    (hj : k ≤ j) : (step f)^[j] (x₀, xm1) = (step f)^[k] (x₀, xm1) := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [Function.iterate_succ_apply', ih, step_eq_self hk]

/-- **The root separates a bracketing pair.** Let $I$ be the closed interval with the endpoints
$x_{-1}$ and $x_0$, let $f$ be continuous on $I$, and let $\alpha$ be the only zero of $f$ in
$I$. If $u, v \in I$ satisfy $f(u) f(v) < 0$, then $(u - \alpha)(v - \alpha) < 0$.

The intermediate value theorem gives a zero strictly between $u$ and $v$, and uniqueness
identifies it with $\alpha$. -/
theorem sub_mul_sub_neg_of_mul_neg (hf : ContinuousOn f (uIcc xm1 x₀)) {α u v : ℝ}
    (huniq : ∀ y ∈ uIcc xm1 x₀, f y = 0 → y = α) (hu : u ∈ uIcc xm1 x₀) (hv : v ∈ uIcc xm1 x₀)
    (hfuv : f u * f v < 0) : (u - α) * (v - α) < 0 := by
  have hsub : uIcc u v ⊆ uIcc xm1 x₀ := uIcc_subset_uIcc hu hv
  have hle : min u v ≤ max u v := min_le_max
  have hcont : ContinuousOn f (Icc (min u v) (max u v)) := hf.mono hsub
  have hmul : f (min u v) * f (max u v) < 0 := by
    rcases le_total u v with hle' | hle'
    · rwa [min_eq_left hle', max_eq_right hle']
    · rw [min_eq_right hle', max_eq_left hle', mul_comm]; exact hfuv
  obtain ⟨β, hβ, hfβ⟩ := exists_eq_zero_Ioo_of_mul_neg hle hcont hmul
  have hβα : β = α := huniq β (hsub (Ioo_subset_Icc_self hβ)) hfβ
  subst hβα
  rcases le_total u v with hle' | hle'
  · rw [min_eq_left hle', max_eq_right hle'] at hβ
    nlinarith [hβ.1, hβ.2]
  · rw [min_eq_right hle', max_eq_left hle'] at hβ
    nlinarith [hβ.1, hβ.2]

/-- **A lower bound for the first divided difference at a bracketing pair.** Let $f(\alpha) = 0$,
let $u \neq v$ with $(u - \alpha)(v - \alpha) < 0$ and $f(u) f(v) < 0$, and let $m > 0$ satisfy
$m \le |g(u)|$ and $m \le |g(v)|$, where $g = \operatorname{dslope} f \alpha$. Then
$m \le |f[u, v]|$.

The identities $f(u) = (u - \alpha) g(u)$ and $f(v) = (v - \alpha) g(v)$ (`sub_smul_dslope`) and
the two sign conditions give $g(u) g(v) > 0$. Then the numerator of $f[u, v] = ((v - \alpha)
g(v) - (u - \alpha) g(u)) / (v - u)$ is a sum of two terms of the same sign, of total modulus at
least $m |v - u|$. -/
theorem le_abs_newton_two_of_mul_neg {α m u v : ℝ} (hα : f α = 0) (huv : u ≠ v)
    (hsign : (u - α) * (v - α) < 0) (hfuv : f u * f v < 0) (hm : 0 < m)
    (hgu : m ≤ |dslope f α u|) (hgv : m ≤ |dslope f α v|) :
    m ≤ |DividedDifference.newton f ![u, v]| := by
  set gu := dslope f α u with hgudef
  set gv := dslope f α v with hgvdef
  have hfu : f u = (u - α) * gu := by
    have h := sub_smul_dslope f α u
    simp only [smul_eq_mul] at h
    rw [hα, sub_zero] at h
    exact h.symm
  have hfv : f v = (v - α) * gv := by
    have h := sub_smul_dslope f α v
    simp only [smul_eq_mul] at h
    rw [hα, sub_zero] at h
    exact h.symm
  have hkey : ((u - α) * (v - α)) * (gu * gv) < 0 := by
    rw [hfu, hfv] at hfuv; nlinarith [hfuv]
  have hprod : 0 < gu * gv := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hvu : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  have hsq1 : m ^ 2 ≤ gu ^ 2 := by nlinarith [abs_nonneg gu, sq_abs gu]
  have hsq2 : m ^ 2 ≤ gv ^ 2 := by nlinarith [abs_nonneg gv, sq_abs gv]
  have hsq3 : m ^ 2 ≤ gu * gv := by
    have h : m ^ 2 ≤ |gu| * |gv| := by nlinarith [abs_nonneg gu, abs_nonneg gv]
    rwa [← abs_mul, abs_of_pos hprod] at h
  rw [DividedDifference.newton_two_eq _ huv, hfu, hfv, abs_div, le_div_iff₀ (abs_pos.2 hvu)]
  have key : (m * |v - u|) ^ 2 ≤ ((v - α) * gv - (u - α) * gu) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [mul_nonneg (sq_nonneg (v - α)) (sub_nonneg.2 hsq2),
      mul_nonneg (sq_nonneg (u - α)) (sub_nonneg.2 hsq1),
      mul_nonneg (neg_nonneg.2 hsign.le) (sub_nonneg.2 hsq3)]
  nlinarith [abs_nonneg ((v - α) * gv - (u - α) * gu), sq_abs ((v - α) * gv - (u - α) * gu)]

/-- **Regula falsi converges linearly.** Let $I$ be the closed interval with the endpoints $x_{-1}$
and $x_0$, let $f$ be continuous on $I$ with $f(x_0) f(x_{-1}) < 0$, and let $\alpha$ be the
only zero of $f$ in $I$. Let $f$ be $C^2$ at $\alpha$ with $f'(\alpha) \neq 0$. Then the regula
falsi iterates converge to $\alpha$ with the order $1$ in the sense of `ConvergesWithOrder`,
that is, Definition 6.1 of [quarteroni2000numerical].

[quarteroni2000numerical], §6.2.2, states that "the Regula Falsi method has linear convergence
order", and quotes it from Ralston and Rabinowitz without proof. The hypothesis
$f''(\alpha) \neq 0$ of the source is not needed, and neither is a convexity assumption that
identifies the endpoint that is eventually frozen. The constant of the proof is
$M_2 |x_0 - x_{-1}| / m_1$, with $m_1$ and $M_2$ the uniform bounds on the two divided
differences described in the section comment above. -/
theorem convergesWithOrder_one_iterate (hf : ContinuousOn f (uIcc xm1 x₀)) (h : f x₀ * f xm1 < 0)
    {α : ℝ} (huniq : ∀ y ∈ uIcc xm1 x₀, f y = 0 → y = α) (hC : ContDiffAt ℝ 2 f α)
    (hf' : deriv f α ≠ 0) : ConvergesWithOrder (iterate f xm1 x₀) α 1 := by
  refine ⟨tendsto_iterate hf h huniq, ?_⟩
  -- the root, and its position strictly inside the bracket
  have hxne : xm1 ≠ x₀ := by
    intro heq
    rw [heq] at h
    nlinarith [sq_nonneg (f x₀)]
  have hle : min xm1 x₀ ≤ max xm1 x₀ := min_le_max
  have hmul : f (min xm1 x₀) * f (max xm1 x₀) < 0 := by
    rcases le_total xm1 x₀ with hle' | hle'
    · rw [min_eq_left hle', max_eq_right hle', mul_comm]; exact h
    · rwa [min_eq_right hle', max_eq_left hle']
  obtain ⟨β, hβ, hfβ⟩ := exists_eq_zero_Ioo_of_mul_neg hle hf hmul
  have hβα : β = α := huniq β (Ioo_subset_Icc_self hβ) hfβ
  subst hβα
  have hα : f β = 0 := hfβ
  have hαI : β ∈ uIcc xm1 x₀ := Ioo_subset_Icc_self hβ
  have hInhds : uIcc xm1 x₀ ∈ 𝓝 β :=
    Filter.mem_of_superset (Ioo_mem_nhds hβ.1 hβ.2) Ioo_subset_Icc_self
  -- the divided slope `g = dslope f β` is continuous and zero-free on the bracket
  have hdiff : DifferentiableAt ℝ f β := hC.differentiableAt (by norm_num)
  have hgc : ContinuousOn (dslope f β) (uIcc xm1 x₀) := (continuousOn_dslope hInhds).2 ⟨hf, hdiff⟩
  have hgne : ∀ x ∈ uIcc xm1 x₀, dslope f β x ≠ 0 := by
    intro x hx
    rcases eq_or_ne x β with rfl | hxa
    · rw [dslope_same]; exact hf'
    · rw [dslope_of_ne _ hxa, slope_def_field]
      refine div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 hxa)
      intro hfx
      exact hxa (huniq x hx (by rw [hfx, hα]))
  obtain ⟨m, hmpos, hmg⟩ : ∃ m, 0 < m ∧ ∀ x ∈ uIcc xm1 x₀, m ≤ |dslope f β x| := by
    obtain ⟨z, hzI, hz⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hgc.abs
    exact ⟨|dslope f β z|, abs_pos.2 (hgne z hzI), fun x hx => hz hx⟩
  obtain ⟨Mg, hMg⟩ := isCompact_uIcc.exists_bound_of_continuousOn hgc
  -- the `C¹` bound for `g` near the root
  have hC2 : ContDiffAt ℝ (1 + 1 : ℕ) f β := by simpa using hC
  have hgC1 : ContDiffAt ℝ 1 (dslope f β) β := ContDiffAt.dslope_same (n := 1) hC2
  obtain ⟨δ, hδ, hball⟩ := exists_ball_abs_slope_sub_deriv_le hgC1 one_pos
  set M₂ : ℝ := max (|deriv (dslope f β) β| + 1) (4 * Mg / δ) with hM₂def
  have hM₂pos : 0 < M₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hspan : max xm1 x₀ - min xm1 x₀ ≤ |xm1 - x₀| := by
    rcases le_total xm1 x₀ with hle' | hle'
    · rw [min_eq_left hle', max_eq_right hle', abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [min_eq_right hle', max_eq_left hle', abs_of_nonneg (by linarith)]
  have hdiam : ∀ a ∈ uIcc xm1 x₀, |a - β| ≤ |xm1 - x₀| := by
    intro a ha
    rw [abs_sub_le_iff]
    constructor <;> linarith [ha.1, ha.2, hαI.1, hαI.2]
  refine ⟨M₂ / m * |xm1 - x₀|, by positivity, ?_⟩
  by_cases hroot : ∃ k, f (iterate f xm1 x₀ k) = 0
  · -- an iterate is an exact root: the method stalls there
    obtain ⟨k, hk⟩ := hroot
    have hstall : ∀ j, k ≤ j → iterate f xm1 x₀ j = β := by
      intro j hj
      have hj' := state_eq_of_apply_eq_zero (f := f) (x₀ := x₀) (xm1 := xm1) hk hj
      rw [iterate, hj', ← iterate]
      exact huniq _ (iterate_mem_uIcc h k) hk
    filter_upwards [eventually_ge_atTop k] with j hj
    rw [hstall j hj, hstall (j + 1) (by omega)]
    simp
  · simp only [not_exists] at hroot
    filter_upwards [(tendsto_iterate hf h huniq).eventually
      (Metric.ball_mem_nhds β (half_pos hδ))] with k hk
    have hbr : f ((step f)^[k] (x₀, xm1)).1 * f ((step f)^[k] (x₀, xm1)).2 < 0 :=
      mul_neg_iterate h hroot k
    set s := (step f)^[k] (x₀, xm1) with hsdef
    set v := s.1 with hvdef
    set u := s.2 with hudef
    have hvI : v ∈ uIcc xm1 x₀ := (state_mem_uIcc h k).1
    have huI : u ∈ uIcc xm1 x₀ := (state_mem_uIcc h k).2.1
    have hfv : f v ≠ 0 := fun h0 => by rw [h0, zero_mul] at hbr; exact lt_irrefl _ hbr
    have hfu : f u ≠ 0 := fun h0 => by rw [h0, mul_zero] at hbr; exact lt_irrefl _ hbr
    have hva : v ≠ β := fun h0 => hfv (by rw [h0, hα])
    have hua : u ≠ β := fun h0 => hfu (by rw [h0, hα])
    have huv : u ≠ v := by
      intro h0
      rw [h0] at hbr
      nlinarith [sq_nonneg (f v)]
    have hsign : (u - β) * (v - β) < 0 :=
      sub_mul_sub_neg_of_mul_neg hf huniq huI hvI (by rw [mul_comm]; exact hbr)
    have hden : m ≤ |DividedDifference.newton f ![u, v]| :=
      le_abs_newton_two_of_mul_neg hα huv hsign (by rw [mul_comm]; exact hbr) hmpos
        (hmg u huI) (hmg v hvI)
    have hvclose : |v - β| < δ / 2 := by
      have hveq : v = iterate f xm1 x₀ k := rfl
      rw [hveq, ← Real.dist_eq]
      exact hk
    -- the second divided difference is bounded, in both regimes
    have hnum : |DividedDifference.newton f ![u, v, β]| ≤ M₂ := by
      rw [DividedDifference.newton_three_eq_newton_two_dslope _ β huv hua hva,
        DividedDifference.newton_two_eq _ huv]
      rcases lt_or_ge (|u - β|) δ with hclose | hfar
      · have hu' : u ∈ Metric.ball β δ := by rw [Metric.mem_ball, Real.dist_eq]; exact hclose
        have hv' : v ∈ Metric.ball β δ := by
          rw [Metric.mem_ball, Real.dist_eq]
          linarith
        have hb := hball u hu' v hv' huv
        have hb2 := abs_le.1 hb
        refine le_trans (b := |deriv (dslope f β) β| + 1) ?_ (le_max_left _ _)
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (deriv (dslope f β) β), hb2.1]
        · linarith [le_abs_self (deriv (dslope f β) β), hb2.2]
      · have hvu : δ / 2 ≤ |v - u| := by
          have habs : |u - β| - |v - β| ≤ |u - v| := by
            have h' := abs_sub_abs_le_abs_sub (u - β) (v - β)
            simpa using h'
          rw [abs_sub_comm v u]
          linarith
        have hbound : |dslope f β v - dslope f β u| ≤ 2 * Mg := by
          have h1 := hMg v hvI
          have h2 := hMg u huI
          rw [Real.norm_eq_abs] at h1 h2
          calc |dslope f β v - dslope f β u| ≤ |dslope f β v| + |dslope f β u| := abs_sub _ _
            _ ≤ 2 * Mg := by linarith
        have hvupos : (0 : ℝ) < |v - u| := lt_of_lt_of_le (by positivity) hvu
        rw [abs_div, div_le_iff₀ hvupos]
        refine le_trans hbound ?_
        have hmax : 4 * Mg / δ ≤ M₂ := le_max_right _ _
        have hkey : 4 * Mg / δ * (δ / 2) = 2 * Mg := by field_simp; ring
        nlinarith [hvu, hmax, hM₂pos]
    -- the error recursion
    have hstep := Secant.abs_sub_root_le hα huv hua hva hmpos hden hnum
    rw [iterate_succ, secantPoint]
    calc |v - (v - u) / (f v - f u) * f v - β| ≤ M₂ / m * (|v - β| * |u - β|) := hstep
      _ ≤ M₂ / m * (|v - β| * |xm1 - x₀|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiam u huI) (abs_nonneg _))
            (div_pos hM₂pos hmpos).le
      _ = M₂ / m * |xm1 - x₀| * |v - β| := by ring
      _ = M₂ / m * |xm1 - x₀| * ‖iterate f xm1 x₀ k - β‖ ^ (1 : ℝ) := by
          rw [Real.rpow_one, Real.norm_eq_abs]
          rfl

end RegulaFalsi

namespace Muller

open DividedDifference

/-!
### The quadratic interpolant

Muller's method interpolates $f$ by a quadratic at the last three iterates $x_{k-2}, x_{k-1}, x_k$.
In the Lean code these are the arguments `x₀ x₁ x₂`.
-/

/-- The **leading coefficient of the Muller interpolant**: the second divided difference
$$d = f[x_k, x_{k-1}, x_{k-2}]$$
of [quarteroni2000numerical], §6.4.3. -/
noncomputable def quadCoeff (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) : ℝ := newton f ![x₂, x₁, x₀]

/-- The **linear coefficient of the Muller interpolant** at $x_k$: the number
$$w = f[x_k, x_{k-1}] + (x_k - x_{k-1}) f[x_k, x_{k-1}, x_{k-2}]$$
of [quarteroni2000numerical], §6.4.3. With it, the interpolant is
$p_2(x) = f(x_k) + w (x - x_k) + d (x - x_k)^2$. -/
noncomputable def linCoeff (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) : ℝ :=
  newton f ![x₂, x₁] + (x₂ - x₁) * quadCoeff f x₀ x₁ x₂

/-- The **radicand** $w^2 - 4 f(x_k) d$ under the square root of (6.30) of
[quarteroni2000numerical].

It is nonnegative near a simple real root (`Muller.LocalData.nonneg_radicand`), where
$w \to f'(\alpha) \neq 0$ and $f(x_k) \to 0$, but not in general. A negative radicand is exactly
the case of a pair of complex-conjugate zeros of the parabola, which is what lets the complex
form of the method find complex roots. -/
noncomputable def radicand (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) : ℝ :=
  linCoeff f x₀ x₁ x₂ ^ 2 - 4 * f x₂ * quadCoeff f x₀ x₁ x₂

/-- The **denominator** of (6.30) of [quarteroni2000numerical]: $w + r$ if $|w - r| \le |w + r|$,
and $w - r$ otherwise, where $r = \sqrt{w^2 - 4 f(x_k) d}$. So the sign is chosen to maximize
the modulus of $w \pm r$.

This choice makes the step pick the zero of the parabola nearest to $x_k$. It enters the
analysis through `Muller.abs_linCoeff_le_abs_den`. The square root is `Real.sqrt`, which is $0$
for a negative radicand; then the denominator is $w$. -/
noncomputable def den (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) : ℝ :=
  if |linCoeff f x₀ x₁ x₂ - Real.sqrt (radicand f x₀ x₁ x₂)|
      ≤ |linCoeff f x₀ x₁ x₂ + Real.sqrt (radicand f x₀ x₁ x₂)| then
    linCoeff f x₀ x₁ x₂ + Real.sqrt (radicand f x₀ x₁ x₂)
  else linCoeff f x₀ x₁ x₂ - Real.sqrt (radicand f x₀ x₁ x₂)

/-- The **new point of a Muller step**:
$$x_{k+1} = x_k - \frac{2 f(x_k)}{w \pm \sqrt{w^2 - 4 f(x_k) d}},$$
with the denominator `Muller.den`. This is (6.30) of [quarteroni2000numerical] with the
numerator rationalized. When the denominator is $0$, the new point is $x_k$, since Lean defines
$a / 0 = 0$. -/
noncomputable def next (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) : ℝ := x₂ - 2 * f x₂ / den f x₀ x₁ x₂

/-- The **quadratic interpolant** of $f$ at $x_{k-2}, x_{k-1}, x_k$ in Newton's form based at $x_k$:
$$p_2(t) = f(x_k) + w (t - x_k) + d (t - x_k)^2.$$

This is the interpolant of [quarteroni2000numerical], §6.4.3. It interpolates $f$ at the three
nodes (`Muller.interp_apply_node`), and `Muller.next` is one of its zeros
(`Muller.interp_next_eq_zero`). -/
noncomputable def interp (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) (t : ℝ) : ℝ :=
  f x₂ + linCoeff f x₀ x₁ x₂ * (t - x₂) + quadCoeff f x₀ x₁ x₂ * (t - x₂) ^ 2

variable {f : ℝ → ℝ} {α ε η x₀ x₁ x₂ : ℝ}

/-- One **Muller step** from the triple $(x_{k-2}, x_{k-1}, x_k)$ to the triple
$(x_{k-1}, x_k, x_{k+1})$, where $x_{k+1}$ is `Muller.next`, the zero
$$x_k - \frac{2 f(x_k)}{w \pm \sqrt{w^2 - 4 f(x_k) d}}$$
of the quadratic interpolant nearest to $x_k$, with the sign that maximizes the modulus of the
denominator. This is (6.30) of [quarteroni2000numerical].

The arithmetic is real. The square root is `Real.sqrt`, which is $0$ for a negative radicand,
that is, for a pair of complex zeros of the parabola. The complex form of the method, which
finds complex roots of polynomials, would continue there with the complex power `Complex.cpow`. -/
noncomputable def step (f : ℝ → ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.2.1, s.2.2, next f s.1 s.2.1 s.2.2)

/-- **The Newton form interpolates.** If $x_{k-2}$, $x_{k-1}$ and $x_k$ are pairwise distinct, then
$p_2(x_j) = f(x_j)$ for $j = k-2, k-1, k$.

So `Muller.interp` is the quadratic interpolant of $f$ at the three nodes, and `Muller.step` is
the method of [quarteroni2000numerical], §6.4.3. -/
theorem interp_apply_node (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    interp f x₀ x₁ x₂ x₀ = f x₀ ∧ interp f x₀ x₁ x₂ x₁ = f x₁ ∧
      interp f x₀ x₁ x₂ x₂ = f x₂ := by
  have a01 : x₀ - x₁ ≠ 0 := sub_ne_zero.2 h01
  have a02 : x₀ - x₂ ≠ 0 := sub_ne_zero.2 h02
  have a12 : x₁ - x₂ ≠ 0 := sub_ne_zero.2 h12
  have a10 : x₁ - x₀ ≠ 0 := sub_ne_zero.2 h01.symm
  have a20 : x₂ - x₀ ≠ 0 := sub_ne_zero.2 h02.symm
  have a21 : x₂ - x₁ ≠ 0 := sub_ne_zero.2 h12.symm
  refine ⟨?_, ?_, by simp [interp]⟩ <;>
    · rw [interp, linCoeff, quadCoeff, newton_three_eq, newton_two_eq _ h12.symm]
      field_simp
      ring

/-- **The sign rule makes the denominator at least as large as $w$.** For all $x_{k-2}$, $x_{k-1}$
and $x_k$, the linear coefficient $w$ and the denominator of the Muller step satisfy
$|w| \le |w \pm r|$, with $r = \sqrt{w^2 - 4 f(x_k) d}$ and the sign of `Muller.den`.

The proof is $2|w| = |(w + r) + (w - r)| \le |w + r| + |w - r|$, and the denominator is the one
of $w \pm r$ with the larger modulus. This inequality is the whole content of the sign rule for
the error analysis: it keeps $x_{k+1}$ near $x_k$ rather than at the far zero of the parabola. -/
theorem abs_linCoeff_le_abs_den (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) :
    |linCoeff f x₀ x₁ x₂| ≤ |den f x₀ x₁ x₂| := by
  rw [den]
  set w := linCoeff f x₀ x₁ x₂
  set r := Real.sqrt (radicand f x₀ x₁ x₂)
  have key : 2 * |w| ≤ |w + r| + |w - r| := by
    have h := abs_add_le (w + r) (w - r)
    rwa [show (w + r) + (w - r) = 2 * w by ring, abs_mul, abs_two] at h
  split_ifs with h
  · linarith
  · linarith [not_le.1 h]

/-- **The quadratic equation of the denominator.** If the radicand $w^2 - 4 f(x_k) d$ is
nonnegative, then the denominator $D$ of the Muller step satisfies
$$D^2 - 2 w D + 4 d f(x_k) = 0.$$

This holds because $D = w \pm r$ with $r^2 = w^2 - 4 f(x_k) d$. -/
theorem den_quadratic (hrad : 0 ≤ radicand f x₀ x₁ x₂) :
    den f x₀ x₁ x₂ ^ 2 - 2 * linCoeff f x₀ x₁ x₂ * den f x₀ x₁ x₂ +
      4 * quadCoeff f x₀ x₁ x₂ * f x₂ = 0 := by
  have hr : Real.sqrt (radicand f x₀ x₁ x₂) ^ 2
      = linCoeff f x₀ x₁ x₂ ^ 2 - 4 * f x₂ * quadCoeff f x₀ x₁ x₂ := by
    rw [Real.sq_sqrt hrad, radicand]
  rw [den]
  split_ifs <;> linear_combination hr

/-- **The Muller step lands on a zero of the quadratic interpolant.** If the radicand
$w^2 - 4 f(x_k) d$ is nonnegative and the denominator $D$ of the step is nonzero, then
$p_2(x_{k+1}) = 0$.

This is the defining property of the method. With $h = -2 f(x_k)/D$ one has $p_2(x_k + h) =
f(x_k) (D^2 - 2 w D + 4 d f(x_k)) / D^2$, which is $0$ by `Muller.den_quadratic`. The
nonnegative radicand restricts this to real arithmetic. -/
theorem interp_next_eq_zero (hrad : 0 ≤ radicand f x₀ x₁ x₂) (hden : den f x₀ x₁ x₂ ≠ 0) :
    interp f x₀ x₁ x₂ (next f x₀ x₁ x₂) = 0 := by
  have hkey := den_quadratic (f := f) (x₀ := x₀) (x₁ := x₁) (x₂ := x₂) hrad
  rw [interp, next]
  field_simp
  linear_combination f x₂ * hkey

/-- **The value of the interpolant at the root.** Let $f(\alpha) = 0$, and let $x_{k-2}$, $x_{k-1}$
and $x_k$ be pairwise distinct and different from $\alpha$. Then
$$p_2(\alpha) = -f[x_{k-2}, x_{k-1}, x_k, \alpha] (\alpha - x_{k-2})(\alpha - x_{k-1})(\alpha -
  x_k).$$

This is the divided-difference form of the interpolation error at $\alpha$, the formula (3.2.5)
of [han2009theoretical] written out. It is the four-node analogue of
`Secant.sub_root_eq_mul_newton`, and like it an algebraic identity in the values of $f$. -/
theorem interp_root_eq (hα : f α = 0) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (h0 : x₀ ≠ α) (h1 : x₁ ≠ α) (h2 : x₂ ≠ α) :
    interp f x₀ x₁ x₂ α =
      -(newton f ![x₀, x₁, x₂, α] * ((α - x₀) * (α - x₁) * (α - x₂))) := by
  rw [interp, linCoeff, quadCoeff, newton_three_eq, newton_two_eq _ h12.symm, newton_four_eq, hα]
  have a01 : x₀ - x₁ ≠ 0 := sub_ne_zero.2 h01
  have a02 : x₀ - x₂ ≠ 0 := sub_ne_zero.2 h02
  have a12 : x₁ - x₂ ≠ 0 := sub_ne_zero.2 h12
  have a10 : x₁ - x₀ ≠ 0 := sub_ne_zero.2 h01.symm
  have a20 : x₂ - x₀ ≠ 0 := sub_ne_zero.2 h02.symm
  have a21 : x₂ - x₁ ≠ 0 := sub_ne_zero.2 h12.symm
  have b0 : x₀ - α ≠ 0 := sub_ne_zero.2 h0
  have b1 : x₁ - α ≠ 0 := sub_ne_zero.2 h1
  have b2 : x₂ - α ≠ 0 := sub_ne_zero.2 h2
  have c0 : α - x₀ ≠ 0 := sub_ne_zero.2 h0.symm
  have c1 : α - x₁ ≠ 0 := sub_ne_zero.2 h1.symm
  have c2 : α - x₂ ≠ 0 := sub_ne_zero.2 h2.symm
  field_simp
  ring

/-- **Muller's error identity.** Let $f(\alpha) = 0$, and let $x_{k-2}$, $x_{k-1}$ and $x_k$ be
pairwise distinct and different from $\alpha$. Let the radicand $w^2 - 4 f(x_k) d$ be
nonnegative and the denominator of the step be nonzero. With $e_j = \alpha - x_j$, the new error
satisfies
$$e_{k+1} \bigl(w + d (\alpha + x_{k+1} - 2 x_k)\bigr) = -f[x_{k-2}, x_{k-1}, x_k, \alpha]\,
  e_{k-2} e_{k-1} e_k.$$

The factor on the left is $p_2'(x_{k+1}) + d e_{k+1}$, which tends to $f'(\alpha) \neq 0$. The
proof does not name the second zero of the parabola. It expands $p_2$ about $x_{k+1}$, where
$p_2(x_{k+1}) = 0$ (`Muller.interp_next_eq_zero`), and this leaves exactly $p_2(\alpha) =
e_{k+1} (p_2'(x_{k+1}) + d e_{k+1})$. In the secant identity `Secant.sub_root_eq_mul_newton`,
the corresponding relation is linear in the new error. -/
theorem sub_next_mul_eq (hα : f α = 0) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (h0 : x₀ ≠ α) (h1 : x₁ ≠ α) (h2 : x₂ ≠ α)
    (hrad : 0 ≤ radicand f x₀ x₁ x₂) (hden : den f x₀ x₁ x₂ ≠ 0) :
    (α - next f x₀ x₁ x₂) * (linCoeff f x₀ x₁ x₂ +
        quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂)) =
      -(newton f ![x₀, x₁, x₂, α] * ((α - x₀) * (α - x₁) * (α - x₂))) := by
  have h := interp_next_eq_zero hrad hden
  rw [← interp_root_eq hα h01 h02 h12 h0 h1 h2, ← sub_zero (interp f x₀ x₁ x₂ α), ← h,
    interp, interp]
  ring

/-! ### Local bounds -/

/-- **Local bounds for the Muller analysis** on the ball $B = (\alpha - \varepsilon, \alpha +
\varepsilon)$, all with the same tolerance $\eta$. They hold if, for all $x, y, z \in B$:
* $|f[x, y] - f'(\alpha)| \le \eta$ when $x \neq y$;
* $|f[x, y, z] - f''(\alpha)/2| \le \eta$ when $x, y, z$ are pairwise distinct;
* $|f[x, y, z, \alpha] - f'''(\alpha)/6| \le \eta$ when $x, y, z$ are pairwise distinct and
  different from $\alpha$;
* $|g(x) - f'(\alpha)| \le \eta$, where $g = \operatorname{dslope} f \alpha$.

The theorem `Muller.exists_localData` gives such bounds near every point at which $f$ is $C^3$. -/
structure LocalData (f : ℝ → ℝ) (α ε η : ℝ) : Prop where
  /-- For distinct $x, y$ in the ball, $|f[x, y] - f'(\alpha)| \le \eta$. -/
  first : ∀ x ∈ Metric.ball α ε, ∀ y ∈ Metric.ball α ε, x ≠ y →
    |newton f ![x, y] - deriv f α| ≤ η
  /-- For pairwise distinct $x, y, z$ in the ball, $|f[x, y, z] - f''(\alpha)/2| \le \eta$. -/
  second : ∀ x ∈ Metric.ball α ε, ∀ y ∈ Metric.ball α ε, ∀ z ∈ Metric.ball α ε,
    x ≠ y → x ≠ z → y ≠ z → |newton f ![x, y, z] - iteratedDeriv 2 f α / 2| ≤ η
  /-- For pairwise distinct $x, y, z$ in the ball, all different from $\alpha$,
  $|f[x, y, z, \alpha] - f'''(\alpha)/6| \le \eta$. -/
  third : ∀ x ∈ Metric.ball α ε, ∀ y ∈ Metric.ball α ε, ∀ z ∈ Metric.ball α ε,
    x ≠ y → x ≠ z → y ≠ z → x ≠ α → y ≠ α → z ≠ α →
    |newton f ![x, y, z, α] - iteratedDeriv 3 f α / 6| ≤ η
  /-- For $x$ in the ball, $|\operatorname{dslope} f \alpha\, x - f'(\alpha)| \le \eta$. -/
  base : ∀ x ∈ Metric.ball α ε, |dslope f α x - deriv f α| ≤ η

/-- If the Muller local bounds hold on a ball of radius $\varepsilon$ and
$\varepsilon' \le \varepsilon$, then they hold on the ball of radius $\varepsilon'$ with the
same tolerance. -/
theorem LocalData.mono (h : LocalData f α ε η) {ε' : ℝ} (hle : ε' ≤ ε) : LocalData f α ε' η :=
  ⟨fun x hx y hy => h.first x (Metric.ball_subset_ball hle hx) y (Metric.ball_subset_ball hle hy),
   fun x hx y hy z hz => h.second x (Metric.ball_subset_ball hle hx) y
      (Metric.ball_subset_ball hle hy) z (Metric.ball_subset_ball hle hz),
   fun x hx y hy z hz => h.third x (Metric.ball_subset_ball hle hx) y
      (Metric.ball_subset_ball hle hy) z (Metric.ball_subset_ball hle hz),
   fun x hx => h.base x (Metric.ball_subset_ball hle hx)⟩

/-- **The smallness conditions** on the radius $\varepsilon$ and the tolerance $\eta$ that the
Muller step estimates need. They hold if $\varepsilon > 0$, $\eta > 0$, $f'(\alpha) \neq 0$, and
$$8 \eta \le |f'(\alpha)|, \qquad 16 \varepsilon \Bigl(\frac{|f''(\alpha)|}{2} + \eta\Bigr) \le
  |f'(\alpha)|, \qquad 32 \varepsilon (|f'(\alpha)| + \eta) \Bigl(\frac{|f''(\alpha)|}{2} +
  \eta\Bigr) \le |f'(\alpha)|^2.$$

The number $|f''(\alpha)|/2 + \eta$ bounds the second divided difference. The first inequality
keeps $w$ within $|f'(\alpha)|/4$ of $f'(\alpha)$. The second makes the term $(x_k - x_{k-1}) d$
of $w$ small. The third makes $4 f(x_k) d$ small enough that the radicand stays nonnegative and
the step $x_{k+1} - x_k$ stays short. -/
structure Small (f : ℝ → ℝ) (α ε η : ℝ) : Prop where
  /-- The radius is positive: $0 < \varepsilon$. -/
  eps_pos : 0 < ε
  /-- The tolerance is positive: $0 < \eta$. -/
  eta_pos : 0 < η
  /-- The root is simple: $f'(\alpha) \neq 0$. -/
  deriv_ne : deriv f α ≠ 0
  /-- The tolerance is small: $8 \eta \le |f'(\alpha)|$. -/
  eta_le : 8 * η ≤ |deriv f α|
  /-- The radius is small: $16 \varepsilon (|f''(\alpha)|/2 + \eta) \le |f'(\alpha)|$. -/
  eps_le : 16 * (ε * (|iteratedDeriv 2 f α| / 2 + η)) ≤ |deriv f α|
  /-- The radius is small: $32 \varepsilon (|f'(\alpha)| + \eta)(|f''(\alpha)|/2 + \eta) \le
  |f'(\alpha)|^2$.
  -/
  eps_le' : 32 * (ε * ((|deriv f α| + η) * (|iteratedDeriv 2 f α| / 2 + η))) ≤ |deriv f α| ^ 2

/-- A triple $(x_{k-2}, x_{k-1}, x_k)$ of consecutive Muller iterates is **admissible** in the ball
$(\alpha - \varepsilon, \alpha + \varepsilon)$ if all three points lie in the ball, are pairwise
distinct, and are different from $\alpha$.

These are exactly the conditions on the nodes in the error identity `Muller.sub_next_mul_eq`. -/
structure IsAdmissible (α ε x₀ x₁ x₂ : ℝ) : Prop where
  /-- The oldest point lies in the ball. -/
  mem₀ : x₀ ∈ Metric.ball α ε
  /-- The middle point lies in the ball. -/
  mem₁ : x₁ ∈ Metric.ball α ε
  /-- The newest point lies in the ball. -/
  mem₂ : x₂ ∈ Metric.ball α ε
  /-- The oldest and the middle point are distinct. -/
  ne₀₁ : x₀ ≠ x₁
  /-- The oldest and the newest point are distinct. -/
  ne₀₂ : x₀ ≠ x₂
  /-- The middle and the newest point are distinct. -/
  ne₁₂ : x₁ ≠ x₂
  /-- The oldest point is not the root $\alpha$. -/
  ne₀ : x₀ ≠ α
  /-- The middle point is not the root $\alpha$. -/
  ne₁ : x₁ ≠ α
  /-- The newest point is not the root $\alpha$. -/
  ne₂ : x₂ ≠ α

/-- The oldest point $x_{k-2}$ of an admissible triple satisfies $|x_{k-2} - \alpha| < \varepsilon$.
-/
theorem IsAdmissible.abs_lt₀ (hs : IsAdmissible α ε x₀ x₁ x₂) : |x₀ - α| < ε := by
  rw [← Real.dist_eq]; exact Metric.mem_ball.1 hs.mem₀

/-- If an admissible triple exists in the ball of radius $\varepsilon$, then $\varepsilon > 0$. -/
theorem IsAdmissible.eps_pos (hs : IsAdmissible α ε x₀ x₁ x₂) : 0 < ε :=
  lt_of_le_of_lt (abs_nonneg _) hs.abs_lt₀

/-- The middle point $x_{k-1}$ of an admissible triple satisfies $|x_{k-1} - \alpha| < \varepsilon$.
-/
theorem IsAdmissible.abs_lt₁ (hs : IsAdmissible α ε x₀ x₁ x₂) : |x₁ - α| < ε := by
  rw [← Real.dist_eq]; exact Metric.mem_ball.1 hs.mem₁

/-- The newest point $x_k$ of an admissible triple satisfies $|x_k - \alpha| < \varepsilon$. -/
theorem IsAdmissible.abs_lt₂ (hs : IsAdmissible α ε x₀ x₁ x₂) : |x₂ - α| < ε := by
  rw [← Real.dist_eq]; exact Metric.mem_ball.1 hs.mem₂

/-- Under the Muller local bounds, the leading coefficient of the interpolant at an admissible
triple satisfies $|d| \le |f''(\alpha)|/2 + \eta$. -/
theorem LocalData.abs_quadCoeff_le (hdata : LocalData f α ε η)
    (hs : IsAdmissible α ε x₀ x₁ x₂) :
    |quadCoeff f x₀ x₁ x₂| ≤ |iteratedDeriv 2 f α| / 2 + η := by
  have h := hdata.second x₂ hs.mem₂ x₁ hs.mem₁ x₀ hs.mem₀ hs.ne₁₂.symm hs.ne₀₂.symm hs.ne₀₁.symm
  have h2 := abs_sub_abs_le_abs_sub (newton f ![x₂, x₁, x₀]) (iteratedDeriv 2 f α / 2)
  rw [abs_div, abs_two] at h2
  rw [quadCoeff]
  linarith

/-- Let $f(\alpha) = 0$. Under the Muller local bounds, the newest point $x_k$ of an admissible
triple satisfies $|f(x_k)| \le \varepsilon (|f'(\alpha)| + \eta)$.

The proof uses $f(x) = (x - \alpha) \operatorname{dslope} f \alpha\, x$. -/
theorem LocalData.abs_apply_le (hα : f α = 0) (hdata : LocalData f α ε η)
    (hs : IsAdmissible α ε x₀ x₁ x₂) : |f x₂| ≤ ε * (|deriv f α| + η) := by
  have hds : f x₂ = (x₂ - α) * dslope f α x₂ := by
    have h := sub_smul_dslope f α x₂
    rw [hα, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hdsb : |dslope f α x₂| ≤ |deriv f α| + η := by
    have h := hdata.base x₂ hs.mem₂
    have h2 := abs_sub_abs_le_abs_sub (dslope f α x₂) (deriv f α)
    linarith
  rw [hds, abs_mul]
  exact mul_le_mul hs.abs_lt₂.le hdsb (abs_nonneg _) hs.eps_pos.le

/-- **The linear coefficient is close to $f'(\alpha)$.** Under the Muller local bounds and the
smallness conditions, the linear coefficient at an admissible triple satisfies
$$|w - f'(\alpha)| \le \frac{|f'(\alpha)|}{4}.$$

This holds because $w = f[x_k, x_{k-1}] + (x_k - x_{k-1}) d$, the first term is within $\eta$ of
$f'(\alpha)$, and $|x_k - x_{k-1}| < 2\varepsilon$. -/
theorem LocalData.abs_linCoeff_sub_le (hdata : LocalData f α ε η) (hsm : Small f α ε η)
    (hs : IsAdmissible α ε x₀ x₁ x₂) :
    |linCoeff f x₀ x₁ x₂ - deriv f α| ≤ |deriv f α| / 4 := by
  have hd := hdata.abs_quadCoeff_le hs
  have hfirst := hdata.first x₂ hs.mem₂ x₁ hs.mem₁ hs.ne₁₂.symm
  have hx : |x₂ - x₁| ≤ 2 * ε := by
    calc |x₂ - x₁| ≤ |x₂ - α| + |α - x₁| := abs_sub_le _ _ _
      _ ≤ 2 * ε := by rw [abs_sub_comm α x₁]; linarith [hs.abs_lt₁, hs.abs_lt₂]
  have hmul : |(x₂ - x₁) * quadCoeff f x₀ x₁ x₂| ≤ 2 * ε * (|iteratedDeriv 2 f α| / 2 + η) := by
    rw [abs_mul]
    exact mul_le_mul hx hd (abs_nonneg _) (by linarith [hs.eps_pos])
  have htri : |linCoeff f x₀ x₁ x₂ - deriv f α|
      ≤ |newton f ![x₂, x₁] - deriv f α| + |(x₂ - x₁) * quadCoeff f x₀ x₁ x₂| := by
    rw [linCoeff, show newton f ![x₂, x₁] + (x₂ - x₁) * quadCoeff f x₀ x₁ x₂ - deriv f α
      = (newton f ![x₂, x₁] - deriv f α) + (x₂ - x₁) * quadCoeff f x₀ x₁ x₂ by ring]
    exact abs_add_le _ _
  linarith [hsm.eta_le, hsm.eps_le]

/-- Under the Muller local bounds and the smallness conditions, the linear coefficient at an
admissible triple satisfies $3 |f'(\alpha)|/4 \le |w|$. -/
theorem LocalData.le_abs_linCoeff (hdata : LocalData f α ε η) (hsm : Small f α ε η)
    (hs : IsAdmissible α ε x₀ x₁ x₂) : 3 * |deriv f α| / 4 ≤ |linCoeff f x₀ x₁ x₂| := by
  have h := hdata.abs_linCoeff_sub_le hsm hs
  have h2 := abs_sub_abs_le_abs_sub (deriv f α) (linCoeff f x₀ x₁ x₂)
  rw [abs_sub_comm] at h2
  linarith

/-- Under the Muller local bounds and the smallness conditions, the linear coefficient at an
admissible triple satisfies $|w| \le 5 |f'(\alpha)|/4$. -/
theorem LocalData.abs_linCoeff_le (hdata : LocalData f α ε η) (hsm : Small f α ε η)
    (hs : IsAdmissible α ε x₀ x₁ x₂) : |linCoeff f x₀ x₁ x₂| ≤ 5 * |deriv f α| / 4 := by
  have h := hdata.abs_linCoeff_sub_le hsm hs
  have h2 := abs_sub_abs_le_abs_sub (linCoeff f x₀ x₁ x₂) (deriv f α)
  linarith

/-- **The radicand is nonnegative near a simple real root.** Let $f(\alpha) = 0$. Under the Muller
local bounds and the smallness conditions, the radicand at an admissible triple satisfies
$0 \le w^2 - 4 f(x_k) d$.

So the real form of Muller's method is the right one there. The proof uses
$w^2 \ge 9 f'(\alpha)^2/16$ and $|4 f(x_k) d| \le |f'(\alpha)|^2/8$. This discharges the
hypothesis of `Muller.interp_next_eq_zero`. -/
theorem LocalData.nonneg_radicand (hα : f α = 0) (hdata : LocalData f α ε η)
    (hsm : Small f α ε η) (hs : IsAdmissible α ε x₀ x₁ x₂) : 0 ≤ radicand f x₀ x₁ x₂ := by
  have ha : 0 < |deriv f α| := abs_pos.2 hsm.deriv_ne
  have hwlo := hdata.le_abs_linCoeff hsm hs
  have hd := hdata.abs_quadCoeff_le hs
  have hfx := hdata.abs_apply_le hα hs
  have hlin2 : (3 * |deriv f α| / 4) ^ 2 ≤ linCoeff f x₀ x₁ x₂ ^ 2 := by
    rw [← sq_abs (linCoeff f x₀ x₁ x₂)]
    exact pow_le_pow_left₀ (by positivity) hwlo 2
  have hprod : |4 * f x₂ * quadCoeff f x₀ x₁ x₂|
      ≤ 4 * (ε * (|deriv f α| + η)) * (|iteratedDeriv 2 f α| / 2 + η) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hfx (by norm_num)) hd (abs_nonneg _) ?_
    exact mul_nonneg (by norm_num) (mul_nonneg hs.eps_pos.le
      (by linarith [abs_nonneg (deriv f α), hsm.eta_pos]))
  rw [radicand]
  linarith [(abs_le.1 hprod).2, hsm.eps_le', sq_nonneg (deriv f α), sq_abs (deriv f α)]

/-- Under the Muller local bounds and the smallness conditions, the denominator $D$ of the Muller
step at an admissible triple satisfies $3 |f'(\alpha)|/4 \le |D|$.

The proof uses the sign rule `Muller.abs_linCoeff_le_abs_den`. -/
theorem LocalData.le_abs_den (hdata : LocalData f α ε η) (hsm : Small f α ε η)
    (hs : IsAdmissible α ε x₀ x₁ x₂) : 3 * |deriv f α| / 4 ≤ |den f x₀ x₁ x₂| :=
  (hdata.le_abs_linCoeff hsm hs).trans (abs_linCoeff_le_abs_den f x₀ x₁ x₂)

/-- Under the Muller local bounds and the smallness conditions, the denominator of the Muller step
at an admissible triple is nonzero. -/
theorem LocalData.den_ne_zero (hdata : LocalData f α ε η) (hsm : Small f α ε η)
    (hs : IsAdmissible α ε x₀ x₁ x₂) : den f x₀ x₁ x₂ ≠ 0 := fun h => by
  have ha : 0 < |deriv f α| := abs_pos.2 hsm.deriv_ne
  have h2 := hdata.le_abs_den hsm hs
  rw [h, abs_zero] at h2
  linarith

/-- **The step is short.** Let $f(\alpha) = 0$. Under the Muller local bounds and the smallness
conditions, a Muller step from an admissible triple satisfies
$$|d| |x_{k+1} - x_k| \le \frac{|f'(\alpha)|}{12}.$$

This holds because $|x_{k+1} - x_k| |D| = 2 |f(x_k)|$, where $|f(x_k)|$ is of order
$\varepsilon$ and the denominator $D$ is bounded away from $0$. -/
theorem LocalData.abs_quadCoeff_mul_next_sub_le (hα : f α = 0) (hdata : LocalData f α ε η)
    (hsm : Small f α ε η) (hs : IsAdmissible α ε x₀ x₁ x₂) :
    |quadCoeff f x₀ x₁ x₂| * |next f x₀ x₁ x₂ - x₂| ≤ |deriv f α| / 12 := by
  have ha : 0 < |deriv f α| := abs_pos.2 hsm.deriv_ne
  have hd := hdata.abs_quadCoeff_le hs
  have hfx := hdata.abs_apply_le hα hs
  have hden0 := hdata.den_ne_zero hsm hs
  have hnx : |next f x₀ x₁ x₂ - x₂| * |den f x₀ x₁ x₂| = 2 * |f x₂| := by
    rw [next, show x₂ - 2 * f x₂ / den f x₀ x₁ x₂ - x₂ = -(2 * f x₂ / den f x₀ x₁ x₂) by ring,
      abs_neg, abs_div, div_mul_cancel₀ _ (abs_ne_zero.2 hden0), abs_mul]
    norm_num
  have hstep : |next f x₀ x₁ x₂ - x₂| * (3 * |deriv f α| / 4) ≤ 2 * (ε * (|deriv f α| + η)) := by
    have h1 : |next f x₀ x₁ x₂ - x₂| * (3 * |deriv f α| / 4)
        ≤ |next f x₀ x₁ x₂ - x₂| * |den f x₀ x₁ x₂| :=
      mul_le_mul_of_nonneg_left (hdata.le_abs_den hsm hs) (abs_nonneg _)
    rw [hnx] at h1
    linarith
  have e1 : |quadCoeff f x₀ x₁ x₂| * (|next f x₀ x₁ x₂ - x₂| * (3 * |deriv f α| / 4))
      ≤ (|iteratedDeriv 2 f α| / 2 + η) * (2 * (ε * (|deriv f α| + η))) :=
    mul_le_mul hd hstep (mul_nonneg (abs_nonneg _) (by positivity))
      (by linarith [abs_nonneg (iteratedDeriv 2 f α), hsm.eta_pos])
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 3 * |deriv f α| / 4 by positivity)
  linarith [e1, hsm.eps_le', sq_abs (deriv f α)]

/-- **The factor in Muller's error identity is close to $f'(\alpha)$.** Let $f(\alpha) = 0$. Under
the Muller local bounds and the smallness conditions, a Muller step from an admissible triple
satisfies
$$\frac{|f'(\alpha)|}{2} \le \bigl|w + d (\alpha + x_{k+1} - 2 x_k)\bigr| \le \frac{3
  |f'(\alpha)|}{2}.$$

This holds because $\alpha + x_{k+1} - 2 x_k = (\alpha - x_k) + (x_{k+1} - x_k)$, and both terms
are short. Here the sign rule of (6.30) of [quarteroni2000numerical] is used: it bounds
$x_{k+1} - x_k$, and so excludes the far zero of the parabola. -/
theorem LocalData.effSlope_bounds (hα : f α = 0) (hdata : LocalData f α ε η)
    (hsm : Small f α ε η) (hs : IsAdmissible α ε x₀ x₁ x₂) :
    |deriv f α| / 2 ≤ |linCoeff f x₀ x₁ x₂ +
        quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂)| ∧
      |linCoeff f x₀ x₁ x₂ + quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂)|
        ≤ 3 * |deriv f α| / 2 := by
  have ha : 0 < |deriv f α| := abs_pos.2 hsm.deriv_ne
  have hd := hdata.abs_quadCoeff_le hs
  have h3 := hdata.abs_quadCoeff_mul_next_sub_le hα hsm hs
  have h2 : |quadCoeff f x₀ x₁ x₂| * |x₂ - α| ≤ |deriv f α| / 16 := by
    have h : |quadCoeff f x₀ x₁ x₂| * |x₂ - α| ≤ (|iteratedDeriv 2 f α| / 2 + η) * ε :=
      mul_le_mul hd hs.abs_lt₂.le (abs_nonneg _)
        (by linarith [abs_nonneg (iteratedDeriv 2 f α), hsm.eta_pos])
    linarith [hsm.eps_le]
  have hsplit : |α + next f x₀ x₁ x₂ - 2 * x₂| ≤ |x₂ - α| + |next f x₀ x₁ x₂ - x₂| := by
    rw [show α + next f x₀ x₁ x₂ - 2 * x₂ = -(x₂ - α) + (next f x₀ x₁ x₂ - x₂) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
  have hsub : |quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂)|
      ≤ 7 * |deriv f α| / 48 := by
    rw [abs_mul]
    have h4 := mul_le_mul_of_nonneg_left hsplit (abs_nonneg (quadCoeff f x₀ x₁ x₂))
    linarith
  have hwlo := hdata.le_abs_linCoeff hsm hs
  have hwhi := hdata.abs_linCoeff_le hsm hs
  refine ⟨?_, ?_⟩
  · have h := abs_sub_abs_le_abs_sub (linCoeff f x₀ x₁ x₂)
      (linCoeff f x₀ x₁ x₂ + quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂))
    rw [show linCoeff f x₀ x₁ x₂ - (linCoeff f x₀ x₁ x₂ +
      quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂))
      = -(quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂)) by ring, abs_neg] at h
    linarith
  · have h := abs_add_le (linCoeff f x₀ x₁ x₂)
      (quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂))
    linarith

/-- **Local bounds near a point where $f$ is $C^3$.** If $f$ is $C^3$ at $\alpha$ and $\eta > 0$,
then there is $\varepsilon > 0$ such that the Muller local bounds `Muller.LocalData` hold on
$(\alpha - \varepsilon, \alpha + \varepsilon)$ with the tolerance $\eta$.

The third divided difference is handled by
`DividedDifference.newton_four_eq_newton_three_dslope`, which turns $f[x, y, z, \alpha]$ into
the second divided difference of $g = \operatorname{dslope} f \alpha$. By Hadamard's lemma
(`ContDiffAt.dslope_same` and `iteratedDeriv_dslope_same`), $g$ is $C^2$ at $\alpha$ with
$g''(\alpha)/2 = f'''(\alpha)/6$. -/
theorem exists_localData (hf : ContDiffAt ℝ 3 f α) (hη : 0 < η) :
    ∃ ε > 0, LocalData f α ε η := by
  have hf1 : ContDiffAt ℝ 1 f α := hf.of_le (by norm_num)
  have hf2 : ContDiffAt ℝ 2 f α := hf.of_le (by norm_num)
  have hf3 : ContDiffAt ℝ ((2 : ℕ) + 1 : ℕ) f α := by simpa using hf
  have hg : ContDiffAt ℝ ((2 : ℕ)) (dslope f α) α := ContDiffAt.dslope_same (n := 2) hf3
  have hgd : iteratedDeriv 2 (dslope f α) α / 2 = iteratedDeriv 3 f α / 6 := by
    rw [iteratedDeriv_dslope_same hf3]
    norm_num
    ring
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_ball_abs_slope_sub_deriv_le hf1 hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_ball_abs_newton_three_sub_le hf2 hη
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_ball_abs_newton_three_sub_le (by exact_mod_cast hg) hη
  obtain ⟨δ₄, hδ₄, h₄⟩ := Metric.eventually_nhds_iff.1
    (hg.continuousAt.eventually (Metric.closedBall_mem_nhds (dslope f α α) hη))
  have m₁ : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m₂ : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m₃ : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have m₄ : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [newton_two_eq _ hxy]
    exact h₁ x (Metric.ball_subset_ball m₁ hx) y (Metric.ball_subset_ball m₁ hy) hxy
  · intro x hx y hy z hz hxy hxz hyz
    exact h₂ x (Metric.ball_subset_ball m₂ hx) y (Metric.ball_subset_ball m₂ hy) z
      (Metric.ball_subset_ball m₂ hz) hxy hxz hyz
  · intro x hx y hy z hz hxy hxz hyz hxα hyα hzα
    rw [newton_four_eq_newton_three_dslope f α hxy hxz hyz hxα hyα hzα, ← hgd]
    exact h₃ x (Metric.ball_subset_ball m₃ hx) y (Metric.ball_subset_ball m₃ hy) z
      (Metric.ball_subset_ball m₃ hz) hxy hxz hyz
  · intro x hx
    have h := h₄ (Metric.ball_subset_ball m₄ hx)
    rw [Real.dist_eq, dslope_same] at h
    exact h

/-! ### One step -/

/-- **One Muller step from an admissible triple.** Let $f(\alpha) = 0$, and let the Muller local
bounds and the smallness conditions hold. Let $m$ and $M$ be real numbers with
$$m \cdot \frac{3 |f'(\alpha)|}{2} \le \frac{|f'''(\alpha)|}{6} - \eta, \qquad
  \frac{|f'''(\alpha)|}{6} + \eta \le M \cdot \frac{|f'(\alpha)|}{2}, \qquad M \varepsilon^2 \le
  \frac12.$$
Then for every admissible triple $(x_{k-2}, x_{k-1}, x_k)$ the new point $x_{k+1}$ satisfies
$$m |e_{k-2} e_{k-1} e_k| \le |e_{k+1}| \le M |e_{k-2} e_{k-1} e_k|,$$
lies in the ball $(\alpha - \varepsilon, \alpha + \varepsilon)$, and differs from $x_{k-1}$ and
from $x_k$.

The proof divides Muller's error identity `Muller.sub_next_mul_eq` by the factor that
`Muller.LocalData.effSlope_bounds` bounds. -/
theorem LocalData.step_bounds (hα : f α = 0) (hdata : LocalData f α ε η) (hsm : Small f α ε η)
    {m M : ℝ} (hm : m * (3 * |deriv f α| / 2) ≤ |iteratedDeriv 3 f α| / 6 - η)
    (hM : |iteratedDeriv 3 f α| / 6 + η ≤ M * (|deriv f α| / 2)) (hMε : M * ε ^ 2 ≤ 1 / 2)
    (hs : IsAdmissible α ε x₀ x₁ x₂) :
    m * (|x₀ - α| * |x₁ - α| * |x₂ - α|) ≤ |next f x₀ x₁ x₂ - α| ∧
      |next f x₀ x₁ x₂ - α| ≤ M * (|x₀ - α| * |x₁ - α| * |x₂ - α|) ∧
      next f x₀ x₁ x₂ ∈ Metric.ball α ε ∧
      next f x₀ x₁ x₂ ≠ x₁ ∧ next f x₀ x₁ x₂ ≠ x₂ := by
  have ha : 0 < |deriv f α| := abs_pos.2 hsm.deriv_ne
  have habs6 : |iteratedDeriv 3 f α / 6| = |iteratedDeriv 3 f α| / 6 := by
    rw [abs_div]; norm_num
  have hN := hdata.third x₀ hs.mem₀ x₁ hs.mem₁ x₂ hs.mem₂ hs.ne₀₁ hs.ne₀₂ hs.ne₁₂ hs.ne₀ hs.ne₁
    hs.ne₂
  have hNlo : |iteratedDeriv 3 f α| / 6 - η ≤ |newton f ![x₀, x₁, x₂, α]| := by
    have h := abs_sub_abs_le_abs_sub (iteratedDeriv 3 f α / 6) (newton f ![x₀, x₁, x₂, α])
    rw [abs_sub_comm, habs6] at h
    linarith
  have hNhi : |newton f ![x₀, x₁, x₂, α]| ≤ |iteratedDeriv 3 f α| / 6 + η := by
    have h := abs_sub_abs_le_abs_sub (newton f ![x₀, x₁, x₂, α]) (iteratedDeriv 3 f α / 6)
    rw [habs6] at h
    linarith
  obtain ⟨hLlo, hLhi⟩ := hdata.effSlope_bounds hα hsm hs
  have hident : |next f x₀ x₁ x₂ - α| *
      |linCoeff f x₀ x₁ x₂ + quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂)|
      = |newton f ![x₀, x₁, x₂, α]| * (|x₀ - α| * |x₁ - α| * |x₂ - α|) := by
    have h := sub_next_mul_eq hα hs.ne₀₁ hs.ne₀₂ hs.ne₁₂ hs.ne₀ hs.ne₁ hs.ne₂
      (hdata.nonneg_radicand hα hsm hs) (hdata.den_ne_zero hsm hs)
    have h' := congrArg abs h
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_sub_comm α x₀, abs_sub_comm α x₁,
      abs_sub_comm α x₂] at h'
    rw [abs_sub_comm (next f x₀ x₁ x₂) α, h']
  have hP : 0 ≤ |x₀ - α| * |x₁ - α| * |x₂ - α| := by positivity
  have hM0 : 0 < M := by
    have h : 0 < M * (|deriv f α| / 2) := by
      linarith [abs_nonneg (iteratedDeriv 3 f α), hsm.eta_pos]
    nlinarith [h, ha]
  have hupper : |next f x₀ x₁ x₂ - α| ≤ M * (|x₀ - α| * |x₁ - α| * |x₂ - α|) := by
    have h1 : |next f x₀ x₁ x₂ - α| * (|deriv f α| / 2)
        ≤ |next f x₀ x₁ x₂ - α| *
          |linCoeff f x₀ x₁ x₂ + quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂)| :=
      mul_le_mul_of_nonneg_left hLlo (abs_nonneg _)
    rw [hident] at h1
    have h2 : |newton f ![x₀, x₁, x₂, α]| * (|x₀ - α| * |x₁ - α| * |x₂ - α|)
        ≤ M * (|deriv f α| / 2) * (|x₀ - α| * |x₁ - α| * |x₂ - α|) :=
      mul_le_mul_of_nonneg_right (hNhi.trans hM) hP
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < |deriv f α| / 2 by positivity)
    linarith
  have hlower : m * (|x₀ - α| * |x₁ - α| * |x₂ - α|) ≤ |next f x₀ x₁ x₂ - α| := by
    have h1 : |next f x₀ x₁ x₂ - α| *
        |linCoeff f x₀ x₁ x₂ + quadCoeff f x₀ x₁ x₂ * (α + next f x₀ x₁ x₂ - 2 * x₂)|
        ≤ |next f x₀ x₁ x₂ - α| * (3 * |deriv f α| / 2) :=
      mul_le_mul_of_nonneg_left hLhi (abs_nonneg _)
    rw [hident] at h1
    have h2 : m * (3 * |deriv f α| / 2) * (|x₀ - α| * |x₁ - α| * |x₂ - α|)
        ≤ |newton f ![x₀, x₁, x₂, α]| * (|x₀ - α| * |x₁ - α| * |x₂ - α|) :=
      mul_le_mul_of_nonneg_right (hm.trans hNlo) hP
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 3 * |deriv f α| / 2 by positivity)
    linarith
  have hεnn : (0:ℝ) ≤ ε := hs.eps_pos.le
  have hkey₁ : |x₀ - α| * |x₁ - α| * |x₂ - α| ≤ ε * |x₁ - α| * ε :=
    mul_le_mul (mul_le_mul_of_nonneg_right hs.abs_lt₀.le (abs_nonneg _)) hs.abs_lt₂.le
      (abs_nonneg _) (mul_nonneg hεnn (abs_nonneg _))
  have hkey₂ : |x₀ - α| * |x₁ - α| * |x₂ - α| ≤ ε * ε * |x₂ - α| :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hs.abs_lt₀.le hs.abs_lt₁.le (abs_nonneg _) hεnn) (abs_nonneg _)
  have hsmall₁ : |next f x₀ x₁ x₂ - α| ≤ |x₁ - α| / 2 :=
    calc |next f x₀ x₁ x₂ - α| ≤ M * (|x₀ - α| * |x₁ - α| * |x₂ - α|) := hupper
      _ ≤ M * (ε * |x₁ - α| * ε) := by gcongr
      _ = M * ε ^ 2 * |x₁ - α| := by ring
      _ ≤ 1 / 2 * |x₁ - α| := by gcongr
      _ = |x₁ - α| / 2 := by ring
  have hsmall₂ : |next f x₀ x₁ x₂ - α| ≤ |x₂ - α| / 2 :=
    calc |next f x₀ x₁ x₂ - α| ≤ M * (|x₀ - α| * |x₁ - α| * |x₂ - α|) := hupper
      _ ≤ M * (ε * ε * |x₂ - α|) := by gcongr
      _ = M * ε ^ 2 * |x₂ - α| := by ring
      _ ≤ 1 / 2 * |x₂ - α| := by gcongr
      _ = |x₂ - α| / 2 := by ring
  refine ⟨hlower, hupper, ?_, fun h => ?_, fun h => ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    linarith [hs.abs_lt₂, abs_nonneg (x₂ - α)]
  · rw [h] at hsmall₁
    linarith [abs_pos.2 (sub_ne_zero.2 hs.ne₁)]
  · rw [h] at hsmall₂
    linarith [abs_pos.2 (sub_ne_zero.2 hs.ne₂)]

/-- Under the hypotheses of `Muller.LocalData.step_bounds` and with $0 < m$, the Muller step maps an
admissible triple $(x_{k-2}, x_{k-1}, x_k)$ to an admissible triple $(x_{k-1}, x_k, x_{k+1})$.

A number $m > 0$ with the required bound exists when $f'''(\alpha) \neq 0$ and
$\eta < |f'''(\alpha)|/6$. -/
theorem LocalData.isAdmissible_step (hα : f α = 0) (hdata : LocalData f α ε η)
    (hsm : Small f α ε η) {m M : ℝ} (hm0 : 0 < m)
    (hm : m * (3 * |deriv f α| / 2) ≤ |iteratedDeriv 3 f α| / 6 - η)
    (hM : |iteratedDeriv 3 f α| / 6 + η ≤ M * (|deriv f α| / 2)) (hMε : M * ε ^ 2 ≤ 1 / 2)
    (hs : IsAdmissible α ε x₀ x₁ x₂) :
    IsAdmissible α ε x₁ x₂ (next f x₀ x₁ x₂) := by
  obtain ⟨hlo, hup, hmem, hne₁, hne₂⟩ := hdata.step_bounds hα hsm hm hM hMε hs
  have hne : next f x₀ x₁ x₂ ≠ α := by
    intro h
    rw [h, sub_self, abs_zero] at hlo
    have : 0 < m * (|x₀ - α| * |x₁ - α| * |x₂ - α|) := by
      have h0 := abs_pos.2 (sub_ne_zero.2 hs.ne₀)
      have h1 := abs_pos.2 (sub_ne_zero.2 hs.ne₁)
      have h2 := abs_pos.2 (sub_ne_zero.2 hs.ne₂)
      positivity
    linarith
  exact ⟨hs.mem₁, hs.mem₂, hmem, hs.ne₁₂, Ne.symm hne₁, Ne.symm hne₂, hs.ne₁, hs.ne₂, hne⟩

/-! ### The orbit -/

/-- The **Muller iterates** from the three starting values $x_0$, $x_1$ and $x_2$: the last
component of the $k$-th iterate of `Muller.step` from the triple $(x_0, x_1, x_2)$.

The value `iterate f x₀ x₁ x₂ k` is the iterate $x^{(k+2)}$ of [quarteroni2000numerical],
(6.30), so `iterate f x₀ x₁ x₂ 0` is $x_2$. -/
noncomputable def iterate (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) (k : ℕ) : ℝ :=
  ((step f)^[k] (x₀, x₁, x₂)).2.2

/-- For every triple $s$ and every $k$, the $(k+1)$-st Muller state is obtained from the $k$-th
state $(a, b, c)$ by dropping $a$ and appending `Muller.next` of $(a, b, c)$: it is
$(b, c, \operatorname{next}(a, b, c))$. -/
theorem iterate_succ_state (f : ℝ → ℝ) (s : ℝ × ℝ × ℝ) (k : ℕ) :
    (step f)^[k + 1] s = (((step f)^[k] s).2.1, ((step f)^[k] s).2.2,
      next f ((step f)^[k] s).1 ((step f)^[k] s).2.1 ((step f)^[k] s).2.2) := by
  rw [Function.iterate_succ_apply']
  rfl

/-- **Decay in steps of three.** Let $(E_k)$ be a sequence of nonnegative real numbers with
$E_{k+3} \le E_k/2$ for all $k$. Then $E_k \to 0$.

Each residue class modulo $3$ decays geometrically. This is how the upper bound $|e_{k+1}| \le M
|e_{k-2} e_{k-1} e_k| \le M \varepsilon^2 |e_{k-2}|$ alone gives the convergence of Muller's
method. It is the three-term analogue of `Secant.tendsto_zero_of_le_mul`, where the sharper
Fibonacci decay was available, because there both factors could be taken small. -/
theorem tendsto_zero_of_le_half {E : ℕ → ℝ} (hE : ∀ k, 0 ≤ E k)
    (hrec : ∀ k, E (k + 3) ≤ E k / 2) : Tendsto E atTop (𝓝 0) := by
  set C := max (E 0) (max (E 1) (E 2)) with hC
  have key : ∀ j i, i < 3 → E (3 * j + i) ≤ C / 2 ^ j := by
    intro j
    induction j with
    | zero =>
      intro i hi
      simp only [Nat.mul_zero, Nat.zero_add, pow_zero, div_one]
      rcases i with _ | _ | _ | i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
      · omega
    | succ j ih =>
      intro i hi
      have hidx : 3 * (j + 1) + i = 3 * j + i + 3 := by ring
      rw [hidx]
      calc E (3 * j + i + 3) ≤ E (3 * j + i) / 2 := hrec _
        _ ≤ C / 2 ^ j / 2 := by gcongr; exact ih i hi
        _ = C / 2 ^ (j + 1) := by rw [pow_succ]; ring
  have hbound : ∀ n, E n ≤ C / 2 ^ (n / 3) := by
    intro n
    have h := key (n / 3) (n % 3) (Nat.mod_lt _ (by norm_num))
    rwa [Nat.div_add_mod] at h
  refine squeeze_zero hE hbound ?_
  have h1 : Tendsto (fun j : ℕ => C / 2 ^ j) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1:ℝ) / 2 < 1)).const_mul C
    rw [mul_zero] at h
    refine h.congr fun j => ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv]
  refine h1.comp (tendsto_atTop_atTop.2 fun b => ⟨3 * b, fun n hn => by omega⟩)

/-- **The tribonacci order from a two-sided triple-product recursion.** Let $(e_k)$ be a sequence of
positive real numbers, and let $0 < c$ and $C$ be real numbers with
$$c\, e_{k+2} e_{k+1} e_k \le e_{k+3} \le C\, e_{k+2} e_{k+1} e_k$$
for all $k$. Then there is $B > 0$ with $e_{k+1} \le B e_k^\tau$ for all $k$, where $\tau$ is
`Real.tribonacci`, the real root of $\tau^3 = \tau^2 + \tau + 1$.

In the logarithmic variables $u_k = \log e_k$ and $s_k = u_{k+1} - \tau u_k$, the upper bound
gives $s_{k+3} \le \log C + (1 - \tau) u_{k+3} + u_{k+2} + u_{k+1}$. The lower bound, used with
the negative coefficient $1 - \tau$, turns this into
$$s_{k+3} \le L + (2 - \tau) s_{k+1} + \frac{\tau - 1}{\tau} s_k.$$
The two identities $(2 - \tau)(\tau + 1) = (\tau - 1)/\tau$ and $1 - (2 - \tau) - (\tau -
1)/\tau = (\tau - 1)^2/\tau$ both come from the cubic. Both coefficients $a = 2 - \tau$ and
$b = (\tau - 1)/\tau$ are positive, and their sum is less than $1$ exactly because
$\tau \neq 1$. So the monotone induction of the golden-ratio case
(`Secant.exists_le_mul_rpow_goldenRatio`) bounds $s$ above by
$\max(L / (1 - a - b), s_0, s_1, s_2)$, and no spectral-radius argument for the two-dimensional
recursion is needed. [isaacson1994analysis], pp. 99–101, gives the golden-ratio analogue in
limit form; this is the bound form that `ConvergesWithOrder` needs. -/
theorem exists_le_mul_rpow_tribonacci {e : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hpos : ∀ k, 0 < e k)
    (hupper : ∀ k, e (k + 3) ≤ C * (e (k + 2) * e (k + 1) * e k))
    (hlower : ∀ k, c * (e (k + 2) * e (k + 1) * e k) ≤ e (k + 3)) :
    ∃ B > 0, ∀ k, e (k + 1) ≤ B * e k ^ Real.tribonacci := by
  have hprod : ∀ k, 0 < e (k + 2) * e (k + 1) * e k := fun k =>
    mul_pos (mul_pos (hpos _) (hpos _)) (hpos _)
  have hC : 0 < C := by
    by_contra hC
    push Not at hC
    have := mul_nonpos_of_nonpos_of_nonneg hC (hprod 0).le
    linarith [hupper 0, hpos 3]
  set p := Real.tribonacci with hp
  have hcube : p ^ 3 = p ^ 2 + p + 1 := by rw [hp]; exact Real.tribonacci_pow_three
  have hp1 : 1 < p := Real.one_lt_tribonacci
  have hp2 : p < 2 := Real.tribonacci_lt_two
  have hp0 : 0 < p := lt_trans one_pos hp1
  have hB0 : 0 < (p - 1) / p := by positivity
  have hAB : (2 - p) + (p - 1) / p < 1 := by
    have h : (1 : ℝ) - (2 - p) - (p - 1) / p = (p - 1) ^ 2 / p := by field_simp; ring
    have h2 : 0 < (p - 1) ^ 2 / p := div_pos (by nlinarith) hp0
    linarith
  have hcoef : (p - 1) / p - (2 - p) * p = 2 - p := by
    field_simp
    nlinarith [hcube]
  have hbp : (p - 1) / p * p = p - 1 := div_mul_cancel₀ _ hp0.ne'
  set u : ℕ → ℝ := fun k => Real.log (e k) with hu
  have hu_up : ∀ k, u (k + 3) ≤ Real.log C + (u (k + 2) + u (k + 1) + u k) := fun k => by
    have h := Real.log_le_log (hpos _) (hupper k)
    rw [Real.log_mul hC.ne' (hprod k).ne', Real.log_mul (mul_pos (hpos _) (hpos _)).ne'
      (hpos _).ne', Real.log_mul (hpos _).ne' (hpos _).ne'] at h
    simp only [hu]
    linarith
  have hu_lo : ∀ k, Real.log c + (u (k + 2) + u (k + 1) + u k) ≤ u (k + 3) := fun k => by
    have h := Real.log_le_log (mul_pos hc (hprod k)) (hlower k)
    rw [Real.log_mul hc.ne' (hprod k).ne', Real.log_mul (mul_pos (hpos _) (hpos _)).ne'
      (hpos _).ne', Real.log_mul (hpos _).ne' (hpos _).ne'] at h
    simp only [hu]
    linarith
  set s : ℕ → ℝ := fun k => u (k + 1) - p * u k with hs
  set L : ℝ := Real.log C + (1 - p) * Real.log c with hL
  have hrec : ∀ k, s (k + 3) ≤ L + (2 - p) * s (k + 1) + (p - 1) / p * s k := fun k => by
    have h1 := hu_up (k + 1)
    have h2 := mul_le_mul_of_nonneg_left (hu_lo k) (by linarith : (0:ℝ) ≤ p - 1)
    have hrhs : L + (2 - p) * (u (k + 2) - p * u (k + 1)) + (p - 1) / p * (u (k + 1) - p * u k)
        = L + (2 - p) * u (k + 2) + ((p - 1) / p - (2 - p) * p) * u (k + 1)
          - ((p - 1) / p * p) * u k := by ring
    simp only [hs]
    rw [hrhs, hcoef, hbp, hL]
    have h3 : k + 1 + 3 = k + 4 := by omega
    rw [h3] at h1
    linarith
  set S : ℝ := max (L / (1 - (2 - p) - (p - 1) / p)) (max (s 0) (max (s 1) (s 2))) with hS
  have hSpos : (0 : ℝ) < 1 - (2 - p) - (p - 1) / p := by linarith
  have hLS : L ≤ (1 - (2 - p) - (p - 1) / p) * S := by
    have := le_max_left (L / (1 - (2 - p) - (p - 1) / p)) (max (s 0) (max (s 1) (s 2)))
    rwa [div_le_iff₀ hSpos, mul_comm] at this
  have hbound : ∀ k, s k ≤ S ∧ s (k + 1) ≤ S ∧ s (k + 2) ≤ S := by
    intro k
    induction k with
    | zero => exact ⟨(le_max_left _ _).trans (le_max_right _ _),
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      calc s (k + 3) ≤ L + (2 - p) * s (k + 1) + (p - 1) / p * s k := hrec k
        _ ≤ (1 - (2 - p) - (p - 1) / p) * S + (2 - p) * S + (p - 1) / p * S := by
            gcongr
            · exact ih.2.1
            · exact ih.1
        _ = S := by ring
  refine ⟨Real.exp S, Real.exp_pos S, fun k => ?_⟩
  have hk : u (k + 1) ≤ S + p * u k := by
    have := (hbound k).1
    simp only [hs] at this
    linarith
  calc e (k + 1) = Real.exp (u (k + 1)) := (Real.exp_log (hpos _)).symm
    _ ≤ Real.exp (S + p * u k) := Real.exp_le_exp.2 hk
    _ = Real.exp S * e k ^ p := by
        rw [Real.exp_add, Real.rpow_def_of_pos (hpos k), mul_comm (Real.log _)]

/-! ### Local convergence with the tribonacci order -/

/-- **Muller's method has the order of the tribonacci constant $\tau \approx 1.8393$.** Let
$f(\alpha) = 0$, let $f$ be $C^3$ at $\alpha$, and let $f'(\alpha) \neq 0$ and
$f'''(\alpha) \neq 0$. Then there is $\varepsilon > 0$ with the following property. For all
pairwise distinct starting values $x_0, x_1, x_2 \in (\alpha - \varepsilon, \alpha +
\varepsilon)$, all different from $\alpha$, the Muller iterates converge to $\alpha$ with the
order `Real.tribonacci` in the sense of `ConvergesWithOrder`.

This is the order stated in [quarteroni2000numerical], §6.4.3, where it is printed as
$p \simeq 1.84$ and quoted from Hildebrand without proof. The hypothesis $f'''(\alpha) \neq 0$
is what the order needs, as $f''(\alpha) \neq 0$ is needed for the golden-ratio order of the
secant method (`Secant.exists_ball_convergesWithOrder_goldenRatio`): without a lower bound on
the error the two-sided recursion degenerates. The source states the sharper limit form
$|e_{k+1}| / |e_k|^p \to |f'''(\alpha)/f'(\alpha)|/6$, which this bound form does not claim. The
proof applies `Muller.LocalData.step_bounds` with $m = 2 (|f'''(\alpha)|/6 - \eta) / (3
|f'(\alpha)|)$ and $M = 2 (|f'''(\alpha)|/6 + \eta) / |f'(\alpha)|$. As
$\varepsilon, \eta \to 0$ these tend to $|f'''(\alpha)| / (9 |f'(\alpha)|)$ and
$|f'''(\alpha)| / (3 |f'(\alpha)|)$, which enclose the limit constant of the source. -/
theorem exists_ball_convergesWithOrder (hα : f α = 0) (hf : ContDiffAt ℝ 3 f α)
    (hf' : deriv f α ≠ 0) (hf3 : iteratedDeriv 3 f α ≠ 0) :
    ∃ ε > 0, ∀ x₀ ∈ Metric.ball α ε, ∀ x₁ ∈ Metric.ball α ε, ∀ x₂ ∈ Metric.ball α ε,
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ → x₀ ≠ α → x₁ ≠ α → x₂ ≠ α →
      ConvergesWithOrder (iterate f x₀ x₁ x₂) α Real.tribonacci := by
  set η : ℝ := min (|deriv f α| / 8) (|iteratedDeriv 3 f α| / 12) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηA : 8 * η ≤ |deriv f α| := by
    have := min_le_left (|deriv f α| / 8) (|iteratedDeriv 3 f α| / 12); rw [hηdef]; linarith
  have hηT : η ≤ |iteratedDeriv 3 f α| / 12 := min_le_right _ _
  set M : ℝ := 2 * (|iteratedDeriv 3 f α| / 6 + η) / |deriv f α| with hMdef
  set m : ℝ := 2 * (|iteratedDeriv 3 f α| / 6 - η) / (3 * |deriv f α|) with hmdef
  have hM0 : 0 < M := by rw [hMdef]; positivity
  have hm0 : 0 < m := by
    rw [hmdef]
    have : 0 < |iteratedDeriv 3 f α| / 6 - η := by linarith
    positivity
  have hMeq' : M * (|deriv f α| / 2) = |iteratedDeriv 3 f α| / 6 + η := by
    rw [hMdef]; field_simp
  have hmeq' : m * (3 * |deriv f α| / 2) = |iteratedDeriv 3 f α| / 6 - η := by
    rw [hmdef]; field_simp
  have hMeq : |iteratedDeriv 3 f α| / 6 + η ≤ M * (|deriv f α| / 2) := hMeq'.ge
  have hmeq : m * (3 * |deriv f α| / 2) ≤ |iteratedDeriv 3 f α| / 6 - η := hmeq'.le
  obtain ⟨δ, hδ, hdata⟩ := exists_localData hf hη
  set c₁ : ℝ := |deriv f α| / (16 * (|iteratedDeriv 2 f α| / 2 + η)) with hc₁
  set c₂ : ℝ := |deriv f α| ^ 2 / (32 * ((|deriv f α| + η) * (|iteratedDeriv 2 f α| / 2 + η)))
    with hc₂
  set c₃ : ℝ := 1 / (2 * M) with hc₃
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  set ε : ℝ := min δ (min 1 (min c₁ (min c₂ c₃))) with hεdef
  have hε : 0 < ε := lt_min hδ (lt_min one_pos (lt_min hc₁0 (lt_min hc₂0 hc₃0)))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεc₁ : ε ≤ c₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεc₂ : ε ≤ c₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεc₃ : ε ≤ c₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hsm : Small f α ε η := by
    refine ⟨hε, hη, hf', hηA, ?_, ?_⟩
    · have h := (le_div_iff₀ (by positivity : (0:ℝ) < 16 * (|iteratedDeriv 2 f α| / 2 + η))).1
        (hεc₁.trans_eq hc₁)
      linarith
    · have h := (le_div_iff₀ (by positivity :
        (0:ℝ) < 32 * ((|deriv f α| + η) * (|iteratedDeriv 2 f α| / 2 + η)))).1
        (hεc₂.trans_eq hc₂)
      linarith
  have hMε : M * ε ^ 2 ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * M)).1 (hεc₃.trans_eq hc₃)
    calc M * ε ^ 2 = M * ε * ε := by ring
      _ ≤ M * ε * 1 := by gcongr
      _ = M * ε := by ring
      _ ≤ 1 / 2 := by linarith
  have hdata' : LocalData f α ε η := hdata.mono hεδ
  refine ⟨ε, hε, fun x₀ hx₀ x₁ hx₁ x₂ hx₂ h01 h02 h12 h0 h1 h2 => ?_⟩
  have hs : IsAdmissible α ε x₀ x₁ x₂ := ⟨hx₀, hx₁, hx₂, h01, h02, h12, h0, h1, h2⟩
  set s : ℝ × ℝ × ℝ := (x₀, x₁, x₂) with hsdef
  set X : ℕ → ℝ := fun k => ((step f)^[k] s).1 with hXdef
  have hX1 : ∀ k, X (k + 1) = ((step f)^[k] s).2.1 := fun k => by
    simp only [hXdef, iterate_succ_state]
  have hX2 : ∀ k, X (k + 2) = ((step f)^[k] s).2.2 := fun k => by
    simp only [hXdef, show k + 2 = k + 1 + 1 from rfl, iterate_succ_state]
  have hX3 : ∀ k, X (k + 3) = next f (X k) (X (k + 1)) (X (k + 2)) := fun k => by
    rw [hX1 k, hX2 k]
    simp only [hXdef, show k + 3 = k + 1 + 1 + 1 from rfl, iterate_succ_state]
  have hadm : ∀ k, IsAdmissible α ε (X k) (X (k + 1)) (X (k + 2)) := by
    intro k
    induction k with
    | zero => exact hs
    | succ k ih =>
      have h := hdata'.isAdmissible_step hα hsm hm0 hmeq hMeq hMε ih
      rwa [← hX3 k] at h
  set e : ℕ → ℝ := fun k => |X k - α| with hedef
  have hepos : ∀ k, 0 < e k := fun k => abs_pos.2 (sub_ne_zero.2 (hadm k).ne₀)
  have helt : ∀ k, e k < ε := fun k => (hadm k).abs_lt₀
  have hbounds : ∀ k, m * (e k * e (k + 1) * e (k + 2)) ≤ e (k + 3) ∧
      e (k + 3) ≤ M * (e k * e (k + 1) * e (k + 2)) := by
    intro k
    obtain ⟨hlo, hup, -, -, -⟩ := hdata'.step_bounds hα hsm hmeq hMeq hMε (hadm k)
    rw [hedef]
    simp only [hX3 k]
    exact ⟨hlo, hup⟩
  have hhalf : ∀ k, e (k + 3) ≤ e k / 2 := by
    intro k
    have hup := (hbounds k).2
    have hb : e (k + 1) * e (k + 2) ≤ ε * ε :=
      mul_le_mul (helt (k + 1)).le (helt (k + 2)).le (hepos (k + 2)).le hε.le
    have h1 : M * (e k * e (k + 1) * e (k + 2)) ≤ M * ε ^ 2 * e k :=
      calc M * (e k * e (k + 1) * e (k + 2)) = M * e k * (e (k + 1) * e (k + 2)) := by ring
        _ ≤ M * e k * (ε * ε) :=
            mul_le_mul_of_nonneg_left hb (mul_nonneg hM0.le (hepos k).le)
        _ = M * ε ^ 2 * e k := by ring
    have h2 : M * ε ^ 2 * e k ≤ 1 / 2 * e k :=
      mul_le_mul_of_nonneg_right hMε (hepos k).le
    linarith
  have htend0 : Tendsto e atTop (𝓝 0) :=
    tendsto_zero_of_le_half (fun k => abs_nonneg _) hhalf
  have htendX : Tendsto X atTop (𝓝 α) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact htend0.congr fun k => by rw [Real.dist_eq]
  have hiter : ∀ k, iterate f x₀ x₁ x₂ k = X (k + 2) := fun k => by rw [hX2 k, iterate]
  refine ⟨?_, ?_⟩
  · refine (htendX.comp (tendsto_add_atTop_nat 2)).congr fun k => ?_
    rw [hiter k]
    rfl
  obtain ⟨Bc, hBc, hbound⟩ := exists_le_mul_rpow_tribonacci (c := m) (C := M) hm0 hepos
    (fun k => by linarith [(hbounds k).2]) (fun k => by linarith [(hbounds k).1])
  refine ⟨Bc, hBc, Eventually.of_forall fun k => ?_⟩
  have h := hbound (k + 2)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hiter k, hiter (k + 1)]
  exact h

end Muller
