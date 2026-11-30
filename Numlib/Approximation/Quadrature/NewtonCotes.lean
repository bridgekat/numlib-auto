/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Numlib.Analysis.Calculus.ContDiff.ContDiffMapIcc
import Numlib.Analysis.Calculus.Deriv.RootMultiplicity
import Numlib.Approximation.Quadrature.CompositeQuadrature
import Numlib.Approximation.Interpolation.NewtonForm
import Numlib.MeasureTheory.Integral.IntervalIntegral
import Numlib.Topology.Order.IntermediateValue

/-!
# Newton–Cotes quadrature

The Newton–Cotes rules are the interpolatory quadrature rules at equispaced nodes
([quarteroni2000numerical], §9.2–9.5 and §9.7). On $[a, b]$, the *closed* rule with $n + 1$ nodes
uses the nodes $x_i = a + ih$, $h = (b - a)/n$, $i = 0, \dots, n$, and the *open* rule uses the
interior nodes $x_i = a + (i + 1)h$, $h = (b - a)/(n + 2)$. Both rules have the form
$h \sum_{i=0}^n w_i f(x_i)$. The weights $w_i$ are the integrals over $[0, n]$ (closed) or
$[-1, n + 1]$ (open) of the *cardinal polynomials* $\varphi_i(t) = \prod_{k \neq i} (t - k)/(i - k)$
of the integer nodes $0, \dots, n$, so they depend on $n$ alone. The midpoint rule is the open rule
with $n = 0$, and the trapezoidal and Simpson rules are the closed rules with $n = 1$ and $n = 2$.

Write $\pi_{n+1}(t) = \prod_{i=0}^n (t - i)$ for the nodal polynomial of the integer nodes, $I_n(f)$
and $\tilde I_n(f)$ for the closed and the open rule, and $I_{n,m}(f)$ for the composite closed rule
on $m$ panels of width $H = (b - a)/m$. The closed rule is exact to degree $n$, and to degree
$n + 1$ when $n$ is even. For even $n$ its error is
$$\int_a^b f - I_n(f) = \frac{M_n}{(n + 2)!} h^{n+3} f^{(n+2)}(\xi), \qquad M_n = \int_0^n t \,
  \pi_{n+1}(t) \, dt < 0,$$
and the open rule with even $n$ has the same formula with $\tilde M_n = \int_{-1}^{n+1} t \,
\pi_{n+1}(t) \, dt > 0$ and $h = (b - a)/(n + 2)$. For odd $n$ the module proves that the error at
$x^{n+1}$ is $h^{n+2} K_n \neq 0$, with $K_n = \int_0^n \pi_{n+1}(t) \, dt$, and an error bound of
order $h^{n+2}$. The module also treats the composite rules, Hermite quadrature, the corrected
trapezoidal rule, and the a posteriori error estimate of adaptive Simpson quadrature.

## Main definitions

* `Quadrature.midpointRule`: the midpoint rule $(b - a) f((a + b)/2)$.
* `Quadrature.midpointSum`: the composite midpoint rule $H \sum_{k < m} g(a + (k + 1/2) H)$.
* `Quadrature.intNode`: the integer nodes $0, 1, \dots, n$.
* `Quadrature.cardinalPoly`: the cardinal polynomials $\varphi_i$ of the integer nodes.
* `Quadrature.intNodal`: the nodal polynomial $\pi_{n+1}$ of the integer nodes.
* `Quadrature.newtonCotesWeight`: the closed weights $w_i = \int_0^n \varphi_i$.
* `Quadrature.openNewtonCotesWeight`: the open weights $\tilde w_i = \int_{-1}^{n+1} \varphi_i$.
* `Quadrature.closedNewtonCotes`: the closed rule $I_n(f) = h \sum_i w_i f(a + ih)$.
* `Quadrature.openNewtonCotes`: the open rule $\tilde I_n(f) = h \sum_i \tilde w_i f(a + (i + 1)h)$.
* `Quadrature.compositeNewtonCotes`: the composite closed rule $I_{n,m}(f)$.
* `Quadrature.newtonCotesM`, `Quadrature.newtonCotesK`: the constants
  $M_n = \int_0^n t \, \pi_{n+1}$ and $K_n = \int_0^n \pi_{n+1}$ of the error formulas.
* `Quadrature.openNewtonCotesM`, `Quadrature.openNewtonCotesK`: the constants
  $\tilde M_n = \int_{-1}^{n+1} t \, \pi_{n+1}$ and $\tilde K_n = \int_{-1}^{n+1} \pi_{n+1}$ of the
  open rules.
* `Quadrature.hermiteBasisL`, `Quadrature.hermiteBasisM`: the Hermite cardinal polynomials
  $\mathcal{L}_k$ and $\mathcal{M}_k$.
* `Quadrature.hermiteQuadrature`: the Hermite quadrature rule $\sum_k \alpha_k f(x_k) + \sum_k
  \beta_k f'(x_k)$.
* `Quadrature.correctedTrapezoid`, `Quadrature.correctedTrapezoidSum`: the corrected trapezoidal
  rule and its composite form.

## Main results

* `Quadrature.exists_sub_midpoint_eq`: the midpoint error is $((b - a)/2)^3 g''(\xi)/3$.
* `Quadrature.sub_composite_midpoint_eq`: the composite midpoint error is $(b - a) H^2 g''(\xi)/24$.
* `Quadrature.tendsto_midpointSum`: the composite midpoint rule converges for every continuous
  integrand.
* `Quadrature.newtonCotesWeight_symm`: the closed weights are symmetric, $w_{n-i} = w_i$.
* `Quadrature.sum_newtonCotesWeight`: the closed weights sum to $n$.
* `Quadrature.closedNewtonCotes_eq_sum_integral_basis`: the closed rule is the Lagrange quadrature
  formula at the equispaced nodes of $[a, b]$.
* `Quadrature.integral_eq_closedNewtonCotes_of_degree_le`: the closed rule is exact to degree $n$.
* `Quadrature.integral_eq_closedNewtonCotes_of_even`: for even $n$, the closed rule is exact to
  degree $n + 1$.
* `Quadrature.isExactOn_closedNewtonCotes`: the closed rule is exact to degree $n$ in the sense of
  `Quadrature.IsExactOn`.
* `Quadrature.integral_intNodal_pos_of_even`: for even $n$, $W(x) = \int_0^x \pi_{n+1} > 0$ on
  $(0, n)$.
* `Quadrature.newtonCotesM_neg`: for even $n > 0$, $M_n < 0$.
* `Quadrature.exists_sub_closedNewtonCotes_eq_of_even`: the error formula of the closed rules with
  even $n$.
* `Quadrature.not_integral_eq_closedNewtonCotes_of_even`: for even $n$, the degree of exactness of
  the closed rule is exactly $n + 1$.
* `Quadrature.integral_sub_closedNewtonCotes_pow_eq`: the error of the closed rule at $x^{n+1}$ is
  $h^{n+2} K_n$.
* `Quadrature.not_integral_eq_closedNewtonCotes_of_odd`: for odd $n$, the degree of exactness of the
  closed rule is exactly $n$.
* `Quadrature.abs_sub_closedNewtonCotes_le_of_contDiffOn`: for every $n \ge 1$, the error of the
  closed rule is $O(h^{n+2})$ for a $C^{n+1}$ integrand.
* `Quadrature.integral_intNodal_neg_one_mul_nonneg`: $(-1)^{n+1} \tilde W(x) \ge 0$ on
  $[-1, n + 1]$, where $\tilde W(x) = \int_{-1}^x \pi_{n+1}$.
* `Quadrature.openNewtonCotesM_pos`: for even $n$, $\tilde M_n > 0$.
* `Quadrature.exists_sub_openNewtonCotes_eq_of_even`: the error formula of the open rules with even
  $n$.
* `Quadrature.exists_sub_compositeNewtonCotes_eq_of_even`: the error formula of the composite closed
  rules with even $n$.
* `Quadrature.abs_sub_compositeNewtonCotes_le`: the Riemann-sum error bound of the composite rules
  with nonnegative weights.
* `Quadrature.abs_sub_compositeNewtonCotes_le_of_contDiffOn`: the $O(H^{n+1})$ error bound of the
  composite closed rules for a $C^{n+1}$ integrand.
* `Quadrature.tendsto_compositeNewtonCotes_of_contDiffOn`: the composite closed rules converge for a
  $C^{n+1}$ integrand, with no sign condition on the weights.
* `Quadrature.integral_eq_hermiteQuadrature_of_degree_le`: Hermite quadrature at $n + 1$ nodes is
  exact to degree $2n + 1$.
* `Quadrature.exists_sub_correctedTrapezoid_eq`: the corrected trapezoidal error is
  $(b - a)^5 g^{(4)}(\xi)/720$.
* `Quadrature.sub_correctedTrapezoidSum_eq`: the composite corrected trapezoidal error is
  $(b - a) H^4 g^{(4)}(\xi)/720$.
* `Quadrature.abs_sub_simpson_add_estimate_le`: the a posteriori error estimate of adaptive Simpson
  quadrature, with an explicit remainder.

## Proof outline

The error of the closed rule is $\int_a^b (f - \Pi_n f)$, and $f - \Pi_n f = \phi \, \omega$, where
$\omega = \prod_i (x - x_i)$ is the nodal polynomial and $\phi(x) = f[x_0, \dots, x_n, x]$ is the
divided difference with $x$ appended. Integration by parts against $W(x) = \int_a^x \omega$ gives
$-\int_a^b W \phi'$, because $W$ vanishes at both endpoints when $n$ is even ($\omega$ is odd about
the midpoint). The derivative $\phi'(x) = f[x_0, \dots, x_n, x, x]$ is the leading coefficient of a
Hermite interpolant of $f$, so it lies between the extreme values of $f^{(n+2)}/(n + 2)!$. Since
$W > 0$ inside $(a, b)$, the intermediate value theorem applies. The function $\phi$ is smooth
across the nodes, because it is the iterated `dslope` of $f - \Pi_n f$ at the nodes (Hadamard's
lemma, `Numlib.Analysis.Calculus.Deriv.RootMultiplicity`), and
`DividedDifference.hasDerivAt_newton_snoc` identifies $\phi'$ with the Hermite coefficient away from
the nodes. The positivity of $W$ says that the integrals of $\pi_{n+1}$ over the unit panels
alternate in sign with decreasing modulus up to the midpoint. This follows from the identity
$\pi_{n+1}(t + 1)(t - n) = \pi_{n+1}(t)(t + 1)$. The sign argument is that of
[isaacson1994analysis], pp. 308–314.

The sign of the error, with the Peano kernel of order $n + 1$, then gives the mean value form: if
the kernel changed sign, an integrand whose derivative $f^{(n+2)}$ is a bump concentrated where the
kernel has the wrong sign would contradict the sign of the error.

## Implementation notes

* The rules are real functions of the integrand and the endpoints.
  `Quadrature.isExactOn_closedNewtonCotes` and `Quadrature.isInterpolatory_closedNewtonCotes`
  restate the closed rule in the vocabulary of `Numlib.Approximation.Quadrature`, on $C([a, b])$
  with the functional `ContinuousMap.integralIccCLM`. `Quadrature.midpointSum` follows the style of
  `Quadrature.trapezoidSum` of `Numlib.Approximation.Quadrature.CompositeQuadrature`.
* `Quadrature.closedNewtonCotes` is meaningful for $n \ge 1$. For $n = 0$ it has the value $0$,
  because Lean gives $(b - a)/0 = 0$.
* The constants $M_n$, $K_n$, $\tilde M_n$ and $\tilde K_n$ correspond to (9.19) and (9.20) of
  [quarteroni2000numerical], where Theorem 9.2 states the sign facts $M_n < 0$, $K_n < 0$,
  $\tilde M_n > 0$ and $\tilde K_n > 0$. The book states $K_n < 0$ and $\tilde M_n > 0$ without
  proof, and for $M_n < 0$ it cites the positivity of $W$ from p. 309 of [isaacson1994analysis]. All
  four signs are proved here.
* Comparison with [quarteroni2000numerical]. The composite error (9.26) prints $M_n/(n + 2)^{n+3}$;
  the correct constant is $M_n/n^{n+3}$ (`Quadrature.exists_sub_compositeNewtonCotes_eq_of_even`).
  The Riemann-sum bound of Property 9.1 holds with the constant $1$ in place of $2$
  (`Quadrature.abs_sub_compositeNewtonCotes_le`). The composite corrected trapezoidal rule (9.32)
  prints $(b - a)^2/12$, which should read $H^2/12$, as in Program 75 of the book
  (`Quadrature.correctedTrapezoidSum`). The adaptive Simpson estimate
  $|I - S_2| \simeq |S - S_2|/15$ holds with the sign $I - S_2 \approx -(S - S_2)/15$
  (`Quadrature.abs_sub_simpson_add_estimate_le`).
* **The sharp error formula for odd $n$ is not formalized.** For odd $n$, (9.20) of
  [quarteroni2000numerical] states $\int_a^b f - I_n(f) = K_n h^{n+2} f^{(n+1)}(\eta)/(n + 1)!$ for
  some $\eta \in (a, b)$, $h = (b - a)/n$, together with the open analogue with $\tilde K_n > 0$ and
  $h = (b - a)/(n + 2)$, and the composite form (9.27). The book states all three without proof. The
  statements are true, but no proof of them is within reach of the library. Everything that the book
  draws from (9.20) is proved without it: `Quadrature.integral_sub_closedNewtonCotes_pow_eq` gives
  the error $h^{n+2} K_n$ at $x^{n+1}$, so the degree of exactness is exactly $n$
  (`Quadrature.not_integral_eq_closedNewtonCotes_of_odd`);
  `Quadrature.abs_sub_closedNewtonCotes_le_of_contDiffOn` and
  `Quadrature.abs_sub_compositeNewtonCotes_le_of_contDiffOn` give the orders $O(h^{n+2})$ and
  $O(H^{n+1})$ with a constant that is not sharp; and
  `Quadrature.tendsto_compositeNewtonCotes_of_contDiffOn` gives the convergence. Only the sharp
  constant is missing. The following items record what a proof needs.
* *The reduction.* Peano's theorem at order $n$ applies, because the rule is exact to degree $n$
  (`Quadrature.integral_eq_closedNewtonCotes_of_degree_le`), and the mean value lemma
  `intervalIntegral.exists_mem_Ioo_integral_mul_eq_mul_integral_of_nonpos` finishes. So (9.20) is
  equivalent to the constant sign of the Peano kernel of order $n$. On the reference interval
  $[0, n]$ with the nodes $0, \dots, n$ and the weights $w_i$, this kernel is $-\Phi/n!$ with
  $\Phi(t) = \sum_i w_i (t - i)_+^n - t^{n+1}/(n + 1)$, so (9.20) is the inequality $\Phi \ge 0$ on
  $[0, n]$. The function $\Phi$ is symmetric about $n/2$ (for odd $n$ the rule annihilates
  $(x - t)^n$). It vanishes to order exactly $n$ at each endpoint, since
  $\Phi(t) = w_0 t^n - t^{n+1}/(n + 1)$ near $0$ and $w_0 > 0$. Its derivative of order $n$ is
  $\Phi^{(n)} = n! \, D$ with $D(s) = \sum_{i \le s} w_i - s$, the sawtooth of the partial sums of
  the weights: $D$ falls with slope $-1$ on each panel and jumps by $w_i$ at each node, and the
  moment equations say that $D$ is orthogonal to the polynomials of degree at most $n - 1$ on
  $[0, n]$. The open rules differ only in the nodes and the reference interval, and the composite
  case (9.27) is the routine sum of the panel formulas.
* *The statement is true.* For every odd $n \le 31$, the inequality $\Phi \ge 0$ is verified, not
  sampled, by exact rational arithmetic: the Bernstein coefficients of each panel polynomial of
  $\Phi$, subdivided until all of them are nonnegative. The same computation verifies
  $\Phi(n/2) > 0$ and $\Phi' \ge 0$ on $[0, n/2]$, that is, that $\Phi$ is unimodal.
* *First route, integration by parts.* For odd $n$, $W(x) = \int_0^x \pi_{n+1}$ does not vanish at
  the right endpoint ($W(n) = K_n < 0$, `Quadrature.newtonCotesK_neg`), and $\pi_{n+1}$ is even
  about the midpoint, so $W(x) + W(n - x) = W(n)$. Integration by parts of the divided-difference
  form of the error against $W \le 0$, or against $W - W(n) \ge 0$, proves
  $\int_a^b f - I_n(f) \le 0$ only on the cone of the $f$ whose derivative $f^{(n+1)}$ is
  nonnegative *and monotone*. This cone contains no bump, so the contradiction argument of
  `Quadrature.peanoKernel_closedNewtonCotes_nonpos_of_even` cannot start. Testing against the cone
  gives only $\int_0^s \Phi \ge 0$ and $\int_s^n \Phi \ge 0$ for every $s$.
* *Second route, iterated Steffensen on the half interval.* Let $D_j$ be the $j$-th primitive of $D$
  that vanishes to order $j$ at $0$, so that $D_j = \Phi^{(n-j)}/n!$ and Taylor's formula with
  integral remainder reads $\Phi(t) = \frac{n!}{(n - j - 1)!} \int_0^t D_j(u) (t - u)^{n-j-1} \,
  du$. For even $j$ the weight $(t - u)^{n-j-1}$ is nonnegative, so $D_j \ge 0$ on $[0, n/2]$ would
  give $\Phi \ge 0$ there, and the symmetry of $\Phi$ would finish. Even $j$ is also the only parity
  worth trying: $D_j$ is antisymmetric about $n/2$ for even $j$ and symmetric for odd $j$, and for
  odd $j$ the inequality $D_j \ge 0$ on the half interval forces $D_j \ge 0$ on all of $[0, n]$,
  hence $D_{j+1} \equiv 0$. This is why Steffensen's criterion $D_1 \ge 0$ fails for every
  $n \ge 2$, and with it every odd $j \le n - 2$. Exact computation excludes the even $j$ too:
  $D_j \ge 0$ on $[0, n/2]$ fails for every even $j \le n - 3$. It fails already at $j = 2$, where
  it is the inequality $\sum_i w_i (t - i)_+^2 \ge t^3/3$ on $[0, n/2]$, which fails at $n = 5$. It
  holds only at $j = n - 1$, where it is the unimodality $\Phi' \ge 0$, a statement as strong as the
  theorem itself.
* *Third route, Rolle's theorem with the symmetry.* $\Phi$ has a zero of multiplicity exactly $n$ at
  each endpoint. So if $\Phi$ has $Z$ zeros in $(0, n)$, counted with multiplicity, then
  $\Phi^{(n)} = n! \, D$ has at least $n + Z$ sign changes. With $\mathrm{sc}(n)$ the number of sign
  changes of $D$ on $(0, n)$, this is $Z \le \mathrm{sc}(n) - n$. If $\Phi(n/2) > 0$ and $\Phi$ were
  negative somewhere, its negative set would be symmetric about $n/2$ and would avoid $n/2$, so
  $\Phi$ would have two sign changes in $(0, n/2)$ and two in $(n/2, n)$, that is, $Z \ge 4$. Since
  $\mathrm{sc}(n)$ is odd, **$\mathrm{sc}(n) \le n + 2$ together with $\Phi(n/2) > 0$ proves (9.20)
  for that $n$.** Exact computation of the weights gives $\mathrm{sc}(n) = 5, 9, 13, 13, 13, 13, 17,
  17, 21, 21, \dots$ at $n = 3, 5, 7, 9, 11, 13, 15, \dots$, and, throughout $11 \le n \le 61$,
  $\mathrm{sc}(n) = n$ for $n \equiv 1 \pmod 4$ and $\mathrm{sc}(n) = n + 2$ for
  $n \equiv 3 \pmod 4$. So the criterion holds at $n = 3$ and at every odd $n$ with
  $11 \le n \le 61$. It fails exactly at $n = 5, 7, 9$, three finite cases that the exact
  computation above settles. The count $\mathrm{sc}(n) = 2n - 1$ holds only for $n \le 7$: from
  $n = 9$ on the weights oscillate, $D$ loses sign changes, and the count comes within one of
  closing the theorem, so the rule is *easier* to analyse the worse its weights behave.
* *What is left.* $D$ changes sign inside the panel $k$ exactly when $d_k = \sum_{i \le k} w_i - k$
  lies in $(0, 1)$, and at the node $k + 1$ exactly when $d_k - 1$ and $d_{k+1}$ have opposite
  signs. There are $n$ panels and $n - 1$ interior nodes, so $\mathrm{sc}(n) \le n + 2$ follows from
  the condition **$\sum_{i \le k} w_i \notin (k, k + 1)$ for every $k \in \{1, \dots, n - 2\}$ with
  $k \neq (n - 1)/2$**, and this condition is all that is missing. The three excluded indices are
  forced and harmless: $d_0 = w_0 \in (0, 1)$, $d_{(n-1)/2} = 1/2$ by
  `Quadrature.newtonCotesWeight_symm` and `Quadrature.sum_newtonCotesWeight`, and
  $d_{n-1} = 1 - w_n \in (0, 1)$. The condition holds for every odd $n$ with $13 \le n \le 61$,
  where $d_k \in (0, 1)$ holds at those three indices and nowhere else. It fails only for
  $n \le 11$, where the weights are still positive and small enough that every partial sum lies in
  its own panel; these $n$ are covered by the exact computation. A proof for general $n$ therefore
  needs the sign pattern of the partial sums of the Newton–Cotes weights, uniformly in $n$, that is,
  asymptotics of the weights. Only the first panel is elementary: $w_0 \ge 1/(n + 1)$, because
  $\log(1 - x/j)$ is concave, so $\prod_{j=2}^n (1 - x/j) \ge n^{-x}$ on $[0, 1]$, and $\int_0^1
  (1 - x) n^{-x} \, dx = (1/\lambda)(1 - (1 - 1/n)/\lambda)$ with $\lambda = \log n$ exceeds
  $1/(n + 1)$ for $n \ge 1$. A proof also needs $\Phi(n/2) > 0$ for general $n$, and an iterated
  Rolle count with multiplicities for a $C^{n-1}$ piecewise polynomial, which Mathlib does not have.
  This is a research problem, so the three statements are not formalized.
-/

open Filter Polynomial Set Topology intervalIntegral
open MeasureTheory (volume)

namespace Quadrature

/-! ### Mean value lemmas -/

section MeanValue

variable {a b : ℝ} {K f : ℝ → ℝ}

/-- **Collecting panel errors.** Let $a \le b$, let $u$ be continuous on $[a, b]$, let
$m \in \mathbb{N}$, let $\xi_0, \dots, \xi_{m-1} \in [a, b]$ and $c \in \mathbb{R}$. Then there
is $\eta \in [a, b]$ with
$$\sum_{j < m} c \, u(\xi_j) = m \, c \, u(\eta).$$

This is the discrete mean value theorem `ContinuousOn.exists_sum_mul_eq_mul_sum` with unit
weights. -/
theorem exists_sum_mul_eq_of_forall_mem (hab : a ≤ b) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b))
    {m : ℕ} {ξ : ℕ → ℝ} (hξ : ∀ j < m, ξ j ∈ Icc a b) (c : ℝ) :
    ∃ η ∈ Icc a b, ∑ j ∈ Finset.range m, c * u (ξ j) = m * c * u η := by
  obtain ⟨η, hη, h⟩ := hu.exists_sum_mul_eq_mul_sum hab (ι := Fin m)
    (x := fun j => ξ j) (fun j => hξ j j.2) (δ := fun _ => (1 : ℝ)) fun _ => zero_le_one
  refine ⟨η, hη, ?_⟩
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  rw [Finset.sum_range (fun j => c * u (ξ j)), ← Finset.mul_sum, h]
  ring

end MeanValue

/-! ### The midpoint rule -/

section Midpoint

variable {a b : ℝ} {g g' g'' : ℝ → ℝ}

/-- The **midpoint rule** (rectangle rule) on $[a, b]$ is $(b - a) f((a + b)/2)$, the integral of
the constant interpolant of $f$ at the midpoint. This is (9.5) of [quarteroni2000numerical]. -/
noncomputable def midpointRule (f : ℝ → ℝ) (a b : ℝ) : ℝ := (b - a) * f ((a + b) / 2)

/-- The **composite midpoint rule** on the uniform mesh of $m$ panels of width $H$ starting at $a$
is
$$H \sum_{k < m} g(a + (k + 1/2) H).$$
This is (9.7) of [quarteroni2000numerical]. -/
noncomputable def midpointSum (g : ℝ → ℝ) (a H : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, H * g (a + (k + 1 / 2) * H)

/-- The **Peano kernel of the midpoint rule** on $[\alpha, \beta]$ is $K(t) = (t - \alpha)^2/2$ for
$t \le (\alpha + \beta)/2$ and $K(t) = (\beta - t)^2/2$ otherwise.

The kernel is continuous (`Quadrature.continuous_midpointKernel`) and nonnegative
(`Quadrature.midpointKernel_nonneg`), and for $\alpha \le \beta$ it integrates to
$(\beta - \alpha)^3/24$ over $[\alpha, \beta]$ (`Quadrature.integral_midpointKernel`). -/
noncomputable def midpointKernel (α β t : ℝ) : ℝ :=
  if t ≤ (α + β) / 2 then (t - α) ^ 2 / 2 else (β - t) ^ 2 / 2

/-- The midpoint kernel on $[\alpha, \beta]$ is continuous on $\mathbb{R}$: its two branches agree
at the midpoint. -/
theorem continuous_midpointKernel (α β : ℝ) : Continuous (midpointKernel α β) := by
  unfold midpointKernel
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    fun t ht => ?_
  have ht' : t = (α + β) / 2 := ht
  rw [ht']
  ring

/-- The midpoint kernel is nonnegative at every $t \in \mathbb{R}$. -/
theorem midpointKernel_nonneg (α β t : ℝ) : 0 ≤ midpointKernel α β t := by
  unfold midpointKernel
  split_ifs <;> positivity

/-- For $t \le (\alpha + \beta)/2$, the midpoint kernel at $t$ is $(t - \alpha)^2/2$. -/
theorem midpointKernel_of_le {α β t : ℝ} (ht : t ≤ (α + β) / 2) :
    midpointKernel α β t = (t - α) ^ 2 / 2 := by
  simp [midpointKernel, ht]

/-- For $t \ge (\alpha + \beta)/2$, the midpoint kernel at $t$ is $(\beta - t)^2/2$. -/
theorem midpointKernel_of_ge {α β t : ℝ} (ht : (α + β) / 2 ≤ t) :
    midpointKernel α β t = (β - t) ^ 2 / 2 := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [midpointKernel_of_le h.ge, ← h]
    ring
  · simp [midpointKernel, not_le.2 h]

/-- If $p'' = 1$, then $\int_u^v p g'' - \int_u^v g = \bigl[p g' - p' g\bigr]_u^v$, because
$p g'' - g$ is the derivative of $p g' - p' g$. -/
private theorem integral_quadratic_kernel_sub {p p₁ : ℝ → ℝ} {u v : ℝ}
    (hp : ∀ x : ℝ, HasDerivAt p (p₁ x) x) (hp₁ : ∀ x : ℝ, HasDerivAt p₁ 1 x)
    (hg : ∀ x ∈ uIcc u v, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ uIcc u v, HasDerivAt g' (g'' x) x)
    (hg'' : IntervalIntegrable g'' volume u v) :
    (∫ t in u..v, p t * g'' t) - ∫ t in u..v, g t
      = (p v * g' v - p₁ v * g v) - (p u * g' u - p₁ u * g u) := by
  have hdp : Differentiable ℝ p := fun y => (hp y).differentiableAt
  have hcg : ContinuousOn g (uIcc u v) := fun y hy =>
    (hg y hy).continuousAt.continuousWithinAt
  have hpg : IntervalIntegrable (fun t => p t * g'' t) volume u v :=
    hg''.continuousOn_mul hdp.continuous.continuousOn
  have hgi : IntervalIntegrable g volume u v := hcg.intervalIntegrable
  have hΦ : ∀ y ∈ uIcc u v,
      HasDerivAt (fun t => p t * g' t - p₁ t * g t) (p y * g'' y - g y) y := by
    intro y hy
    exact (((hp y).mul (hg' y hy)).sub ((hp₁ y).mul (hg y hy))).congr_deriv (by ring)
  rw [← integral_sub hpg hgi]
  exact integral_eq_sub_of_hasDerivAt hΦ (hpg.sub hgi)

/-- **Peano's formula for the midpoint rule on one panel.** Let $\alpha \le \beta$, let $g$ have the
derivative $g'$ and $g'$ the derivative $g''$ at every point of $[\alpha, \beta]$, and let $g''$
be integrable on $[\alpha, \beta]$. Then
$$\int_\alpha^\beta g - (\beta - \alpha) g\Bigl(\frac{\alpha + \beta}{2}\Bigr) =
  \int_\alpha^\beta K(t) g''(t) \, dt,$$
where $K$ is the midpoint kernel `Quadrature.midpointKernel`. This is the computation of §9.2.1
of [quarteroni2000numerical].

The proof applies one integration-by-parts identity on each half panel. The boundary terms at
the midpoint cancel, because the two branches of the kernel agree there and have opposite first
derivatives. -/
theorem sub_midpoint_eq_integral_peanoKernel {α β : ℝ} (hαβ : α ≤ β)
    (hg : ∀ x ∈ Icc α β, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc α β, HasDerivAt g' (g'' x) x)
    (hg'' : IntervalIntegrable g'' volume α β) :
    (∫ t in α..β, g t) - midpointRule g α β
      = ∫ t in α..β, midpointKernel α β t * g'' t := by
  set c := (α + β) / 2 with hc
  have hαc : α ≤ c := by linarith
  have hcβ : c ≤ β := by linarith
  have hsubL : uIcc α c ⊆ Icc α β := by
    rw [uIcc_of_le hαc]; exact Icc_subset_Icc le_rfl hcβ
  have hsubR : uIcc c β ⊆ Icc α β := by
    rw [uIcc_of_le hcβ]; exact Icc_subset_Icc hαc le_rfl
  have hint : IntervalIntegrable g'' volume α β := hg''
  have hL := integral_quadratic_kernel_sub (u := α) (v := c) (g := g) (g' := g') (g'' := g'')
    (p := fun t => (t - α) ^ 2 / 2) (p₁ := fun t => t - α)
    (fun y => ((((hasDerivAt_id' y).sub_const α).pow 2).div_const 2).congr_deriv
      (by push_cast; ring))
    (fun y => (hasDerivAt_id' y).sub_const α)
    (fun y hy => hg y (hsubL hy)) (fun y hy => hg' y (hsubL hy))
    (hint.mono_set (by rw [uIcc_of_le hαβ]; exact hsubL))
  have hR := integral_quadratic_kernel_sub (u := c) (v := β) (g := g) (g' := g') (g'' := g'')
    (p := fun t => (β - t) ^ 2 / 2) (p₁ := fun t => t - β)
    (fun y => ((((hasDerivAt_id' y).const_sub β).pow 2).div_const 2).congr_deriv
      (by push_cast; ring))
    (fun y => (hasDerivAt_id' y).sub_const β)
    (fun y hy => hg y (hsubR hy)) (fun y hy => hg' y (hsubR hy))
    (hint.mono_set (by rw [uIcc_of_le hαβ]; exact hsubR))
  have hgL : IntervalIntegrable g volume α c := ContinuousOn.intervalIntegrable fun y hy =>
    (hg y (hsubL hy)).continuousAt.continuousWithinAt
  have hgR : IntervalIntegrable g volume c β := ContinuousOn.intervalIntegrable fun y hy =>
    (hg y (hsubR hy)).continuousAt.continuousWithinAt
  have hKL : IntervalIntegrable (fun t => midpointKernel α β t * g'' t) volume α c :=
    (hint.mono_set (by rw [uIcc_of_le hαβ]; exact hsubL)).continuousOn_mul
      (continuous_midpointKernel α β).continuousOn
  have hKR : IntervalIntegrable (fun t => midpointKernel α β t * g'' t) volume c β :=
    (hint.mono_set (by rw [uIcc_of_le hαβ]; exact hsubR)).continuousOn_mul
      (continuous_midpointKernel α β).continuousOn
  have eL : (∫ t in α..c, midpointKernel α β t * g'' t)
      = ∫ t in α..c, (t - α) ^ 2 / 2 * g'' t := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hαc] at ht
    rw [midpointKernel_of_le ht.2]
  have eR : (∫ t in c..β, midpointKernel α β t * g'' t)
      = ∫ t in c..β, (β - t) ^ 2 / 2 * g'' t := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hcβ] at ht
    rw [midpointKernel_of_ge ht.1]
  rw [← integral_add_adjacent_intervals hKL hKR, ← integral_add_adjacent_intervals hgL hgR,
    eL, eR, midpointRule, ← hc]
  simp only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div,
    zero_mul, sub_zero] at hL hR
  have hcα : c - α = β - c := by rw [hc]; ring
  have hsq : (c - α) ^ 2 = (β - c) ^ 2 := by rw [hcα]
  linear_combination -hL - hR - (g' c / 2) * hsq

/-- For $\alpha \le \beta$, the midpoint kernel integrates to $(\beta - \alpha)^3/24$ over
$[\alpha, \beta]$. -/
theorem integral_midpointKernel {α β : ℝ} (hαβ : α ≤ β) :
    (∫ t in α..β, midpointKernel α β t) = (β - α) ^ 3 / 24 := by
  set c := (α + β) / 2 with hc
  have hαc : α ≤ c := by linarith
  have hcβ : c ≤ β := by linarith
  have hK : ∀ u v, IntervalIntegrable (midpointKernel α β) volume u v := fun u v =>
    (continuous_midpointKernel α β).intervalIntegrable u v
  rw [← integral_add_adjacent_intervals (hK α c) (hK c β)]
  have eL : (∫ t in α..c, midpointKernel α β t) = ∫ t in α..c, (t - α) ^ 2 / 2 := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hαc] at ht
    exact midpointKernel_of_le ht.2
  have eR : (∫ t in c..β, midpointKernel α β t) = ∫ t in c..β, (β - t) ^ 2 / 2 := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hcβ] at ht
    exact midpointKernel_of_ge ht.1
  have vL : (∫ t in α..c, (t - α) ^ 2 / 2) = (c - α) ^ 3 / 6 := by
    have hF : ∀ x ∈ uIcc α c, HasDerivAt (fun t : ℝ => (t - α) ^ 3 / 6) ((x - α) ^ 2 / 2) x :=
      fun x _ => ((((hasDerivAt_id' x).sub_const α).pow 3).div_const 6).congr_deriv
        (by push_cast; ring)
    rw [integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have vR : (∫ t in c..β, (β - t) ^ 2 / 2) = (β - c) ^ 3 / 6 := by
    have hF : ∀ x ∈ uIcc c β,
        HasDerivAt (fun t : ℝ => -((β - t) ^ 3 / 6)) ((β - x) ^ 2 / 2) x :=
      fun x _ => (((((hasDerivAt_id' x).const_sub β).pow 3).div_const 6).neg).congr_deriv
        (by push_cast; ring)
    rw [integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [eL, eR, vL, vR, hc]
  ring

/-- **The midpoint error in mean value form.** Let $a \le b$, let $g$ have the derivative $g'$ and
$g'$ the derivative $g''$ at every point of $[a, b]$, and let $g''$ be continuous on $[a, b]$.
Then there is $\xi \in [a, b]$ with
$$\int_a^b g - (b - a) g\Bigl(\frac{a + b}{2}\Bigr) = \frac{h^3}{3} g''(\xi), \qquad h =
  \frac{b - a}{2}.$$
This is (9.6) of [quarteroni2000numerical].

The proof uses that the midpoint kernel is nonnegative and integrates to $(b - a)^3/24 = h^3/3$. -/
theorem exists_sub_midpoint_eq (hab : a ≤ b) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x) (hg'' : ContinuousOn g'' (Icc a b)) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, g t) - midpointRule g a b = ((b - a) / 2) ^ 3 / 3 * g'' ξ := by
  rw [sub_midpoint_eq_integral_peanoKernel hab hg hg' (hg''.intervalIntegrable_of_Icc hab)]
  obtain ⟨ξ, hξ, h⟩ := exists_integral_mul_eq_mul_integral hab
    (continuous_midpointKernel a b).continuousOn hg'' fun t _ => midpointKernel_nonneg a b t
  refine ⟨ξ, hξ, ?_⟩
  rw [h, integral_midpointKernel hab]
  ring

/-- **The composite midpoint error in mean value form.** Let $a < b$, $m \ge 1$ and $H = (b - a)/m$.
Let $g$ have the derivative $g'$ and $g'$ the derivative $g''$ at every point of $[a, b]$, and
let $g''$ be continuous on $[a, b]$. Then there is $\xi \in [a, b]$ with
$$\int_a^b g - H \sum_{k < m} g(a + (k + 1/2) H) = \frac{b - a}{24} H^2 g''(\xi).$$
This is (9.8) of [quarteroni2000numerical].

The panel errors $H^3 g''(\xi_k)/24$ are collected by the discrete mean value theorem
`Quadrature.exists_sum_mul_eq_of_forall_mem`. -/
theorem sub_composite_midpoint_eq (hab : a < b) {m : ℕ} (hm : 0 < m) {H : ℝ}
    (hH : H = (b - a) / m) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x) (hg'' : ContinuousOn g'' (Icc a b)) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, g t) - midpointSum g a H m = (b - a) / 24 * H ^ 2 * g'' ξ := by
  have hHpos : 0 < H := by rw [hH]; positivity
  set x : ℕ → ℝ := fun j => a + j * H with hxdef
  have hx0 : x 0 = a := by simp [hxdef]
  have hxm : x m = b := by
    have hc : (m : ℝ) * ((b - a) / m) = b - a := by field_simp
    simp only [hxdef, hH, hc]
    ring
  have hxstep : ∀ j : ℕ, x (j + 1) - x j = H := by
    intro j; rw [hxdef]; push_cast; ring
  have hxmono : ∀ j : ℕ, x j ≤ x (j + 1) := fun j => by linarith [hxstep j, hHpos]
  have hxmem : ∀ j ≤ m, x j ∈ Icc a b := by
    intro j hj
    refine ⟨?_, ?_⟩
    · simp only [hxdef]; nlinarith [hHpos.le, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
      simp only [hxdef, hH]
      rw [← sub_nonneg]
      have : b - (a + j * ((b - a) / m)) = (m - j) * ((b - a) / m) := by field_simp; ring
      rw [this]
      exact mul_nonneg (by linarith) (by positivity)
  have hxsub : ∀ j < m, Icc (x j) (x (j + 1)) ⊆ Icc a b := fun j hj =>
    Icc_subset_Icc (hxmem j hj.le).1 (hxmem (j + 1) hj).2
  -- the panel errors
  have hpanel : ∀ j < m, ∃ ξ ∈ Icc (x j) (x (j + 1)),
      (∫ t in (x j)..(x (j + 1)), g t) - H * g (a + (j + 1 / 2) * H) = H ^ 3 / 24 * g'' ξ := by
    intro j hj
    obtain ⟨ξ, hξ, h⟩ := exists_sub_midpoint_eq (hxmono j) (fun y hy => hg y (hxsub j hj hy))
      (fun y hy => hg' y (hxsub j hj hy)) (hg''.mono (hxsub j hj))
    refine ⟨ξ, hξ, ?_⟩
    have hmid : (x j + x (j + 1)) / 2 = a + (j + 1 / 2) * H := by
      simp only [hxdef]; push_cast; ring
    rw [midpointRule, hmid, hxstep j] at h
    rw [h]
    ring
  choose! ξ hξmem hξeq using hpanel
  have hint : ∀ j < m, IntervalIntegrable g volume (x j) (x (j + 1)) := by
    intro j hj
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    exact (hg y (hxsub j hj (by rwa [uIcc_of_le (hxmono j)] at hy))).continuousAt
      |>.continuousWithinAt
  have hsplit : (∫ t in a..b, g t) - midpointSum g a H m
      = ∑ j ∈ Finset.range m, H ^ 3 / 24 * g'' (ξ j) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [hx0, hxm] at hsum
    rw [midpointSum, ← hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => hξeq j (Finset.mem_range.mp hj)
  obtain ⟨η, hη, hsum⟩ := exists_sum_mul_eq_of_forall_mem hab.le hg''
    (fun j hj => hxsub j hj (hξmem j hj)) (H ^ 3 / 24)
  refine ⟨η, hη, ?_⟩
  rw [hsplit, hsum]
  have hmH : (m : ℝ) * H = b - a := by rw [hH]; field_simp
  calc (m : ℝ) * (H ^ 3 / 24) * g'' η = (m * H) * H ^ 2 / 24 * g'' η := by ring
    _ = (b - a) / 24 * H ^ 2 * g'' η := by rw [hmH]; ring

/-- **Convergence of the composite midpoint rule.** Let $a \le b$ and let $g$ be continuous on
$[a, b]$. Let $N_k \ge 1$ be numbers of panels with mesh widths $h_k = (b - a)/N_k$ that tend to
$0$ as $k \to \infty$. Then the composite midpoint rules with $N_k$ panels of width $h_k$
converge to $\int_a^b g$. This is Property 9.1 of [quarteroni2000numerical] for $n = 0$.

The proof is an instance of the Riemann sum theorem `Quadrature.tendsto_compositeSum`, with the
one-node panel rule at the midpoint of each panel. -/
theorem tendsto_midpointSum {N : ℕ → ℕ} {hs : ℕ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hN : ∀ n, 0 < N n) (hhs : ∀ n, hs n = (b - a) / N n)
    (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => midpointSum g a (hs n) (N n)) atTop (𝓝 (∫ t in a..b, g t)) := by
  have h := tendsto_uniformMesh (g := g) (ω := ![1]) (c := ![1 / 2]) hab hg hN hhs hlim
    (by intro i; fin_cases i; norm_num) (by simp) (by intro i; fin_cases i; norm_num)
  refine h.congr fun n => ?_
  rw [midpointSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
  ring_nf

end Midpoint

/-! ### Integer nodes, cardinal polynomials and the nodal polynomial -/

section Nodes

variable {n : ℕ}

/-- The **integer nodes** $0, 1, \dots, n$, the reference nodes of every Newton–Cotes rule: the node
with index $i$ is the real number $i$. -/
def intNode (n : ℕ) (i : Fin (n + 1)) : ℝ := (i : ℕ)

/-- The integer node with index $i$ is the natural number $i$, cast to $\mathbb{R}$. -/
@[simp]
theorem intNode_apply (i : Fin (n + 1)) : intNode n i = (i : ℕ) := rfl

/-- The integer nodes $0, \dots, n$ are distinct. -/
theorem intNode_injective (n : ℕ) : Function.Injective (intNode n) := fun _ _ h =>
  Fin.ext (Nat.cast_injective (R := ℝ) h)

/-- The reflection of the indices $i \mapsto n - i$ (`Fin.rev`) reflects the integer nodes: the node
with index $n - i$ is $n - i$. -/
theorem intNode_rev (i : Fin (n + 1)) : intNode n (Fin.rev i) = n - intNode n i := by
  simp only [intNode_apply, Fin.val_rev]
  have hi : (i : ℕ) + 1 ≤ n + 1 := i.2
  rw [Nat.cast_sub hi]
  push_cast
  ring

/-- The **cardinal polynomials** of the integer nodes $0, \dots, n$ are the Lagrange basis
polynomials
$$\varphi_i(t) = \prod_{k \neq i} \frac{t - k}{i - k}, \qquad i = 0, \dots, n.$$
-/
noncomputable def cardinalPoly (n : ℕ) (i : Fin (n + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (intNode n) i

/-- The cardinal polynomial $\varphi_i$ has degree at most $n$. -/
theorem degree_cardinalPoly_lt (i : Fin (n + 1)) : (cardinalPoly n i).degree < n + 1 := by
  rw [cardinalPoly, Lagrange.degree_basis (intNode_injective n).injOn (Finset.mem_univ i)]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  exact_mod_cast Nat.lt_succ_self n

/-- The cardinal polynomial $\varphi_i$ takes the value $1$ at the node $i$ and the value $0$ at the
other integer nodes. -/
theorem cardinalPoly_eval_intNode (i j : Fin (n + 1)) :
    (cardinalPoly n i).eval (intNode n j) = if j = i then 1 else 0 := by
  split_ifs with h
  · rw [h, cardinalPoly, Lagrange.eval_basis_self (intNode_injective n).injOn (Finset.mem_univ i)]
  · rw [cardinalPoly, Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ j)]

/-- The reflection $t \mapsto n - t$ carries $\varphi_i$ to $\varphi_{n-i}$:
$\varphi_i(n - X) = \varphi_{n-i}$ as polynomials. -/
theorem cardinalPoly_comp_sub (i : Fin (n + 1)) :
    (cardinalPoly n i).comp (C (n : ℝ) - X) = cardinalPoly n (Fin.rev i) := by
  refine Lagrange.eq_basis_of_eval (intNode_injective n).injOn ?_ (Finset.mem_univ _)
    fun j _ => ?_
  · refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    have h1 : (cardinalPoly n i).natDegree ≤ n :=
      Polynomial.natDegree_le_of_degree_le (Order.le_of_lt_succ (degree_cardinalPoly_lt i))
    have h2 : (C (n : ℝ) - X).natDegree ≤ 1 := by
      rw [show C (n : ℝ) - X = C (-1) * X + C (n : ℝ) by simp; ring]
      exact Polynomial.natDegree_linear_le
    have := Polynomial.natDegree_comp_le (p := cardinalPoly n i) (q := C (n : ℝ) - X)
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast lt_of_le_of_lt this (by nlinarith)
  · rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      ← intNode_rev, cardinalPoly_eval_intNode]
    simp only [Fin.rev_eq_iff]

/-- For every $t \in \mathbb{R}$, $\varphi_i(n - t) = \varphi_{n-i}(t)$. -/
theorem cardinalPoly_eval_sub (i : Fin (n + 1)) (t : ℝ) :
    (cardinalPoly n i).eval (n - t) = (cardinalPoly n (Fin.rev i)).eval t := by
  rw [← cardinalPoly_comp_sub, Polynomial.eval_comp]
  simp

/-- The cardinal polynomials of the integer nodes sum to the constant polynomial $1$. -/
theorem sum_cardinalPoly (n : ℕ) : ∑ i, cardinalPoly n i = 1 :=
  Lagrange.sum_basis (intNode_injective n).injOn Finset.univ_nonempty

/-- The **nodal polynomial of the integer nodes** is $\pi_{n+1}(t) = \prod_{i=0}^n (t - i)$. -/
noncomputable def intNodal (n : ℕ) : ℝ[X] := ∏ i : Fin (n + 1), (X - C (intNode n i))

/-- The value of $\pi_{n+1}$ at $t$ is the product $\prod_{i=0}^n (t - i)$ over the indices in
`Fin (n + 1)`. -/
theorem intNodal_eval (t : ℝ) : (intNodal n).eval t = ∏ i : Fin (n + 1), (t - (i : ℕ)) := by
  simp [intNodal, Polynomial.eval_prod]

/-- The value of $\pi_{n+1}$ at $t$ is the product $\prod_{i=0}^n (t - i)$ over the indices in
`Finset.range (n + 1)`. -/
theorem intNodal_eval_eq_prod_range (t : ℝ) :
    (intNodal n).eval t = ∏ i ∈ Finset.range (n + 1), (t - (i : ℕ)) := by
  rw [intNodal_eval, Finset.prod_range]

/-- The nodal polynomial $\pi_{n+1}$ vanishes at every integer node. -/
theorem intNodal_eval_intNode (i : Fin (n + 1)) : (intNodal n).eval (intNode n i) = 0 := by
  rw [intNodal_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The nodal polynomial $\pi_{n+1}$ vanishes at every natural number $k \le n$. -/
theorem intNodal_eval_natCast {k : ℕ} (hk : k ≤ n) : (intNodal n).eval (k : ℝ) = 0 :=
  intNodal_eval_intNode ⟨k, Nat.lt_succ_of_le hk⟩

/-- **Symmetry of the nodal polynomial about the midpoint** $n/2$: for every $t \in \mathbb{R}$,
$$\pi_{n+1}(n - t) = (-1)^{n+1} \pi_{n+1}(t).$$
So $\pi_{n+1}$ is odd about the midpoint for even $n$ and even about the midpoint for odd $n$. -/
theorem intNodal_comp_sub (t : ℝ) :
    (intNodal n).eval (n - t) = (-1) ^ (n + 1) * (intNodal n).eval t := by
  rw [intNodal_eval, intNodal_eval]
  have e : ∀ i : Fin (n + 1), ((n : ℝ) - t - i) = -(t - ((Fin.rev i : ℕ) : ℝ)) := by
    intro i
    rw [Fin.val_rev, Nat.cast_sub i.2]
    push_cast
    ring
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin (n + 1) => t - (i : ℕ))

/-- **The shift identity** of the nodal polynomial: for every $t \in \mathbb{R}$,
$$\pi_{n+1}(t + 1)(t - n) = \pi_{n+1}(t)(t + 1).$$
The shift by one moves the factor $t + 1$ in and the factor $t - n$ out. -/
theorem intNodal_eval_add_one_mul (t : ℝ) :
    (intNodal n).eval (t + 1) * (t - n) = (intNodal n).eval t * (t + 1) := by
  rw [intNodal_eval, intNodal_eval, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  have e : ∀ i : Fin n, (t + 1 - ((i : ℕ) + 1 : ℕ)) = t - (i : ℕ) := by
    intro i; push_cast; ring
  rw [Finset.prod_congr rfl fun i _ => e i]
  ring

end Nodes

/-! ### The weights -/

section Weights

variable {n : ℕ}

/-- The **closed Newton–Cotes weights** are $w_i = \int_0^n \varphi_i(t) \, dt$, $i = 0, \dots, n$,
where $\varphi_i$ are the cardinal polynomials of the integer nodes. They are tabulated in Table
9.2 (left) of §9.3 of [quarteroni2000numerical]. -/
noncomputable def newtonCotesWeight (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  ∫ t in (0 : ℝ)..n, (cardinalPoly n i).eval t

/-- The **open Newton–Cotes weights** are $\tilde w_i = \int_{-1}^{n+1} \varphi_i(t) \, dt$,
$i = 0, \dots, n$, where $\varphi_i$ are the cardinal polynomials of the integer nodes. They are
tabulated in Table 9.2 (right) of §9.3 of [quarteroni2000numerical]. -/
noncomputable def openNewtonCotesWeight (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  ∫ t in (-1 : ℝ)..(n + 1), (cardinalPoly n i).eval t

/-- **Symmetry of the closed weights**: $w_{n-i} = w_i$ for $i = 0, \dots, n$.

The substitution $t \mapsto n - t$ carries $\varphi_i$ to $\varphi_{n-i}$ and $[0, n]$ to
itself. -/
theorem newtonCotesWeight_symm (i : Fin (n + 1)) :
    newtonCotesWeight n (Fin.rev i) = newtonCotesWeight n i := by
  unfold newtonCotesWeight
  have h := integral_comp_sub_left (fun t => (cardinalPoly n i).eval t) (a := 0) (b := n) (n : ℝ)
  simp only [sub_self, sub_zero] at h
  rw [← h]
  exact integral_congr fun t _ => (cardinalPoly_eval_sub i t).symm

/-- **Symmetry of the open weights**: $\tilde w_{n-i} = \tilde w_i$ for $i = 0, \dots, n$. -/
theorem openNewtonCotesWeight_symm (i : Fin (n + 1)) :
    openNewtonCotesWeight n (Fin.rev i) = openNewtonCotesWeight n i := by
  unfold openNewtonCotesWeight
  have h := integral_comp_sub_left (fun t => (cardinalPoly n i).eval t) (a := -1) (b := n + 1)
    (n : ℝ)
  rw [show (n : ℝ) - (n + 1) = -1 by ring, show (n : ℝ) - (-1) = n + 1 by ring] at h
  rw [← h]
  exact integral_congr fun t _ => (cardinalPoly_eval_sub i t).symm

/-- For all $u, v$, the integrals $\int_u^v \varphi_i$ of the cardinal polynomials sum to $v - u$.
-/
private theorem sum_integral_cardinalPoly (n : ℕ) (u v : ℝ) :
    ∑ i, ∫ t in u..v, (cardinalPoly n i).eval t = v - u := by
  rw [← integral_finsetSum fun i _ => (Polynomial.continuous _).intervalIntegrable _ _]
  have e : ∀ t, ∑ i, (cardinalPoly n i).eval t = 1 := by
    intro t
    rw [← Polynomial.eval_finsetSum, sum_cardinalPoly, Polynomial.eval_one]
  simp [e]

/-- The closed weights sum to $n$: $\sum_{i=0}^n w_i = n$, because the cardinal polynomials sum to
$1$. -/
theorem sum_newtonCotesWeight (n : ℕ) : ∑ i, newtonCotesWeight n i = n := by
  unfold newtonCotesWeight
  rw [sum_integral_cardinalPoly, sub_zero]

/-- The open weights sum to $n + 2$: $\sum_{i=0}^n \tilde w_i = n + 2$. -/
theorem sum_openNewtonCotesWeight (n : ℕ) : ∑ i, openNewtonCotesWeight n i = n + 2 := by
  unfold openNewtonCotesWeight
  rw [sum_integral_cardinalPoly]
  ring

end Weights

/-! ### The rules -/

section Rules

variable {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}

/-- The **closed Newton–Cotes rule** with $n + 1$ nodes on $[a, b]$ is
$$I_n(f) = h \sum_{i=0}^n w_i f(a + ih), \qquad h = \frac{b - a}{n},$$
with the closed weights $w_i$ of `Quadrature.newtonCotesWeight`. This is the rule of §9.3 of
[quarteroni2000numerical].

The rule is meaningful for $n \ge 1$. For $n = 0$ its value is $0$, because Lean gives
$(b - a)/0 = 0$. -/
noncomputable def closedNewtonCotes (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) / n * ∑ i : Fin (n + 1), newtonCotesWeight n i * f (a + i * ((b - a) / n))

/-- The **open Newton–Cotes rule** with $n + 1$ interior nodes on $[a, b]$ is
$$\tilde I_n(f) = h \sum_{i=0}^n \tilde w_i f(a + (i + 1)h), \qquad h = \frac{b - a}{n + 2},$$
with the open weights $\tilde w_i$ of `Quadrature.openNewtonCotesWeight`. This is the rule of
§9.3 of [quarteroni2000numerical]. -/
noncomputable def openNewtonCotes (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) / (n + 2) * ∑ i : Fin (n + 1),
    openNewtonCotesWeight n i * f (a + (i + 1) * ((b - a) / (n + 2)))

/-- The **composite closed Newton–Cotes rule** on $m$ panels of $[a, b]$ is
$$I_{n,m}(f) = \sum_{j < m} I_n(f; [a + jH, a + (j + 1)H]), \qquad H = \frac{b - a}{m},$$
the closed rule applied on each panel. This is (9.25) of [quarteroni2000numerical]. -/
noncomputable def compositeNewtonCotes (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m,
    closedNewtonCotes n f (a + j * ((b - a) / m)) (a + (j + 1) * ((b - a) / m))

/-- Let $n \ge 1$, $a < b$, $h = (b - a)/n$, and let $\ell_i$ be the Lagrange basis polynomials of
the equispaced nodes $a + kh$, $k = 0, \dots, n$. Then $\int_a^b \ell_i = h w_i$ for every $i$. -/
theorem integral_basis_eq_mul_newtonCotesWeight (hn : 0 < n) (hab : a < b) (i : Fin (n + 1)) :
    (∫ t in a..b,
        (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => a + k * ((b - a) / n)) i).eval t)
      = (b - a) / n * newtonCotesWeight n i := by
  set h := (b - a) / n with hh
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : 0 < h := by rw [hh]; positivity
  have hcomp := Lagrange.basis_comp_affine (intNode_injective n) (c := a) (h := h) hpos.ne' i
  have hnodes : (fun k : Fin (n + 1) => a + h * intNode n k)
      = fun k : Fin (n + 1) => a + k * ((b - a) / n) := by
    funext k; simp only [intNode_apply, hh]; ring
  rw [hnodes] at hcomp
  have hcov := integral_comp_mul_add
    (fun t => (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => a + k * ((b - a) / n)) i).eval t)
    (a := 0) (b := n) hpos.ne' a
  simp only [mul_zero, zero_add, smul_eq_mul] at hcov
  have hend : h * n + a = b := by rw [hh, div_mul_cancel₀ _ hnR.ne']; ring
  rw [hend] at hcov
  have hcomp' : (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => a + k * ((b - a) / n)) i).comp
      (C h * X + C a) = cardinalPoly n i := hcomp
  rw [newtonCotesWeight, ← hcomp']
  rw [show (∫ t in (0 : ℝ)..n, ((Lagrange.basis Finset.univ
      (fun k : Fin (n + 1) => a + k * ((b - a) / n)) i).comp (C h * X + C a)).eval t)
      = ∫ t in (0 : ℝ)..n, (Lagrange.basis Finset.univ
        (fun k : Fin (n + 1) => a + k * ((b - a) / n)) i).eval (h * t + a) from
      integral_congr fun t _ => by simp [Polynomial.eval_comp]]
  rw [hcov, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- **The closed rule is the Lagrange quadrature formula at the equispaced nodes.** Let $n \ge 1$,
$a < b$, $h = (b - a)/n$, $x_i = a + ih$, and let $\ell_i$ be the Lagrange basis polynomials of
the nodes $x_0, \dots, x_n$. Then for every $f$,
$$I_n(f) = \sum_{i=0}^n \Bigl(\int_a^b \ell_i\Bigr) f(x_i).$$
The weights $\int_a^b \ell_i = h w_i$ depend on the interval only through the factor $h$. This
is the unnumbered display for the weights $\alpha_i$ in §9.3 of [quarteroni2000numerical]. -/
theorem closedNewtonCotes_eq_sum_integral_basis (hn : 0 < n) (hab : a < b) (f : ℝ → ℝ) :
    closedNewtonCotes n f a b
      = ∑ i : Fin (n + 1), (∫ t in a..b,
          (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => a + k * ((b - a) / n)) i).eval t)
        * f (a + i * ((b - a) / n)) := by
  rw [closedNewtonCotes, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_basis_eq_mul_newtonCotesWeight hn hab i]; ring

/-- Let $a < b$, $h = (b - a)/(n + 2)$, and let $\ell_i$ be the Lagrange basis polynomials of the
equispaced nodes $a + (k + 1)h$, $k = 0, \dots, n$. Then $\int_a^b \ell_i = h \tilde w_i$ for
every $i$. -/
theorem integral_basis_eq_mul_openNewtonCotesWeight (hab : a < b) (i : Fin (n + 1)) :
    (∫ t in a..b, (Lagrange.basis Finset.univ
        (fun k : Fin (n + 1) => a + (k + 1) * ((b - a) / (n + 2))) i).eval t)
      = (b - a) / (n + 2) * openNewtonCotesWeight n i := by
  set h := (b - a) / (n + 2) with hh
  have hpos : 0 < h := by rw [hh]; positivity
  have hcomp := Lagrange.basis_comp_affine (intNode_injective n) (c := a + h) (h := h) hpos.ne' i
  have hnodes : (fun k : Fin (n + 1) => a + h + h * intNode n k)
      = fun k : Fin (n + 1) => a + (k + 1) * ((b - a) / (n + 2)) := by
    funext k; simp only [intNode_apply, hh]; ring
  rw [hnodes] at hcomp
  have hcov := integral_comp_mul_add
    (fun t => (Lagrange.basis Finset.univ
      (fun k : Fin (n + 1) => a + (k + 1) * ((b - a) / (n + 2))) i).eval t)
    (a := -1) (b := n + 1) hpos.ne' (a + h)
  simp only [smul_eq_mul] at hcov
  have hstart : h * (-1) + (a + h) = a := by ring
  have hend : h * (n + 1) + (a + h) = b := by rw [hh]; field_simp; ring
  rw [hstart, hend] at hcov
  have hcomp' : (Lagrange.basis Finset.univ
      (fun k : Fin (n + 1) => a + (k + 1) * ((b - a) / (n + 2))) i).comp
      (C h * X + C (a + h)) = cardinalPoly n i := hcomp
  rw [openNewtonCotesWeight, ← hcomp']
  rw [show (∫ t in (-1 : ℝ)..(n + 1), ((Lagrange.basis Finset.univ
      (fun k : Fin (n + 1) => a + (k + 1) * ((b - a) / (n + 2))) i).comp
        (C h * X + C (a + h))).eval t)
      = ∫ t in (-1 : ℝ)..(n + 1), (Lagrange.basis Finset.univ
        (fun k : Fin (n + 1) => a + (k + 1) * ((b - a) / (n + 2))) i).eval (h * t + (a + h)) from
      integral_congr fun t _ => by simp [Polynomial.eval_comp]]
  rw [hcov, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- **The open rule is the Lagrange quadrature formula at the interior equispaced nodes.** Let
$a < b$, $h = (b - a)/(n + 2)$, $x_i = a + (i + 1)h$, and let $\ell_i$ be the Lagrange basis
polynomials of the nodes $x_0, \dots, x_n$. Then for every $f$,
$$\tilde I_n(f) = \sum_{i=0}^n \Bigl(\int_a^b \ell_i\Bigr) f(x_i).$$
-/
theorem openNewtonCotes_eq_sum_integral_basis (hab : a < b) (f : ℝ → ℝ) :
    openNewtonCotes n f a b
      = ∑ i : Fin (n + 1), (∫ t in a..b, (Lagrange.basis Finset.univ
          (fun k : Fin (n + 1) => a + (k + 1) * ((b - a) / (n + 2))) i).eval t)
        * f (a + (i + 1) * ((b - a) / (n + 2))) := by
  rw [openNewtonCotes, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_basis_eq_mul_openNewtonCotesWeight hab i]; ring

/-- Let $v_0, \dots, v_n$ be nodes, let $r_0, \dots, r_n$ be values, and let $\ell_i$ be the
Lagrange basis polynomials of the nodes. Then the Lagrange interpolant $\Pi$ of the values $r_i$
at the nodes $v_i$ satisfies $\int_u^w \Pi = \sum_i (\int_u^w \ell_i) r_i$ for all $u, w$. -/
theorem integral_eval_interpolate (v r : Fin (n + 1) → ℝ) (u w : ℝ) :
    (∫ t in u..w, (Lagrange.interpolate Finset.univ v r).eval t)
      = ∑ i, (∫ t in u..w, (Lagrange.basis Finset.univ v i).eval t) * r i := by
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [integral_finsetSum fun i _ =>
    ((Polynomial.continuous _).const_mul _).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring

/-- A Lagrange quadrature formula is exact to degree $n$. Let $v_0, \dots, v_n$ be distinct nodes
with Lagrange basis polynomials $\ell_i$, let $u, w \in \mathbb{R}$, and let $p$ be a polynomial
of degree at most $n$. Then
$$\int_u^w p = \sum_{i=0}^n \Bigl(\int_u^w \ell_i\Bigr) p(v_i).$$

The polynomial $p$ is its own interpolant. -/
theorem integral_eq_sum_integral_basis_mul {v : Fin (n + 1) → ℝ} (hv : Function.Injective v)
    (u w : ℝ) {p : ℝ[X]} (hp : p.degree ≤ n) :
    (∫ t in u..w, p.eval t)
      = ∑ i, (∫ t in u..w, (Lagrange.basis Finset.univ v i).eval t) * p.eval (v i) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hp (by exact_mod_cast Nat.lt_succ_self n)
  have heq := Lagrange.eq_interpolate hv.injOn hdeg
  conv_lhs => rw [heq]
  exact integral_eval_interpolate v _ u w

/-- **The closed rule is exact to degree $n$.** Let $n \ge 1$, $a < b$, and let $p$ be a polynomial
of degree at most $n$. Then $\int_a^b p = I_n(p)$. This is stated in §9.1 and §9.3 of
[quarteroni2000numerical]. -/
theorem integral_eq_closedNewtonCotes_of_degree_le (hn : 0 < n) (hab : a < b) {p : ℝ[X]}
    (hp : p.degree ≤ n) :
    (∫ t in a..b, p.eval t) = closedNewtonCotes n (fun t => p.eval t) a b := by
  have hinj : Function.Injective fun k : Fin (n + 1) => a + k * ((b - a) / n) := by
    intro k l hkl
    have : (k : ℝ) = l := by
      have h := hkl
      simp only at h
      have hne : (b - a) / n ≠ 0 := by positivity
      exact mul_right_cancel₀ hne (by linarith)
    exact Fin.ext (by exact_mod_cast this)
  rw [closedNewtonCotes_eq_sum_integral_basis hn hab]
  exact integral_eq_sum_integral_basis_mul hinj a b hp

/-- **The open rule is exact to degree $n$.** Let $a < b$ and let $p$ be a polynomial of degree at
most $n$. Then $\int_a^b p = \tilde I_n(p)$. -/
theorem integral_eq_openNewtonCotes_of_degree_le (hab : a < b) {p : ℝ[X]} (hp : p.degree ≤ n) :
    (∫ t in a..b, p.eval t) = openNewtonCotes n (fun t => p.eval t) a b := by
  have hinj : Function.Injective fun k : Fin (n + 1) => a + (k + 1) * ((b - a) / (n + 2)) := by
    intro k l hkl
    have : (k : ℝ) = l := by
      have h := hkl
      simp only at h
      have hne : (b - a) / (n + 2) ≠ 0 := by positivity
      exact mul_right_cancel₀ hne (by linarith)
    exact Fin.ext (by exact_mod_cast this)
  rw [openNewtonCotes_eq_sum_integral_basis hab]
  exact integral_eq_sum_integral_basis_mul hinj a b hp

/-- **The moment equations of the closed weights, polynomial form.** Let $n \ge 1$ and let $p$ be a
polynomial of degree at most $n$. Then
$$\int_0^n p = \sum_{i=0}^n w_i \, p(i).$$
So the closed weights solve the moment equations on the reference interval $[0, n]$. -/
theorem integral_eq_sum_newtonCotesWeight_mul (hn : 0 < n) {p : ℝ[X]} (hp : p.degree ≤ n) :
    (∫ t in (0 : ℝ)..n, p.eval t)
      = ∑ i : Fin (n + 1), newtonCotesWeight n i * p.eval (intNode n i) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [integral_eq_closedNewtonCotes_of_degree_le hn hnR hp, closedNewtonCotes]
  simp only [sub_zero, div_self hnR.ne', one_mul, mul_one, zero_add, intNode_apply]

/-- **The moment equations of the open weights, polynomial form.** Let $p$ be a polynomial of degree
at most $n$. Then
$$\int_{-1}^{n+1} p = \sum_{i=0}^n \tilde w_i \, p(i).$$
-/
theorem integral_eq_sum_openNewtonCotesWeight_mul {p : ℝ[X]} (hp : p.degree ≤ n) :
    (∫ t in (-1 : ℝ)..(n + 1), p.eval t)
      = ∑ i : Fin (n + 1), openNewtonCotesWeight n i * p.eval (intNode n i) := by
  rw [integral_eq_openNewtonCotes_of_degree_le (by linarith) hp, openNewtonCotes]
  have h : ((n : ℝ) + 1 - -1) / (n + 2) = 1 := by field_simp; ring
  simp only [h, one_mul, mul_one, intNode_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ring

/-- The closed rule is linear in the integrand: $I_n(f + cg) = I_n(f) + c I_n(g)$ for all $f$, $g$,
$c$, $a$, $b$. -/
theorem closedNewtonCotes_add_mul (f g : ℝ → ℝ) (c a b : ℝ) :
    closedNewtonCotes n (fun t => f t + c * g t) a b
      = closedNewtonCotes n f a b + c * closedNewtonCotes n g a b := by
  simp only [closedNewtonCotes, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The open rule is linear in the integrand: $\tilde I_n(f + cg) = \tilde I_n(f) + c \tilde I_n(g)$
for all $f$, $g$, $c$, $a$, $b$. -/
theorem openNewtonCotes_add_mul (f g : ℝ → ℝ) (c a b : ℝ) :
    openNewtonCotes n (fun t => f t + c * g t) a b
      = openNewtonCotes n f a b + c * openNewtonCotes n g a b := by
  simp only [openNewtonCotes, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For $n \ge 1$ and $a \le b$, the nodes $a + i(b - a)/n$ of the closed rule lie in $[a, b]$. -/
theorem closedNewtonCotes_node_mem (hn : 0 < n) (hab : a ≤ b) (i : Fin (n + 1)) :
    a + i * ((b - a) / n) ∈ Icc a b := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have hh : 0 ≤ (b - a) / n := by
    positivity
  refine ⟨by nlinarith, ?_⟩
  have : (i : ℝ) * ((b - a) / n) ≤ n * ((b - a) / n) := mul_le_mul_of_nonneg_right hi hh
  rw [mul_div_cancel₀ _ hnR.ne'] at this
  linarith

/-- For $n \ge 1$ and $a < b$, the nodes $a + i(b - a)/n$, $i = 0, \dots, n$, of the closed rule are
distinct. -/
theorem closedNewtonCotes_node_injective (hn : 0 < n) (hab : a < b) :
    Function.Injective fun k : Fin (n + 1) => a + k * ((b - a) / n) := by
  intro k l hkl
  have : (k : ℝ) = l := by
    have h := hkl
    simp only at h
    have hne : (b - a) / n ≠ 0 := by positivity
    exact mul_right_cancel₀ hne (by linarith)
  exact Fin.ext (by exact_mod_cast this)

/-- **The closed rule is exact to degree $n$ on $C([a, b])$.** Let $n \ge 1$ and $a < b$. The rule
with the weights $h w_i$ at the nodes $a + ih \in [a, b]$, $h = (b - a)/n$, is exact to degree
$n$ for the integral functional on $C([a, b])$.

This is the statement `Quadrature.IsExactOn` of `Numlib.Approximation.Quadrature`, with the
integral functional `ContinuousMap.integralIccCLM`. -/
theorem isExactOn_closedNewtonCotes (hn : 0 < n) (hab : a < b) :
    IsExactOn (ContinuousMap.integralIccCLM hab.le b)
      (fun i : Fin (n + 1) => (b - a) / n * newtonCotesWeight n i)
      (fun i : Fin (n + 1) =>
        (⟨a + i * ((b - a) / n), closedNewtonCotes_node_mem hn hab.le i⟩ : Icc a b)) n := by
  intro q hq
  obtain ⟨p, hp, hqp⟩ := mem_polyLE_iff.mp hq
  rw [functional_apply, ContinuousMap.integralIccCLM_apply]
  have hlhs : ∑ i : Fin (n + 1), (b - a) / n * newtonCotesWeight n i
      * q ⟨a + i * ((b - a) / n), closedNewtonCotes_node_mem hn hab.le i⟩
      = closedNewtonCotes n (fun t => p.eval t) a b := by
    rw [closedNewtonCotes, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hqp]; ring
  rw [hlhs, ← integral_eq_closedNewtonCotes_of_degree_le hn hab hp]
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hab.le] at ht
  rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem hab.le _ ht, hqp]

/-- **The closed rule is interpolatory on $C([a, b])$.** Let $n \ge 1$ and $a < b$. The weights
$h w_i$ of the closed rule are the integrals over $[a, b]$ of the Lagrange basis functions of
its nodes $a + ih$, $h = (b - a)/n$.

This is the statement `Quadrature.IsInterpolatory` for the integral functional
`ContinuousMap.integralIccCLM`. -/
theorem isInterpolatory_closedNewtonCotes (hn : 0 < n) (hab : a < b) :
    IsInterpolatory (ContinuousMap.integralIccCLM hab.le b)
      (fun i : Fin (n + 1) => (b - a) / n * newtonCotesWeight n i)
      (fun i : Fin (n + 1) =>
        (⟨a + i * ((b - a) / n), closedNewtonCotes_node_mem hn hab.le i⟩ : Icc a b)) := by
  have hinj : Function.Injective fun i : Fin (n + 1) =>
      (⟨a + i * ((b - a) / n), closedNewtonCotes_node_mem hn hab.le i⟩ : Icc a b) :=
    fun i j h => closedNewtonCotes_node_injective hn hab (congrArg Subtype.val h)
  exact (isInterpolatory_iff_isExactOn hinj).2 (isExactOn_closedNewtonCotes hn hab)

/-- For $a \le b$, the nodes $a + (i + 1)(b - a)/(n + 2)$ of the open rule lie in $[a, b]$. -/
theorem openNewtonCotes_node_mem (hab : a ≤ b) (i : Fin (n + 1)) :
    a + ((i : ℕ) + 1) * ((b - a) / (n + 2)) ∈ Icc a b := by
  have hnR : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have hh : 0 ≤ (b - a) / ((n : ℝ) + 2) := by
    positivity
  refine ⟨by nlinarith, ?_⟩
  have h1 : (((i : ℕ) : ℝ) + 1) * ((b - a) / ((n : ℝ) + 2))
      ≤ ((n : ℝ) + 2) * ((b - a) / ((n : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_right (by linarith) hh
  rw [mul_div_cancel₀ _ hnR.ne'] at h1
  linarith

/-- For $a < b$, the nodes $a + (i + 1)(b - a)/(n + 2)$, $i = 0, \dots, n$, of the open rule are
distinct. -/
theorem openNewtonCotes_node_injective (hab : a < b) :
    Function.Injective fun k : Fin (n + 1) => a + ((k : ℕ) + 1) * ((b - a) / (n + 2)) := by
  intro k l hkl
  have hne : (b - a) / ((n : ℝ) + 2) ≠ 0 := by positivity
  have h := hkl
  simp only at h
  have : ((k : ℕ) : ℝ) + 1 = ((l : ℕ) : ℝ) + 1 := mul_right_cancel₀ hne (by linarith)
  exact Fin.ext (by exact_mod_cast (by linarith : ((k : ℕ) : ℝ) = ((l : ℕ) : ℝ)))

/-- For odd $k$ and all $a, b \in \mathbb{R}$, $\int_a^b (t - (a + b)/2)^k \, dt = 0$. -/
theorem integral_pow_sub_midpoint_of_odd {k : ℕ} (hk : Odd k) (a b : ℝ) :
    (∫ t in a..b, (t - (a + b) / 2) ^ k) = 0 := by
  rw [integral_comp_sub_right (fun t => t ^ k), integral_pow]
  have hab : a - (a + b) / 2 = -(b - (a + b) / 2) := by ring
  rw [hab, Even.neg_pow (hk.add_one), sub_self, zero_div]

/-- **For even $n$, the closed rule is exact to degree $n + 1$.** Let $n \ge 1$ be even, let
$a < b$, and let $p$ be a polynomial of degree at most $n + 1$. Then $\int_a^b p = I_n(p)$. This
is the degree of exactness $n + 1$ in Theorem 9.2 of [quarteroni2000numerical].

The proof uses only symmetry. A polynomial of degree at most $n + 1$ is a polynomial of degree
at most $n$ plus a multiple of $(x - (a + b)/2)^{n+1}$. This odd power about the midpoint
integrates to zero, and the rule also sends it to zero, because the nodes are symmetric about
the midpoint and the weights are symmetric (`Quadrature.newtonCotesWeight_symm`). -/
theorem integral_eq_closedNewtonCotes_of_even (hn : Even n) (hn0 : 0 < n) (hab : a < b)
    {p : ℝ[X]} (hp : p.degree ≤ n + 1) :
    (∫ t in a..b, p.eval t) = closedNewtonCotes n (fun t => p.eval t) a b := by
  set c : ℝ := (a + b) / 2 with hc
  set r : ℝ[X] := (X - C c) ^ (n + 1) with hr
  set q : ℝ[X] := p - C (p.coeff (n + 1)) * r with hq
  have hrmonic : r.Monic := (monic_X_sub_C c).pow _
  have hrnat : r.natDegree = n + 1 := by rw [hr, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hqdeg : q.degree ≤ n := by
    rw [degree_le_iff_coeff_zero]
    intro m hm
    have hm' : n + 1 ≤ m := by
      have : n < m := by exact_mod_cast hm
      omega
    rw [hq, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le hm' with h | h
    · rw [← h, ← hrnat, hrmonic.coeff_natDegree, hrnat, mul_one, sub_self]
    · have hpm : p.coeff m = 0 :=
        coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (by exact_mod_cast h))
      have hrm : r.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hrnat]; exact h)
      rw [hpm, hrm, mul_zero, sub_self]
  have hpq : ∀ t, p.eval t = q.eval t + p.coeff (n + 1) * r.eval t := by
    intro t
    simp only [hq, eval_sub, eval_mul, eval_C]
    ring
  have hodd : Odd (n + 1) := hn.add_one
  -- the odd power integrates to zero
  have hrint : (∫ t in a..b, r.eval t) = 0 := by
    have : (fun t => r.eval t) = fun t => (t - (a + b) / 2) ^ (n + 1) := by
      funext t; simp [hr, hc]
    rw [this, integral_pow_sub_midpoint_of_odd hodd]
  -- and the rule sends it to zero, by symmetry
  have hrrule : closedNewtonCotes n (fun t => r.eval t) a b = 0 := by
    have hnodes : ∀ i : Fin (n + 1),
        a + (Fin.rev i : ℕ) * ((b - a) / n) - c = -(a + i * ((b - a) / n) - c) := by
      intro i
      rw [Fin.val_rev, Nat.cast_sub i.2, hc]
      push_cast
      field_simp
      ring
    have hsum : ∑ i : Fin (n + 1), newtonCotesWeight n i * r.eval (a + i * ((b - a) / n))
        = -∑ i : Fin (n + 1), newtonCotesWeight n i * r.eval (a + i * ((b - a) / n)) := by
      conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.revPerm_apply, newtonCotesWeight_symm, hr, eval_pow, eval_sub, eval_X,
        eval_C]
      rw [hnodes i, Odd.neg_pow hodd]
      ring
    have : ∑ i : Fin (n + 1), newtonCotesWeight n i * r.eval (a + i * ((b - a) / n)) = 0 := by
      linarith
    rw [closedNewtonCotes, this, mul_zero]
  have hint : (fun t => p.eval t) = fun t => q.eval t + p.coeff (n + 1) * r.eval t := by
    funext t; exact hpq t
  rw [hint, closedNewtonCotes_add_mul, ← integral_eq_closedNewtonCotes_of_degree_le hn0 hab hqdeg,
    hrrule, mul_zero, add_zero, integral_add ((Polynomial.continuous _).intervalIntegrable _ _)
      (((Polynomial.continuous _).const_mul _).intervalIntegrable _ _),
    integral_const_mul, hrint, mul_zero, add_zero]

/-- **For even $n$, the open rule is exact to degree $n + 1$.** Let $n$ be even, let $a < b$, and
let $p$ be a polynomial of degree at most $n + 1$. Then $\int_a^b p = \tilde I_n(p)$. This is
the degree of exactness $n + 1$ in Theorem 9.2 of [quarteroni2000numerical].

The proof is the same as that of `Quadrature.integral_eq_closedNewtonCotes_of_even`. The power
$(x - (a + b)/2)^{n+1}$ integrates to zero, and the rule sends it to zero, because the nodes
$a + (i + 1)h$, $h = (b - a)/(n + 2)$, are symmetric about the midpoint and the weights are
symmetric (`Quadrature.openNewtonCotesWeight_symm`). -/
theorem integral_eq_openNewtonCotes_of_even (hn : Even n) (hab : a < b) {p : ℝ[X]}
    (hp : p.degree ≤ n + 1) :
    (∫ t in a..b, p.eval t) = openNewtonCotes n (fun t => p.eval t) a b := by
  set c : ℝ := (a + b) / 2 with hc
  set r : ℝ[X] := (X - C c) ^ (n + 1) with hr
  set q : ℝ[X] := p - C (p.coeff (n + 1)) * r with hq
  have hrmonic : r.Monic := (monic_X_sub_C c).pow _
  have hrnat : r.natDegree = n + 1 := by rw [hr, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hqdeg : q.degree ≤ n := by
    rw [degree_le_iff_coeff_zero]
    intro m hm
    have hm' : n + 1 ≤ m := by
      have : n < m := by exact_mod_cast hm
      omega
    rw [hq, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le hm' with h | h
    · rw [← h, ← hrnat, hrmonic.coeff_natDegree, hrnat, mul_one, sub_self]
    · have hpm : p.coeff m = 0 :=
        coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (by exact_mod_cast h))
      have hrm : r.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hrnat]; exact h)
      rw [hpm, hrm, mul_zero, sub_self]
  have hpq : ∀ t, p.eval t = q.eval t + p.coeff (n + 1) * r.eval t := by
    intro t
    simp only [hq, eval_sub, eval_mul, eval_C]
    ring
  have hodd : Odd (n + 1) := hn.add_one
  -- the odd power integrates to zero
  have hrint : (∫ t in a..b, r.eval t) = 0 := by
    have : (fun t => r.eval t) = fun t => (t - (a + b) / 2) ^ (n + 1) := by
      funext t; simp [hr, hc]
    rw [this, integral_pow_sub_midpoint_of_odd hodd]
  -- and the rule sends it to zero, by symmetry
  have hrrule : openNewtonCotes n (fun t => r.eval t) a b = 0 := by
    have hnodes : ∀ i : Fin (n + 1),
        a + (((Fin.rev i : Fin (n + 1)) : ℕ) + 1) * ((b - a) / (n + 2)) - c
          = -(a + ((i : ℕ) + 1) * ((b - a) / (n + 2)) - c) := by
      intro i
      rw [Fin.val_rev, Nat.cast_sub i.2, hc]
      push_cast
      field_simp
      ring
    have hsum : ∑ i : Fin (n + 1),
        openNewtonCotesWeight n i * r.eval (a + ((i : ℕ) + 1) * ((b - a) / (n + 2)))
          = -∑ i : Fin (n + 1),
            openNewtonCotesWeight n i * r.eval (a + ((i : ℕ) + 1) * ((b - a) / (n + 2))) := by
      conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.revPerm_apply, openNewtonCotesWeight_symm, hr, eval_pow, eval_sub, eval_X,
        eval_C]
      rw [hnodes i, Odd.neg_pow hodd]
      ring
    have hz : ∑ i : Fin (n + 1),
        openNewtonCotesWeight n i * r.eval (a + ((i : ℕ) + 1) * ((b - a) / (n + 2))) = 0 := by
      linarith
    rw [openNewtonCotes, hz, mul_zero]
  have hint : (fun t => p.eval t) = fun t => q.eval t + p.coeff (n + 1) * r.eval t := by
    funext t; exact hpq t
  rw [hint, openNewtonCotes_add_mul, ← integral_eq_openNewtonCotes_of_degree_le hab hqdeg,
    hrrule, mul_zero, add_zero, integral_add ((Polynomial.continuous _).intervalIntegrable _ _)
      (((Polynomial.continuous _).const_mul _).intervalIntegrable _ _),
    integral_const_mul, hrint, mul_zero, add_zero]

/-- **The moment equations of the closed weights.** Let $n \ge 1$ and $k \le n$. Then
$$\sum_{i=0}^n w_i \, i^k = \frac{n^{k+1}}{k + 1}.$$
-/
theorem sum_newtonCotesWeight_mul_pow (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    ∑ i : Fin (n + 1), newtonCotesWeight n i * ((i : ℕ) : ℝ) ^ k = (n : ℝ) ^ (k + 1) / (k + 1) := by
  have h := integral_eq_sum_newtonCotesWeight_mul hn (p := X ^ k)
    (by rw [degree_X_pow]; exact_mod_cast hk)
  simp only [eval_pow, eval_X, intNode_apply] at h
  rw [← h, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

/-- **The moment equations of the open weights.** Let $k \le n$. Then
$$\sum_{i=0}^n \tilde w_i \, i^k = \frac{(n + 1)^{k+1} - (-1)^{k+1}}{k + 1}.$$
-/
theorem sum_openNewtonCotesWeight_mul_pow {k : ℕ} (hk : k ≤ n) :
    ∑ i : Fin (n + 1), openNewtonCotesWeight n i * ((i : ℕ) : ℝ) ^ k
      = (((n : ℝ) + 1) ^ (k + 1) - (-1) ^ (k + 1)) / (k + 1) := by
  have h := integral_eq_sum_openNewtonCotesWeight_mul (n := n) (p := X ^ k)
    (by rw [degree_X_pow]; exact_mod_cast hk)
  simp only [eval_pow, eval_X, intNode_apply] at h
  rw [← h, integral_pow]

/-- The closed weights for $n = 1$ are $(1/2, 1/2)$, the weights of the trapezoidal rule. This is an
entry of Table 9.2 of [quarteroni2000numerical]. -/
theorem newtonCotesWeight_one : newtonCotesWeight 1 = ![1 / 2, 1 / 2] := by
  have h0 := sum_newtonCotesWeight_mul_pow (n := 1) one_pos (k := 0) (by norm_num)
  change ∑ i : Fin 2, newtonCotesWeight 1 i * ((i : ℕ) : ℝ) ^ 0 = _ at h0
  have h1 := sum_newtonCotesWeight_mul_pow (n := 1) one_pos (k := 1) (by norm_num)
  change ∑ i : Fin 2, newtonCotesWeight 1 i * ((i : ℕ) : ℝ) ^ 1 = _ at h1
  norm_num [Fin.sum_univ_two] at h0 h1
  funext i
  fin_cases i <;> simp <;> linarith

/-- The closed weights for $n = 2$ are $(1/3, 4/3, 1/3)$, the weights of Simpson's rule. This is an
entry of Table 9.2 of [quarteroni2000numerical]. -/
theorem newtonCotesWeight_two : newtonCotesWeight 2 = ![1 / 3, 4 / 3, 1 / 3] := by
  have h0 := sum_newtonCotesWeight_mul_pow (n := 2) two_pos (k := 0) (by norm_num)
  change ∑ i : Fin 3, newtonCotesWeight 2 i * ((i : ℕ) : ℝ) ^ 0 = _ at h0
  have h1 := sum_newtonCotesWeight_mul_pow (n := 2) two_pos (k := 1) (by norm_num)
  change ∑ i : Fin 3, newtonCotesWeight 2 i * ((i : ℕ) : ℝ) ^ 1 = _ at h1
  have h2 := sum_newtonCotesWeight_mul_pow (n := 2) two_pos (k := 2) (by norm_num)
  change ∑ i : Fin 3, newtonCotesWeight 2 i * ((i : ℕ) : ℝ) ^ 2 = _ at h2
  norm_num [Fin.sum_univ_three] at h0 h1 h2
  funext i
  fin_cases i <;> simp <;> linarith

/-- The closed weights for $n = 3$ are $(3/8, 9/8, 9/8, 3/8)$, the weights of the $3/8$ rule. This
is an entry of Table 9.2 of [quarteroni2000numerical]. -/
theorem newtonCotesWeight_three : newtonCotesWeight 3 = ![3 / 8, 9 / 8, 9 / 8, 3 / 8] := by
  have h0 := sum_newtonCotesWeight_mul_pow (n := 3) three_pos (k := 0) (by norm_num)
  change ∑ i : Fin 4, newtonCotesWeight 3 i * ((i : ℕ) : ℝ) ^ 0 = _ at h0
  have h1 := sum_newtonCotesWeight_mul_pow (n := 3) three_pos (k := 1) (by norm_num)
  change ∑ i : Fin 4, newtonCotesWeight 3 i * ((i : ℕ) : ℝ) ^ 1 = _ at h1
  have h2 := sum_newtonCotesWeight_mul_pow (n := 3) three_pos (k := 2) (by norm_num)
  change ∑ i : Fin 4, newtonCotesWeight 3 i * ((i : ℕ) : ℝ) ^ 2 = _ at h2
  have h3 := sum_newtonCotesWeight_mul_pow (n := 3) three_pos (k := 3) (by norm_num)
  change ∑ i : Fin 4, newtonCotesWeight 3 i * ((i : ℕ) : ℝ) ^ 3 = _ at h3
  norm_num [Fin.sum_univ_four] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp <;> linarith

/-- The open weight for $n = 0$ is $2$, the weight of the midpoint rule. This is an entry of Table
9.2 of [quarteroni2000numerical]. -/
theorem openNewtonCotesWeight_zero : openNewtonCotesWeight 0 = ![2] := by
  have h0 := sum_openNewtonCotesWeight_mul_pow (n := 0) (k := 0) le_rfl
  change ∑ i : Fin 1, openNewtonCotesWeight 0 i * ((i : ℕ) : ℝ) ^ 0 = _ at h0
  norm_num [Fin.sum_univ_one] at h0
  funext i
  fin_cases i
  simpa using h0

/-- The open weights for $n = 2$ are $(8/3, -4/3, 8/3)$. This is the first Newton–Cotes rule with a
negative weight. This is an entry of Table 9.2 of [quarteroni2000numerical]. -/
theorem openNewtonCotesWeight_two : openNewtonCotesWeight 2 = ![8 / 3, -4 / 3, 8 / 3] := by
  have h0 := sum_openNewtonCotesWeight_mul_pow (n := 2) (k := 0) (by norm_num)
  change ∑ i : Fin 3, openNewtonCotesWeight 2 i * ((i : ℕ) : ℝ) ^ 0 = _ at h0
  have h1 := sum_openNewtonCotesWeight_mul_pow (n := 2) (k := 1) (by norm_num)
  change ∑ i : Fin 3, openNewtonCotesWeight 2 i * ((i : ℕ) : ℝ) ^ 1 = _ at h1
  have h2 := sum_openNewtonCotesWeight_mul_pow (n := 2) (k := 2) (by norm_num)
  change ∑ i : Fin 3, openNewtonCotesWeight 2 i * ((i : ℕ) : ℝ) ^ 2 = _ at h2
  norm_num [Fin.sum_univ_three] at h0 h1 h2
  funext i
  fin_cases i <;> simp <;> linarith

/-- **The closed rule with $n = 1$ is the trapezoidal rule**:
$I_1(f) = \frac{b - a}{2} (f(a) + f(b))$ for all $f$, $a$, $b$. This is (9.11) of
[quarteroni2000numerical]. -/
theorem closedNewtonCotes_one (f : ℝ → ℝ) (a b : ℝ) :
    closedNewtonCotes 1 f a b = (b - a) / 2 * (f a + f b) := by
  simp [closedNewtonCotes, newtonCotesWeight_one, Fin.sum_univ_succ]
  ring_nf

/-- The closed rule with $n = 1$ on $[a, b]$ is the composite trapezoidal sum
`Quadrature.trapezoidSum` with one panel of width $b - a$. -/
theorem closedNewtonCotes_one_eq_trapezoidSum (f : ℝ → ℝ) (a b : ℝ) :
    closedNewtonCotes 1 f a b = trapezoidSum f a (b - a) 1 := by
  rw [closedNewtonCotes_one, trapezoidSum, Finset.sum_range_one]
  simp

/-- **The closed rule with $n = 2$ is Simpson's rule**: $I_2(f) = \frac{b - a}{6} \bigl(f(a) + 4
f((a + b)/2) + f(b)\bigr)$ for all $f$, $a$, $b$. This is (9.15) of [quarteroni2000numerical]. -/
theorem closedNewtonCotes_two (f : ℝ → ℝ) (a b : ℝ) :
    closedNewtonCotes 2 f a b = (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
  simp [closedNewtonCotes, newtonCotesWeight_two, Fin.sum_univ_succ]
  ring_nf

/-- The closed rule with $n = 2$ on $[a, b]$ is the composite Simpson sum `Quadrature.simpsonSum`
with one panel of width $b - a$. -/
theorem closedNewtonCotes_two_eq_simpsonSum (f : ℝ → ℝ) (a b : ℝ) :
    closedNewtonCotes 2 f a b = simpsonSum f a (b - a) 1 := by
  rw [closedNewtonCotes_two, simpsonSum, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
  ring_nf

/-- **The open rule with $n = 0$ is the midpoint rule**: $\tilde I_0(f) = (b - a) f((a + b)/2)$ for
all $f$, $a$, $b$. This corresponds to the weight $\tilde w_0 = 2$ of §9.3 of
[quarteroni2000numerical]. -/
theorem openNewtonCotes_zero (f : ℝ → ℝ) (a b : ℝ) :
    openNewtonCotes 0 f a b = midpointRule f a b := by
  simp [openNewtonCotes, openNewtonCotesWeight_zero, midpointRule]
  ring_nf

end Rules

/-! ### The constants of the error formulae -/

section Constants

/-- The constant $M_n = \int_0^n t \, \pi_{n+1}(t) \, dt$ of the error formula of the closed rules
with even $n$. This is the constant of (9.19) of [quarteroni2000numerical]. -/
noncomputable def newtonCotesM (n : ℕ) : ℝ := ∫ t in (0 : ℝ)..n, t * (intNodal n).eval t

/-- The constant $K_n = \int_0^n \pi_{n+1}(t) \, dt$ of the error formula of the closed rules with
odd $n$. This is the constant of (9.20) of [quarteroni2000numerical]. -/
noncomputable def newtonCotesK (n : ℕ) : ℝ := ∫ t in (0 : ℝ)..n, (intNodal n).eval t

/-- The constant $\tilde M_n = \int_{-1}^{n+1} t \, \pi_{n+1}(t) \, dt$ of the error formula of the
open rules with even $n$. This is the constant of (9.19) of [quarteroni2000numerical] for the
open rules. -/
noncomputable def openNewtonCotesM (n : ℕ) : ℝ :=
  ∫ t in (-1 : ℝ)..(n + 1), t * (intNodal n).eval t

/-- The constant $\tilde K_n = \int_{-1}^{n+1} \pi_{n+1}(t) \, dt$ of the error formula of the open
rules with odd $n$. This is the constant of (9.20) of [quarteroni2000numerical] for the open
rules. -/
noncomputable def openNewtonCotesK (n : ℕ) : ℝ := ∫ t in (-1 : ℝ)..(n + 1), (intNodal n).eval t

end Constants

/-! ### The sign of the nodal polynomial, and the positivity of $W$ -/

section Sign

variable {n : ℕ}

/-- The nodal polynomial with one more node: $\pi_{n+2}(t) = \pi_{n+1}(t)(t - (n + 1))$ for every
$t \in \mathbb{R}$. -/
theorem intNodal_succ_eval (n : ℕ) (t : ℝ) :
    (intNodal (n + 1)).eval t = (intNodal n).eval t * (t - (n + 1)) := by
  rw [intNodal_eval, intNodal_eval, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  push_cast
  ring

/-- The nodal polynomial is positive beyond its last node: $\pi_{n+1}(t) > 0$ for $t > n$. -/
theorem intNodal_eval_pos_of_lt {t : ℝ} (ht : (n : ℝ) < t) : 0 < (intNodal n).eval t := by
  rw [intNodal_eval]
  refine Finset.prod_pos fun i _ => ?_
  have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  linarith

/-- **The sign of the nodal polynomial between two nodes.** For natural numbers $k \le n$ and
$t \in (k, k + 1)$,
$$(-1)^{n-k} \pi_{n+1}(t) > 0.$$
The exponent $n - k$ is the number of nodes to the right of $t$. -/
theorem intNodal_eval_mul_neg_one_pow_pos :
    ∀ (n k : ℕ), k ≤ n → ∀ t : ℝ, (k : ℝ) < t → t < k + 1 →
      0 < (-1) ^ (n - k) * (intNodal n).eval t := by
  intro n
  induction n with
  | zero =>
    intro k hk t hkt _
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simpa [intNodal_eval] using hkt
  | succ n ih =>
    intro k hk t hkt htk
    rw [intNodal_succ_eval]
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hlt
      have h := ih k hk' t hkt htk
      have hneg : t - (n + 1) < 0 := by
        have : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hk' 1
        linarith
      have hsucc : n + 1 - k = (n - k) + 1 := by omega
      rw [hsucc, pow_succ]
      nlinarith
    · obtain rfl : k = n + 1 := le_antisymm hk hge
      rw [Nat.sub_self, pow_zero, one_mul]
      push_cast at hkt
      have := intNodal_eval_pos_of_lt (n := n) (t := t) (by linarith)
      nlinarith

/-- For even $n$, even $k \le n$ and $t \in (k, k + 1)$, $\pi_{n+1}(t) > 0$. -/
theorem intNodal_eval_pos_of_even (hn : Even n) {k : ℕ} (hk : k ≤ n) (hke : Even k) {t : ℝ}
    (hkt : (k : ℝ) < t) (htk : t < k + 1) : 0 < (intNodal n).eval t := by
  have h := intNodal_eval_mul_neg_one_pow_pos n k hk t hkt htk
  have he : Even (n - k) := (Nat.even_sub hk).2 ⟨fun _ => hke, fun _ => hn⟩
  rwa [he.neg_one_pow, one_mul] at h

/-- For even $n$, odd $k \le n$ and $t \in (k, k + 1)$, $\pi_{n+1}(t) < 0$. -/
theorem intNodal_eval_neg_of_even (hn : Even n) {k : ℕ} (hk : k ≤ n) (hko : Odd k) {t : ℝ}
    (hkt : (k : ℝ) < t) (htk : t < k + 1) : (intNodal n).eval t < 0 := by
  have h := intNodal_eval_mul_neg_one_pow_pos n k hk t hkt htk
  have ho : Odd (n - k) := by
    refine Nat.not_even_iff_odd.1 fun h' => ?_
    rw [Nat.even_sub hk] at h'
    exact (Nat.not_even_iff_odd.2 hko) (h'.1 hn)
  rw [ho.neg_one_pow] at h
  linarith

/-- **The modulus of the nodal polynomial decreases under a unit shift on the left half of
$[0, n]$.** Let $t > -1$ with $2t + 1 < n$ and $\pi_{n+1}(t) \neq 0$. Then
$$|\pi_{n+1}(t + 1)| < |\pi_{n+1}(t)|.$$

This follows from the shift identity $\pi_{n+1}(t + 1)(t - n) = \pi_{n+1}(t)(t + 1)$, since
$0 < t + 1 < n - t$. -/
theorem abs_intNodal_eval_add_one_lt {t : ℝ} (ht0 : -1 < t) (ht : 2 * t + 1 < n)
    (hne : (intNodal n).eval t ≠ 0) :
    |(intNodal n).eval (t + 1)| < |(intNodal n).eval t| := by
  have hid := intNodal_eval_add_one_mul (n := n) t
  have h1 : |(intNodal n).eval (t + 1)| * (n - t) = |(intNodal n).eval t| * (t + 1) := by
    have := congrArg abs hid
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < t + 1),
      abs_of_neg (by linarith : t - n < 0)] at this
    linarith [this]
  have hpos : 0 < |(intNodal n).eval t| := abs_pos.2 hne
  have hnt : 0 < (n : ℝ) - t := by linarith
  by_contra hle
  push Not at hle
  have : |(intNodal n).eval t| * (n - t) ≤ |(intNodal n).eval (t + 1)| * (n - t) :=
    mul_le_mul_of_nonneg_right hle hnt.le
  nlinarith

/-- The nodal polynomial $\pi_{n+1}$ is integrable on every interval $[u, v]$, because it is
continuous. -/
theorem intervalIntegrable_intNodal (n : ℕ) (u v : ℝ) :
    IntervalIntegrable (fun t => (intNodal n).eval t) volume u v :=
  (Polynomial.continuous _).intervalIntegrable u v

/-- Let $n$ be even, let $l \in \mathbb{N}$ with $4l + 4 \le n$, and let $t \in (2l, 2l + 1)$. Then
$\pi_{n+1}(t) + \pi_{n+1}(t + 1) > 0$, because $\pi_{n+1}(t) > 0$ there and
$|\pi_{n+1}(t + 1)| < \pi_{n+1}(t)$. -/
theorem intNodal_eval_add_eval_add_one_pos (hn : Even n) {l : ℕ} (hl : 4 * l + 4 ≤ n) {t : ℝ}
    (hlt : (2 * l : ℕ) < t) (htl : t < (2 * l : ℕ) + 1) :
    0 < (intNodal n).eval t + (intNodal n).eval (t + 1) := by
  have hpos : 0 < (intNodal n).eval t :=
    intNodal_eval_pos_of_even hn (by omega) (even_two_mul l) hlt htl
  have hn' : 2 * t + 1 < n := by
    have : ((4 * l + 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast hl
    push_cast at this hlt htl
    linarith
  have ht0 : -1 < t := by
    linarith
  have hlt' := abs_intNodal_eval_add_one_lt ht0 hn' hpos.ne'
  rw [abs_of_pos hpos] at hlt'
  linarith [neg_abs_le ((intNodal n).eval (t + 1))]

/-- For even $n$ and even $k < n$, the integral of $\pi_{n+1}$ over the unit panel $[k, k + 1]$ is
positive. -/
theorem integral_intNodal_panel_pos (hn : Even n) {k : ℕ} (hk : k < n) (hke : Even k) :
    0 < ∫ t in (k : ℝ)..(k + 1), (intNodal n).eval t :=
  intervalIntegral_pos_of_pos_on (intervalIntegrable_intNodal n _ _)
    (fun t ht => intNodal_eval_pos_of_even hn hk.le hke ht.1 ht.2) (by linarith)

/-- For even $n$ and odd $k < n$, the integral of $\pi_{n+1}$ over the unit panel $[k, k + 1]$ is
negative. -/
theorem integral_intNodal_panel_neg (hn : Even n) {k : ℕ} (hk : k < n) (hko : Odd k) :
    (∫ t in (k : ℝ)..(k + 1), (intNodal n).eval t) < 0 := by
  have h := intervalIntegral_pos_of_pos_on (f := fun t => -(intNodal n).eval t)
    (intervalIntegrable_intNodal n _ _).neg
    (fun t ht => neg_pos.2 (intNodal_eval_neg_of_even hn hk.le hko ht.1 ht.2))
    (by linarith : (k : ℝ) < k + 1)
  rw [integral_neg] at h
  linarith

/-- For even $n$ and $l \in \mathbb{N}$ with $4l + 4 \le n$, the integral of $\pi_{n+1}$ over the
double panel $[2l, 2l + 2]$ is positive.

The two unit panels combine into one integral of $\pi_{n+1}(t) + \pi_{n+1}(t + 1)$ over
$[2l, 2l + 1]$. -/
theorem integral_intNodal_double_panel_pos (hn : Even n) {l : ℕ} (hl : 4 * l + 4 ≤ n) :
    0 < ∫ t in ((2 * l : ℕ) : ℝ)..((2 * l : ℕ) + 2), (intNodal n).eval t := by
  have hsplit := integral_add_adjacent_intervals (intervalIntegrable_intNodal n ((2 * l : ℕ) : ℝ)
    ((2 * l : ℕ) + 1)) (intervalIntegrable_intNodal n ((2 * l : ℕ) + 1) ((2 * l : ℕ) + 2))
  have hshift : (∫ t in ((2 * l : ℕ) : ℝ) + 1..((2 * l : ℕ) + 2), (intNodal n).eval t)
      = ∫ t in ((2 * l : ℕ) : ℝ)..((2 * l : ℕ) + 1), (intNodal n).eval (t + 1) := by
    rw [integral_comp_add_right (fun t => (intNodal n).eval t) 1]
    congr 1
    ring
  have hc1 : Continuous fun t : ℝ => (intNodal n).eval (t + 1) := by fun_prop
  rw [← hsplit, hshift, ← integral_add (f := fun t => (intNodal n).eval t)
    (g := fun t => (intNodal n).eval (t + 1)) (intervalIntegrable_intNodal n _ _)
    (hc1.intervalIntegrable _ _)]
  exact intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun t : ℝ => (intNodal n).eval t + (intNodal n).eval (t + 1))
      |>.intervalIntegrable _ _)
    (fun t ht => intNodal_eval_add_eval_add_one_pos hn hl ht.1 ht.2) (by linarith)

/-- Let $n$ be even and $W(x) = \int_0^x \pi_{n+1}$. For every natural number $k$ with $2k \le n$,
$W(k) \ge 0$, and $W(k) > 0$ if moreover $k \ge 1$.

The values $W(k)$ are the partial sums of the integrals over the unit panels, which alternate in
sign with decreasing modulus. -/
theorem integral_intNodal_natCast_pos (hn : Even n) :
    ∀ k : ℕ, 2 * k ≤ n →
      0 ≤ (∫ t in (0 : ℝ)..k, (intNodal n).eval t) ∧
        (1 ≤ k → 0 < ∫ t in (0 : ℝ)..k, (intNodal n).eval t) := by
  -- even `k = 2l`, by induction on `l`
  have heven : ∀ l : ℕ, 4 * l ≤ n →
      0 ≤ (∫ t in (0 : ℝ)..((2 * l : ℕ) : ℝ), (intNodal n).eval t) ∧
        (1 ≤ l → 0 < ∫ t in (0 : ℝ)..((2 * l : ℕ) : ℝ), (intNodal n).eval t) := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      have ih' := ih (by omega)
      have hdouble := integral_intNodal_double_panel_pos hn (l := l) (by omega)
      have hsplit := integral_add_adjacent_intervals (intervalIntegrable_intNodal n 0
        ((2 * l : ℕ) : ℝ)) (intervalIntegrable_intNodal n ((2 * l : ℕ) : ℝ) ((2 * l : ℕ) + 2))
      have hcast : ((2 * (l + 1) : ℕ) : ℝ) = ((2 * l : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hcast, ← hsplit]
      exact ⟨by linarith [ih'.1], fun _ => by linarith [ih'.1]⟩
  intro k hk
  rcases Nat.even_or_odd k with ⟨l, hl⟩ | ⟨l, hl⟩
  · have hl' : k = 2 * l := by omega
    subst hl'
    exact ⟨(heven l (by omega)).1, fun h1 => (heven l (by omega)).2 (by omega)⟩
  · subst hl
    have h2l := heven l (by omega)
    have hpanel := integral_intNodal_panel_pos hn (k := 2 * l) (by omega) (even_two_mul l)
    have hsplit := integral_add_adjacent_intervals (intervalIntegrable_intNodal n 0
      ((2 * l : ℕ) : ℝ)) (intervalIntegrable_intNodal n ((2 * l : ℕ) : ℝ) ((2 * l : ℕ) + 1))
    have hcast : ((2 * l + 1 : ℕ) : ℝ) = ((2 * l : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, ← hsplit]
    exact ⟨by linarith [h2l.1], fun _ => by linarith [h2l.1]⟩

/-- Let $n$ be even. For $0 < x$ with $2x \le n$, $\int_0^x \pi_{n+1} > 0$.

Between two consecutive integers, $W(x) = \int_0^x \pi_{n+1}$ is monotone, so its value lies
between its values at two integers, which are both nonnegative and not both zero. -/
theorem integral_intNodal_pos_of_le_half (hn : Even n) {x : ℝ} (hx0 : 0 < x) (hxn : 2 * x ≤ n) :
    0 < ∫ t in (0 : ℝ)..x, (intNodal n).eval t := by
  set k := ⌊x⌋₊ with hk
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxk : x < k + 1 := Nat.lt_floor_add_one x
  have hkn : 2 * k ≤ n := by
    have : (2 * k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  rcases eq_or_lt_of_le hkx with heq | hlt
  · -- `x` is an integer
    have hk1 : 1 ≤ k := by
      by_contra h
      push Not at h
      have : k = 0 := by omega
      rw [this] at heq
      simp at heq
      linarith
    rw [← heq]
    exact (integral_intNodal_natCast_pos hn k hkn).2 hk1
  · have hsplit := integral_add_adjacent_intervals (intervalIntegrable_intNodal n 0 k)
      (intervalIntegrable_intNodal n k x)
    rcases Nat.even_or_odd k with hke | hko
    · -- even `k`: `π > 0` on `(k, x)`
      have hkn' : k < n := by
        rcases Nat.eq_zero_or_pos k with h0 | hpos
        · rw [h0]
          have : (0 : ℝ) < n := by linarith
          exact_mod_cast this
        · omega
      have hint : 0 < ∫ t in (k : ℝ)..x, (intNodal n).eval t :=
        intervalIntegral_pos_of_pos_on (intervalIntegrable_intNodal n _ _)
          (fun t ht => intNodal_eval_pos_of_even hn hkn'.le hke ht.1 (by linarith [ht.2])) hlt
      rw [← hsplit]
      linarith [(integral_intNodal_natCast_pos hn k hkn).1]
    · -- odd `k`: `π < 0` on `(x, k + 1)`, and `W(k + 1) > 0`
      have hkn2 : 2 * (k + 1) ≤ n := by
        have h1 : (2 * k : ℝ) < n := by linarith
        have h2 : 2 * k < n := by exact_mod_cast h1
        obtain ⟨m, hm⟩ := hn
        omega
      have hsplit' := integral_add_adjacent_intervals (intervalIntegrable_intNodal n 0 x)
        (intervalIntegrable_intNodal n x (k + 1))
      have hneg : (∫ t in x..((k : ℝ) + 1), (intNodal n).eval t) < 0 := by
        have h := intervalIntegral_pos_of_pos_on (f := fun t => -(intNodal n).eval t)
          (intervalIntegrable_intNodal n _ _).neg
          (fun t ht => neg_pos.2 (intNodal_eval_neg_of_even hn (by omega) hko
            (by linarith [ht.1]) ht.2)) hxk
        rw [integral_neg] at h
        linarith
      have hW := (integral_intNodal_natCast_pos hn (k + 1) hkn2).2 (by omega)
      push_cast at hW
      linarith

/-- **The symmetry of $W$ for even $n$.** Let $n$ be even and $W(x) = \int_0^x \pi_{n+1}$. Then
$W(n - x) = W(x)$ for every $x \in \mathbb{R}$.

The nodal polynomial is odd about the midpoint, so $W(n) = 0$ and
$\int_x^n \pi_{n+1} = -W(n - x)$. -/
theorem integral_intNodal_sub_eq (hn : Even n) (x : ℝ) :
    (∫ t in (0 : ℝ)..(n - x), (intNodal n).eval t) = ∫ t in (0 : ℝ)..x, (intNodal n).eval t := by
  have hodd : ∀ t : ℝ, (intNodal n).eval (n - t) = -(intNodal n).eval t := by
    intro t
    rw [intNodal_comp_sub, hn.add_one.neg_one_pow]
    ring
  -- `∫_u^v π(n - s) ds = -∫_u^v π`, transported to `∫_{n-v}^{n-u} π`
  have hrefl : ∀ u v : ℝ, (∫ s in (n - v)..(n - u), (intNodal n).eval s)
      = -∫ s in u..v, (intNodal n).eval s := by
    intro u v
    rw [← integral_comp_sub_left (fun s => (intNodal n).eval s) (n : ℝ), ← integral_neg]
    exact integral_congr fun s _ => hodd s
  have hWn : (∫ t in (0 : ℝ)..n, (intNodal n).eval t) = 0 := by
    have h := hrefl 0 n
    rw [sub_self, sub_zero] at h
    linarith
  have hsplit := integral_add_adjacent_intervals (intervalIntegrable_intNodal n 0 x)
    (intervalIntegrable_intNodal n x n)
  have h := hrefl x n
  rw [sub_self] at h
  linarith

/-- **Positivity of $W$.** Let $n$ be even and let $0 < x < n$. Then
$$W(x) = \int_0^x \pi_{n+1}(t) \, dt > 0.$$
This is the fact that Theorem 9.2 of [quarteroni2000numerical] cites from p. 309 of
[isaacson1994analysis].

The integrals of $\pi_{n+1}$ over the unit panels alternate in sign, starting with a positive
one, and their moduli decrease strictly up to the midpoint $n/2$
(`Quadrature.abs_intNodal_eval_add_one_lt`). So $W$ is positive at the integers $1, \dots, n/2$.
Since $W$ is monotone between consecutive integers, it is positive on $(0, n/2]$, and the
symmetry $W(n - x) = W(x)$ gives the rest. -/
theorem integral_intNodal_pos_of_even (hn : Even n) {x : ℝ} (hx0 : 0 < x) (hxn : x < n) :
    0 < ∫ t in (0 : ℝ)..x, (intNodal n).eval t := by
  rcases le_or_gt (2 * x) n with h | h
  · exact integral_intNodal_pos_of_le_half hn hx0 h
  · rw [← integral_intNodal_sub_eq hn]
    exact integral_intNodal_pos_of_le_half hn (by linarith) (by linarith)

/-- For even $n$ and $0 \le x \le n$, $\int_0^x \pi_{n+1} \ge 0$. -/
theorem integral_intNodal_nonneg_of_even (hn : Even n) {x : ℝ} (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    0 ≤ ∫ t in (0 : ℝ)..x, (intNodal n).eval t := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp
  rcases eq_or_lt_of_le hxn with rfl | hxn'
  · rw [← integral_intNodal_sub_eq hn, sub_self]
    simp
  · exact (integral_intNodal_pos_of_even hn hx0' hxn').le

/-- **$M_n < 0$ for even $n \ge 2$.** Let $n \ge 1$ be even. Then
$M_n = \int_0^n t \, \pi_{n+1}(t) \, dt < 0$. This is the sign fact of Theorem 9.2 of
[quarteroni2000numerical].

Integration by parts gives $M_n = [t W(t)]_0^n - \int_0^n W = -\int_0^n W$, since $W(n) = 0$,
and $W > 0$ inside $(0, n)$. -/
theorem newtonCotesM_neg (hn : Even n) (hn0 : 0 < n) : newtonCotesM n < 0 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  set W : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (intNodal n).eval t with hW
  have hWd : ∀ x, HasDerivAt W ((intNodal n).eval x) x := fun x =>
    ((Polynomial.continuous _).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun x => (hWd x).continuousAt
  have hparts := integral_mul_deriv_eq_deriv_mul (a := 0) (b := n) (u := fun t => t)
    (u' := fun _ => (1 : ℝ)) (v := W) (v' := fun t => (intNodal n).eval t)
    (fun x _ => hasDerivAt_id' x) (fun x _ => hWd x) intervalIntegrable_const
    (intervalIntegrable_intNodal n _ _)
  have hWn : W n = 0 := by
    have h := integral_intNodal_sub_eq hn (n : ℝ)
    rw [sub_self] at h
    simp only [hW, integral_same] at h ⊢
    exact h.symm
  rw [newtonCotesM, hparts, hWn]
  simp only [mul_zero, zero_mul, sub_zero, one_mul, zero_sub, neg_lt_zero]
  refine integral_pos_of_continuousOn_of_nonneg hnR hWc.continuousOn
    (fun t ht => integral_intNodal_nonneg_of_even hn ht.1 ht.2) (c := n / 2)
    ⟨by positivity, by linarith⟩ ?_
  exact integral_intNodal_pos_of_even hn (by positivity) (by linarith)

/-- For even $n$, $K_n = \int_0^n \pi_{n+1} = 0$, because the nodal polynomial is odd about the
midpoint. -/
theorem newtonCotesK_eq_zero_of_even (hn : Even n) : newtonCotesK n = 0 := by
  have h := integral_intNodal_sub_eq hn (n : ℝ)
  rw [sub_self, integral_same] at h
  exact h.symm

/-- **The sign of the nodal polynomial to the left of its first node.** For $t < 0$,
$(-1)^{n+1} \pi_{n+1}(t) > 0$, since all $n + 1$ factors $t - i$ are negative.

This covers the panel $(-1, 0)$ of the open rules, which
`Quadrature.intNodal_eval_mul_neg_one_pow_pos` does not reach because its panel index is a
natural number. -/
theorem intNodal_eval_mul_neg_one_pow_pos_of_neg {t : ℝ} (ht : t < 0) :
    0 < (-1) ^ (n + 1) * (intNodal n).eval t := by
  have hcard : ((-1 : ℝ)) ^ (n + 1) = ∏ _i : Fin (n + 1), (-1 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [intNodal_eval, hcard, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i _ => ?_
  nlinarith

/-- For even $n$ and $x > n$, $\int_0^x \pi_{n+1} > 0$, because $\int_0^n \pi_{n+1} = 0$ and
$\pi_{n+1} > 0$ on $(n, x)$. -/
theorem integral_intNodal_pos_of_even_of_lt (hn : Even n) {x : ℝ} (hx : (n : ℝ) < x) :
    0 < ∫ t in (0 : ℝ)..x, (intNodal n).eval t := by
  have hsplit := integral_add_adjacent_intervals (intervalIntegrable_intNodal n 0 (n : ℝ))
    (intervalIntegrable_intNodal n (n : ℝ) x)
  have h0 : (∫ t in (0 : ℝ)..(n : ℝ), (intNodal n).eval t) = 0 := by
    have := newtonCotesK_eq_zero_of_even hn
    rwa [newtonCotesK] at this
  have hlast : 0 < ∫ t in (n : ℝ)..x, (intNodal n).eval t :=
    intervalIntegral_pos_of_pos_on (intervalIntegrable_intNodal n _ _)
      (fun t ht => intNodal_eval_pos_of_lt ht.1) hx
  rw [← hsplit, h0]
  linarith

/-- For even $n$ and every $x \ge 0$, $\int_0^x \pi_{n+1} \ge 0$. -/
theorem integral_intNodal_nonneg_of_even' (hn : Even n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∫ t in (0 : ℝ)..x, (intNodal n).eval t := by
  rcases le_or_gt x n with h | h
  · exact integral_intNodal_nonneg_of_even hn hx h
  · exact (integral_intNodal_pos_of_even_of_lt hn h).le

/-- **The recursion for the primitive of the nodal polynomial**: with $V(t) = \int_u^t \pi_{p+1}$,
$$\int_u^x \pi_{p+2} = (x - (p + 1)) V(x) - \int_u^x V.$$
It comes from integration by parts of $\pi_{p+2}(t) = \pi_{p+1}(t)(t - (p + 1))$, with no
boundary term at $u$ because $V(u) = 0$; for $x \le p + 1$ both terms on the right have the sign
of $-V$. -/
private theorem integral_intNodal_succ_eq (p : ℕ) (u x : ℝ) :
    (∫ t in u..x, (intNodal (p + 1)).eval t)
      = (x - ((p : ℝ) + 1)) * (∫ t in u..x, (intNodal p).eval t)
        - ∫ t in u..x, ∫ s in u..t, (intNodal p).eval s := by
  have hVd : ∀ t : ℝ, HasDerivAt (fun y => ∫ s in u..y, (intNodal p).eval s)
      ((intNodal p).eval t) t := fun t =>
    ((Polynomial.continuous _).integral_hasStrictDerivAt u t).hasDerivAt
  have hparts := integral_mul_deriv_eq_deriv_mul (a := u) (b := x)
    (u := fun t => t - ((p : ℝ) + 1)) (u' := fun _ => (1 : ℝ))
    (v := fun y => ∫ s in u..y, (intNodal p).eval s) (v' := fun t => (intNodal p).eval t)
    (fun t _ => (hasDerivAt_id t).sub_const _) (fun t _ => hVd t) intervalIntegrable_const
    (intervalIntegrable_intNodal p u x)
  simp only [integral_same, mul_zero, sub_zero, one_mul] at hparts
  rw [integral_congr (g := fun t => (t - ((p : ℝ) + 1)) * (intNodal p).eval t)
    fun t _ => by rw [intNodal_succ_eval]; ring]
  rw [hparts]

/-- **$W \le 0$ on $[0, n]$ for odd $n$.** Let $n$ be odd and $0 \le x \le n$. Then
$\int_0^x \pi_{n+1} \le 0$. This is the companion of
`Quadrature.integral_intNodal_nonneg_of_even` for odd $n$.

Write $n = p + 1$ with $p$ even. In the integration by parts of
$\pi_{p+2} = \pi_{p+1}(t - (p + 1))$, both terms are nonpositive, because the primitive of
$\pi_{p+1}$ is nonnegative and $x \le p + 1$. -/
theorem integral_intNodal_nonpos_of_odd (hn : Odd n) {x : ℝ} (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    (∫ t in (0 : ℝ)..x, (intNodal n).eval t) ≤ 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hpe : Even (2 * m) := even_two_mul m
  have hcast : ((2 * m + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [integral_intNodal_succ_eq (2 * m) 0 x]
  rw [hcast] at hxn
  have h1 : (x - (((2 * m : ℕ) : ℝ) + 1)) *
      (∫ t in (0 : ℝ)..x, (intNodal (2 * m)).eval t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (integral_intNodal_nonneg_of_even' hpe hx0)
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, (intNodal (2 * m)).eval s :=
    integral_nonneg hx0 fun t ht => integral_intNodal_nonneg_of_even' hpe ht.1
  linarith

/-- **$K_n < 0$ for odd $n$.** Let $n$ be odd. Then $K_n = \int_0^n \pi_{n+1}(t) \, dt < 0$. Theorem
9.2 and (9.20) of [quarteroni2000numerical] state this sign without proof.

Write $n = p + 1$ with $p$ even. Integration by parts gives $K_n = -\int_0^{p+1} W_p$ with
$W_p(x) = \int_0^x \pi_{p+1} \ge 0$, and $W_p$ is positive at $p + 1/2$. -/
theorem newtonCotesK_neg (hn : Odd n) : newtonCotesK n < 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hpe : Even (2 * m) := even_two_mul m
  have hcast : ((2 * m + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [newtonCotesK, hcast, integral_intNodal_succ_eq (2 * m) 0, sub_self, zero_mul, zero_sub,
    neg_lt_zero]
  have hWc : Continuous fun y : ℝ => ∫ s in (0 : ℝ)..y, (intNodal (2 * m)).eval s :=
    continuous_iff_continuousAt.2 fun y =>
      (((Polynomial.continuous _).integral_hasStrictDerivAt 0 y).hasDerivAt).continuousAt
  refine integral_pos_of_continuousOn_of_nonneg (by positivity) hWc.continuousOn
    (fun t ht => integral_intNodal_nonneg_of_even' hpe ht.1) (c := ((2 * m : ℕ) : ℝ) + 1 / 2)
    ⟨by positivity, by linarith⟩ ?_
  exact integral_intNodal_pos_of_even_of_lt hpe (by linarith)

/-- For even $n$, $\int_{-1}^{n+1} \pi_{n+1} = 0$: the nodal polynomial is odd about $n/2$, which is
also the midpoint of the interval $[-1, n + 1]$ of the open rules. -/
theorem integral_intNodal_neg_one_eq_zero_of_even (hn : Even n) :
    (∫ t in (-1 : ℝ)..((n : ℝ) + 1), (intNodal n).eval t) = 0 := by
  have h := integral_intNodal_sub_eq hn ((n : ℝ) + 1)
  rw [show (n : ℝ) - ((n : ℝ) + 1) = -1 by ring] at h
  have hsym : (∫ t in (-1 : ℝ)..(0 : ℝ), (intNodal n).eval t)
      = -∫ t in (0 : ℝ)..(-1 : ℝ), (intNodal n).eval t := integral_symm _ _
  have hsplit := integral_add_adjacent_intervals (intervalIntegrable_intNodal n (-1) 0)
    (intervalIntegrable_intNodal n 0 ((n : ℝ) + 1))
  rw [← hsplit, hsym, h]
  ring

/-- **The sign of $\tilde W$ on the interval of the open rules.** For every $n \in \mathbb{N}$ and
$x \in [-1, n + 1]$,
$$(-1)^{n+1} \tilde W(x) \ge 0, \qquad \tilde W(x) = \int_{-1}^x \pi_{n+1}(t) \, dt.$$
So $\tilde W \le 0$ for even $n$ and $\tilde W \ge 0$ for odd $n$.

The proof is an induction on $n$ through the recursion for the primitive of the nodal
polynomial. On $[-1, n + 1]$, the two terms of the recursion have the sign opposite to that of
the previous $\tilde W$. The last panel $[n + 1, n + 2]$ is handled by the positivity of
$\pi_{n+2}$ beyond its last node when $n + 1$ is odd, and by
`Quadrature.integral_intNodal_neg_one_eq_zero_of_even` when $n + 1$ is even. -/
theorem integral_intNodal_neg_one_mul_nonneg :
    ∀ (n : ℕ) (x : ℝ), -1 ≤ x → x ≤ (n : ℝ) + 1 →
      0 ≤ (-1) ^ (n + 1) * ∫ t in (-1 : ℝ)..x, (intNodal n).eval t := by
  intro n
  induction n with
  | zero =>
    intro x hx1 hx2
    have hval : (∫ t in (-1 : ℝ)..x, (intNodal 0).eval t) = (x ^ 2 - 1) / 2 := by
      rw [integral_congr (g := fun t : ℝ => t) fun t _ => by
        simp [intNodal_eval], integral_id]
      norm_num
    rw [hval]
    push_cast at hx2
    nlinarith
  | succ p ih =>
    have hmain : ∀ x : ℝ, -1 ≤ x → x ≤ (p : ℝ) + 1 →
        0 ≤ (-1) ^ (p + 2) * ∫ t in (-1 : ℝ)..x, (intNodal (p + 1)).eval t := by
      intro x hx1 hx2
      rw [integral_intNodal_succ_eq p (-1) x]
      have hterm1 : 0 ≤ (-1 : ℝ) ^ (p + 2) *
          ((x - ((p : ℝ) + 1)) * ∫ t in (-1 : ℝ)..x, (intNodal p).eval t) := by
        have h := ih x hx1 hx2
        have hrw : (-1 : ℝ) ^ (p + 2) *
            ((x - ((p : ℝ) + 1)) * ∫ t in (-1 : ℝ)..x, (intNodal p).eval t)
            = (((p : ℝ) + 1) - x) *
              ((-1) ^ (p + 1) * ∫ t in (-1 : ℝ)..x, (intNodal p).eval t) := by
          rw [pow_succ]; ring
        rw [hrw]
        exact mul_nonneg (by linarith) h
      have hterm2 : 0 ≤ (-1 : ℝ) ^ (p + 2) *
          (-∫ t in (-1 : ℝ)..x, ∫ s in (-1 : ℝ)..t, (intNodal p).eval s) := by
        have hrw : (-1 : ℝ) ^ (p + 2) *
            (-∫ t in (-1 : ℝ)..x, ∫ s in (-1 : ℝ)..t, (intNodal p).eval s)
            = ∫ t in (-1 : ℝ)..x, (-1) ^ (p + 1) * ∫ s in (-1 : ℝ)..t, (intNodal p).eval s := by
          rw [integral_const_mul, pow_succ]; ring
        rw [hrw]
        exact integral_nonneg hx1 fun t ht => ih t ht.1 (by linarith [ht.2])
      linarith
    intro x hx1 hx2
    rcases le_or_gt x ((p : ℝ) + 1) with hx | hx
    · exact hmain x hx1 hx
    · have hcast : (((p + 1 : ℕ) : ℝ)) = (p : ℝ) + 1 := by push_cast; ring
      push_cast at hx2
      rcases Nat.even_or_odd (p + 1) with hpe | hpo
      · have hzero := integral_intNodal_neg_one_eq_zero_of_even hpe
        rw [hcast] at hzero
        have hsplit2 := integral_add_adjacent_intervals
          (intervalIntegrable_intNodal (p + 1) (-1) x)
          (intervalIntegrable_intNodal (p + 1) x ((p : ℝ) + 1 + 1))
        have htail : 0 ≤ ∫ t in x..((p : ℝ) + 1 + 1), (intNodal (p + 1)).eval t := by
          refine integral_nonneg (by linarith) fun t ht => ?_
          rcases eq_or_lt_of_le (le_trans hx.le ht.1) with heq | hlt
          · rw [← heq, ← hcast, intNodal_eval_natCast le_rfl]
          · exact (intNodal_eval_pos_of_lt (by rwa [hcast])).le
        have hev : (-1 : ℝ) ^ (p + 1 + 1) = -1 := hpe.add_one.neg_one_pow
        rw [hev, neg_one_mul, neg_nonneg]
        linarith
      · have hhead := hmain ((p : ℝ) + 1) (by linarith) le_rfl
        have hsplit := integral_add_adjacent_intervals
          (intervalIntegrable_intNodal (p + 1) (-1) ((p : ℝ) + 1))
          (intervalIntegrable_intNodal (p + 1) ((p : ℝ) + 1) x)
        have htail : 0 ≤ ∫ t in ((p : ℝ) + 1)..x, (intNodal (p + 1)).eval t := by
          refine integral_nonneg hx.le fun t ht => ?_
          rcases eq_or_lt_of_le ht.1 with heq | hlt
          · rw [← heq, ← hcast, intNodal_eval_natCast le_rfl]
          · exact (intNodal_eval_pos_of_lt (by rwa [hcast])).le
        have hsign : (0 : ℝ) ≤ (-1) ^ (p + 1 + 1) := by
          rcases Nat.even_or_odd p with h | h
          · rw [(h.add_one.add_one).neg_one_pow]; norm_num
          · exact absurd h.add_one (Nat.not_even_iff_odd.2 hpo)
        rw [← hsplit, mul_add]
        exact add_nonneg hhead (mul_nonneg hsign htail)

/-- **$\tilde M_n > 0$ for even $n$.** Let $n$ be even. Then $\tilde M_n = \int_{-1}^{n+1} t \,
\pi_{n+1}(t) \, dt > 0$. Theorem 9.2 and (9.19) of [quarteroni2000numerical] state this sign
without proof.

Integration by parts gives $\tilde M_n = -\int_{-1}^{n+1} \tilde W$, because $\tilde W(-1) = 0$
and $\tilde W(n + 1) = 0$ (`Quadrature.integral_intNodal_neg_one_eq_zero_of_even`). Then
$\tilde W \le 0$ by `Quadrature.integral_intNodal_neg_one_mul_nonneg`, strictly on the first
panel. -/
theorem openNewtonCotesM_pos (hn : Even n) : 0 < openNewtonCotesM n := by
  set W : ℝ → ℝ := fun y => ∫ s in (-1 : ℝ)..y, (intNodal n).eval s with hW
  have hWd : ∀ t : ℝ, HasDerivAt W ((intNodal n).eval t) t := fun t =>
    ((Polynomial.continuous _).integral_hasStrictDerivAt (-1) t).hasDerivAt
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun y => (hWd y).continuousAt
  have hparts := integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := (n : ℝ) + 1)
    (u := fun t => t) (u' := fun _ => (1 : ℝ)) (v := W) (v' := fun t => (intNodal n).eval t)
    (fun t _ => hasDerivAt_id' t) (fun t _ => hWd t) intervalIntegrable_const
    (intervalIntegrable_intNodal n _ _)
  have hWtop : W ((n : ℝ) + 1) = 0 := integral_intNodal_neg_one_eq_zero_of_even hn
  have hWbot : W (-1) = 0 := by simp [hW]
  have hWnonpos : ∀ t ∈ Icc (-1 : ℝ) ((n : ℝ) + 1), 0 ≤ -W t := by
    intro t ht
    have h := integral_intNodal_neg_one_mul_nonneg n t ht.1 ht.2
    rw [hn.add_one.neg_one_pow, neg_one_mul] at h
    simpa [hW] using h
  have hneg : 0 < -W (-(1 / 2) : ℝ) := by
    have h := intervalIntegral_pos_of_pos_on (f := fun t => -(intNodal n).eval t)
      (intervalIntegrable_intNodal n (-1) (-(1 / 2))).neg
      (fun t ht => by
        have h2 := intNodal_eval_mul_neg_one_pow_pos_of_neg (n := n) (t := t)
          (by linarith [ht.2])
        rw [hn.add_one.neg_one_pow] at h2
        linarith)
      (by norm_num)
    rw [integral_neg] at h
    simpa [hW] using h
  have hpos : 0 < ∫ t in (-1 : ℝ)..((n : ℝ) + 1), -W t :=
    integral_pos_of_continuousOn_of_nonneg (by linarith) hWc.neg.continuousOn hWnonpos
      (c := -(1 / 2)) ⟨by norm_num, by linarith⟩ hneg
  rw [integral_neg] at hpos
  have hone : (∫ x in (-1 : ℝ)..((n : ℝ) + 1), 1 * W x)
      = ∫ x in (-1 : ℝ)..((n : ℝ) + 1), W x := integral_congr fun x _ => one_mul _
  rw [openNewtonCotesM, hparts, hWtop, hWbot, hone]
  linarith

/-- **$\tilde K_n > 0$ for odd $n$.** Let $n$ be odd. Then $\tilde K_n = \int_{-1}^{n+1}
\pi_{n+1}(t) \, dt > 0$. This is the sign fact of Theorem 9.2 and (9.20) of
[quarteroni2000numerical] for the open rules.

The integral over $[-1, n]$ is nonnegative by `Quadrature.integral_intNodal_neg_one_mul_nonneg`,
and the last panel $[n, n + 1]$ contributes a positive amount, because $\pi_{n+1} > 0$ beyond
its last node. -/
theorem openNewtonCotesK_pos (hn : Odd n) : 0 < openNewtonCotesK n := by
  have hhead : 0 ≤ ∫ t in (-1 : ℝ)..(n : ℝ), (intNodal n).eval t := by
    have h := integral_intNodal_neg_one_mul_nonneg n (n : ℝ) (by linarith) (by linarith)
    rwa [hn.add_one.neg_one_pow, one_mul] at h
  have htail : 0 < ∫ t in (n : ℝ)..((n : ℝ) + 1), (intNodal n).eval t :=
    intervalIntegral_pos_of_pos_on (intervalIntegrable_intNodal n _ _)
      (fun t ht => intNodal_eval_pos_of_lt ht.1) (by linarith)
  have hsplit := integral_add_adjacent_intervals (intervalIntegrable_intNodal n (-1) (n : ℝ))
    (intervalIntegrable_intNodal n (n : ℝ) ((n : ℝ) + 1))
  rw [openNewtonCotesK, ← hsplit]
  linarith

end Sign

/-! ### The error of the closed rules with even $n$ -/

section Error

variable {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}

/-- Every continuous function $\psi : \mathbb{R} \to \mathbb{R}$ is the $k$-th derivative of a
function of class $C^k$: there is $g \in C^k(\mathbb{R})$ with $g^{(k)} = \psi$. The function
$g$ is a $k$-fold primitive of $\psi$. -/
theorem exists_contDiff_iteratedDeriv_eq (k : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ k g ∧ iteratedDeriv k g = ψ := by
  induction k with
  | zero => exact ⟨ψ, contDiff_zero.2 hψ, iteratedDeriv_zero⟩
  | succ k ih =>
    obtain ⟨g, hg, hgψ⟩ := ih
    have hgc : Continuous g := hg.continuous
    refine ⟨fun x => ∫ t in (0 : ℝ)..x, g t, ?_, ?_⟩
    · have hd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, g t) (g x) x := fun x =>
        (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
      have hderiv : deriv (fun x => ∫ t in (0 : ℝ)..x, g t) = g := funext fun x => (hd x).deriv
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_deriv, hderiv]
      exact ⟨fun x => (hd x).differentiableAt, fun h => absurd h (WithTop.natCast_ne_top k), hg⟩
    · rw [iteratedDeriv_succ']
      have hderiv : deriv (fun x => ∫ t in (0 : ℝ)..x, g t) = g := funext fun x =>
        ((hgc.integral_hasStrictDerivAt 0 x).hasDerivAt).deriv
      rw [hderiv, hgψ]

/-- For $n \ge 1$ and $a < b$, the equality $a + j(b - a)/n = a + k(b - a)/n$ of two nodes with
natural indices $j, k$ implies $j = k$. -/
private theorem node_injective (hn : 0 < n) (hab : a < b) {j k : ℕ}
    (h : a + j * ((b - a) / n) = a + k * ((b - a) / n)) : j = k := by
  have hpos : (b - a) / n ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hpos (by linarith : (j : ℝ) * ((b - a) / n) = k * ((b - a) / n))

/-- **The sign of the integral of an interpolation error.** Let $a < b$ and let $x_0, x_1, \dots$ be
an injective sequence of real numbers with $x_0, \dots, x_n \in [a, b]$. Let
$\omega(t) = \prod_{j=0}^n (t - x_j)$ and $W(t) = \int_a^t \omega$, and let
$\sigma \in \mathbb{R}$ with $W(b) = 0$ and $\sigma W(t) \ge 0$ for all $t \in [a, b]$. Let
$f \in C^{n+2}(\mathbb{R})$ with $f^{(n+2)} \ge 0$ everywhere, and let $\Pi_n f$ be the Lagrange
interpolant of $f$ at $x_0, \dots, x_n$. Then
$$\sigma \int_a^b (f - \Pi_n f) \le 0.$$

This is Steffensen's divided-difference argument. Write $f - \Pi_n f = \phi \, \omega$ with
$\phi(x) = f[x_0, \dots, x_n, x]$, made $C^1$ across the nodes as an iterated `dslope`.
Integration by parts against $W$, which vanishes at both endpoints, gives
$\int_a^b (f - \Pi_n f) = -\int_a^b \phi' W$. The derivative
$\phi'(x) = f[x_0, \dots, x_n, x, x]$ is the leading coefficient of a Hermite interpolant of
$f$, hence a value of $f^{(n+2)}/(n + 2)!$ by Rolle's theorem with multiplicities. The theorem
is the common core of `Quadrature.sub_closedNewtonCotes_nonpos_of_even` ($\sigma = 1$) and
`Quadrature.sub_openNewtonCotes_nonneg_of_even` ($\sigma = -1$). -/
theorem mul_integral_sub_interpolate_nonpos (hab : a < b)
    (hf : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f) (hf' : ∀ t, 0 ≤ iteratedDeriv (n + 2) f t)
    {x : ℕ → ℝ} (hx : Function.Injective x) (hxmem : ∀ k ≤ n, x k ∈ Icc a b) {σ : ℝ}
    (hWb : ∫ s in a..b, ∏ j ∈ Finset.range (n + 1), (s - x j) = 0)
    (hWσ : ∀ t ∈ Icc a b, 0 ≤ σ * ∫ s in a..t, ∏ j ∈ Finset.range (n + 1), (s - x j)) :
    σ * ∫ t in a..b, (f t - (Lagrange.interpolate Finset.univ (fun i : Fin (n + 1) => x i)
      fun i => f (x i)).eval t) ≤ 0 := by
  classical
  set v : Fin (n + 1) → ℝ := fun i => x i with hvdef
  have hv : Function.Injective v := fun i j hij => Fin.ext (hx hij)
  set P : ℝ[X] := Lagrange.interpolate Finset.univ v fun i => f (v i) with hP
  set g₀ : ℝ → ℝ := fun t => f t - P.eval t with hg₀
  have hg₀node : ∀ k ≤ n, g₀ (x k) = 0 := by
    intro k hk
    have : x k = v ⟨k, Nat.lt_succ_of_le hk⟩ := rfl
    simp only [hg₀, this, hP, Lagrange.eval_interpolate_at_node _ hv.injOn (Finset.mem_univ _),
      sub_self]
  -- the divided difference `f[x_0, …, x_n, ·]`, smooth across the nodes as an iterated `dslope`
  let G : ℕ → ℝ → ℝ := fun k => Nat.rec g₀ (fun k Gk => dslope Gk (x k)) k
  have hGsucc : ∀ k, G (k + 1) = dslope (G k) (x k) := fun k => rfl
  have hGsmooth : ∀ k ≤ n + 1, ContDiff ℝ ((n + 2 - k : ℕ) : WithTop ℕ∞) (G k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact hf.sub (contDiff_eval P _)
    | succ k ih =>
      intro hk
      have e : n + 2 - k = (n + 2 - (k + 1)) + 1 := by omega
      have := ih (by omega)
      rw [e] at this
      rw [hGsucc]
      exact this.dslope (x k)
  have hGeq : ∀ k ≤ n + 1, ∀ t, (∀ j < k, t ≠ x j) →
      G k t = g₀ t / ∏ j ∈ Finset.range k, (t - x j) := by
    intro k
    induction k with
    | zero => intro _ t _; change g₀ t = _; simp
    | succ k ih =>
      intro hk t ht
      have hGk0 : G k (x k) = 0 := by
        rw [ih (by omega) (x k) fun j hj hjk => absurd (hx hjk) (by omega)]
        rw [hg₀node k (by omega), zero_div]
      rw [hGsucc, dslope_of_ne _ (ht k (Nat.lt_succ_self k)), slope_def_field, hGk0, sub_zero,
        ih (by omega) t fun j hj => ht j (Nat.lt_succ_of_lt hj), Finset.prod_range_succ, div_div]
  set φ : ℝ → ℝ := G (n + 1) with hφ
  have hφC1 : ContDiff ℝ 1 φ := by
    have := hGsmooth (n + 1) le_rfl
    rwa [show n + 2 - (n + 1) = 1 by omega] at this
  set D : ℝ → ℝ := deriv φ with hD
  have hφD : ∀ t, HasDerivAt φ (D t) t := fun t =>
    (hφC1.differentiable one_ne_zero t).hasDerivAt
  have hDc : Continuous D := hφC1.continuous_deriv le_rfl
  -- the nodal polynomial and its primitive `W`
  set ω : ℝ → ℝ := fun t => ∏ j ∈ Finset.range (n + 1), (t - x j) with hω
  have hωc : Continuous ω := by fun_prop
  have hφω : ∀ t, g₀ t = φ t * ω t := by
    intro t
    by_cases hnode : ∃ j < n + 1, t = x j
    · obtain ⟨j, hj, rfl⟩ := hnode
      rw [hg₀node j (by omega), hω]
      simp only
      rw [Finset.prod_eq_zero (Finset.mem_range.2 hj) (sub_self _), mul_zero]
    · push Not at hnode
      have hne : ω t ≠ 0 := by
        simp only [hω]
        exact Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (hnode j (Finset.mem_range.1 hj))
      rw [hφ, hGeq (n + 1) le_rfl t hnode]
      simp only [hω] at hne ⊢
      rw [div_mul_cancel₀ _ hne]
  set W : ℝ → ℝ := fun t => ∫ s in a..t, ω s with hW
  have hWd : ∀ t, HasDerivAt W (ω t) t := fun t =>
    (hωc.integral_hasStrictDerivAt a t).hasDerivAt
  have hWa : W a = 0 := by simp [hW]
  -- integration by parts
  have hparts := integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := φ) (u' := D) (v := W)
    (v' := ω) (fun t _ => hφD t) (fun t _ => hWd t) (hDc.intervalIntegrable _ _)
    (hωc.intervalIntegrable _ _)
  -- `φ' ≥ 0` away from the nodes: it is a Hermite coefficient, a value of `f^{(n+2)}/(n+2)!`
  have hDnn : ∀ t ∈ Ioo a b, t ∉ Set.range v → 0 ≤ D t := by
    intro t ht htv
    have hopen : IsOpen (Set.range v)ᶜ := (Set.finite_range v).isClosed.isOpen_compl
    have hφloc : φ =ᶠ[𝓝 t] fun y => DividedDifference.newton f (Fin.snoc v y) := by
      filter_upwards [hopen.mem_nhds htv] with y hy
      have hy' : Function.Injective (Fin.snoc v y : Fin (n + 2) → ℝ) :=
        Fin.snoc_injective_iff.2 ⟨hv, hy⟩
      rw [DividedDifference.eval_interpolate_snoc_sub f hy', hφ, hGeq (n + 1) le_rfl y
        fun j hj hyj => hy ⟨⟨j, hj⟩, hyj.symm⟩]
      congr 1
      exact (Fin.prod_univ_eq_prod_range (fun j => y - x j) (n + 1)).symm
    have hdiff : DifferentiableAt ℝ f t :=
      hf.differentiable (by exact_mod_cast Nat.succ_ne_zero (n + 1)) t
    have hnd := DividedDifference.hasDerivAt_newton_snoc hv htv hdiff
    have hDt : D t = (Hermite.interpolate (Fin.snoc v t) (Fin.snoc (fun _ => 0) 1) f).coeff
        (n + 2) := (hφD t).unique (hnd.congr_of_eventuallyEq hφloc)
    -- Rolle with multiplicities for `f - H`
    set w : Fin (n + 2) → ℝ := Fin.snoc v t with hw
    set μ : Fin (n + 2) → ℕ := Fin.snoc (fun _ => 0) 1 with hμ
    set H : ℝ[X] := Hermite.interpolate w μ f with hH
    have hwinj : Function.Injective w := Fin.snoc_injective_iff.2 ⟨hv, htv⟩
    have hwmem : ∀ i, w i ∈ Icc a b := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [hw, Fin.snoc_last]
        exact Ioo_subset_Icc_self ht
      · simp only [hw, Fin.snoc_castSucc]
        exact hxmem j (Nat.lt_succ_iff.1 j.2)
    have hμsum : ∑ i, (μ i + 1) = n + 1 + 2 := by
      rw [Fin.sum_univ_castSucc]
      simp [hμ, Fin.snoc_castSucc, Fin.snoc_last]
    have hHdeg : H.natDegree ≤ n + 2 := by
      have := Hermite.degree_interpolate_lt hwinj μ f
      rw [hμsum] at this
      exact natDegree_le_of_degree_le (Order.le_of_lt_succ (by exact_mod_cast this))
    set g : ℝ → ℝ := f - fun y => H.eval y with hg
    have hgC : ContDiff ℝ ((n + 1 + 1 : ℕ) : WithTop ℕ∞) g := hf.sub (contDiff_eval H _)
    have hzero : ∀ i, ∀ j ≤ μ i, iteratedDeriv j g (w i) = 0 := by
      intro i j hj
      have hj2 : j ≤ n + 2 := by
        have : μ i ≤ 1 := by
          refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [hμ, Fin.snoc_last, Fin.snoc_castSucc]
        omega
      rw [hg, iteratedDeriv_sub (hf.contDiffAt.of_le (by exact_mod_cast hj2))
        (contDiff_eval H _).contDiffAt]
      simp only [Polynomial.iteratedDeriv_eval]
      rw [Hermite.eval_iterate_derivative_interpolate hwinj i hj, sub_self]
    obtain ⟨ξ, hξ, hξ0⟩ := Hermite.exists_iteratedDeriv_eq_zero (N := n + 1) hgC hwinj hwmem
      hμsum hzero
    rw [hg, iteratedDeriv_sub hf.contDiffAt (contDiff_eval H _).contDiffAt] at hξ0
    simp only [Polynomial.iteratedDeriv_eval,
      Polynomial.iterate_derivative_eq_C_of_natDegree_le hHdeg, eval_C] at hξ0
    rw [hDt]
    have hfac : (0 : ℝ) < (n + 2).factorial := by positivity
    have := hf' ξ
    exact (mul_nonneg_iff_of_pos_left hfac).1 (by linarith)
  have hWb' : W b = 0 := hWb
  -- hence `σ ∫ φ' W ≥ 0`, and the error is `-∫ φ' W`
  have hint : 0 ≤ σ * ∫ t in a..b, D t * W t := by
    rw [← integral_const_mul]
    refine integral_nonneg_of_ae_restrict hab.le ?_
    have hfinset : ((({a, b} : Set ℝ) ∪ Set.range v)).Finite :=
      ((Set.finite_singleton b).insert a).union (Set.finite_range v)
    have hfin : ∀ᵐ t ∂volume, t ∉ (({a, b} : Set ℝ) ∪ Set.range v) :=
      hfinset.countable.ae_notMem volume
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
      MeasureTheory.ae_restrict_of_ae hfin] with t ht htv
    have hta : t ≠ a := fun he => htv (Or.inl (by simp [he]))
    have htb : t ≠ b := fun he => htv (Or.inl (by simp [he]))
    have htv' : t ∉ Set.range v := fun hr => htv (Or.inr hr)
    have hDt := hDnn t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩ htv'
    have hWt : 0 ≤ σ * W t := hWσ t ht
    exact (mul_nonneg hDt hWt).trans_eq (by ring)
  change σ * ∫ t in a..b, g₀ t ≤ 0
  rw [integral_congr fun t _ => hφω t, hparts, hWa, hWb']
  nlinarith [hint]

/-- **The sign of the error of the closed rule with even $n$.** Let $n \ge 1$ be even, let $a < b$,
and let $f \in C^{n+2}(\mathbb{R})$ with $f^{(n+2)} \ge 0$ everywhere. Then
$$\int_a^b f - I_n(f) \le 0.$$
This is the sign half of the error formula.

The proof is `Quadrature.mul_integral_sub_interpolate_nonpos` with $\sigma = 1$; the hypothesis
$W \ge 0$ comes from `Quadrature.integral_intNodal_nonneg_of_even`. -/
theorem sub_closedNewtonCotes_nonpos_of_even (hn : Even n) (hn0 : 0 < n) (hab : a < b)
    (hf : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f) (hf' : ∀ t, 0 ≤ iteratedDeriv (n + 2) f t) :
    (∫ t in a..b, f t) - closedNewtonCotes n f a b ≤ 0 := by
  classical
  set h : ℝ := (b - a) / n with hh
  have hpos : 0 < h := by rw [hh]; positivity
  have hnh : (n : ℝ) * h = b - a := by rw [hh]; field_simp
  set x : ℕ → ℝ := fun k => a + k * h with hxdef
  have hx : Function.Injective x := fun j k hjk => node_injective hn0 hab hjk
  have hxmem : ∀ k ≤ n, x k ∈ Icc a b := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    refine ⟨by simp only [hxdef]; nlinarith, ?_⟩
    simp only [hxdef]
    have : (k : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right hk' hpos.le
    linarith
  -- the error is the integral of `f - Π_n f`
  have hE : (∫ t in a..b, f t) - closedNewtonCotes n f a b
      = ∫ t in a..b, (f t - (Lagrange.interpolate Finset.univ (fun i : Fin (n + 1) => x i)
          fun i => f (x i)).eval t) := by
    have hNC : closedNewtonCotes n f a b = ∫ t in a..b,
        (Lagrange.interpolate Finset.univ (fun i : Fin (n + 1) => x i) fun i => f (x i)).eval t :=
      (closedNewtonCotes_eq_sum_integral_basis hn0 hab f).trans
        (integral_eval_interpolate _ _ a b).symm
    rw [hNC, ← integral_sub ((hf.continuous).intervalIntegrable _ _)
      ((Polynomial.continuous _).intervalIntegrable _ _)]
  -- the nodal polynomial and its primitive `W`
  set ω : ℝ → ℝ := fun t => ∏ j ∈ Finset.range (n + 1), (t - x j) with hω
  set W : ℝ → ℝ := fun t => ∫ s in a..t, ω s with hW
  -- `W` is the scaled reference primitive `h^{n+2} ∫_0^{(t - a)/h} π_{n+1}`
  have hωπ : ∀ s : ℝ, ω (h * s + a) = h ^ (n + 1) * (intNodal n).eval s := by
    intro s
    simp only [hω, hxdef, intNodal_eval_eq_prod_range]
    have e : ∀ j ∈ Finset.range (n + 1), h * s + a - (a + j * h) = h * (s - j) := fun j _ => by
      ring
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hWval : ∀ t, W t = h ^ (n + 2) * ∫ s in (0 : ℝ)..((t - a) / h), (intNodal n).eval s := by
    intro t
    have hcov := integral_comp_mul_add (fun s => ω s) (a := 0) (b := (t - a) / h) hpos.ne' a
    simp only [mul_zero, zero_add, smul_eq_mul] at hcov
    rw [mul_div_cancel₀ _ hpos.ne', sub_add_cancel] at hcov
    have hI : (∫ s in (0 : ℝ)..((t - a) / h), ω (h * s + a))
        = h ^ (n + 1) * ∫ s in (0 : ℝ)..((t - a) / h), (intNodal n).eval s := by
      rw [← integral_const_mul]
      exact integral_congr fun s _ => hωπ s
    rw [hI] at hcov
    calc W t = h * (h⁻¹ * W t) := by field_simp
      _ = h * (h ^ (n + 1) * ∫ s in (0 : ℝ)..((t - a) / h), (intNodal n).eval s) := by
          rw [← hcov]
      _ = _ := by ring
  have hWnn : ∀ t ∈ Icc a b, 0 ≤ W t := by
    intro t ht
    rw [hWval]
    refine mul_nonneg (by positivity) (integral_intNodal_nonneg_of_even hn ?_ ?_)
    · exact div_nonneg (by linarith [ht.1]) hpos.le
    · rw [div_le_iff₀ hpos]
      linarith [ht.2]
  have hWb : W b = 0 := by
    have hba : (b - a) / h = n := by
      have : b - a ≠ 0 := by linarith
      rw [hh]
      field_simp
    rw [hWval, hba]
    have := newtonCotesK_eq_zero_of_even hn
    rw [newtonCotesK] at this
    rw [this, mul_zero]
  have hgen := mul_integral_sub_interpolate_nonpos (σ := 1) hab hf hf' hx hxmem hWb
    fun t ht => by rw [one_mul]; exact hWnn t ht
  rw [hE]
  linarith

/-- For even $n \ge 1$ and $a < b$, the closed rule with the weights $h w_i$ at the nodes $a + ih$,
$h = (b - a)/n$, integrates every polynomial of degree at most $n + 1$ exactly; this is the form
of exactness that Peano's theorem takes as a hypothesis. -/
private theorem closedNewtonCotes_exact_aux (hn : Even n) (hn0 : 0 < n) (hab : a < b) :
    ∀ p : ℝ[X], p.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) →
      (∫ t in a..b, p.eval t) = ∑ i : Fin (n + 1),
        (b - a) / n * newtonCotesWeight n i * p.eval (a + i * ((b - a) / n)) := by
  intro p hp
  rw [integral_eq_closedNewtonCotes_of_even hn hn0 hab (by exact_mod_cast hp), closedNewtonCotes,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Peano kernel of the closed rule with even $n$ has constant sign** (Steffensen). Let
$n \ge 1$ be even, let $a < b$, $h = (b - a)/n$, and let $K_{n+1}$ be the Peano kernel of order
$n + 1$ on $[a, b]$ of the rule with the weights $h w_i$ at the nodes $a + ih$. Then
$K_{n+1}(t) \le 0$ for every $t \in [a, b]$.

The kernel is `Quadrature.peanoKernel`. Suppose that $K_{n+1}(t_0) > 0$ at an interior point.
For a $C^{n+2}$ integrand whose derivative $f^{(n+2)}$ is a bump concentrated where
$K_{n+1} > 0$, Peano's theorem gives a positive error, while
`Quadrature.sub_closedNewtonCotes_nonpos_of_even` gives a nonpositive one. The endpoints follow
by continuity. -/
theorem peanoKernel_closedNewtonCotes_nonpos_of_even (hn : Even n) (hn0 : 0 < n) (hab : a < b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    peanoKernel a b (fun i : Fin (n + 1) => (b - a) / n * newtonCotesWeight n i)
      (fun i : Fin (n + 1) => a + i * ((b - a) / n)) (n + 1) t ≤ 0 := by
  set w' : Fin (n + 1) → ℝ := fun i => (b - a) / n * newtonCotesWeight n i with hw'
  set z : Fin (n + 1) → ℝ := fun i => a + i * ((b - a) / n) with hz
  set K : ℝ → ℝ := peanoKernel a b w' z (n + 1) with hK
  have hKc : ContinuousOn K (Icc a b) := continuousOn_peanoKernel w' z (by omega)
  have hzmem : ∀ i, z i ∈ Icc a b := fun i => closedNewtonCotes_node_mem hn0 hab.le i
  have hexact := closedNewtonCotes_exact_aux hn hn0 hab
  -- the interior
  have hIoo : ∀ t ∈ Ioo a b, K t ≤ 0 := by
    intro t ht
    by_contra hpos
    push Not at hpos
    have hcont : ContinuousAt K t := hKc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ s, |s - t| < r → 0 < K s := by
      obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hpos))
      exact ⟨r, hr, fun s hs => h (by rwa [Real.dist_eq])⟩
    let ψ : ContDiffBump t := ⟨r / 2, r, by positivity, by linarith⟩
    obtain ⟨g, hg, hgψ⟩ := exists_contDiff_iteratedDeriv_eq (n + 2) ψ.continuous
    -- Peano's theorem for `g`
    have hF : ∀ k ≤ n + 1, ∀ s ∈ Icc a b,
        HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g s) s := by
      intro k hk s _
      have hd := hg.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < n + 2))
      rw [iteratedDeriv_succ]
      exact (hd s).hasDerivAt
    have hc : ContinuousOn (iteratedDeriv (n + 1 + 1) g) (Icc a b) := by
      rw [hgψ]
      exact ψ.continuous.continuousOn
    have hpeano := error_eq_integral_peanoKernel (F := fun k => iteratedDeriv k g) (m := n + 1)
      hab.le hzmem hF hc hexact
    simp only [iteratedDeriv_zero, hgψ] at hpeano
    have hNC : ∑ i, w' i * g (z i) = closedNewtonCotes n g a b := by
      rw [closedNewtonCotes, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hw', hz]; ring
    rw [hNC] at hpeano
    -- the kernel integral against the bump is positive
    have hprod : ∀ s ∈ Icc a b, 0 ≤ K s * ψ s := by
      intro s _
      by_cases hs : |s - t| < r
      · exact mul_nonneg (hball s hs).le ψ.nonneg
      · rw [ψ.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 hs), mul_zero]
    have hpos' : 0 < ∫ s in a..b, K s * ψ s :=
      integral_pos_of_continuousOn_of_nonneg hab (hKc.mul ψ.continuous.continuousOn) hprod ht
        (mul_pos hpos (ψ.pos_of_mem_ball (Metric.mem_ball_self hr)))
    -- but the error is nonpositive
    have hnonpos := sub_closedNewtonCotes_nonpos_of_even hn hn0 hab hg fun s => by
      rw [hgψ]; exact ψ.nonneg
    rw [hpeano] at hnonpos
    exact absurd hpos' (not_lt.2 hnonpos)
  -- the endpoints, by continuity
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · rw [← hta]
    have hlim : Tendsto K (𝓝[Ioo a b] a) (𝓝 (K a)) :=
      (hKc a (left_mem_Icc.2 hab.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have := left_nhdsWithin_Ioo_neBot hab
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hIoo)
  rcases eq_or_lt_of_le ht.2 with htb | htb
  · rw [htb]
    have hlim : Tendsto K (𝓝[Ioo a b] b) (𝓝 (K b)) :=
      (hKc b (right_mem_Icc.2 hab.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have := right_nhdsWithin_Ioo_neBot hab
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hIoo)
  exact hIoo t ⟨hta, htb⟩

/-- **The integral of the Peano kernel of a rule exact to degree $n + 1$.** Let $a \le b$, let
$z_0, \dots, z_n \in [a, b]$ be nodes and $w_0, \dots, w_n$ weights such that
$\int_a^b p = \sum_i w_i p(z_i)$ for every polynomial $p$ of degree at most $n + 1$, and let
$\omega = \prod_i (X - z_i)$. Then the Peano kernel $K_{n+1}$ of order $n + 1$ of the rule
satisfies
$$\int_a^b K_{n+1} = \frac{1}{(n + 2)!} \int_a^b \omega(t)(t - b) \, dt.$$

The proof is Peano's theorem at $x^{n+2}/(n + 2)!$: the polynomial $x^{n+2} - \omega(x)(x - b)$
has degree at most $n + 1$, so the rule integrates it exactly, and $\omega$ vanishes at the
nodes. This is the common step of `Quadrature.integral_peanoKernel_closedNewtonCotes_of_even`
and `Quadrature.integral_peanoKernel_openNewtonCotes_of_even`. -/
theorem integral_peanoKernel_eq_integral_nodal_mul (hab : a ≤ b) {w z : Fin (n + 1) → ℝ}
    (hzmem : ∀ i, z i ∈ Icc a b)
    (hexact : ∀ p : ℝ[X], p.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) →
      (∫ t in a..b, p.eval t) = ∑ i, w i * p.eval (z i)) :
    (∫ t in a..b, peanoKernel a b w z (n + 1) t)
      = ((n + 1 + 1).factorial : ℝ)⁻¹ *
        ∫ t in a..b, (∏ i : Fin (n + 1), (X - C (z i))).eval t * (t - b) := by
  classical
  -- Peano's theorem at `q = x^{n+2}/(n+2)!`
  set c : ℝ := ((n + 1 + 1).factorial : ℝ)⁻¹ with hc
  set q : ℝ[X] := C c * X ^ (n + 1 + 1) with hq
  have hqnat : q.natDegree ≤ n + 1 + 1 := natDegree_C_mul_X_pow_le c (n + 1 + 1)
  set F : ℕ → ℝ → ℝ := fun k t => (derivative^[k] q).eval t with hF
  have hFd : ∀ k ≤ n + 1, ∀ t ∈ Icc a b, HasDerivAt (F k) (F (k + 1) t) t := by
    intro k _ t _
    have := (derivative^[k] q).hasDerivAt t
    simpa only [hF, Function.iterate_succ_apply'] using this
  have hFtop : F (n + 1 + 1) = fun _ => 1 := by
    funext t
    change (derivative^[n + 1 + 1] q).eval t = 1
    rw [Polynomial.iterate_derivative_eq_C_of_natDegree_le hqnat, eval_C, hq, coeff_C_mul,
      coeff_X_pow]
    simp only [ite_true, mul_one, hc]
    field_simp
  have hpeano := error_eq_integral_peanoKernel (F := F) (m := n + 1) hab hzmem hFd
    (by rw [hFtop]; exact continuousOn_const) hexact
  rw [hFtop] at hpeano
  simp only [mul_one] at hpeano
  rw [← hpeano]
  -- the error at `x^{n+2}`
  set ω : ℝ[X] := ∏ i : Fin (n + 1), (X - C (z i)) with hω
  have hωmonic : ω.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (z i)
  have hωnat : ω.natDegree = n + 1 := by
    rw [hω, natDegree_prod _ _ fun i _ => (monic_X_sub_C (z i)).ne_zero]
    simp
  have hωz : ∀ i, ω.eval (z i) = 0 := fun i => by
    rw [hω, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  set r : ℝ[X] := X ^ (n + 1 + 1) - ω * (X - C b) with hr
  have hrdeg : r.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
    have hmon : (ω * (X - C b)).Monic := hωmonic.mul (monic_X_sub_C b)
    have hdeg : (ω * (X - C b)).natDegree = n + 1 + 1 := by
      rw [natDegree_mul hωmonic.ne_zero (monic_X_sub_C b).ne_zero, hωnat, natDegree_X_sub_C]
    have h1 : (X ^ (n + 1 + 1) : ℝ[X]).degree = (ω * (X - C b)).degree := by
      rw [degree_X_pow, degree_eq_natDegree hmon.ne_zero, hdeg]
    have hlt := degree_sub_lt_left h1 (by simp) (by rw [leadingCoeff_X_pow, hmon.leadingCoeff])
    rw [degree_X_pow] at hlt
    exact Order.le_of_lt_succ (by exact_mod_cast hlt)
  have hsplit : ∀ t, F 0 t = c * (ω.eval t * (t - b) + r.eval t) := by
    intro t
    simp only [hF, Function.iterate_zero, id, hq, eval_mul, eval_C, eval_pow, eval_X, hr,
      eval_sub]
    ring
  have hrexact := hexact r hrdeg
  have hωint : IntervalIntegrable (fun t => ω.eval t * (t - b)) volume a b :=
    (by fun_prop : Continuous fun t => ω.eval t * (t - b)).intervalIntegrable _ _
  have hrint : IntervalIntegrable (fun t => r.eval t) volume a b :=
    (Polynomial.continuous _).intervalIntegrable _ _
  have hlhs : (∫ t in a..b, F 0 t) - ∑ i, w i * F 0 (z i)
      = c * ∫ t in a..b, ω.eval t * (t - b) := by
    have h1 : (∫ t in a..b, F 0 t)
        = c * ((∫ t in a..b, ω.eval t * (t - b)) + ∫ t in a..b, r.eval t) := by
      rw [← integral_add hωint hrint, ← integral_const_mul]
      exact integral_congr fun t _ => hsplit t
    have h2 : ∑ i, w i * F 0 (z i) = c * ∑ i, w i * r.eval (z i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hsplit, hωz]; ring
    rw [h1, h2, ← hrexact]
    ring
  exact hlhs

/-- **The integral of the Peano kernel of the closed rule with even $n$.** Let $n \ge 1$ be even,
let $a < b$ and $h = (b - a)/n$. Then the Peano kernel $K_{n+1}$ of order $n + 1$ of the closed
rule satisfies
$$\int_a^b K_{n+1} = \frac{M_n}{(n + 2)!} h^{n+3}.$$
This is the computation after (9.23) of [quarteroni2000numerical].

By `Quadrature.integral_peanoKernel_eq_integral_nodal_mul`, the integral is $\frac{1}{(n + 2)!}
\int_a^b \omega_{n+1}(x)(x - b) \, dx$, and the substitution $x = a + \tau h$, $t = n - \tau$
turns this into $h^{n+3} \int_0^n t \, \pi_{n+1}(t) \, dt / (n + 2)!$. -/
theorem integral_peanoKernel_closedNewtonCotes_of_even (hn : Even n) (hn0 : 0 < n) (hab : a < b) :
    (∫ t in a..b, peanoKernel a b (fun i : Fin (n + 1) => (b - a) / n * newtonCotesWeight n i)
        (fun i : Fin (n + 1) => a + i * ((b - a) / n)) (n + 1) t)
      = newtonCotesM n / (n + 2).factorial * ((b - a) / n) ^ (n + 3) := by
  classical
  set h : ℝ := (b - a) / n with hh
  have hpos : 0 < h := by rw [hh]; positivity
  have hnh : (n : ℝ) * h = b - a := by rw [hh]; field_simp
  set w' : Fin (n + 1) → ℝ := fun i => h * newtonCotesWeight n i with hw'
  set z : Fin (n + 1) → ℝ := fun i => a + i * h with hz
  have hzmem : ∀ i, z i ∈ Icc a b := fun i => closedNewtonCotes_node_mem hn0 hab.le i
  have hexact : ∀ p : ℝ[X], p.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) →
      (∫ t in a..b, p.eval t) = ∑ i, w' i * p.eval (z i) :=
    closedNewtonCotes_exact_aux hn hn0 hab
  rw [integral_peanoKernel_eq_integral_nodal_mul hab.le hzmem hexact]
  set c : ℝ := ((n + 1 + 1).factorial : ℝ)⁻¹ with hc
  set ω : ℝ[X] := ∏ i : Fin (n + 1), (X - C (z i)) with hω
  -- the substitution `x = a + τ h`, `t = n - τ`
  have hωπ : ∀ s : ℝ, ω.eval (h * s + a) = h ^ (n + 1) * (intNodal n).eval s := by
    intro s
    rw [hω, eval_prod, intNodal_eval]
    have e : ∀ i : Fin (n + 1), (X - C (z i)).eval (h * s + a) = h * (s - i) := fun i => by
      simp only [eval_sub, eval_X, eval_C, hz]; ring
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hcov := integral_comp_mul_add (fun t => ω.eval t * (t - b)) (a := 0) (b := n) hpos.ne' a
  simp only [mul_zero, zero_add, smul_eq_mul] at hcov
  rw [show h * n + a = b by linarith] at hcov
  have hI : (∫ s in (0 : ℝ)..n, ω.eval (h * s + a) * (h * s + a - b))
      = h ^ (n + 2) * ∫ s in (0 : ℝ)..n, (intNodal n).eval s * (s - n) := by
    rw [← integral_const_mul]
    refine integral_congr fun s _ => ?_
    rw [hωπ, show h * s + a - b = h * (s - n) by linarith]
    ring
  have hM : (∫ s in (0 : ℝ)..n, (intNodal n).eval s * (s - n)) = newtonCotesM n := by
    have h := integral_comp_sub_left (fun s => (intNodal n).eval s * (s - n)) (a := 0) (b := n)
      (n : ℝ)
    simp only [sub_self, sub_zero] at h
    rw [← h, newtonCotesM]
    refine integral_congr fun s _ => ?_
    rw [intNodal_comp_sub, hn.add_one.neg_one_pow]
    ring
  rw [hI, hM] at hcov
  have hint : (∫ t in a..b, ω.eval t * (t - b)) = h ^ (n + 3) * newtonCotesM n := by
    calc (∫ t in a..b, ω.eval t * (t - b)) = h * (h⁻¹ * ∫ t in a..b, ω.eval t * (t - b)) := by
          field_simp
      _ = h * (h ^ (n + 2) * newtonCotesM n) := by rw [← hcov]
      _ = _ := by ring
  rw [hint, hc]
  ring

/-- **The error of the closed Newton–Cotes rules with even $n$.** Let $n \ge 1$ be even, let
$a < b$, $h = (b - a)/n$, and let $f$ be of class $C^{n+2}$ on an open set $U \supseteq [a, b]$.
Then there is $\xi \in (a, b)$ with
$$\int_a^b f - I_n(f) = \frac{M_n}{(n + 2)!} h^{n+3} f^{(n+2)}(\xi),$$
where $M_n = \int_0^n t \, \pi_{n+1}(t) \, dt < 0$ (`Quadrature.newtonCotesM_neg`). This is
Theorem 9.2 and (9.19) of [quarteroni2000numerical].

The proof combines Peano's theorem at order $n + 1$ (the rule is exact to degree $n + 1$), the
constant sign of the kernel, its integral, and the weighted mean value theorem for integrals. -/
theorem exists_sub_closedNewtonCotes_eq_of_even (hn : Even n) (hn0 : 0 < n) (hab : a < b)
    {U : Set ℝ} (hU : IsOpen U) (hUab : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f U) :
    ∃ ξ ∈ Ioo a b, (∫ t in a..b, f t) - closedNewtonCotes n f a b
      = newtonCotesM n / (n + 2).factorial * ((b - a) / n) ^ (n + 3)
        * iteratedDeriv (n + 2) f ξ := by
  set w' : Fin (n + 1) → ℝ := fun i => (b - a) / n * newtonCotesWeight n i with hw'
  set z : Fin (n + 1) → ℝ := fun i => a + i * ((b - a) / n) with hz
  set K : ℝ → ℝ := peanoKernel a b w' z (n + 1) with hK
  have hzmem : ∀ i, z i ∈ Icc a b := fun i => closedNewtonCotes_node_mem hn0 hab.le i
  have hF : ∀ k ≤ n + 1, ∀ t ∈ Icc a b,
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := fun k hk t ht =>
    hf.hasDerivAt_iteratedDeriv_of_isOpen hU (by omega) (hUab ht)
  have hc : ContinuousOn (iteratedDeriv (n + 1 + 1) f) (Icc a b) :=
    (hf.continuousOn_iteratedDeriv_of_isOpen hU le_rfl).mono hUab
  have hpeano := error_eq_integral_peanoKernel (F := fun k => iteratedDeriv k f) (m := n + 1)
    hab.le hzmem hF hc (closedNewtonCotes_exact_aux hn hn0 hab)
  simp only [iteratedDeriv_zero] at hpeano
  have hNC : ∑ i, w' i * f (z i) = closedNewtonCotes n f a b := by
    rw [closedNewtonCotes, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hw', hz]; ring
  rw [hNC] at hpeano
  have hKint := integral_peanoKernel_closedNewtonCotes_of_even hn hn0 hab
  have hKneg : (∫ t in a..b, K t) < 0 := by
    rw [hK, hKint]
    have := newtonCotesM_neg hn hn0
    have hfac : (0 : ℝ) < (n + 2).factorial := by positivity
    have hpow : (0 : ℝ) < ((b - a) / n) ^ (n + 3) := by positivity
    have : newtonCotesM n / (n + 2).factorial < 0 := div_neg_of_neg_of_pos this hfac
    exact mul_neg_of_neg_of_pos this hpow
  obtain ⟨ξ, hξ, hξval⟩ := exists_mem_Ioo_integral_mul_eq_mul_integral_of_nonpos hab
    (continuousOn_peanoKernel w' z (by omega)) hc
    (fun t ht => peanoKernel_closedNewtonCotes_nonpos_of_even hn hn0 hab ht) hKneg
  refine ⟨ξ, hξ, ?_⟩
  rw [hpeano, hξval, hKint]
  ring

/-- **For even $n$, the degree of exactness of the closed rule is exactly $n + 1$.** Let $n \ge 1$
be even and $a < b$. Then $\int_a^b t^{n+2} \, dt \neq I_n(t^{n+2})$. This is the statement "the
degree of exactness is equal to $n + 1$" of Theorem 9.2 of [quarteroni2000numerical].

The derivative of order $n + 2$ of $x^{n+2}$ is the nonzero constant $(n + 2)!$, and
$M_n \neq 0$. -/
theorem not_integral_eq_closedNewtonCotes_of_even (hn : Even n) (hn0 : 0 < n) (hab : a < b) :
    (∫ t in a..b, t ^ (n + 2)) ≠ closedNewtonCotes n (fun t => t ^ (n + 2)) a b := by
  have hcd : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (fun t : ℝ => t ^ (n + 2)) univ :=
    (contDiff_id.pow _).contDiffOn
  obtain ⟨ξ, -, hξ⟩ := exists_sub_closedNewtonCotes_eq_of_even hn hn0 hab isOpen_univ
    (subset_univ _) hcd
  have hder : iteratedDeriv (n + 2) (fun t : ℝ => t ^ (n + 2)) ξ = (n + 2).factorial := by
    have e : (fun t : ℝ => t ^ (n + 2)) = fun t => (X ^ (n + 2) : ℝ[X]).eval t := by
      funext t; simp
    rw [e, Polynomial.iteratedDeriv_eval,
      Polynomial.iterate_derivative_eq_C_of_natDegree_le (natDegree_X_pow_le (R := ℝ) (n + 2))]
    simp
  rw [hder] at hξ
  intro heq
  rw [heq, sub_self] at hξ
  have hM := newtonCotesM_neg hn hn0
  have hpow : (0 : ℝ) < ((b - a) / n) ^ (n + 3) := by positivity
  have : newtonCotesM n / (n + 2).factorial * ((b - a) / n) ^ (n + 3) * (n + 2).factorial
      = newtonCotesM n * ((b - a) / n) ^ (n + 3) := by field_simp
  rw [this] at hξ
  exact absurd hξ.symm (mul_neg_of_neg_of_pos hM hpow).ne

/-- **The error of the closed rule at $x^{n+1}$.** Let $n \ge 1$, $a < b$ and $h = (b - a)/n$. Then
$$\int_a^b t^{n+1} \, dt - I_n(t^{n+1}) = h^{n+2} K_n.$$

The rule is exact to degree $n$, and $x^{n+1} = \omega_{n+1}(x) + q(x)$ with $q$ of degree at
most $n$, where $\omega_{n+1}$ is the nodal polynomial of the nodes of the rule, which the rule
annihilates. So the error is $\int_a^b \omega_{n+1}$, and the substitution $x = a + \tau h$
turns it into $h^{n+2} \int_0^n \pi_{n+1}$. -/
theorem integral_sub_closedNewtonCotes_pow_eq (hn : 0 < n) (hab : a < b) :
    (∫ t in a..b, t ^ (n + 1)) - closedNewtonCotes n (fun t => t ^ (n + 1)) a b
      = ((b - a) / n) ^ (n + 2) * newtonCotesK n := by
  classical
  set h : ℝ := (b - a) / n with hh
  have hpos : 0 < h := by rw [hh]; positivity
  have hnh : (n : ℝ) * h = b - a := by rw [hh]; field_simp
  set z : Fin (n + 1) → ℝ := fun i => a + ((i : ℕ) : ℝ) * h with hz
  set ω : ℝ[X] := ∏ i : Fin (n + 1), (X - C (z i)) with hω
  have hωmonic : ω.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (z i)
  have hωnat : ω.natDegree = n + 1 := by
    rw [hω, natDegree_prod _ _ fun i _ => (monic_X_sub_C (z i)).ne_zero]
    simp
  have hωz : ∀ i, ω.eval (z i) = 0 := fun i => by
    rw [hω, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  set r : ℝ[X] := X ^ (n + 1) - ω with hr
  have hrdeg : r.degree ≤ (n : WithBot ℕ) := by
    have h1 : (X ^ (n + 1) : ℝ[X]).degree = ω.degree := by
      rw [degree_X_pow, degree_eq_natDegree hωmonic.ne_zero, hωnat]
    have hlt := degree_sub_lt_left h1 (by simp) (by rw [leadingCoeff_X_pow, hωmonic.leadingCoeff])
    rw [degree_X_pow] at hlt
    exact Order.le_of_lt_succ (by exact_mod_cast hlt)
  have hsplit : ∀ t : ℝ, t ^ (n + 1) = ω.eval t + r.eval t := by
    intro t
    simp only [hr, eval_sub, eval_pow, eval_X]
    ring
  have hωint : IntervalIntegrable (fun t => ω.eval t) volume a b :=
    (Polynomial.continuous _).intervalIntegrable _ _
  have hrint : IntervalIntegrable (fun t => r.eval t) volume a b :=
    (Polynomial.continuous _).intervalIntegrable _ _
  have hrexact := integral_eq_closedNewtonCotes_of_degree_le hn hab hrdeg
  -- split the error
  have hlhs : (∫ t in a..b, t ^ (n + 1)) - closedNewtonCotes n (fun t => t ^ (n + 1)) a b
      = ∫ t in a..b, ω.eval t := by
    have h1 : (∫ t in a..b, t ^ (n + 1))
        = (∫ t in a..b, ω.eval t) + ∫ t in a..b, r.eval t := by
      rw [← integral_add hωint hrint]
      exact integral_congr fun t _ => hsplit t
    have h2 : closedNewtonCotes n (fun t => t ^ (n + 1)) a b
        = closedNewtonCotes n (fun t => r.eval t) a b := by
      rw [closedNewtonCotes, closedNewtonCotes]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [hsplit, show a + ((i : ℕ) : ℝ) * ((b - a) / n) = z i from rfl, hωz, zero_add]
    rw [h1, h2, ← hrexact]
    ring
  rw [hlhs]
  -- the substitution `x = a + τ h`
  have hωπ : ∀ s : ℝ, ω.eval (h * s + a) = h ^ (n + 1) * (intNodal n).eval s := by
    intro s
    rw [hω, eval_prod, intNodal_eval]
    have e : ∀ i : Fin (n + 1), (X - C (z i)).eval (h * s + a) = h * (s - i) := fun i => by
      simp only [eval_sub, eval_X, eval_C, hz]; ring
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hcov := integral_comp_mul_add (fun t => ω.eval t) (a := (0 : ℝ)) (b := (n : ℝ)) hpos.ne' a
  simp only [smul_eq_mul, mul_zero, zero_add] at hcov
  rw [show h * (n : ℝ) + a = b by linarith] at hcov
  have hI : (∫ s in (0 : ℝ)..(n : ℝ), ω.eval (h * s + a))
      = h ^ (n + 1) * ∫ s in (0 : ℝ)..(n : ℝ), (intNodal n).eval s := by
    rw [← integral_const_mul]
    exact integral_congr fun s _ => hωπ s
  rw [hI, ← newtonCotesK] at hcov
  calc (∫ t in a..b, ω.eval t) = h * (h⁻¹ * ∫ t in a..b, ω.eval t) := by field_simp
    _ = h * (h ^ (n + 1) * newtonCotesK n) := by rw [← hcov]
    _ = _ := by ring

/-- **For odd $n$, the degree of exactness of the closed rule is exactly $n$.** Let $n$ be odd and
$a < b$. Then $\int_a^b t^{n+1} \, dt \neq I_n(t^{n+1})$. This is the statement "the degree of
exactness is thus equal to $n$" of Theorem 9.2 of [quarteroni2000numerical].

The error at $x^{n+1}$ is $h^{n+2} K_n$ with $K_n < 0$ (`Quadrature.newtonCotesK_neg`). -/
theorem not_integral_eq_closedNewtonCotes_of_odd (hn : Odd n) (hab : a < b) :
    (∫ t in a..b, t ^ (n + 1)) ≠ closedNewtonCotes n (fun t => t ^ (n + 1)) a b := by
  have hn0 : 0 < n := hn.pos
  have h := integral_sub_closedNewtonCotes_pow_eq hn0 hab
  have hK := newtonCotesK_neg hn
  have hpow : (0 : ℝ) < ((b - a) / n) ^ (n + 2) := by
    positivity
  intro heq
  rw [heq, sub_self] at h
  exact absurd h.symm (mul_neg_of_pos_of_neg hpow hK).ne

/-- **The error bound of order $h^{n+2}$ of the closed rules.** Let $n \ge 1$, $a < b$,
$h = (b - a)/n$, let $f$ be of class $C^{n+1}$ on an open set $U \supseteq [a, b]$, and let
$|f^{(n+1)}| \le M$ on $[a, b]$. Then
$$\Bigl|\int_a^b f - I_n(f)\Bigr| \le \frac{M}{(n + 1)!} h^{n+2} \int_0^n |\pi_{n+1}(s)| \,
  ds.$$

The error is the integral of the interpolation error $f - \Pi_n f$, which the Lagrange error
formula bounds by $M |\omega_{n+1}|/(n + 1)!$. The substitution $x = a + \tau h$ scales
$\int_a^b |\omega_{n+1}|$ to $h^{n+2} \int_0^n |\pi_{n+1}|$. For odd $n$ this is the order
$n + 2$ of the error. The sharp constant $K_n/(n + 1)!$ of (9.20) of [quarteroni2000numerical]
is not formalized; the module doc comment explains why. -/
theorem abs_sub_closedNewtonCotes_le_of_contDiffOn (hn : 0 < n) (hab : a < b) {U : Set ℝ}
    (hU : IsOpen U) (hUab : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f U) {M : ℝ}
    (hM : ∀ t ∈ Icc a b, |iteratedDeriv (n + 1) f t| ≤ M) :
    |(∫ t in a..b, f t) - closedNewtonCotes n f a b|
      ≤ M / (n + 1).factorial * ((b - a) / n) ^ (n + 2)
        * ∫ s in (0 : ℝ)..(n : ℝ), |(intNodal n).eval s| := by
  classical
  set h : ℝ := (b - a) / n with hh
  have hpos : 0 < h := by rw [hh]; positivity
  have hnh : (n : ℝ) * h = b - a := by rw [hh]; field_simp
  set v : Fin (n + 1) → ℝ := fun i => a + ((i : ℕ) : ℝ) * h with hv
  have hvinj : Function.Injective v := closedNewtonCotes_node_injective hn hab
  have hvmem : ∀ i, v i ∈ Icc a b := fun i => closedNewtonCotes_node_mem hn hab.le i
  set P : ℝ[X] := Lagrange.interpolate Finset.univ v fun i => f (v i) with hP
  set ω : ℝ → ℝ := fun t => ∏ i : Fin (n + 1), (t - v i) with hω
  have hωc : Continuous ω := by fun_prop
  have hfc : ContinuousOn f (Icc a b) := (hf.continuousOn).mono hUab
  -- the error is the integral of the interpolation error
  have hE : (∫ t in a..b, f t) - closedNewtonCotes n f a b = ∫ t in a..b, (f t - P.eval t) := by
    have hNC : closedNewtonCotes n f a b = ∫ t in a..b, P.eval t :=
      (closedNewtonCotes_eq_sum_integral_basis hn hab f).trans
        (integral_eval_interpolate _ _ a b).symm
    rw [hNC, ← integral_sub (hfc.intervalIntegrable_of_Icc hab.le)
      ((Polynomial.continuous _).intervalIntegrable _ _)]
  -- the pointwise bound
  have hbound : ∀ t ∈ Icc a b,
      |f t - P.eval t| ≤ M / (n + 1).factorial * |ω t| := by
    intro t ht
    obtain ⟨ξ, hξ, hξeq⟩ :=
      Lagrange.exists_sub_interpolate_eq_of_contDiffOn hab hU hUab hf hvinj hvmem ht
    rw [hξeq, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))]
    gcongr
    exact hM ξ (Ioo_subset_Icc_self hξ)
  -- integrate the bound
  have hint1 : IntervalIntegrable (fun t => |f t - P.eval t|) volume a b :=
    ((hfc.sub (Polynomial.continuous _).continuousOn).abs).intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable (fun t => M / (n + 1).factorial * |ω t|) volume a b :=
    ((hωc.abs.const_mul _)).intervalIntegrable _ _
  have hstep : |(∫ t in a..b, f t) - closedNewtonCotes n f a b|
      ≤ M / (n + 1).factorial * ∫ t in a..b, |ω t| := by
    rw [hE]
    refine le_trans (abs_integral_le_integral_abs hab.le) ?_
    rw [← integral_const_mul]
    exact integral_mono_on hab.le hint1 hint2 hbound
  -- the substitution `x = a + τ h`
  have hωπ : ∀ s : ℝ, ω (h * s + a) = h ^ (n + 1) * (intNodal n).eval s := by
    intro s
    simp only [hω, hv, intNodal_eval]
    have e : ∀ i : Fin (n + 1), h * s + a - (a + ((i : ℕ) : ℝ) * h) = h * (s - i) := fun i => by
      ring
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hcov := integral_comp_mul_add (fun t => |ω t|) (a := (0 : ℝ)) (b := (n : ℝ)) hpos.ne' a
  simp only [smul_eq_mul, mul_zero, zero_add] at hcov
  rw [show h * (n : ℝ) + a = b by linarith] at hcov
  have hI : (∫ s in (0 : ℝ)..(n : ℝ), |ω (h * s + a)|)
      = h ^ (n + 1) * ∫ s in (0 : ℝ)..(n : ℝ), |(intNodal n).eval s| := by
    rw [← integral_const_mul]
    refine integral_congr fun s _ => ?_
    rw [hωπ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ (n + 1))]
  rw [hI] at hcov
  have habs : (∫ t in a..b, |ω t|)
      = h ^ (n + 2) * ∫ s in (0 : ℝ)..(n : ℝ), |(intNodal n).eval s| := by
    calc (∫ t in a..b, |ω t|) = h * (h⁻¹ * ∫ t in a..b, |ω t|) := by field_simp
      _ = h * (h ^ (n + 1) * ∫ s in (0 : ℝ)..(n : ℝ), |(intNodal n).eval s|) := by rw [← hcov]
      _ = _ := by ring
  rw [habs] at hstep
  calc |(∫ t in a..b, f t) - closedNewtonCotes n f a b|
      ≤ M / (n + 1).factorial
        * (h ^ (n + 2) * ∫ s in (0 : ℝ)..(n : ℝ), |(intNodal n).eval s|) := hstep
    _ = _ := by ring

end Error

/-! ### The error of the open rules with even $n$ -/

section OpenError

variable {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}

/-- For $a < b$, the equality $a + (j + 1)(b - a)/(n + 2) = a + (k + 1)(b - a)/(n + 2)$ of two open
nodes with natural indices $j, k$ implies $j = k$. -/
private theorem open_node_injective (hab : a < b) {j k : ℕ}
    (h : a + ((j : ℝ) + 1) * ((b - a) / (n + 2)) = a + ((k : ℝ) + 1) * ((b - a) / (n + 2))) :
    j = k := by
  have hne : (b - a) / ((n : ℝ) + 2) ≠ 0 := by positivity
  have h1 : ((j : ℝ) + 1) * ((b - a) / ((n : ℝ) + 2))
      = ((k : ℝ) + 1) * ((b - a) / ((n : ℝ) + 2)) := by linarith
  have h2 := mul_right_cancel₀ hne h1
  exact_mod_cast (by linarith : (j : ℝ) = (k : ℝ))

/-- **The sign of the error of the open rule with even $n$.** Let $n$ be even, let $a < b$, and let
$f \in C^{n+2}(\mathbb{R})$ with $f^{(n+2)} \ge 0$ everywhere. Then
$$\int_a^b f - \tilde I_n(f) \ge 0.$$
This is the open counterpart of `Quadrature.sub_closedNewtonCotes_nonpos_of_even` and the sign
half of the error formula.

The proof is `Quadrature.mul_integral_sub_interpolate_nonpos` with $\sigma = -1$. The function
$W(x) = \int_a^x \omega$ vanishes at both endpoints of $[a, b]$, because the nodal polynomial of
the open rule is odd about the midpoint for even $n$. The sign is opposite to that of the closed
case because here $W \le 0$ (`Quadrature.integral_intNodal_neg_one_mul_nonneg`). -/
theorem sub_openNewtonCotes_nonneg_of_even (hn : Even n) (hab : a < b)
    (hf : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f) (hf' : ∀ t, 0 ≤ iteratedDeriv (n + 2) f t) :
    0 ≤ (∫ t in a..b, f t) - openNewtonCotes n f a b := by
  classical
  set h : ℝ := (b - a) / (n + 2) with hh
  have hpos : 0 < h := by rw [hh]; positivity
  have hnh : ((n : ℝ) + 2) * h = b - a := by rw [hh]; field_simp
  set x : ℕ → ℝ := fun k => a + ((k : ℝ) + 1) * h with hxdef
  have hx : Function.Injective x := fun j k hjk => open_node_injective hab hjk
  have hxmem : ∀ k ≤ n, x k ∈ Icc a b := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    refine ⟨by simp only [hxdef]; nlinarith, ?_⟩
    simp only [hxdef]
    have hle : ((k : ℝ) + 1) * h ≤ ((n : ℝ) + 2) * h := by nlinarith
    linarith
  -- the error is the integral of `f - Π_n f`
  have hE : (∫ t in a..b, f t) - openNewtonCotes n f a b
      = ∫ t in a..b, (f t - (Lagrange.interpolate Finset.univ (fun i : Fin (n + 1) => x i)
          fun i => f (x i)).eval t) := by
    have hNC : openNewtonCotes n f a b = ∫ t in a..b,
        (Lagrange.interpolate Finset.univ (fun i : Fin (n + 1) => x i) fun i => f (x i)).eval t :=
      (openNewtonCotes_eq_sum_integral_basis hab f).trans
        (integral_eval_interpolate _ _ a b).symm
    rw [hNC, ← integral_sub ((hf.continuous).intervalIntegrable _ _)
      ((Polynomial.continuous _).intervalIntegrable _ _)]
  -- the nodal polynomial and its primitive `W`
  set ω : ℝ → ℝ := fun t => ∏ j ∈ Finset.range (n + 1), (t - x j) with hω
  set W : ℝ → ℝ := fun t => ∫ s in a..t, ω s with hW
  -- `W` is the scaled reference primitive `h^{n+2} ∫_{-1}^{(t - a - h)/h} π_{n+1}`
  have hωπ : ∀ s : ℝ, ω (h * s + (a + h)) = h ^ (n + 1) * (intNodal n).eval s := by
    intro s
    simp only [hω, hxdef, intNodal_eval_eq_prod_range]
    have e : ∀ j ∈ Finset.range (n + 1),
        h * s + (a + h) - (a + ((j : ℝ) + 1) * h) = h * (s - j) := fun j _ => by ring
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hWval : ∀ t, W t
      = h ^ (n + 2) * ∫ s in (-1 : ℝ)..((t - a - h) / h), (intNodal n).eval s := by
    intro t
    have hcov := integral_comp_mul_add (fun s => ω s) (a := (-1 : ℝ)) (b := (t - a - h) / h)
      hpos.ne' (a + h)
    simp only [smul_eq_mul] at hcov
    rw [show h * (-1) + (a + h) = a by ring, mul_div_cancel₀ _ hpos.ne',
      show t - a - h + (a + h) = t by ring] at hcov
    have hI : (∫ s in (-1 : ℝ)..((t - a - h) / h), ω (h * s + (a + h)))
        = h ^ (n + 1) * ∫ s in (-1 : ℝ)..((t - a - h) / h), (intNodal n).eval s := by
      rw [← integral_const_mul]
      exact integral_congr fun s _ => hωπ s
    rw [hI] at hcov
    calc W t = h * (h⁻¹ * W t) := by field_simp
      _ = h * (h ^ (n + 1) * ∫ s in (-1 : ℝ)..((t - a - h) / h), (intNodal n).eval s) := by
          rw [← hcov]
      _ = _ := by ring
  have hWnp : ∀ t ∈ Icc a b, W t ≤ 0 := by
    intro t ht
    rw [hWval]
    have hsign := integral_intNodal_neg_one_mul_nonneg n ((t - a - h) / h) ?_ ?_
    · rw [hn.add_one.neg_one_pow, neg_one_mul, neg_nonneg] at hsign
      have hpow : (0 : ℝ) < h ^ (n + 2) := by positivity
      nlinarith
    · rw [le_div_iff₀ hpos]
      linarith [ht.1]
    · rw [div_le_iff₀ hpos]
      nlinarith [ht.2]
  have hWb : W b = 0 := by
    have hba : (b - a - h) / h = (n : ℝ) + 1 := by
      field_simp
      linarith
    rw [hWval, hba, integral_intNodal_neg_one_eq_zero_of_even hn, mul_zero]
  have hgen := mul_integral_sub_interpolate_nonpos (σ := -1) hab hf hf' hx hxmem hWb
    fun t ht => by
      have := hWnp t ht
      change 0 ≤ -1 * W t
      linarith
  rw [hE]
  linarith

/-- For even $n$ and $a < b$, the open rule with the weights $h \tilde w_i$ at the nodes
$a + (i + 1)h$, $h = (b - a)/(n + 2)$, integrates every polynomial of degree at most $n + 1$
exactly; this is the form of exactness that Peano's theorem takes as a hypothesis. -/
private theorem openNewtonCotes_exact_aux (hn : Even n) (hab : a < b) :
    ∀ p : ℝ[X], p.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) →
      (∫ t in a..b, p.eval t) = ∑ i : Fin (n + 1),
        (b - a) / (n + 2) * openNewtonCotesWeight n i
          * p.eval (a + ((i : ℕ) + 1) * ((b - a) / (n + 2))) := by
  intro p hp
  rw [integral_eq_openNewtonCotes_of_even hn hab (by exact_mod_cast hp), openNewtonCotes,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Peano kernel of the open rule with even $n$ has constant sign** (Steffensen). Let $n$ be
even, let $a < b$, $h = (b - a)/(n + 2)$, and let $K_{n+1}$ be the Peano kernel of order $n + 1$
on $[a, b]$ of the rule with the weights $h \tilde w_i$ at the nodes $a + (i + 1)h$. Then
$K_{n+1}(t) \ge 0$ for every $t \in [a, b]$.

The kernel is `Quadrature.peanoKernel`. Suppose that $K_{n+1}(t_0) < 0$ at an interior point.
For a $C^{n+2}$ integrand whose derivative $f^{(n+2)}$ is a bump concentrated where
$K_{n+1} < 0$, Peano's theorem gives a negative error, while
`Quadrature.sub_openNewtonCotes_nonneg_of_even` gives a nonnegative one. The endpoints follow by
continuity. -/
theorem peanoKernel_openNewtonCotes_nonneg_of_even (hn : Even n) (hab : a < b) {t : ℝ}
    (ht : t ∈ Icc a b) :
    0 ≤ peanoKernel a b (fun i : Fin (n + 1) => (b - a) / (n + 2) * openNewtonCotesWeight n i)
      (fun i : Fin (n + 1) => a + ((i : ℕ) + 1) * ((b - a) / (n + 2))) (n + 1) t := by
  set w' : Fin (n + 1) → ℝ := fun i => (b - a) / (n + 2) * openNewtonCotesWeight n i with hw'
  set z : Fin (n + 1) → ℝ := fun i => a + ((i : ℕ) + 1) * ((b - a) / (n + 2)) with hz
  set K : ℝ → ℝ := peanoKernel a b w' z (n + 1) with hK
  have hKc : ContinuousOn K (Icc a b) := continuousOn_peanoKernel w' z (by omega)
  have hzmem : ∀ i, z i ∈ Icc a b := fun i => openNewtonCotes_node_mem hab.le i
  have hexact := openNewtonCotes_exact_aux hn hab
  -- the interior
  have hIoo : ∀ t ∈ Ioo a b, 0 ≤ K t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousAt K t := hKc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ s, |s - t| < r → K s < 0 := by
      obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds hneg))
      exact ⟨r, hr, fun s hs => h (by rwa [Real.dist_eq])⟩
    let ψ : ContDiffBump t := ⟨r / 2, r, by positivity, by linarith⟩
    obtain ⟨g, hg, hgψ⟩ := exists_contDiff_iteratedDeriv_eq (n + 2) ψ.continuous
    -- Peano's theorem for `g`
    have hF : ∀ k ≤ n + 1, ∀ s ∈ Icc a b,
        HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g s) s := by
      intro k hk s _
      have hd := hg.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < n + 2))
      rw [iteratedDeriv_succ]
      exact (hd s).hasDerivAt
    have hc : ContinuousOn (iteratedDeriv (n + 1 + 1) g) (Icc a b) := by
      rw [hgψ]
      exact ψ.continuous.continuousOn
    have hpeano := error_eq_integral_peanoKernel (F := fun k => iteratedDeriv k g) (m := n + 1)
      hab.le hzmem hF hc hexact
    simp only [iteratedDeriv_zero, hgψ] at hpeano
    have hNC : ∑ i, w' i * g (z i) = openNewtonCotes n g a b := by
      rw [openNewtonCotes, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hw', hz]; ring
    rw [hNC] at hpeano
    -- the kernel integral against the bump is negative
    have hprod : ∀ s ∈ Icc a b, 0 ≤ -(K s * ψ s) := by
      intro s _
      by_cases hs : |s - t| < r
      · exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (hball s hs).le ψ.nonneg)
      · rw [ψ.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 hs), mul_zero, neg_zero]
    have hpos' : 0 < ∫ s in a..b, -(K s * ψ s) :=
      integral_pos_of_continuousOn_of_nonneg hab (hKc.mul ψ.continuous.continuousOn).neg hprod ht
        (neg_pos.2 (mul_neg_of_neg_of_pos hneg (ψ.pos_of_mem_ball (Metric.mem_ball_self hr))))
    rw [integral_neg] at hpos'
    -- but the error is nonnegative
    have hnn := sub_openNewtonCotes_nonneg_of_even hn hab hg fun s => by
      rw [hgψ]; exact ψ.nonneg
    rw [hpeano] at hnn
    linarith
  -- the endpoints, by continuity
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · rw [← hta]
    have hlim : Tendsto K (𝓝[Ioo a b] a) (𝓝 (K a)) :=
      (hKc a (left_mem_Icc.2 hab.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have := left_nhdsWithin_Ioo_neBot hab
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hIoo)
  rcases eq_or_lt_of_le ht.2 with htb | htb
  · rw [htb]
    have hlim : Tendsto K (𝓝[Ioo a b] b) (𝓝 (K b)) :=
      (hKc b (right_mem_Icc.2 hab.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have := right_nhdsWithin_Ioo_neBot hab
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hIoo)
  exact hIoo t ⟨hta, htb⟩

/-- **The integral of the Peano kernel of the open rule with even $n$.** Let $n$ be even, let
$a < b$ and $h = (b - a)/(n + 2)$. Then the Peano kernel $K_{n+1}$ of order $n + 1$ of the open
rule satisfies
$$\int_a^b K_{n+1} = \frac{\tilde M_n}{(n + 2)!} h^{n+3}.$$
This is the computation after (9.23) of [quarteroni2000numerical], in the open case.

By `Quadrature.integral_peanoKernel_eq_integral_nodal_mul`, the integral is $\frac{1}{(n + 2)!}
\int_a^b \omega_{n+1}(x)(x - b) \, dx$. The substitution $x = a + (\tau + 1)h$ turns this
integral into $h^{n+3} \int_{-1}^{n+1} \pi_{n+1}(\tau)(\tau - (n + 1)) \, d\tau$, which is
$h^{n+3} \tilde M_n$ because $\pi_{n+1}$ integrates to zero over $[-1, n + 1]$ for even $n$. -/
theorem integral_peanoKernel_openNewtonCotes_of_even (hn : Even n) (hab : a < b) :
    (∫ t in a..b, peanoKernel a b
        (fun i : Fin (n + 1) => (b - a) / (n + 2) * openNewtonCotesWeight n i)
        (fun i : Fin (n + 1) => a + ((i : ℕ) + 1) * ((b - a) / (n + 2))) (n + 1) t)
      = openNewtonCotesM n / (n + 2).factorial * ((b - a) / (n + 2)) ^ (n + 3) := by
  classical
  set h : ℝ := (b - a) / (n + 2) with hh
  have hpos : 0 < h := by rw [hh]; positivity
  have hnh : ((n : ℝ) + 2) * h = b - a := by rw [hh]; field_simp
  set w' : Fin (n + 1) → ℝ := fun i => h * openNewtonCotesWeight n i with hw'
  set z : Fin (n + 1) → ℝ := fun i => a + (((i : ℕ) : ℝ) + 1) * h with hz
  have hzmem : ∀ i, z i ∈ Icc a b := fun i => openNewtonCotes_node_mem hab.le i
  have hexact : ∀ p : ℝ[X], p.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) →
      (∫ t in a..b, p.eval t) = ∑ i, w' i * p.eval (z i) :=
    openNewtonCotes_exact_aux hn hab
  rw [integral_peanoKernel_eq_integral_nodal_mul hab.le hzmem hexact]
  set c : ℝ := ((n + 1 + 1).factorial : ℝ)⁻¹ with hc
  set ω : ℝ[X] := ∏ i : Fin (n + 1), (X - C (z i)) with hω
  -- the substitution `x = a + (τ + 1) h`
  have hωπ : ∀ s : ℝ, ω.eval (h * s + (a + h)) = h ^ (n + 1) * (intNodal n).eval s := by
    intro s
    rw [hω, eval_prod, intNodal_eval]
    have e : ∀ i : Fin (n + 1), (X - C (z i)).eval (h * s + (a + h)) = h * (s - i) := fun i => by
      simp only [eval_sub, eval_X, eval_C, hz]; ring
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hcov := integral_comp_mul_add (fun t => ω.eval t * (t - b)) (a := (-1 : ℝ))
    (b := (n : ℝ) + 1) hpos.ne' (a + h)
  simp only [smul_eq_mul] at hcov
  rw [show h * (-1) + (a + h) = a by ring, show h * ((n : ℝ) + 1) + (a + h) = b by linarith]
    at hcov
  have hI : (∫ s in (-1 : ℝ)..((n : ℝ) + 1), ω.eval (h * s + (a + h)) * (h * s + (a + h) - b))
      = h ^ (n + 2) * ∫ s in (-1 : ℝ)..((n : ℝ) + 1),
          (intNodal n).eval s * (s - ((n : ℝ) + 1)) := by
    rw [← integral_const_mul]
    refine integral_congr fun s _ => ?_
    rw [hωπ, show h * s + (a + h) - b = h * (s - ((n : ℝ) + 1)) by linarith]
    ring
  have hM : (∫ s in (-1 : ℝ)..((n : ℝ) + 1), (intNodal n).eval s * (s - ((n : ℝ) + 1)))
      = openNewtonCotesM n := by
    have hz0 := integral_intNodal_neg_one_eq_zero_of_even hn
    have hd : (∫ s in (-1 : ℝ)..((n : ℝ) + 1), (intNodal n).eval s * (s - ((n : ℝ) + 1)))
        = (∫ s in (-1 : ℝ)..((n : ℝ) + 1), s * (intNodal n).eval s)
          - ((n : ℝ) + 1) * ∫ s in (-1 : ℝ)..((n : ℝ) + 1), (intNodal n).eval s := by
      rw [← integral_const_mul, ← integral_sub
        ((by fun_prop : Continuous fun s : ℝ => s * (intNodal n).eval s).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s : ℝ =>
          ((n : ℝ) + 1) * (intNodal n).eval s).intervalIntegrable _ _)]
      exact integral_congr fun s _ => by ring
    rw [hd, hz0, mul_zero, sub_zero, openNewtonCotesM]
  rw [hI, hM] at hcov
  have hint : (∫ t in a..b, ω.eval t * (t - b)) = h ^ (n + 3) * openNewtonCotesM n := by
    calc (∫ t in a..b, ω.eval t * (t - b)) = h * (h⁻¹ * ∫ t in a..b, ω.eval t * (t - b)) := by
          field_simp
      _ = h * (h ^ (n + 2) * openNewtonCotesM n) := by rw [← hcov]
      _ = _ := by ring
  rw [hint, hc]
  ring

/-- **The error of the open Newton–Cotes rules with even $n$.** Let $n$ be even, let $a < b$,
$h = (b - a)/(n + 2)$, and let $f$ be of class $C^{n+2}$ on an open set $U \supseteq [a, b]$.
Then there is $\xi \in (a, b)$ with
$$\int_a^b f - \tilde I_n(f) = \frac{\tilde M_n}{(n + 2)!} h^{n+3} f^{(n+2)}(\xi),$$
where $\tilde M_n = \int_{-1}^{n+1} t \, \pi_{n+1}(t) \, dt > 0$
(`Quadrature.openNewtonCotesM_pos`). This is Theorem 9.2 and (9.19) of [quarteroni2000numerical]
for the open rules. For $n = 0$ it is the midpoint error `Quadrature.exists_sub_midpoint_eq`.

The proof combines Peano's theorem at order $n + 1$ (the rule is exact to degree $n + 1$), the
constant sign of the kernel, its integral, and the weighted mean value theorem for integrals. -/
theorem exists_sub_openNewtonCotes_eq_of_even (hn : Even n) (hab : a < b) {U : Set ℝ}
    (hU : IsOpen U) (hUab : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f U) :
    ∃ ξ ∈ Ioo a b, (∫ t in a..b, f t) - openNewtonCotes n f a b
      = openNewtonCotesM n / (n + 2).factorial * ((b - a) / (n + 2)) ^ (n + 3)
        * iteratedDeriv (n + 2) f ξ := by
  set w' : Fin (n + 1) → ℝ := fun i => (b - a) / (n + 2) * openNewtonCotesWeight n i with hw'
  set z : Fin (n + 1) → ℝ := fun i => a + ((i : ℕ) + 1) * ((b - a) / (n + 2)) with hz
  set K : ℝ → ℝ := peanoKernel a b w' z (n + 1) with hK
  have hzmem : ∀ i, z i ∈ Icc a b := fun i => openNewtonCotes_node_mem hab.le i
  have hF : ∀ k ≤ n + 1, ∀ t ∈ Icc a b,
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := fun k hk t ht =>
    hf.hasDerivAt_iteratedDeriv_of_isOpen hU (by omega) (hUab ht)
  have hc : ContinuousOn (iteratedDeriv (n + 1 + 1) f) (Icc a b) :=
    (hf.continuousOn_iteratedDeriv_of_isOpen hU le_rfl).mono hUab
  have hpeano := error_eq_integral_peanoKernel (F := fun k => iteratedDeriv k f) (m := n + 1)
    hab.le hzmem hF hc (openNewtonCotes_exact_aux hn hab)
  simp only [iteratedDeriv_zero] at hpeano
  have hNC : ∑ i, w' i * f (z i) = openNewtonCotes n f a b := by
    rw [openNewtonCotes, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hw', hz]; ring
  rw [hNC] at hpeano
  have hKint := integral_peanoKernel_openNewtonCotes_of_even hn hab
  have hKpos : 0 < ∫ t in a..b, K t := by
    rw [hK, hKint]
    have hM := openNewtonCotesM_pos hn
    have hfac : (0 : ℝ) < (n + 2).factorial := by positivity
    have hpow : (0 : ℝ) < ((b - a) / ((n : ℝ) + 2)) ^ (n + 3) := by
      positivity
    exact mul_pos (div_pos hM hfac) hpow
  obtain ⟨ξ, hξ, hξval⟩ := exists_mem_Ioo_integral_mul_eq_mul_integral hab
    (continuousOn_peanoKernel w' z (by omega)) hc
    (fun t ht => peanoKernel_openNewtonCotes_nonneg_of_even hn hab ht) hKpos
  refine ⟨ξ, hξ, ?_⟩
  rw [hpeano, hξval, hKint]
  ring

end OpenError

/-! ### Composite rules -/

section Composite

variable {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}

/-- For $a \le b$, $m \ge 1$ and $j \le m$, the mesh point $a + j(b - a)/m$ lies in $[a, b]$. -/
private theorem mesh_mem (hab : a ≤ b) {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : j ≤ m) :
    a + j * ((b - a) / m) ∈ Icc a b := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hH : 0 ≤ (b - a) / m := by
    positivity
  refine ⟨by nlinarith, ?_⟩
  have : (j : ℝ) * ((b - a) / m) ≤ m * ((b - a) / m) := mul_le_mul_of_nonneg_right hj' hH
  rw [mul_div_cancel₀ _ hmR.ne'] at this
  linarith

/-- **The error of the composite closed Newton–Cotes rules with even $n$.** Let $n \ge 1$ be even,
let $a < b$, $m \ge 1$, $H = (b - a)/m$, and let $f$ be of class $C^{n+2}$ on an open set
$U \supseteq [a, b]$. Then there is $\xi \in [a, b]$ with
$$\int_a^b f - I_{n,m}(f) = \frac{b - a}{(n + 2)!} \cdot \frac{M_n}{n^{n+3}} \, H^{n+2}
  f^{(n+2)}(\xi).$$
This is Theorem 9.3 and (9.26) of [quarteroni2000numerical], with a corrected constant.

[quarteroni2000numerical] prints $M_n/(n + 2)^{n+3}$ in place of $M_n/n^{n+3}$. The node spacing
of the closed rule on a panel is $h = H/n$, so the panel errors are
$M_n (H/n)^{n+3} f^{(n+2)}(\xi_j)/(n + 2)!$, and for $n = 2$ the formula must give the composite
Simpson constant $-(b - a) H^4/2880$. The $m$ panel errors are collected by the discrete mean
value theorem. -/
theorem exists_sub_compositeNewtonCotes_eq_of_even (hn : Even n) (hn0 : 0 < n) (hab : a < b)
    {m : ℕ} (hm : 0 < m) {U : Set ℝ} (hU : IsOpen U) (hUab : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) f U) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, f t) - compositeNewtonCotes n f a b m
      = (b - a) / (n + 2).factorial * (newtonCotesM n / (n : ℝ) ^ (n + 3))
        * ((b - a) / m) ^ (n + 2) * iteratedDeriv (n + 2) f ξ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  set H : ℝ := (b - a) / m with hH
  have hHpos : 0 < H := by rw [hH]; positivity
  have hmH : (m : ℝ) * H = b - a := by rw [hH]; field_simp
  set x : ℕ → ℝ := fun j => a + j * H with hxdef
  have hx0 : x 0 = a := by simp [hxdef]
  have hxm : x m = b := by simp only [hxdef]; linarith
  have hxstep : ∀ j : ℕ, x (j + 1) - x j = H := by
    intro j; simp only [hxdef]; push_cast; ring
  have hxlt : ∀ j : ℕ, x j < x (j + 1) := fun j => by linarith [hxstep j, hHpos]
  have hxmem : ∀ j ≤ m, x j ∈ Icc a b := fun j hj => mesh_mem hab.le hm hj
  have hxsub : ∀ j < m, Icc (x j) (x (j + 1)) ⊆ Icc a b := fun j hj =>
    Icc_subset_Icc (hxmem j hj.le).1 (hxmem (j + 1) hj).2
  have hcont : ContinuousOn (iteratedDeriv (n + 2) f) (Icc a b) :=
    (hf.continuousOn_iteratedDeriv_of_isOpen hU le_rfl).mono hUab
  -- the panel errors
  set c : ℝ := newtonCotesM n / (n + 2).factorial * (H / n) ^ (n + 3) with hc
  have hpanel : ∀ j < m, ∃ ξ ∈ Icc (x j) (x (j + 1)),
      (∫ t in (x j)..(x (j + 1)), f t) - closedNewtonCotes n f (x j) (x (j + 1))
        = c * iteratedDeriv (n + 2) f ξ := by
    intro j hj
    obtain ⟨ξ, hξ, h⟩ := exists_sub_closedNewtonCotes_eq_of_even hn hn0 (hxlt j) hU
      ((hxsub j hj).trans hUab) hf
    exact ⟨ξ, Ioo_subset_Icc_self hξ, by rw [h, hxstep j]⟩
  choose! ξ hξmem hξeq using hpanel
  have hint : ∀ j < m, IntervalIntegrable f volume (x j) (x (j + 1)) := fun j hj =>
    ((hf.continuousOn.mono ((hxsub j hj).trans hUab)).mono
      (by rw [uIcc_of_le (hxlt j).le])).intervalIntegrable
  have hcomp : compositeNewtonCotes n f a b m
      = ∑ j ∈ Finset.range m, closedNewtonCotes n f (x j) (x (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hxdef, hH]
    push_cast
    rfl
  have hsplit : (∫ t in a..b, f t) - compositeNewtonCotes n f a b m
      = ∑ j ∈ Finset.range m, c * iteratedDeriv (n + 2) f (ξ j) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [hx0, hxm] at hsum
    rw [hcomp, ← hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => hξeq j (Finset.mem_range.mp hj)
  obtain ⟨η, hη, hsum⟩ := exists_sum_mul_eq_of_forall_mem hab.le hcont
    (fun j hj => hxsub j hj (hξmem j hj)) c
  refine ⟨η, hη, ?_⟩
  rw [hsplit, hsum, hc, ← hmH, div_pow]
  field_simp
  ring

/-- **The Riemann-sum bound for composite Newton–Cotes rules with nonnegative weights.** Let
$n \ge 1$ with $w_i \ge 0$ for all $i$, let $a \le b$, let $f$ be continuous on $[a, b]$, let
$m \ge 1$, and let $\varepsilon$ satisfy $|f(u) - f(v)| \le \varepsilon$ for all
$u, v \in [a, b]$ with $|u - v| \le (b - a)/m$. Then
$$\Bigl|\int_a^b f - I_{n,m}(f)\Bigr| \le (b - a) \varepsilon.$$
This is Property 9.1 of [quarteroni2000numerical], with the constant $1$ in place of the
constant $2$ of the book.

The proof is an instance of `Quadrature.abs_sub_compositeSum_le` with the panel weights $w_i/n$. -/
theorem abs_sub_compositeNewtonCotes_le (hn : 0 < n) (hw : ∀ i, 0 ≤ newtonCotesWeight n i)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ (b - a) / m → |f u - f v| ≤ ε) :
    |(∫ t in a..b, f t) - compositeNewtonCotes n f a b m| ≤ (b - a) * ε := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set H : ℝ := (b - a) / m with hH
  have hHnn : 0 ≤ H := by
    rw [hH]; positivity
  have hmH : (m : ℝ) * H = b - a := by rw [hH]; field_simp
  have hbound := abs_sub_compositeSum_le (g := f) (N := m) (t := fun j => a + j * H) hf
    (by simp) (by linarith) (fun j _ => by push_cast; nlinarith)
    (fun j _ => by push_cast; rw [hH]; ring_nf; exact le_rfl) (h := H)
    (ω := fun i : Fin (n + 1) => newtonCotesWeight n i / n) (fun i => div_nonneg (hw i) hnR.le)
    (by rw [← Finset.sum_div, sum_newtonCotesWeight, div_self hnR.ne'])
    (y := fun j i => a + j * H + i * (H / n)) (fun j _ i => ?_) hosc
  · convert hbound using 3
    rw [compositeNewtonCotes]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [closedNewtonCotes, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : a + ((j : ℝ) + 1) * ((b - a) / m) - (a + j * ((b - a) / m)) = H := by
      rw [hH]; ring
    have e2 : a + j * H + i * (H / n) = a + j * ((b - a) / m) + i * (H / n) := by rw [hH]
    rw [e1, e2]
    push_cast
    ring_nf
  · have hi : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.2
    have hHn : 0 ≤ H / n := by positivity
    refine ⟨by nlinarith, ?_⟩
    have : (i : ℝ) * (H / n) ≤ n * (H / n) := mul_le_mul_of_nonneg_right hi hHn
    rw [mul_div_cancel₀ _ hnR.ne'] at this
    push_cast
    linarith

/-- **Convergence of the composite Newton–Cotes rules with nonnegative weights.** Let $n \ge 1$ with
$w_i \ge 0$ for all $i$, let $a \le b$, and let $f$ be continuous on $[a, b]$. Then
$I_{n,m}(f) \to \int_a^b f$ as $m \to \infty$. This is Property 9.1 of
[quarteroni2000numerical].

The proof is an instance of `Quadrature.tendsto_uniformMesh`. -/
theorem tendsto_compositeNewtonCotes (hn : 0 < n) (hw : ∀ i, 0 ≤ newtonCotesWeight n i)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun m => compositeNewtonCotes n f a b m) atTop (𝓝 (∫ t in a..b, f t)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hlim : Tendsto (fun m : ℕ => (b - a) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b - a)
  have h := tendsto_uniformMesh (g := f) (N := fun m => m + 1)
    (hs := fun m : ℕ => (b - a) / ((m : ℝ) + 1))
    (ω := fun i : Fin (n + 1) => newtonCotesWeight n i / n)
    (c := fun i : Fin (n + 1) => (i : ℝ) / n) hab hf (fun m => Nat.succ_pos m)
    (fun m => by push_cast; rfl) hlim (fun i => div_nonneg (hw i) hnR.le)
    (by rw [← Finset.sum_div, sum_newtonCotesWeight, div_self hnR.ne'])
    (fun i => ⟨by positivity, by
      rw [div_le_one hnR]
      exact_mod_cast Nat.lt_succ_iff.mp i.2⟩)
  refine h.congr fun m => ?_
  rw [compositeNewtonCotes]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [closedNewtonCotes, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  have e : a + ((j : ℝ) + 1) * ((b - a) / ((m : ℝ) + 1)) - (a + j * ((b - a) / ((m : ℝ) + 1)))
      = (b - a) / ((m : ℝ) + 1) := by ring
  rw [e]
  ring_nf

/-- **The error bound of order $H^{n+1}$ of the composite closed rules.** Let $n \ge 1$, $a < b$,
$m \ge 1$, $H = (b - a)/m$, let $f$ be of class $C^{n+1}$ on an open set $U \supseteq [a, b]$,
and let $|f^{(n+1)}| \le M$ on $[a, b]$. Then
$$\Bigl|\int_a^b f - I_{n,m}(f)\Bigr| \le \frac{b - a}{n} \cdot \frac{M}{(n + 1)!}
  \Bigl(\frac{H}{n}\Bigr)^{n+1} \int_0^n |\pi_{n+1}(s)| \, ds.$$

The $m$ panel errors are bounded by `Quadrature.abs_sub_closedNewtonCotes_le_of_contDiffOn` and
added. Unlike `Quadrature.abs_sub_compositeNewtonCotes_le`, this bound needs no sign condition
on the weights, which fails from $n = 8$ on, but it needs a smooth integrand. -/
theorem abs_sub_compositeNewtonCotes_le_of_contDiffOn (hn : 0 < n) (hab : a < b) {m : ℕ}
    (hm : 0 < m) {U : Set ℝ} (hU : IsOpen U) (hUab : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f U) {M : ℝ}
    (hM : ∀ t ∈ Icc a b, |iteratedDeriv (n + 1) f t| ≤ M) :
    |(∫ t in a..b, f t) - compositeNewtonCotes n f a b m|
      ≤ (b - a) / n * (M / (n + 1).factorial) * ((b - a) / m / n) ^ (n + 1)
        * ∫ s in (0 : ℝ)..(n : ℝ), |(intNodal n).eval s| := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set H : ℝ := (b - a) / m with hH
  have hHpos : 0 < H := by rw [hH]; positivity
  have hmH : (m : ℝ) * H = b - a := by rw [hH]; field_simp
  set C : ℝ := ∫ s in (0 : ℝ)..(n : ℝ), |(intNodal n).eval s| with hC
  set x : ℕ → ℝ := fun j => a + j * H with hxdef
  have hx0 : x 0 = a := by simp [hxdef]
  have hxm : x m = b := by simp only [hxdef]; linarith
  have hxstep : ∀ j : ℕ, x (j + 1) - x j = H := by
    intro j; simp only [hxdef]; push_cast; ring
  have hxlt : ∀ j : ℕ, x j < x (j + 1) := fun j => by linarith [hxstep j, hHpos]
  have hxmem : ∀ j ≤ m, x j ∈ Icc a b := by
    intro j hj
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    refine ⟨by simp only [hxdef]; nlinarith, ?_⟩
    simp only [hxdef]
    nlinarith
  have hxsub : ∀ j < m, Icc (x j) (x (j + 1)) ⊆ Icc a b := fun j hj =>
    Icc_subset_Icc (hxmem j hj.le).1 (hxmem (j + 1) hj).2
  -- the panel bound
  set c : ℝ := M / (n + 1).factorial * (H / n) ^ (n + 2) * C with hc
  have hpanel : ∀ j < m,
      |(∫ t in (x j)..(x (j + 1)), f t) - closedNewtonCotes n f (x j) (x (j + 1))| ≤ c := by
    intro j hj
    have h := abs_sub_closedNewtonCotes_le_of_contDiffOn hn (hxlt j) hU
      ((hxsub j hj).trans hUab) hf (M := M) fun t ht => hM t (hxsub j hj ht)
    rw [hxstep j] at h
    rw [hc]
    calc _ ≤ M / (n + 1).factorial * (H / n) ^ (n + 2) * C := h
      _ = _ := rfl
  have hint : ∀ j < m, IntervalIntegrable f volume (x j) (x (j + 1)) := fun j hj =>
    ((hf.continuousOn.mono ((hxsub j hj).trans hUab)).mono
      (by rw [uIcc_of_le (hxlt j).le])).intervalIntegrable
  have hcomp : compositeNewtonCotes n f a b m
      = ∑ j ∈ Finset.range m, closedNewtonCotes n f (x j) (x (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hxdef, hH]
    push_cast
    rfl
  have hsplit : (∫ t in a..b, f t) - compositeNewtonCotes n f a b m
      = ∑ j ∈ Finset.range m,
        ((∫ t in (x j)..(x (j + 1)), f t) - closedNewtonCotes n f (x j) (x (j + 1))) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [hx0, hxm] at hsum
    rw [hcomp, ← hsum, ← Finset.sum_sub_distrib]
  rw [hsplit]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun j hj => hpanel j (Finset.mem_range.mp hj)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc]
  have hpow : (H / n) ^ (n + 2) = H / n * (H / n) ^ (n + 1) := by ring
  rw [hpow]
  have hmul : (m : ℝ) * (M / (n + 1).factorial * (H / n * (H / n) ^ (n + 1)) * C)
      = ((m : ℝ) * H) / n * (M / (n + 1).factorial) * (H / n) ^ (n + 1) * C := by
    field_simp
  rw [hmul, hmH, hH]

/-- **Convergence of the composite closed rules for a smooth integrand.** Let $n \ge 1$, $a < b$,
and let $f$ be of class $C^{n+1}$ on an open set $U \supseteq [a, b]$. Then
$I_{n,m}(f) \to \int_a^b f$ as $m \to \infty$.

The bound of `Quadrature.abs_sub_compositeNewtonCotes_le_of_contDiffOn` is $O(m^{-(n+1)})$. This
complements `Quadrature.tendsto_compositeNewtonCotes`, which needs only the continuity of $f$
but needs nonnegative weights. -/
theorem tendsto_compositeNewtonCotes_of_contDiffOn (hn : 0 < n) (hab : a < b) {U : Set ℝ}
    (hU : IsOpen U) (hUab : Icc a b ⊆ U)
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f U) :
    Tendsto (fun m => compositeNewtonCotes n f a b m) atTop (𝓝 (∫ t in a..b, f t)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedDeriv_of_isOpen hU le_rfl).mono hUab)
  set C : ℝ := ∫ s in (0 : ℝ)..(n : ℝ), |(intNodal n).eval s| with hC
  set A : ℝ := (b - a) / n * (M / (n + 1).factorial) * ((b - a) / n) ^ (n + 1) * C with hA
  have hbound : ∀ m : ℕ, 0 < m →
      ‖compositeNewtonCotes n f a b m - ∫ t in a..b, f t‖ ≤ A * (1 / (m : ℝ)) ^ (n + 1) := by
    intro m hm
    have h := abs_sub_compositeNewtonCotes_le_of_contDiffOn hn hab hm hU hUab hf
      (M := M) fun t ht => by simpa [Real.norm_eq_abs] using hM t ht
    rw [Real.norm_eq_abs, abs_sub_comm]
    refine le_trans h (le_of_eq ?_)
    rw [hA, ← hC]
    rw [show (b - a) / (m : ℝ) / n = ((b - a) / n) * (1 / (m : ℝ)) by ring, mul_pow]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _)
    (eventually_atTop.2 ⟨1, fun m hm => hbound m hm⟩) ?_
  have hlim : Tendsto (fun m : ℕ => (1 / (m : ℝ)) ^ (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 := h1.pow (n + 1)
    rwa [zero_pow (Nat.succ_ne_zero n)] at h2
  simpa using hlim.const_mul A

end Composite

/-! ### Hermite quadrature and the corrected trapezoidal rule -/

section Hermite

variable {n : ℕ} {a b : ℝ}

/-- The **Hermite cardinal polynomials** $\mathcal{L}_k$ of the nodes $x_0, \dots, x_n$ are
$$\mathcal{L}_k = \Bigl(1 - \frac{\omega''(x_k)}{\omega'(x_k)} (X - x_k)\Bigr) \ell_k^2,$$
where $\ell_k$ is the Lagrange basis polynomial and $\omega$ the nodal polynomial of the nodes.
This is (9.28) of [quarteroni2000numerical].

For distinct nodes, $\mathcal{L}_k$ takes the value $1$ at $x_k$ and $0$ at the other nodes, and
its derivative vanishes at every node. If $\omega'(x_k) = 0$, the quotient has the value $0$ in
Lean. -/
noncomputable def hermiteBasisL (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ[X] :=
  (1 - C ((derivative (derivative (Lagrange.nodal Finset.univ x))).eval (x k)
      / (derivative (Lagrange.nodal Finset.univ x)).eval (x k)) * (X - C (x k)))
    * Lagrange.basis Finset.univ x k ^ 2

/-- The **Hermite cardinal polynomials** $\mathcal{M}_k$ of the nodes $x_0, \dots, x_n$ are
$\mathcal{M}_k = (X - x_k) \ell_k^2$, where $\ell_k$ is the Lagrange basis polynomial of the
nodes. This is (9.28) of [quarteroni2000numerical].

The polynomial $\mathcal{M}_k$ vanishes at every node, and for distinct nodes its derivative is
$1$ at $x_k$ and $0$ at the other nodes. -/
noncomputable def hermiteBasisM (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ[X] :=
  (X - C (x k)) * Lagrange.basis Finset.univ x k ^ 2

/-- For distinct nodes $x_0, \dots, x_n$, $\mathcal{L}_k(x_j) = \delta_{jk}$. -/
theorem hermiteBasisL_eval_node {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (k j : Fin (n + 1)) : (hermiteBasisL x k).eval (x j) = if j = k then 1 else 0 := by
  simp only [hermiteBasisL, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow]
  split_ifs with h
  · rw [h, Lagrange.eval_basis_self hx.injOn (Finset.mem_univ k), sub_self, mul_zero, sub_zero,
      one_pow, mul_one]
  · rw [Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ j)]
    ring

/-- For distinct nodes $x_0, \dots, x_n$, $\mathcal{L}_k'(x_j) = 0$ for all $j, k$. -/
theorem eval_derivative_hermiteBasisL {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (k j : Fin (n + 1)) : (derivative (hermiteBasisL x k)).eval (x j) = 0 := by
  have hnodal_ne : (derivative (Lagrange.nodal Finset.univ x)).eval (x k) ≠ 0 := by
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ k), Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 fun h => (Finset.mem_erase.1 hj).1 (hx h).symm
  simp only [hermiteBasisL, derivative_mul, derivative_sub, derivative_one, derivative_C,
    derivative_X, derivative_pow, eval_add, eval_mul, eval_sub, eval_one, eval_C, eval_X,
    eval_pow, eval_neg, eval_zero, zero_mul, zero_sub, mul_one, sub_zero, neg_mul]
  by_cases h : j = k
  · rw [h, Lagrange.eval_basis_self hx.injOn (Finset.mem_univ k),
      Lagrange.eval_derivative_basis_self hx k, sub_self, mul_zero, sub_zero]
    field_simp
    ring
  · rw [Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ j)]
    ring

/-- For all nodes $x_0, \dots, x_n$, $\mathcal{M}_k(x_j) = 0$ for all $j, k$. -/
theorem hermiteBasisM_eval_node (x : Fin (n + 1) → ℝ) (k j : Fin (n + 1)) :
    (hermiteBasisM x k).eval (x j) = 0 := by
  simp only [hermiteBasisM, eval_mul, eval_sub, eval_X, eval_C, eval_pow]
  by_cases h : j = k
  · rw [h, sub_self, zero_mul]
  · rw [Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ j)]
    ring

/-- For distinct nodes $x_0, \dots, x_n$, $\mathcal{M}_k'(x_j) = \delta_{jk}$. -/
theorem eval_derivative_hermiteBasisM {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (k j : Fin (n + 1)) : (derivative (hermiteBasisM x k)).eval (x j) = if j = k then 1 else 0 := by
  simp only [hermiteBasisM, derivative_mul, derivative_X_sub_C, one_mul, derivative_pow,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow]
  split_ifs with h
  · rw [h, Lagrange.eval_basis_self hx.injOn (Finset.mem_univ k), sub_self, zero_mul]
    ring
  · rw [Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ j)]
    ring

/-- For distinct nodes $x_0, \dots, x_n$, the Hermite cardinal polynomial $\mathcal{L}_k$ has degree
at most $2n + 1$. -/
theorem natDegree_hermiteBasisL_le {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (k : Fin (n + 1)) : (hermiteBasisL x k).natDegree ≤ 2 * n + 1 := by
  have hb : (Lagrange.basis Finset.univ x k ^ 2).natDegree ≤ 2 * n := by
    rw [natDegree_pow, Lagrange.natDegree_basis hx.injOn (Finset.mem_univ k)]
    simp
  have hl : (1 - C ((derivative (derivative (Lagrange.nodal Finset.univ x))).eval (x k)
      / (derivative (Lagrange.nodal Finset.univ x)).eval (x k)) * (X - C (x k))).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  exact (natDegree_mul_le).trans (by omega)

/-- For distinct nodes $x_0, \dots, x_n$, the Hermite cardinal polynomial $\mathcal{M}_k$ has degree
at most $2n + 1$. -/
theorem natDegree_hermiteBasisM_le {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (k : Fin (n + 1)) : (hermiteBasisM x k).natDegree ≤ 2 * n + 1 := by
  have hb : (Lagrange.basis Finset.univ x k ^ 2).natDegree ≤ 2 * n := by
    rw [natDegree_pow, Lagrange.natDegree_basis hx.injOn (Finset.mem_univ k)]
    simp
  exact (natDegree_mul_le).trans (by linarith [natDegree_X_sub_C_le (x k)])

/-- The **Hermite quadrature rule** at the nodes $x_0, \dots, x_n$ for the interval $[a, b]$,
applied to a function $f$ with derivative values $f'$, is
$$\sum_{k=0}^n \alpha_k f(x_k) + \sum_{k=0}^n \beta_k f'(x_k), \qquad \alpha_k = \int_a^b
  \mathcal{L}_k, \quad \beta_k = \int_a^b \mathcal{M}_k.$$
It is the integral of the Hermite interpolant of $f$ at the nodes. This is (9.29) of
[quarteroni2000numerical].

The derivative values are a separate function argument `f'`, and the nodes need not lie in
$[a, b]$. -/
noncomputable def hermiteQuadrature (x : Fin (n + 1) → ℝ) (a b : ℝ) (f f' : ℝ → ℝ) : ℝ :=
  ∑ k, (∫ t in a..b, (hermiteBasisL x k).eval t) * f (x k)
    + ∑ k, (∫ t in a..b, (hermiteBasisM x k).eval t) * f' (x k)

/-- **A polynomial of degree at most $2n + 1$ is its own Hermite interpolant.** Let
$x_0, \dots, x_n$ be distinct and let $p$ be a polynomial of degree at most $2n + 1$. Then
$$p = \sum_{k=0}^n p(x_k) \mathcal{L}_k + \sum_{k=0}^n p'(x_k) \mathcal{M}_k.$$

Both sides have degree at most $2n + 1$ and agree with multiplicity two at every node, so both
are the Hermite interpolant of $p$. -/
theorem eq_sum_hermiteBasis_of_degree_le {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    {p : ℝ[X]} (hp : p.degree ≤ (2 * n + 1 : ℕ)) :
    p = ∑ k, C (p.eval (x k)) * hermiteBasisL x k
      + ∑ k, C ((derivative p).eval (x k)) * hermiteBasisM x k := by
  have hsum : ∑ i : Fin (n + 1), ((fun _ => 1 : Fin (n + 1) → ℕ) i + 1) = 2 * n + 2 := by
    simp; ring
  have hdeg : ∀ q : ℝ[X], q.degree ≤ (2 * n + 1 : ℕ) →
      q.degree < ((∑ i : Fin (n + 1), ((fun _ => 1 : Fin (n + 1) → ℕ) i + 1) : ℕ) : WithBot ℕ) := by
    intro q hq
    rw [hsum]
    exact lt_of_le_of_lt hq (by exact_mod_cast (by omega : 2 * n + 1 < 2 * n + 2))
  set q : ℝ[X] := ∑ k, C (p.eval (x k)) * hermiteBasisL x k
      + ∑ k, C ((derivative p).eval (x k)) * hermiteBasisM x k with hq
  have hqdeg : q.degree ≤ (2 * n + 1 : ℕ) := by
    refine degree_le_of_natDegree_le ?_
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      exact (natDegree_C_mul_le _ _).trans (natDegree_hermiteBasisL_le hx k)
    · refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      exact (natDegree_C_mul_le _ _).trans (natDegree_hermiteBasisM_le hx k)
  -- both `p` and `q` are the Hermite interpolant of `p`
  have hp' := Hermite.eq_interpolate hx (m := fun _ => 1) (f := fun t => p.eval t) (hdeg p hp)
    fun i j hj => by rw [Polynomial.iteratedDeriv_eval]
  have hq' := Hermite.eq_interpolate hx (m := fun _ => 1) (f := fun t => p.eval t) (hdeg q hqdeg)
    fun i j hj => by
      rw [Polynomial.iteratedDeriv_eval]
      simp only
      interval_cases j
      · simp only [Function.iterate_zero, id, hq, eval_add, eval_finsetSum, eval_mul, eval_C,
          hermiteBasisL_eval_node hx, hermiteBasisM_eval_node, mul_zero, Finset.sum_const_zero,
          add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · simp only [Function.iterate_one, hq, derivative_add, derivative_sum, derivative_mul,
          derivative_C, zero_mul, zero_add, eval_add, eval_finsetSum, eval_mul, eval_C,
          eval_derivative_hermiteBasisL hx, eval_derivative_hermiteBasisM hx, mul_zero,
          Finset.sum_const_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hp', hq']

/-- **Hermite quadrature is exact to degree $2n + 1$.** Let $x_0, \dots, x_n$ be distinct, let
$a, b \in \mathbb{R}$, and let $p$ be a polynomial of degree at most $2n + 1$. Then $\int_a^b p$
equals the Hermite quadrature rule applied to $p$ with the derivative values $p'$. This is the
degree of exactness stated in §9.5 of [quarteroni2000numerical]. -/
theorem integral_eq_hermiteQuadrature_of_degree_le {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (a b : ℝ) {p : ℝ[X]} (hp : p.degree ≤ (2 * n + 1 : ℕ)) :
    (∫ t in a..b, p.eval t)
      = hermiteQuadrature x a b (fun t => p.eval t) (fun t => (derivative p).eval t) := by
  have hrep := eq_sum_hermiteBasis_of_degree_le hx hp
  conv_lhs => rw [hrep]
  simp only [eval_add, eval_finsetSum, eval_mul, eval_C]
  rw [integral_add
    ((by fun_prop : Continuous fun t => ∑ k, p.eval (x k) * (hermiteBasisL x k).eval t)
      |>.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t => ∑ k, (derivative p).eval (x k) * (hermiteBasisM x k).eval t)
      |>.intervalIntegrable _ _),
    integral_finsetSum fun k _ => ((Polynomial.continuous _).const_mul _).intervalIntegrable _ _,
    integral_finsetSum fun k _ => ((Polynomial.continuous _).const_mul _).intervalIntegrable _ _,
    hermiteQuadrature]
  simp only [integral_const_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The **corrected trapezoidal rule** on $[a, b]$, applied to $f$ with derivative values $f'$, is
$$\frac{b - a}{2} (f(a) + f(b)) + \frac{(b - a)^2}{12} (f'(a) - f'(b)).$$
It is the Hermite rule at the two nodes $a, b$
(`Quadrature.hermiteQuadrature_two_eq_correctedTrapezoid`). This is (9.30) of
[quarteroni2000numerical]. -/
noncomputable def correctedTrapezoid (f f' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) / 2 * (f a + f b) + (b - a) ^ 2 / 12 * (f' a - f' b)

/-- The **composite corrected trapezoidal rule** on $m$ panels of width $H = (b - a)/m$ is the
composite trapezoidal sum plus the end correction $H^2 (f'(a) - f'(b))/12$. The corrections at
the interior nodes cancel (`Quadrature.correctedTrapezoidSum_eq_sum`). This is (9.32) of
[quarteroni2000numerical], corrected.

[quarteroni2000numerical] prints the factor $(b - a)^2/12$ in (9.32). It should read $H^2/12$,
as in Program 75 of the book. -/
noncomputable def correctedTrapezoidSum (f f' : ℝ → ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  trapezoidSum f a ((b - a) / m) m + ((b - a) / m) ^ 2 / 12 * (f' a - f' b)

/-- **The Hermite rule at the two nodes $a, b$ is the corrected trapezoidal rule.** Let $a \neq b$.
Then for all $f$ and $f'$, the Hermite quadrature rule on $[a, b]$ at the nodes $a, b$ equals
the corrected trapezoidal rule. Its weights are $\alpha_0 = \alpha_1 = (b - a)/2$ and
$\beta_0 = -\beta_1 = (b - a)^2/12$.

The weights are read off the moment equations of the rule, which is exact to degree $3$, at the
polynomials $(x - a)^k$, $k \le 3$. -/
theorem hermiteQuadrature_two_eq_correctedTrapezoid (hab : a ≠ b) (f f' : ℝ → ℝ) :
    hermiteQuadrature ![a, b] a b f f' = correctedTrapezoid f f' a b := by
  have hinj : Function.Injective ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm]
  have hrule : ∀ g g' : ℝ → ℝ, hermiteQuadrature ![a, b] a b g g'
      = (∫ t in a..b, (hermiteBasisL ![a, b] 0).eval t) * g a
        + (∫ t in a..b, (hermiteBasisL ![a, b] 1).eval t) * g b
        + (∫ t in a..b, (hermiteBasisM ![a, b] 0).eval t) * g' a
        + (∫ t in a..b, (hermiteBasisM ![a, b] 1).eval t) * g' b := by
    intro g g'
    simp only [hermiteQuadrature, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  set A : ℝ := ∫ t in a..b, (hermiteBasisL ![a, b] 0).eval t with hA
  set B : ℝ := ∫ t in a..b, (hermiteBasisL ![a, b] 1).eval t with hB
  set C' : ℝ := ∫ t in a..b, (hermiteBasisM ![a, b] 0).eval t with hC
  set D : ℝ := ∫ t in a..b, (hermiteBasisM ![a, b] 1).eval t with hD
  set h : ℝ := b - a with hh
  have hne : h ≠ 0 := sub_ne_zero.2 hab.symm
  -- the moment equations at `(x - a)^k`, `1 ≤ k ≤ 3`
  have hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → h ^ (k + 1) / (k + 1)
      = B * h ^ k + C' * (if k = 1 then 1 else 0) + D * (k * h ^ (k - 1)) := by
    intro k hk1 hk
    have hdeg : ((X - C a) ^ k : ℝ[X]).degree ≤ (2 * 1 + 1 : ℕ) := by
      refine degree_le_of_natDegree_le ?_
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      omega
    have h1 := integral_eq_hermiteQuadrature_of_degree_le hinj a b hdeg
    rw [hrule] at h1
    simp only [eval_pow, eval_sub, eval_X, eval_C, derivative_pow, derivative_X_sub_C, mul_one,
      eval_mul, sub_self] at h1
    rw [integral_comp_sub_right (fun t => t ^ k), sub_self, integral_pow, zero_pow
      (Nat.succ_ne_zero k), sub_zero, ← hh, zero_pow (by omega : k ≠ 0), mul_zero, zero_add]
      at h1
    rw [h1]
    congr 2
    rcases eq_or_ne k 1 with rfl | hk1'
    · simp
    · simp only [hk1', ite_false]
      rw [zero_pow (by omega : k - 1 ≠ 0), mul_zero]
  have E1 := hmom 1 le_rfl (by norm_num)
  have E2 := hmom 2 (by norm_num) (by norm_num)
  have E3 := hmom 3 (by norm_num) (by norm_num)
  norm_num at E1 E2 E3
  -- the exactness at `1` gives `A + B = h`
  have hA' : A + B = h := by
    have h1 := integral_eq_hermiteQuadrature_of_degree_le hinj a b (p := 1)
      (by rw [degree_one]; exact_mod_cast Nat.zero_le _)
    rw [hrule] at h1
    simp only [eval_one, derivative_one, eval_zero, mul_one, mul_zero, add_zero,
      integral_const, smul_eq_mul] at h1
    linarith
  have hD' : D = -h ^ 2 / 12 := by
    have : h ^ 2 * D = h ^ 2 * (-h ^ 2 / 12) := by linear_combination -E3 + h * E2
    exact mul_left_cancel₀ (pow_ne_zero 2 hne) this
  have hB' : B = h / 2 := by
    have : h ^ 2 * B = h ^ 2 * (h / 2) := by
      rw [hD'] at E2
      linear_combination -E2
    exact mul_left_cancel₀ (pow_ne_zero 2 hne) this
  have hC' : C' = h ^ 2 / 12 := by
    rw [hB', hD'] at E1
    linarith
  have hA'' : A = h / 2 := by rw [hB'] at hA'; linarith
  rw [hrule, hA'', hB', hC', hD', correctedTrapezoid, hh]
  ring

/-- **The error of the corrected trapezoidal rule.** Let $a \le b$, and let $g$ be of class $C^4$ on
$[a, b]$ in the following sense: $g, g', g'', g_3$ have the derivatives $g', g'', g_3, g_4$ at
every point of $[a, b]$, and $g_4$ is continuous on $[a, b]$. Then there is $\xi \in [a, b]$
with
$$\int_a^b g - \Bigl(\frac{b - a}{2} (g(a) + g(b)) + \frac{(b - a)^2}{12} (g'(a) -
  g'(b))\Bigr) = \frac{(b - a)^5}{720} g_4(\xi).$$
This is (9.31) of [quarteroni2000numerical].

`Quadrature.integral_peanoKernel_mul_eq` writes the trapezoidal error as $-\frac{(b -
a)^2}{12}(g'(b) - g'(a)) + \int_a^b (t - a)^2 (t - b)^2 g_4(t) \, dt / 24$. So the corrected
trapezoidal error is the last integral, whose kernel is nonnegative and integrates to
$(b - a)^5/720$. -/
theorem exists_sub_correctedTrapezoid_eq (hab : a ≤ b) {g g' g'' g₃ g₄ : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Icc a b, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Icc a b, HasDerivAt g₃ (g₄ x) x) (hc₄ : ContinuousOn g₄ (Icc a b)) :
    ∃ ξ ∈ Icc a b,
      (∫ t in a..b, g t) - correctedTrapezoid g g' a b = (b - a) ^ 5 / 720 * g₄ ξ := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hcg'' : ContinuousOn g'' (Icc a b) := fun x hx =>
    (hg'' x hx).continuousAt.continuousWithinAt
  have hpe := sub_trapezoid_eq_integral_peanoKernel (g := g) (g' := g') (g'' := g'')
    (by rw [huIcc]; exact hg) (by rw [huIcc]; exact hg') (hcg''.intervalIntegrable_of_Icc hab)
  have hem := integral_peanoKernel_mul_eq (α := a) (β := b) (g' := g') (g'' := g'') (g₃ := g₃)
    (g₄ := g₄) (by rw [huIcc]; exact hg') (by rw [huIcc]; exact hg'') (by rw [huIcc]; exact hg₃)
    (hc₄.intervalIntegrable_of_Icc hab)
  obtain ⟨ξ, hξ, hξval⟩ := exists_integral_mul_eq_mul_integral hab
    (by fun_prop : Continuous fun t => (t - a) ^ 2 * (t - b) ^ 2 / 24).continuousOn hc₄
    fun t _ => by positivity
  refine ⟨ξ, hξ, ?_⟩
  rw [correctedTrapezoid]
  rw [integral_peanoKernel_sq] at hξval
  linarith

/-- **The composite corrected trapezoidal rule is the sum of the panel rules.** For all $f$, $f'$,
$a$, $b$ and $m$, the composite corrected trapezoidal rule on $m$ panels equals the sum over
$j < m$ of the corrected trapezoidal rule on the panel $[a + jH, a + (j + 1)H]$,
$H = (b - a)/m$. This is the remark after (9.32) of [quarteroni2000numerical].

The derivative corrections at the interior nodes telescope. -/
theorem correctedTrapezoidSum_eq_sum (f f' : ℝ → ℝ) (a b : ℝ) (m : ℕ) :
    correctedTrapezoidSum f f' a b m
      = ∑ j ∈ Finset.range m,
          correctedTrapezoid f f' (a + j * ((b - a) / m)) (a + (j + 1) * ((b - a) / m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [correctedTrapezoidSum, trapezoidSum]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set H : ℝ := (b - a) / m with hH
  have hb : a + (m : ℝ) * H = b := by rw [hH, mul_div_cancel₀ _ hmR.ne']; ring
  have hstep : ∀ j : ℕ, a + ((j : ℝ) + 1) * H - (a + j * H) = H := fun j => by ring
  have htel : ∑ j ∈ Finset.range m, (f' (a + j * H) - f' (a + (j + 1) * H)) = f' a - f' b := by
    have := Finset.sum_range_sub' (fun j : ℕ => f' (a + j * H)) m
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ] at this
    rw [this, hb]
  simp only [correctedTrapezoid, hstep]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum (Finset.range m) _ (H ^ 2 / 12), htel,
    correctedTrapezoidSum, trapezoidSum]

/-- **The composite corrected trapezoidal error in mean value form.** Let $a < b$, $m \ge 1$ and
$H = (b - a)/m$, and let $g$ be of class $C^4$ on $[a, b]$ in the sense of
`Quadrature.exists_sub_correctedTrapezoid_eq`, with the chain of derivatives
$g', g'', g_3, g_4$. Then there is $\xi \in [a, b]$ with
$$\int_a^b g - C_m(g) = \frac{(b - a) H^4}{720} g_4(\xi),$$
where $C_m(g)$ is the composite corrected trapezoidal rule `Quadrature.correctedTrapezoidSum` on
$m$ panels, applied to $g$ with the derivative $g'$. This is the order $4$ observed in Example
9.5 of [quarteroni2000numerical]. -/
theorem sub_correctedTrapezoidSum_eq (hab : a < b) {m : ℕ} (hm : 0 < m) {g g' g'' g₃ g₄ : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Icc a b, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Icc a b, HasDerivAt g₃ (g₄ x) x) (hc₄ : ContinuousOn g₄ (Icc a b)) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, g t) - correctedTrapezoidSum g g' a b m
      = (b - a) * ((b - a) / m) ^ 4 / 720 * g₄ ξ := by
  set H : ℝ := (b - a) / m with hH
  have hHpos : 0 < H := by rw [hH]; positivity
  have hmH : (m : ℝ) * H = b - a := by rw [hH]; field_simp
  set x : ℕ → ℝ := fun j => a + j * H with hxdef
  have hx0 : x 0 = a := by simp [hxdef]
  have hxm : x m = b := by simp only [hxdef]; linarith
  have hxstep : ∀ j : ℕ, x (j + 1) - x j = H := by
    intro j; simp only [hxdef]; push_cast; ring
  have hxle : ∀ j : ℕ, x j ≤ x (j + 1) := fun j => by linarith [hxstep j, hHpos]
  have hxmem : ∀ j ≤ m, x j ∈ Icc a b := fun j hj => mesh_mem hab.le hm hj
  have hxsub : ∀ j < m, Icc (x j) (x (j + 1)) ⊆ Icc a b := fun j hj =>
    Icc_subset_Icc (hxmem j hj.le).1 (hxmem (j + 1) hj).2
  have hpanel : ∀ j < m, ∃ ξ ∈ Icc (x j) (x (j + 1)),
      (∫ t in (x j)..(x (j + 1)), g t) - correctedTrapezoid g g' (x j) (x (j + 1))
        = H ^ 5 / 720 * g₄ ξ := by
    intro j hj
    obtain ⟨ξ, hξ, h⟩ := exists_sub_correctedTrapezoid_eq (hxle j)
      (fun y hy => hg y (hxsub j hj hy)) (fun y hy => hg' y (hxsub j hj hy))
      (fun y hy => hg'' y (hxsub j hj hy)) (fun y hy => hg₃ y (hxsub j hj hy))
      (hc₄.mono (hxsub j hj))
    exact ⟨ξ, hξ, by rw [h, hxstep j]⟩
  choose! ξ hξmem hξeq using hpanel
  have hint : ∀ j < m, IntervalIntegrable g volume (x j) (x (j + 1)) := by
    intro j hj
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    exact (hg y (hxsub j hj (by rwa [uIcc_of_le (hxle j)] at hy))).continuousAt
      |>.continuousWithinAt
  have hcomp : correctedTrapezoidSum g g' a b m
      = ∑ j ∈ Finset.range m, correctedTrapezoid g g' (x j) (x (j + 1)) := by
    rw [correctedTrapezoidSum_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hxdef, hH]
    push_cast
    rfl
  have hsplit : (∫ t in a..b, g t) - correctedTrapezoidSum g g' a b m
      = ∑ j ∈ Finset.range m, H ^ 5 / 720 * g₄ (ξ j) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [hx0, hxm] at hsum
    rw [hcomp, ← hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => hξeq j (Finset.mem_range.mp hj)
  obtain ⟨η, hη, hsum⟩ := exists_sum_mul_eq_of_forall_mem hab.le hc₄
    (fun j hj => hxsub j hj (hξmem j hj)) (H ^ 5 / 720)
  refine ⟨η, hη, ?_⟩
  rw [hsplit, hsum, ← hmH]
  ring

end Hermite

/-! ### The a posteriori estimate of adaptive Simpson quadrature -/

section Adaptive

variable {α β : ℝ} {g g' g'' g₃ g₄ : ℝ → ℝ}

/-- **The a posteriori error estimate of adaptive Simpson quadrature.** Let $\alpha < \beta$ and
$h_0 = (\beta - \alpha)/2$. Let $g$ be of class $C^4$ on $[\alpha, \beta]$, with the chain of
derivatives $g', g'', g_3, g_4$ on $[\alpha, \beta]$ and $g_4$ continuous there, and let
$|g_4(u) - g_4(v)| \le \omega$ for all $u, v \in [\alpha, \beta]$. Let $S$ be Simpson's rule on
$[\alpha, \beta]$ with one panel and $S_2$ the composite Simpson rule with two panels of width
$h_0$. Then
$$\Bigl|\Bigl(\int_\alpha^\beta g - S_2\Bigr) + \frac{S - S_2}{15}\Bigr| \le \frac{h_0^5}{1350}
  \omega.$$
This makes the estimator (9.42)–(9.44) of [quarteroni2000numerical] rigorous.

The two mean value formulas $\int g - S = -(2h_0)^5 g_4(\xi)/2880$ and $\int g - S_2 = -(2h_0)^5
g_4(\xi_2)/(16 \cdot 2880)$ show that the combination is
$(2h_0)^5 (g_4(\xi) - g_4(\xi_2))/43200$. The estimate $|I - S_2| \simeq |S - S_2|/15$ of the
book is this bound with $\omega$ neglected. Note the sign: $I - S_2 \approx -(S - S_2)/15$. The
rules are `Quadrature.simpsonSum` with one panel of width $\beta - \alpha$ and with two panels
of width $h_0$. -/
theorem abs_sub_simpson_add_estimate_le (hαβ : α < β)
    (hg : ∀ x ∈ Icc α β, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Icc α β, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Icc α β, HasDerivAt g'' (g₃ x) x)
    (hg₃ : ∀ x ∈ Icc α β, HasDerivAt g₃ (g₄ x) x) (hc₄ : ContinuousOn g₄ (Icc α β)) {ω : ℝ}
    (hω : ∀ u ∈ Icc α β, ∀ v ∈ Icc α β, |g₄ u - g₄ v| ≤ ω) :
    |((∫ t in α..β, g t) - simpsonSum g α ((β - α) / 2) 2)
        + (simpsonSum g α (β - α) 1 - simpsonSum g α ((β - α) / 2) 2) / 15|
      ≤ ((β - α) / 2) ^ 5 / 1350 * ω := by
  obtain ⟨ξ, hξ, h1⟩ := sub_composite_simpson_eq hαβ one_pos (by simp : β - α = (β - α) / (1 : ℕ))
    hg hg' hg'' hg₃ hc₄
  obtain ⟨ξ₂, hξ₂, h2⟩ := sub_composite_simpson_eq hαβ two_pos
    (by push_cast; rfl : (β - α) / 2 = (β - α) / (2 : ℕ)) hg hg' hg'' hg₃ hc₄
  have hcomb : ((∫ t in α..β, g t) - simpsonSum g α ((β - α) / 2) 2)
      + (simpsonSum g α (β - α) 1 - simpsonSum g α ((β - α) / 2) 2) / 15
      = ((β - α) / 2) ^ 5 / 1350 * (g₄ ξ - g₄ ξ₂) := by
    have e : simpsonSum g α (β - α) 1 - simpsonSum g α ((β - α) / 2) 2
        = ((∫ t in α..β, g t) - simpsonSum g α ((β - α) / 2) 2)
          - ((∫ t in α..β, g t) - simpsonSum g α (β - α) 1) := by ring
    rw [e, h1, h2]
    ring
  rw [hcomb, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((β - α) / 2) ^ 5 / 1350)]
  exact mul_le_mul_of_nonneg_left (hω ξ hξ ξ₂ hξ₂) (by positivity)

end Adaptive

end Quadrature
