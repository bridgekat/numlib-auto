/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.CartisGouldTointPartII.Section01
import NumlibSurface.Papers.CartisGouldTointPartII.Section02
import NumlibSurface.Papers.CartisGouldTointPartII.Section03
import NumlibSurface.Papers.CartisGouldTointPartII.Section04
import NumlibSurface.Papers.CartisGouldTointPartII.Section05

set_option linter.style.longLine false in
/-!
# Cartis, Gould and Toint, *Adaptive cubic regularisation methods for unconstrained optimization. Part II*

This library formalizes the numbered results of C. Cartis, N. I. M. Gould and Ph. L. Toint,
*Adaptive cubic regularisation methods for unconstrained optimization. Part II: worst-case
function- and derivative-evaluation complexity* [cartis2011adaptiveII]. The paper bounds the number
of iterations, and hence of evaluations of $f$ and its derivatives, that the adaptive cubic
regularisation method (ARC) needs to reach $\|g_k\| \le \epsilon$. The bound is $O(\epsilon^{-2})$
when the step gives at least the Cauchy decrease of the cubic model, and $O(\epsilon^{-3/2})$ for
the variant $\mathrm{ARC}_{(\mathrm{S})}$, whose step minimizes the model over a subspace and
satisfies the stopping test TC.s. The paper also bounds by $O(\epsilon^{-3})$ the number of
iterations until the model Hessian has approximately nonnegative curvature in the subspaces. The
proofs specialize the backbone modules `Numlib.Optimization.ModelBased.CubicRegularization` (runs of
ARC and estimates for one iteration), `Numlib.Optimization.ModelBased.RegularizationUpdate` (the
update of $\sigma_k$ and the count of unsuccessful iterations),
`Numlib.Optimization.Subproblem.CauchyStep`, `Numlib.Optimization.Subproblem.SubspaceMinimizer`,
`Numlib.Optimization.Subproblem.Stopping` and `Numlib.Optimization.Subproblem.MinCurvature` (the
model subproblem), `Numlib.Optimization.ModelBased.QuadraticModel` (Taylor estimates) and
`Numlib.Optimization.Complexity.Telescoping` (counting successful iterations).

## Coverage

The paper has 13 numbered results: Theorems 2.1–2.2, Lemmas 3.1–3.3, 4.1–4.2 and 5.1–5.2, and
Corollaries 3.4 and 5.3–5.5. All 13 are formalized, some with the deviations listed below.
Theorem 2.1 is false as printed: the library gives a counterexample and proves a corrected
statement. Algorithms 2.1 and 4.1 are formulated as predicates on the sequences of iterates,
steps, regularisation weights and Hessian approximations. The assumptions AF.1, AF.3, AF.4, AF.6,
AM.1, AM.4, the test TC.s, and the numbered displays that the statements use are formalized with
them. The introduction, the remarks that cite convergence results of Part I [cartis2011adaptiveI],
and the conclusions are out of scope.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | the problem (1.1) and the cubic model (1.2) |
| §2 A cubic regularisation framework | `Section02` | AF.1, Algorithm 2.1, (2.2)–(2.17); Theorems 2.1–2.2 |
| §3 A bound based on the Cauchy condition | `Section03` | AM.1, AF.4; Lemma 3.1, (2.7); Lemmas 3.2–3.3, Corollary 3.4 |
| §4 A second-order ARC algorithm | `Section04` | (4.1)–(4.8), TC.s, Algorithm 4.1; Lemmas 4.1–4.2 |
| §5 Bounds for $\mathrm{ARC}_{(\mathrm{S})}$ | `Section05` | AF.3, AF.6, AM.4; Lemmas 5.1–5.2, Corollaries 5.3–5.5 |

## Conventions

* Theorem 2.2 is `CartisGouldTointPartII.theorem_2_2`, part (i) of Lemma 3.1 is
  `CartisGouldTointPartII.lemma_3_1_i`, and display (2.10) is `CartisGouldTointPartII.eq_2_10`.
  All declarations are in the namespace `CartisGouldTointPartII`.
* An item whose statement has several unlabelled parts is split into `_i`, `_ii`, `_iii` in the
  order of the source: the two parts of Corollary 3.4 are `CartisGouldTointPartII.corollary_3_4_i`
  and `CartisGouldTointPartII.corollary_3_4_ii`. Remarks are named after the display that they
  state, as `CartisGouldTointPartII.remark_5_35`.
* Since Theorem 2.1 is false as printed, there is no `theorem_2_1`. The corrected bounds (2.13) and
  (2.14) are `CartisGouldTointPartII.theorem_2_1_of_le_succ` and
  `CartisGouldTointPartII.theorem_2_1_sigmaMin_of_le_succ`, and the counterexamples are
  `CartisGouldTointPartII.counterexample_2_1` and
  `CartisGouldTointPartII.counterexample_2_1_of_run`.
* $\mathbb{R}^n$ is `EuclideanSpace ℝ (Fin n)`. The Hessian approximation $B_k$ is a symmetric
  continuous linear map of $\mathbb{R}^n$, $g_k$ is `gradient f (x k)`, and $H(x)$ is
  `Optimization.hessianOperator f x`.
* A run of ARC is a sequence $(x_k, s_k, \sigma_k, B_k)_{k \ge 0}$ that satisfies the steps of the
  algorithm at every iteration. The run terminates at the first iteration $k$ with
  $m_k(s_k) \ge f(x_k)$, that is, at which (2.6) fails; iteration $k$ is *reached* if (2.6) holds
  at every $j < k$.
* The matrix $Q_k$ with orthonormal columns spanning the subspace $\mathcal{L}_k$ is replaced by
  $\mathcal{L}_k$ itself, and $\lambda_{\min}(Q_k^T B_k Q_k)$ by
  `Subproblem.leftmostOn (B k) (L k)`, the least Rayleigh quotient of $B_k$ on $\mathcal{L}_k$,
  which does not depend on the choice of $Q_k$. On the zero subspace it is $0$.

## Deviations from the source

**Section 2.**

* **Theorem 2.1** (correction). The hypothesis $\sigma_k \le \bar\sigma$ for $k \le j$ implies
  neither (2.13) nor (2.14); the bounds also need $\sigma_{j+1} \le \bar\sigma$. See
  `CartisGouldTointPartII.counterexample_2_1_of_run` and
  `CartisGouldTointPartII.theorem_2_1_of_le_succ`.
* **Theorem 2.1** (generalization). The bounds hold for all real sequences that satisfy the update
  (2.5). See `CartisGouldTointPartII.theorem_2_1_of_le_succ`.
* **(2.10)** (reading). The condition is required only before termination. See
  `CartisGouldTointPartII.eq_2_10`.
* **(2.16)** (generalization). $F_k$ and $\epsilon$ are any real numbers. See
  `CartisGouldTointPartII.eq_2_16`.
* **Theorem 2.2** (reading). "$\{f(x_k)\}$ bounded below" means $f(x_k) \ge f_{\mathrm{low}}$ at
  every reached iteration. See `CartisGouldTointPartII.theorem_2_2`.

**Section 3.**

* **Lemmas 3.2–3.3, Corollary 3.4** (reading). The trial points $x_k + s_k$, not only the
  iterates, lie in the convex set $X$ of AF.4. See `CartisGouldTointPartII.lemma_3_2`.
* **Lemma 3.3** (generalization). The bound on $\sigma_k$ also holds at $k = j + 1$. See
  `CartisGouldTointPartII.lemma_3_3`.
* **Corollary 3.4** (reading). "Bounded below" is read at reached iterations, and part (i) is
  stated for every $j$ with $\|g_k\| > \epsilon$ for all $k \le j$. See
  `CartisGouldTointPartII.corollary_3_4_i`.

**Section 4.**

* **Lemma 4.1, (4.3)** (reading). $Q_k^T B_k Q_k + \sigma_k\|s_k\| I \succeq 0$ is stated as
  $d^T B_k d + \sigma_k\|s_k\|\|d\|^2 \ge 0$ for all $d \in \mathcal{L}_k$. See
  `CartisGouldTointPartII.lemma_4_1`.
* **TC.s** (reading). The gradient of the model is written out as
  $g_k + B_k s_k + \sigma_k \|s_k\| s_k$, its value for symmetric $B_k$. See
  `CartisGouldTointPartII.TCs`.
* **Remark after (4.6)** (generalization). A local minimizer of the model satisfies TC.s for every
  $\kappa_\theta \ge 0$. See `CartisGouldTointPartII.tcs_of_isLocalMin`.

**Section 5.**

* **AM.4** (generalization). The constant $C$ may be $0$, which covers $B_k = H(x_k)$. See
  `CartisGouldTointPartII.AssumptionAM4`.
* **Lemma 5.1** (reading). The bound on $\sigma_k$ holds at every reached iteration. See
  `CartisGouldTointPartII.lemma_5_1`.
* **Corollaries 5.3–5.5** (generalization). AM.1 is not assumed, and Corollary 5.4 does not
  assume AF.4. See `CartisGouldTointPartII.corollary_5_3_i`.
* **Corollary 5.5** (correction). The printed constant
  $\kappa^s_{\mathrm{fs}} = \kappa^s_S + \kappa_{\mathrm{curv}} + 1$ does not follow from the
  proof, since a successful iteration can lie in neither of the two counted sets; the library
  proves the bound with $2(\kappa^s_S + \kappa_{\mathrm{curv}}) + 3$. No counterexample to the
  printed constant is known: the printed form is not established, not refuted. See
  `CartisGouldTointPartII.corollary_5_5`.
* **Corollary 5.5** (reading). Condition (2.6) is assumed at $k = 0$. See
  `CartisGouldTointPartII.corollary_5_5`.
* **Corollaries 5.4–5.5 and (5.35)** (reading). $\lambda_{\min}(Q_k^T B_k Q_k)$ is the least
  Rayleigh quotient of $B_k$ on $\mathcal{L}_k$. See `CartisGouldTointPartII.remark_5_35`.

## Not formalized

**Section 4.**

* **Remark after (4.8)** on Lanczos bases. It is a probabilistic remark without a precise
  statement.

**Section 5.**

* **Remark after Corollary 5.3** on models with the term $\sigma_k\|s\|^\alpha/\alpha$. The
  paper says only that "one can show" the bound, without hypotheses on the step.
* **Remark after Corollary 5.4** on negative curvature along $s_k$. It is the special case of
  `CartisGouldTointPartII.corollary_5_4_i` with $\mathcal{L}_k$ spanned by $s_k$, and is not
  stated separately.
* **Text after (5.37)** that the number of iterations is $O(\epsilon_3^{-3})$. It is an informal
  application of Corollary 5.4.
* **Remark on $B_k = H(x_k)$** recovering the bound of Nesterov and Polyak. It is the special case
  of Corollary 5.4 with $C = 0$ and $\mathcal{L}_k = \mathbb{R}^n$, and is not stated separately.

**All sections.**

* **Remarks citing Part I** on global and local convergence. They refer to results of
  [cartis2011adaptiveI].
-/
