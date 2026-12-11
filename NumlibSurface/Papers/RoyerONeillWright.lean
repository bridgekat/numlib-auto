/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.RoyerONeillWright.Section01
import NumlibSurface.Papers.RoyerONeillWright.Section02
import NumlibSurface.Papers.RoyerONeillWright.Section03
import NumlibSurface.Papers.RoyerONeillWright.Section04
import NumlibSurface.Papers.RoyerONeillWright.AppendixA
import NumlibSurface.Papers.RoyerONeillWright.AppendixB
import NumlibSurface.Papers.RoyerONeillWright.AppendixC

set_option linter.style.longLine false in
/-!
# Royer, O'Neill and Wright, *A Newton-CG algorithm with complexity guarantees for smooth unconstrained optimization*

This library formalizes the paper [royer2020newton] by C. W. Royer, M. O'Neill and S. J. Wright
(Math. Program. 180 (2020)). The paper minimizes a nonconvex function $f : \mathbb{R}^n \to
\mathbb{R}$ with a Lipschitz continuous Hessian by a line-search Newton-CG method. Each iteration
applies a capped conjugate gradient method to the damped Newton system
$(\nabla^2 f(x_k) + 2\varepsilon_H I) d = -\nabla f(x_k)$, which returns either an inexact Newton
step or a direction of negative curvature, and falls back on a minimum eigenvalue oracle when the
gradient is small. The paper bounds the number of iterations and of Hessian-vector products needed
to reach a point with $\|\nabla f(x)\| \le \varepsilon_g$ and
$\lambda_{\min}(\nabla^2 f(x)) \ge -\varepsilon_H$, deterministically for the first-order
condition and with high probability for the second-order one. The library formalizes every
numbered assumption, algorithm, lemma, theorem and corollary of the paper and its appendices. The
proofs specialize the backbone modules `Numlib.NumericalLinearAlgebra.Krylov.CappedCG`,
`Numlib.NumericalLinearAlgebra.Krylov.CG.PositivePrefix`,
`Numlib.NumericalLinearAlgebra.Krylov.CG.GeometricDecay`,
`Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos` (with the Kuczyński–Woźniakowski bound
for randomized Lanczos proved in full), `Numlib.RingTheory.Polynomial.ChebyshevFourthKind`,
`Numlib.MeasureTheory.Constructions.UniformSphere`, `Numlib.Probability.AdaptiveTrials`,
`Numlib.Optimization.LineSearch.CubicDecrease`, `Numlib.Optimization.NewtonCG`,
`Numlib.Optimization.NewtonCG.MinEigOracle` and `Numlib.Optimization.NewtonCG.Complexity`.

## Coverage

Every numbered item is formalized: Assumptions 1–3, Algorithms 1, 3, 4 and 5, Procedure 2,
Lemmas 1–10, Theorems 1–5 and Corollaries 1–3, together with the remarks after Assumption 3 and
after Lemma 10, which state that the Lanczos, CG and adaptive Lanczos oracles satisfy
Assumption 3. The displays formalized as declarations of their
own are (2)–(5), (8), (27), (38)–(43), (46), (49), (53), (57), (60), (64), (65), (74) and (77);
the other displays are parts of these statements or steps of proofs. Section 2 surveys the
literature and has only condition (5); Section 5 (discussion) has no statement.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | (2), Assumptions 1–2, (3), (4) |
| §2 Complexity in nonconvex optimization | `Section02` | (5) |
| §3 Damped-Newton/Capped-CG method with negative curvature steps | `Section03` | Algorithm 1, Lemma 1, (8), Procedure 2, Lemma 2, Theorem 1, Algorithm 3 |
| §4 Complexity analysis | `Section04` | Theorem 2, Lemmas 3–6, Theorem 3, Corollary 1, (27), Assumption 3 and the remark after it, Theorem 4, Corollary 2 |
| Appendix A Linear conjugate gradient: relevant properties | `AppendixA` | Algorithm 4, (38)–(40), Lemmas 7–8 |
| Appendix B Implementing Procedure 2 via Lanczos and conjugate gradient | `AppendixB` | (41)–(43), Lemma 9, (46), (49), Theorem 5, Corollary 3, Algorithm 5, (53), Lemma 10 and the remark after it |
| Appendix C Proof of Theorem 2 | `AppendixC` | (57), (60), (64), (65), (74), (77) |

## Conventions

* A declaration is named for the item that it states: Lemma 7 is `RoyerONeillWright.lemma_7`,
  Algorithm 4 is `RoyerONeillWright.algorithm_4`, Assumption 1 is
  `RoyerONeillWright.Assumption1`, and display (38) is `RoyerONeillWright.equation_38`. The
  numbered properties of Lemma 7 are also stated one by one, as
  `RoyerONeillWright.lemma_7_property_1` to `RoyerONeillWright.lemma_7_property_8`. All
  declarations are in the namespace `RoyerONeillWright`, and the module `SectionNN` formalizes §N.
* The space $\mathbb{R}^n$ is a finite-dimensional real inner product space $E$, with
  $n = \operatorname{finrank} E$. The product $u^\top v$ is the inner product `⟪u, v⟫`.
* The gradient $\nabla f(x)$ is `gradient f x` and the Hessian $\nabla^2 f(x)$ is the bounded
  operator `Optimization.hessianOperator f x`. $\lambda_{\min}(\nabla^2 f(x))$ is
  `minCurvature (iteratedFDeriv ℝ 2 f x)`; for an operator $H$ the statements of Section 3 and
  Appendix B use $\lambda_{\min}(H) = \inf_{v \ne 0} v^\top H v / \|v\|^2$, as the infimum of
  `H.rayleighQuotient`.
* A matrix $\bar H$ of the conjugate gradient appendices is an operator `H : E →L[ℝ] E`, and
  "symmetric" is `(H : E →ₗ[ℝ] E).IsSymmetric`.
* The paper's Krylov subspace $\mathcal{K}_t(b, H)$ of (41) is spanned by $b, \dots, H^t b$, so it
  is `Krylov.subspace H b (t + 1)`; "$k$ iterations" of Lanczos or CG is the $k$-dimensional
  subspace.
* "With probability" refers to `MeasureTheory.Measure.uniformSphere E` for one random vector, and
  to `MeasureTheory.Measure.infinitePi` of the seed law for the oracle calls of Algorithm 3. A
  randomized algorithm is a function of its seeds, and a probability bound is a bound on the outer
  measure of the failure set.

## Deviations from the source

* **Assumption 2** (reading). The open neighbourhood "that includes the trial points generated by
  the algorithm" is replaced by a set $C \supseteq \mathcal{L}_f(x_0)$; Section 4 requires the
  closed $\max\{1.1U_g/\varepsilon_H, U_H\}$-neighbourhood of the level set to lie in $C$. See
  `RoyerONeillWright.Assumption2` and `RoyerONeillWright.StandingHypotheses`.
* **Display (4)** (reading). "Assumption 2 is satisfied at $x$ and $x + d$" is read as: the segment
  $[x, x + d]$ lies in $C$. See `RoyerONeillWright.equation_4`.
* **Corollaries 1 and 2** (reading). The condition $M \le U_H$ on the values of $M$ used or
  calculated by Algorithm 1 is imposed on the input $M$. See `RoyerONeillWright.corollary_1` and
  `RoyerONeillWright.corollary_2`.
* **Lemma 1** (generalization). $\varepsilon > 0$ suffices. See `RoyerONeillWright.lemma_1`.
* **Display (8)** (typo). The intended statements are $J \le \lceil \dots \rceil$ and
  $\min\{n, J\} \le \min\{n, \lceil \dots \rceil\}$. See `RoyerONeillWright.equation_8`.
* **Lemma 2** (reading). "$k$ iterations" is the $k$-dimensional Krylov subspace,
  $\delta \in (0, 1)$, and the probability bounds the outer measure of the failure set. See
  `RoyerONeillWright.lemma_2`.
* **Theorem 1** (reading). "$\lambda_{\min}(H) \ge -\varepsilon$ with probability $1 - \delta$"
  bounds the probability of running (9) iterations without nonpositive curvature although
  $\lambda_{\min}(H) < -\varepsilon$. See `RoyerONeillWright.theorem_1`.
* **Algorithm 3** (reading). $\operatorname{sgn}(0) = 1$ in the rescaling, and the method is
  driven by a sequence of oracle seeds. See `RoyerONeillWright.algorithm_3`.
* **Theorem 2** (generalization). The setting of Lemma 1 is not needed. See
  `RoyerONeillWright.theorem_2`.
* **Lemma 3** (generalization). Only twice continuous differentiability at $x_k$ is needed. See
  `RoyerONeillWright.lemma_3`.
* **Lemmas 4 and 5** (reading). $[\,\cdot\,]_+$ is $\lceil\cdot\rceil_+$, and $x_k$ is any point
  of the level set. See `RoyerONeillWright.lemma_4` and `RoyerONeillWright.lemma_5`.
* **Assumption 3** (reading). For every symmetric $H$ with $\|H\| \le U_H$, the seeds giving a
  false certificate or more than $N_{meo}$ products have outer probability at most $\delta$; the
  constant $\mathcal{C}_{meo} \ge 0$ is arbitrary. See `RoyerONeillWright.Assumption3`.
* **Remark after Assumption 3** (reading). $\delta \in (0, 1)$. See
  `RoyerONeillWright.assumption_3_remark`.
* **Theorem 4** (reading). Outer probability of correct termination, with no measurability
  hypothesis; the bound on incorrect termination assumes a measurable event. See
  `RoyerONeillWright.theorem_4`.
* **Corollary 2** (reading). The probability bound is on the outer measure, as in Theorem 4. See
  `RoyerONeillWright.corollary_2`.
* **Lemma 7, Properties 1 and 6** (generalization). Property 1 holds for every $i$, and Property 6
  needs no symmetry. See `RoyerONeillWright.lemma_7_property_1` and
  `RoyerONeillWright.lemma_7_property_6`.
* **Lemma 8** (generalization). Stated for Algorithm 4 with any symmetric $\bar H$ that has
  positive curvature along $p_0, \dots, p_j$, which covers Algorithm 1. See
  `RoyerONeillWright.lemma_8`.
* **Display (43)** (typo). The printed $(a_1, a_2) \in \mathbb{R}^2$ omits $a_2 \ne 0$; as
  printed, the shift invariance is literally false for $a_2 = 0$. See
  `RoyerONeillWright.equation_43`.
* **Lemma 9** (reading). The Ritz values are indexed as in (42). See `RoyerONeillWright.lemma_9`.
* **Lemma 9** (generalization). $\delta \in (0, 1)$ is not needed. See
  `RoyerONeillWright.lemma_9`.
* **Theorem 5** (generalization). $\|b\| = 1$ is not needed. See `RoyerONeillWright.theorem_5`.
* **Corollary 3** (typo). "Unit ball" is the unit sphere. See `RoyerONeillWright.corollary_3_a`.
* **Corollary 3** (reading). $\delta \in (0, 1)$, and part (b) bounds the probability of a missed
  detection. See `RoyerONeillWright.corollary_3_a` and `RoyerONeillWright.corollary_3_b`.
* **Algorithm 5** (typo). $j_{total} = \min\{n, \dots\}$, not $\min\{j_M, \dots\}$. See
  `RoyerONeillWright.algorithm_5`.
* **Algorithm 5, Lemma 10 and the remark after it** (reading). $\delta \in (0, 1)$, not
  $[0, 1)$. See `RoyerONeillWright.lemma_10` and `RoyerONeillWright.lemma_10_remark`.
* **Remark after Lemma 10** (correction). The constant $\mathcal{C}_{meo}$ needs
  $2U_H \ge \varepsilon$. See `RoyerONeillWright.lemma_10_remark` and
  `RoyerONeillWright.lemma_10_remark_counterexample`.

## Not formalized

* **The complexity bounds of the methods cited in Section 2.** They are results of other papers.
* **The $\tilde{\mathcal{O}}$ bounds after Corollaries 1 and 2.** They are asymptotic readings of
  the formalized bounds, with logarithmic factors omitted. (The remark after Corollary 2 prints
  "with probability at most $1 - \bar K_2\delta$" for "at least".)
* **The remark after Theorem 4.** $(1 - \delta)^{\bar K_2} \ge 1 - \delta\bar K_2$ for
  $\delta < 1/\bar K_2$ is Bernoulli's inequality, not a result of the paper.
* **Other unnumbered remarks.** They are out of scope, except the remarks after Assumption 3 and
  after Lemma 10, which are formalized.
* **The discussion of Section 5.** It has no mathematical statement.
-/
