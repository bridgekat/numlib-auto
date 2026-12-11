/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.GouldSimoncini.Section01
import NumlibSurface.Papers.GouldSimoncini.Section02
import NumlibSurface.Papers.GouldSimoncini.Section03
import NumlibSurface.Papers.GouldSimoncini.AppendixA
import NumlibSurface.Papers.GouldSimoncini.AppendixB

set_option linter.style.longLine false in
/-!
# Gould and Simoncini, *Error estimates for iterative algorithms for minimizing regularized quadratic subproblems*

This library formalizes the mathematical results of the paper [gould2020error] by N. I. M. Gould
and V. Simoncini (Optimization Methods and Software 35, 2020; the numbering follows the RAL report
of 19 March 2019). For a symmetric $H \in \mathbb{R}^{n \times n}$ and $g \in \mathbb{R}^n$ the
paper studies the trust-region subproblem (1.1), which minimizes
$q(x) = g^T x + \frac12 x^T H x$ over $\|x\| \le \delta$, and the regularization subproblem (1.2),
which minimizes $q(x) + \frac{\sigma}{p}\|x\|^p$ with $p > 2$. The GLTR and GLRT methods minimize
these models over the Krylov spaces $\mathcal{K}_k = \operatorname{span}\{H^i g\}_{i<k}$, giving
iterates $x_k$. The paper bounds the objective errors of the $x_k$ by the linear rate of Carmon and
Duchi [carmon2018analysis], and their first-order residuals $g + H x_k + \mu_k x_k$ by the Lanczos
process and the decay of the entries of the inverse of a banded matrix
([demko1984decay], Lemma 3.3). The proofs specialize the backbone modules
`Numlib.Optimization.Subproblem.KrylovObjective` (objective rates and the identity of Appendix A),
`Numlib.Optimization.Subproblem.KrylovConvergence` (residual bounds),
`Numlib.Optimization.Subproblem.Multiplier`, `Numlib.Optimization.Subproblem.TrustRegion`,
`Numlib.LinearAlgebra.Matrix.Special.InverseDecay` with
`Numlib.RingTheory.Polynomial.ChebyshevReciprocal`, and the Lanczos modules
`Numlib.NumericalLinearAlgebra.Krylov.Lanczos`, `Numlib.NumericalLinearAlgebra.Eigen.Krylov`,
`Numlib.NumericalLinearAlgebra.Krylov.Moments` and
`Numlib.NumericalLinearAlgebra.Krylov.Convergence.CG.Spectrum`.

## Coverage

The paper has 11 numbered results: Theorems 2.1, 2.2, 3.1 and 3.4, Corollaries 3.2 and 3.5–3.8,
Lemma 3.3 and Lemma 5.1 (Appendix B). All 11 are formalized, together with the problems and
iterates (1.1)–(1.5), the displays (2.1), (2.3), (2.9)–(2.11), (3.1)–(3.35), (A.1)–(A.6) and
(B.1)–(B.5), footnotes 1–4, the remark after (3.17), and the unnumbered claims of §2 and §3.3 on
the Krylov solution at the grade and on $\kappa_m$. Where a printed statement is false, the
library states it as a proposition, proves its negation by an explicit counterexample, and proves a
corrected statement; where it has a typo, the library states the intended statement. The numerical
experiments of §4 and the conclusions of §5 are out of scope.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | the problems (1.1)–(1.5) |
| §2 Solutions from the Krylov space and beyond | `Section02` | Theorems 2.1, 2.2, (2.3), (2.9)–(2.11), footnotes 1–2, $x_m$ at the grade |
| §3 Error bounds | `Section03` | index of §3.1–§3.3 |
| §3.1 Bounds on the decrease of the objective functions | `Section03.ObjectiveDecrease` | Theorem 3.1, Corollary 3.2, (3.5), (3.7), footnote 3 |
| §3.2 Bounds on the decrease of the gradients of the objective functions | `Section03.Residual` | (3.8)–(3.19), Lemma 3.3, Theorem 3.4, Corollaries 3.5–3.8, footnote 4 |
| §3.3 Comments | `Section03.Comments` | (3.31)–(3.35), the CG residual bound, $\kappa_m \le \kappa_*$ |
| Appendix A | `AppendixA` | (A.1)–(A.6), the last display |
| Appendix B | `AppendixB` | (B.2), Lemma 5.1, (B.4)–(B.5) |

## Conventions

* Theorem 3.1 (i) is `GouldSimoncini.theorem_3_1_i`, equation (3.13) is `GouldSimoncini.eq_3_13`,
  and a statement printed in the source that is false is `GouldSimoncini.<name>_printed`, with
  its refutation `GouldSimoncini.<name>_counterexample`.
  All declarations are in the namespace `GouldSimoncini`.
* $H$ is `H : Matrix (Fin n) (Fin n) ℝ` with `H.IsHermitian`, vectors are in
  `EuclideanSpace ℝ (Fin n)`, and $\|H\|$ is the operator norm of `Matrix.toEuclideanCLM H`.
* The eigenpairs $(\lambda_i, u_i)$ are `hH.eigenvalues i` and `hH.eigenvectorBasis i`, unsorted;
  $\lambda_1$ and $\lambda_n$ are `GouldSimoncini.lambdaMin` and `GouldSimoncini.lambdaMax`.
* The index $m$ of the paper is the grade of $g$ with respect to $H$, `GouldSimoncini.grade`.
* Lanczos indices are $0$-based: $v_{j+1}$ is `GouldSimoncini.lanczosVec g H j`, and $\gamma_k$ is
  `GouldSimoncini.lanczosGamma g H k`. The Ritz values $\theta_{i,k}$ are
  `GouldSimoncini.ritz g H k`, increasing in $i$.

## Deviations from the source

**Section 1.**

* **Section 1, the gradient of $q^R$** (generalization). The formula
  $\nabla_x q^R = g + H x + \sigma \|x\|^{p-2} x$ holds for every real $\sigma$ and every $p > 1$.
  See `GouldSimoncini.lagrangianGradient_eq_gradient_qR`.

**Section 2.**

* **Theorem 2.1** (typo). The strict bound $\mu_* > \max(0, -\lambda_1)$ is, as printed,
  literally false for interior solutions; the intended bound is $\mu_* > -\lambda_1$, as in
  Theorem 2.2. See `GouldSimoncini.theorem_2_1`.
* **Footnote 1** (correction). $|\mathcal{I}_+|$ need not be the grade when eigenvalues met by $g$
  repeat; $m$ is read as the grade. See `GouldSimoncini.footnote_1_counterexample` and
  `GouldSimoncini.grade_eq_card_image_IPlus`.
* **Equation (2.10)** (typo). The bound $\mu_m > \max(0, -\lambda_+^{\min})$ is, as printed,
  literally false for interior Krylov solutions; the intended bounds are $\mu_m \ge 0$ and
  $\mu_m > -\lambda_+^{\min}$. See `GouldSimoncini.eq_2_10`.
* **Footnote 2** (typo). The printed "of" is read as "if". See `GouldSimoncini.footnote_2`.
* **Equation (3.3)** (typo). The printed $\lambda_i$ under $\min_{j \in \mathcal{I}_+}$ and
  $\max_{j \in \mathcal{I}_+}$ is $\lambda_j$. See `GouldSimoncini.lambdaPlusMin`.

**Section 3.1.**

* **Theorem 3.1 (ii) and Corollary 3.2 (ii)** (typo). The multipliers are $\sigma\|x_*\|^{p-2}$
  and $\sigma\|x_m\|^{p-2}$, not $\sigma\|x_*\|$ and $\sigma\|x_m\|$. See
  `GouldSimoncini.theorem_3_1_ii`.
* **Footnote 3** (correction). The bound (3.2) is true for every $p > 2$ and is proved. Only the
  footnote's remark that the method of proof of [carmon2018analysis] for $p = 3$ "holds in general"
  is not correct: transferred verbatim, that method gives the constant $36$ only for $p \ge 18/7$,
  and for $2 < p < 18/7$ the library uses a second argument. No counterexample is known to the
  remark about the method itself. See `GouldSimoncini.theorem_3_1_ii`.
* **Corollary 3.2** (generalization). The hypothesis $g \ne 0$ is not needed. See
  `GouldSimoncini.corollary_3_2_i`.
* **Equation (3.7)** (reading). The bound $O(\sqrt{\kappa_m}\log(1/\epsilon))$ is made explicit.
  See `GouldSimoncini.eq_3_7`.

**Section 3.2.**

* **Equation (3.10)** (typo). The printed interlacing inequalities have $k$ and $k + 1$ swapped;
  the intended one is Cauchy interlacing. See `GouldSimoncini.eq_3_10`.
* **Equation (3.10)** (generalization). The inequalities hold for every $k$, not only $k < m$.
  See `GouldSimoncini.eq_3_10`.
* **Equation (3.13)** (reading). The source leaves implicit why $T_k + \mu_k I$ is positive
  definite; the step is the absence of a hard case on Krylov spaces. See
  `GouldSimoncini.eq_3_13`.
* **Lemma 3.3** (generalization). The bandwidth $\beta = 0$ is allowed. See
  `GouldSimoncini.lemma_3_3`.
* **The remark after (3.17)** (typo). The printed threshold $\kappa(M) \ge \sqrt{1 + \sqrt2}$
  has the square root misplaced; the intended one is $\sqrt{\kappa(M)} \ge 1 + \sqrt2$. See
  `GouldSimoncini.remark_3_17`.
* **Theorem 3.4** (typo). The iterate $x_k^*$ is the iterate $x_k$. See
  `GouldSimoncini.theorem_3_4`.
* **Theorem 3.4 and Corollaries 3.5 and 3.7** (reading). The bounds are stated for $g \ne 0$ and
  $1 \le k \le m$. See `GouldSimoncini.theorem_3_4`.
* **Corollary 3.6** (typo). The printed bound on $k$ is reversed and divides by
  $\log t_* < 0$; the intended statement is that the test holds for
  $k \ge \min[m, \lceil \log(\cdot)/\log(1/t_*) \rceil + 1]$. See `GouldSimoncini.corollary_3_6`.
* **Corollary 3.8** (typo). The same reversal as in Corollary 3.6, and the statement refers to
  (1.4) for (1.5). See `GouldSimoncini.corollary_3_8`.

**Section 3.3.**

* **Equation (3.31)** (reading). The source takes the maximum over an unnamed subset of the
  eigenvalues of $A$; the statement takes all of them. See `GouldSimoncini.eq_3_31`.
* **Equation (3.34)** (reading). The inverse $(H + \mu_m I)^{-1}$ is taken on $\mathcal{K}_m$,
  since $H + \mu_m I$ can be singular on $\mathbb{R}^n$. See `GouldSimoncini.eq_3_34`.
* **Equations (3.33)–(3.34)** (generalization). The vector $x_k$ and the scalar $\mu_k$ need not
  come from (1.4). See `GouldSimoncini.eq_3_33` and `GouldSimoncini.eq_3_34`.

**Appendices.**

* **Equation (A.2)** (generalization). The vector $x_k$ and the scalar $\mu_k$ need not come from
  (1.4). See `GouldSimoncini.eq_A_2`.
* **Equation (A.6)** (typo). The intermediate exponent $-4/(\sqrt{\kappa_m} m)$ is
  $-4/\sqrt{\kappa_m}$. See `GouldSimoncini.eq_A_6`.
* **Appendix A, last display** (correction). The printed bound
  $x_k^T (H + \mu_m I)^{-1} x_k \le (x_k - x_m)^T (H + \mu_m I)^{-1} (x_k - x_m) - 2 g^T x_k$ is
  false. See `GouldSimoncini.appendix_A_bound_counterexample`.
* **Lemma 5.1** (generalization). The identity holds for $0 \le j \le k$ and without $g \ne 0$.
  See `GouldSimoncini.lemma_5_1`.
* **Equations (B.4)–(B.5)** (reading). The statement assumes $T_k + \mu_k I$ invertible, which
  holds for the GLTR and GLRT iterates by (3.13). See `GouldSimoncini.eq_B_4`.

## Not formalized

* **§2, the hard case at the grade.** The claim that $\mu_m < -\lambda_1$ forces the hard case
  with $\mu_* = -\lambda_1$ is not used later in the paper; the comparison of $x_m$ with $x_*$ is
  `GouldSimoncini.krylov_grade_solves_iff`.
* **§2, $\mathcal{K}_m = \operatorname{span}\{u_j\}_{j \in \mathcal{I}_+}$.** With $m$ the grade
  only the inclusion holds (`GouldSimoncini.eq_2_3`), with equality exactly when the $\lambda_j$,
  $j \in \mathcal{I}_+$, are distinct.
* **(2.4)–(2.8) and (2.12)–(2.13).** These restate the problems in eigenvector coordinates and
  are only intermediate steps of the source; the conclusions drawn from them are stated directly.
* **§3.3, footnote 5.** Footnote 5 and the surrounding text pose an open question (whether
  $\kappa_k$ increases with $k$) and contain no claim.
* **§3.3, $\rho_k = 0$ for $\mu_m = 0$.** The remark is not stated separately; it is a step of
  `GouldSimoncini.eq_A_5` and `GouldSimoncini.eq_A_6`.
* **§3.3, the CG intermediates.** The identity $\|r_k\|_{A^{-1}} = \|x_k - x_*\|_A$, the
  Chebyshev energy-norm bound and $\|x_0 - x_*\|_A \le \|r_0\| / \sqrt{\lambda_{\min}}$ are steps
  inside the proof of `GouldSimoncini.eq_3_31_residual` and are not stated on their own.
* **Appendix A, remarks after (A.6).** They describe unsuccessful attempts and contain no claim.
* **§4 and §5.** Numerical experiments and conclusions.
-/
