/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section01
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section02
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section03

set_option linter.style.longLine false in
/-!
# Liu and Roosta, *Convergence of Newton-MR under inexact Hessian information*

This library formalizes the mathematical results of the paper [liu2021convergence] by Y. Liu and
F. Roosta (SIAM Journal on Optimization 31, 2021). Newton-MR minimizes $\frac12\|\nabla f\|^2$
along the direction $p = -H^\dagger \nabla f$, the least-norm solution of $\min\|Hp + \nabla f\|$,
with an Armijo line search on $\|\nabla f\|^2$. The paper replaces the Hessian $H$ by a symmetric
approximation $\tilde H$ with $\|\tilde H - H\| \le \varepsilon$. Since the rank may jump,
$\tilde H^\dagger$ is not close to $H^\dagger$. The paper instead bounds the projection of the
gradient on $\operatorname{range}\tilde H$ and the norm of $\tilde H^\dagger \nabla f$, using a
Davis–Kahan type bound. From these bounds it derives global linear convergence and a local
recursion for exact and inexact (MINRES-QLP) updates. The proofs specialize the backbone modules
`Numlib.LinearAlgebra.GeneralizedInverse.MoorePenrose` (the Moore–Penrose inverse of a linear map),
`Numlib.Analysis.Normed.Operator.Spectrum.DavisKahan`,
`Numlib.Analysis.InnerProductSpace.Spectrum.SingularValues`,
`Numlib.Conditioning.PseudoinverseSolution` (Section 2 and Lemma 3.1),
`Numlib.NumericalLinearAlgebra.Projection.Basic`,
`Numlib.NumericalLinearAlgebra.Krylov.RangeInvariant` (Lemmas 3.11–3.14, Definition 3.15),
`Numlib.Optimization.LineSearch.Backtracking` (Lemma 3.3),
`Numlib.Optimization.NewtonMR.Basic` (the assumptions of §1.2, the directions and Algorithm 3.1)
and `Numlib.Optimization.NewtonMR.InexactHessian` (the convergence theorems).

## Coverage

The paper has 35 numbered items in Sections 1–3: Assumptions 1–5, Lemma 1.1, Examples 1–2,
Theorems 2.1, 2.3, 3.4, 3.8, 3.16 and 3.18, Lemmas 2.2, 2.4, 3.1, 3.3 and 3.11–3.14,
Definitions 2.5 and 3.15, Conditions 1 and 2, Corollaries 3.5, 3.6 and 3.9, Remarks 3.2, 3.7,
3.10, 3.17 and 3.19, and Algorithm 3.1. All are formalized except Examples 1–2 and the informal
Remarks 3.2 and 3.7. The library also covers
(1.4), (1.7), (2.1), (2.6), (2.8), (2.11), (2.12), (3.1)–(3.5), (3.7), the displays after
Theorem 2.1 and before Condition 2, the claim "(1.4) implies Assumption 2", and the strongly
convex specialization of §3.3. Where a printed statement is false, the library states it as a
proposition, proves its negation by an explicit counterexample, and proves a corrected statement.
The general case of Lemma 3.14 (over the range-invariant Krylov subspace) is stated as a
proposition without proof: no proof or counterexample is known, and numerical searches found no
violation. Its acute case is proved, and Theorems 3.16 and 3.18 are proved with Lemma 3.14 as a
hypothesis and unconditionally in the acute case. Where a printed proof has a gap that the formal
proof closes (Theorems 3.4 and 3.16, whose step bound $\hat\alpha$ may exceed the cap
$\alpha_k \le 1$), the declaration says so.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1.2 Assumptions | `Section01` | Assumptions 1–4, (1.4), (1.7), Lemma 1.1 |
| §2 Inexact Hessian and matrix perturbation theory | `Section02` | (2.1), Assumption 5, Theorem 2.1, Lemma 2.2, (2.11)–(2.12), Theorem 2.3, Lemma 2.4, Definition 2.5, Condition 1 |
| §3 Newton-MR with Hessian approximations | `Section03` | index of §3.1–§3.3 |
| §3.1 Newton-MR algorithm: review | `Section03.Review` | (3.1)–(3.4), Algorithm 3.1 |
| §3.2.1 Exact updates | `Section03.ExactUpdates` | Lemmas 3.1 and 3.3, (3.5), Theorem 3.4, Corollaries 3.5–3.6, Theorem 3.8, Corollary 3.9, Remark 3.10 |
| §3.2.2 Inexact updates | `Section03.InexactUpdates` | Condition 2, (3.7), Lemmas 3.11–3.14, Definition 3.15, Theorems 3.16 and 3.18, Remarks 3.17 and 3.19 |
| §3.3 Comparison with subsampled Newton method | `Section03.Comparison` | the strongly convex specialization |

## Conventions

* Theorem 2.1 is `LiuRoostaInexactNewtonMR.theorem_2_1`, equation (2.11) is
  `LiuRoostaInexactNewtonMR.eq_2_11`, and a statement printed in the source that is false is
  `LiuRoostaInexactNewtonMR.<name>_printed`, with its refutation
  `LiuRoostaInexactNewtonMR.<name>_printed_counterexample`. All declarations are in the namespace
  `LiuRoostaInexactNewtonMR`.
* $\mathbb{R}^d$ is a finite-dimensional real inner product space $E$. The gradient is
  `gradient f` and the Hessian is `Optimization.hessianOperator f`. Matrices are continuous linear
  maps `E →L[ℝ] E`. `LinearMap.pinv` is the Moore–Penrose inverse $A^\dagger$.
* The results of Section 2 and Lemmas 3.1 and 3.14 are stated at one point, for symmetric
  $H, \tilde H$ and an arbitrary vector $g$ with $\|g - P_{\operatorname{range} H}g\|^2 \le
  (1 - \nu)\|g\|^2$ in place of the gradient (the instance of (1.9b)).
* Orthonormal bases $U$, $U_\perp$ of a range and its complement are replaced by orthogonal
  projections: $\|U^\top g\| = \|P_{\operatorname{range}} g\|$.
* A bound $\|E\| \le \varepsilon$ is stated pointwise, $\|Ev\| \le \varepsilon\|v\|$ for all $v$.

## Deviations from the source

**Section 1.**

* **Assumption 1** (reading). "Twice differentiable" is read as: $f$ and $\nabla f$ are
  differentiable everywhere. See `LiuRoostaInexactNewtonMR.Assumption1`.
* **(1.4) implies Assumption 2** (generalization). No differentiability is needed. See
  `LiuRoostaInexactNewtonMR.assumption2_of_eq_1_4`.
* **The constant $L(x_0) = L_g^2 + L_H\|g(x_0)\|$** (reading). Quoted in §3.3, it is stated for
  $L_g > 0$; for $L_g = 0$ it can vanish (affine $f$), but in §3.3 strong convexity on
  $E \ne 0$ gives $L_g \ge \gamma > 0$. See `LiuRoostaInexactNewtonMR.assumption2_of_eq_1_4_const`
  and `LiuRoostaInexactNewtonMR.strongly_convex_assumptions`.

**Section 2.**

* **Theorem 2.1** (correction). As printed, the eigenvectors are ordered by algebraic eigenvalue,
  and the statement is false for indefinite matrices. The corrected statement orders them by
  $|\lambda|$ (singular vectors). See `LiuRoostaInexactNewtonMR.theorem_2_1_printed_counterexample`
  and `LiuRoostaInexactNewtonMR.theorem_2_1`.
* **Theorem 2.1** (reading). The positive gap $\sigma_j(A) > \sigma_{j+1}(A)$ is assumed in place
  of $1 \le j \le \operatorname{rank} A$; without it the printed bound is meaningless. See
  `LiuRoostaInexactNewtonMR.theorem_2_1`.
* **Lemma 2.2, (2.11), (2.12)** (generalization). Hypotheses the proofs do not use are dropped.
  See `LiuRoostaInexactNewtonMR.lemma_2_2`, `LiuRoostaInexactNewtonMR.eq_2_11` and
  `LiuRoostaInexactNewtonMR.eq_2_12`.
* **(2.12)** (typo). "$r < \tilde r$" should be $r \le \tilde r$. See
  `LiuRoostaInexactNewtonMR.eq_2_12`.
* **Lemma 2.4** (generalization). The constant $\tilde\nu = \nu - 2\varepsilon/\gamma$ of the
  acute case holds without a rank condition, for every perturbation with $0 \le \varepsilon <
  \gamma$ and $\nu \le 1$; the general constant $2\nu - 1 - 4\varepsilon/\gamma$ is at most it. See
  `LiuRoostaInexactNewtonMR.lemma_2_4`.
* **Lemma 2.4** (typo). The last display of the proof omits a factor $\|g\|^2$. See
  `LiuRoostaInexactNewtonMR.lemma_2_4`.

**Section 3.**

* **Algorithm 3.1** (reading). A run is infinite and the stopping test only truncates it; the line
  search returns the idealized largest admissible step, at most $1$ and at least every
  $\beta \le 1$ for which (3.4) holds on $[0, \beta]$, not an arbitrary backtracking step. See
  `LiuRoostaInexactNewtonMR.algorithm_3_1`.
* **Lemma 3.3** (reading). Differentiability of $h$ on the segment is assumed. See
  `LiuRoostaInexactNewtonMR.lemma_3_3`.
* **Lemma 3.3** (generalization). $L \ge 0$ is not needed. See
  `LiuRoostaInexactNewtonMR.lemma_3_3`.
* **Theorems 3.4 and 3.16, Corollaries 3.5–3.6** (reading). The hypotheses of Lemma 2.4 are
  assumed ($\tilde\nu > 0$), and so is $g(x_0) \neq 0$, without which $\eta \le 1$ can fail
  ($f \equiv 0$ with a small constant $L$); the step is the idealized step of Algorithm 3.1. See
  `LiuRoostaInexactNewtonMR.theorem_3_4` and `LiuRoostaInexactNewtonMR.theorem_3_16_of_norm_le`.
* **Corollary 3.5** (generalization). $\delta(t) < 1$ for every real $t$, not only $t \ge 1$. See
  `LiuRoostaInexactNewtonMR.corollary_3_5_delta_lt_one`.
* **Theorems 3.8 and 3.18, Corollary 3.9** (reading). "Assumption 2 replaced with (1.4b)" is read
  as: $f$ is of class $C^2$ with (1.4b). See `LiuRoostaInexactNewtonMR.theorem_3_8` and
  `LiuRoostaInexactNewtonMR.theorem_3_18`.
* **Remark 3.10** (generalization). The constant $c < 1$ is not needed. See
  `LiuRoostaInexactNewtonMR.remark_3_10`.
* **Condition 2** (typo). The text before it reads $\theta \le 1 - \tilde\nu$; the condition
  $1 - \tilde\nu \le \theta$ is the correct one. See `LiuRoostaInexactNewtonMR.Condition2`.
* **(3.7) and Lemma 3.14** (correction). (3.7) allows the Krylov subspace
  $\mathcal{K}_t(\tilde H, g)$ also when $g \notin \operatorname{range}\tilde H$, and there the
  acute bound of Lemma 3.14 is false ($\tilde H = \operatorname{diag}(1, 2, 0)$, $g = (1, 1, 1)$,
  $t = 2$). The iterates are taken over the range-invariant Krylov subspace of Definition 3.15.
  See `LiuRoostaInexactNewtonMR.eq_3_7`, `LiuRoostaInexactNewtonMR.lemma_3_14` and
  `LiuRoostaInexactNewtonMR.lemma_3_14_acute_printed_counterexample`.
* **Lemma 3.11** (typo). In the proof, "$\langle p, H(Hp + g)\rangle = 0$" should have
  $\tilde H$. See `LiuRoostaInexactNewtonMR.lemma_3_11`.
* **Lemma 3.12** (correction). The decoupling is false for Krylov subspaces. The corrected
  statement assumes the subspace is invariant under the projections and lies in
  $\operatorname{range} A$. See `LiuRoostaInexactNewtonMR.lemma_3_12_printed_counterexample` and
  `LiuRoostaInexactNewtonMR.lemma_3_12`.
* **Lemma 3.13** (correction). False as printed; the statement needs
  $\operatorname{range} P \subseteq \operatorname{range} A$. See
  `LiuRoostaInexactNewtonMR.lemma_3_13_printed_counterexample` and
  `LiuRoostaInexactNewtonMR.lemma_3_13`.
* **Theorems 3.16 and 3.18** (correction). Their printed proofs rest on Lemma 3.14, which is open
  in general (no proof or counterexample is known); the statements take it as a hypothesis, and
  the acute versions and the versions with the bound $\|p_k\| \le \|g_k\|/\tilde\gamma$ as a
  hypothesis are unconditional. See
  `LiuRoostaInexactNewtonMR.theorem_3_16`, `LiuRoostaInexactNewtonMR.theorem_3_16_acute`,
  `LiuRoostaInexactNewtonMR.theorem_3_18` and `LiuRoostaInexactNewtonMR.theorem_3_18_acute`.
* **Theorem 3.18** (generalization). Neither the hypotheses of Lemma 2.4 nor Condition 2 are
  needed; the acute case needs neither Assumption 4 nor Assumption 5 nor $\varepsilon > 0$ and
  holds for every $t$. See `LiuRoostaInexactNewtonMR.theorem_3_18` and
  `LiuRoostaInexactNewtonMR.theorem_3_18_acute`.
* **§3.3** (typo). The bound $\varepsilon \le (1 - \rho)\gamma/(2 - \rho)$ should be
  $\varepsilon \le (1 - \rho)\gamma/(3 - \rho)$. See `LiuRoostaInexactNewtonMR.eta_ge`.
* **§3.3** (generalization). The bound on $\eta$ does not need $\varepsilon \ge 0$. See
  `LiuRoostaInexactNewtonMR.eta_ge`.
* **§3.3** (reading). "$\tilde\nu = 1$" is the exact value
  $\|P_{\operatorname{range}\tilde H}g\|^2/\|g\|^2 = 1$ for an invertible $\tilde H$, not the
  constant of Lemma 2.4. See `LiuRoostaInexactNewtonMR.strongly_convex_rate`.

## Not formalized

* **Examples 1 and 2** of §2. Illustrations of Assumption 5 that cite external perturbation
  results; Example 2 is probabilistic.
* **(2.2)–(2.5).** Motivating bounds that quote other works and are not used later.
* **Remarks 3.2 and 3.7.** Informal discussions without a precise statement.
* **Table 1 and the complexity comparison of §3.3.** Order-of-magnitude statements about the
  algorithms of other papers.
* **§4.** Numerical experiments.
-/
