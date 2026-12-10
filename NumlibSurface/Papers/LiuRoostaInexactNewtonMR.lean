/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Init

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

The section modules are planned and not yet written; this module will import them.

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
Lemma 3.14 is stated but its proof is open, so the printed Theorems 3.16 and 3.18 are conditional on
it (see below).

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
  maps `E →L[ℝ] E`, and $A^\dagger$ is `LinearMap.pinv`.
* Orthonormal bases $U$, $U_\perp$ of a range and its complement are replaced by orthogonal
  projections: $\|U^\top g\| = \|P_{\operatorname{range}} g\|$.
* A bound $\|E\| \le \varepsilon$ is stated pointwise, $\|Ev\| \le \varepsilon\|v\|$ for all $v$.

## Deviations from the source

* **Theorem 2.1** (correction). As printed, the eigenvectors are ordered by algebraic eigenvalue,
  and the statement is false for indefinite matrices. The corrected statement orders them by
  $|\lambda|$ (singular vectors) and assumes a positive gap.
* **(2.12)** (typo). "$r < \tilde r$" should be $r \le \tilde r$.
* **Lemma 2.4** (typo, proof). The proof omits a factor $\|g\|^2$.
* **Theorems 3.4 and 3.16** (reading). The hypotheses of Lemma 2.4 are assumed ($\tilde\nu > 0$).
  The theorems also assume $g(x_0) \neq 0$, without which $\eta \le 1$ can fail.
* **Theorems 3.4 and 3.16** (proof gap). The step bound $\hat\alpha$ may exceed the cap
  $\alpha_k \le 1$; the theorems hold as stated by a finer argument.
* **Lemma 3.12** (correction). The decoupling is false for Krylov subspaces. The corrected
  statement assumes the subspace is invariant under the projections.
* **Lemma 3.13** (correction). The statement needs $\operatorname{range} P \subseteq
  \operatorname{range} A$.
* **Lemma 3.14** (open). The printed proof rests on Lemma 3.12 and is invalid. The statement is kept
  and is supported by numerical evidence, but it has no proof; it is proved in the acute case. See
  `LiuRoostaInexactNewtonMR.lemma_3_14` and `LiuRoostaInexactNewtonMR.lemma_3_14_acute`.
* **Theorems 3.16 and 3.18** (conditional). They use Lemma 3.14 only through
  $\|p_k\| \le \|g_k\|/\tilde\gamma$. The printed statements are proved from Lemma 3.14 and are
  therefore conditional on it; the versions with that bound as a hypothesis, and the acute-case
  versions, are unconditional. See `LiuRoostaInexactNewtonMR.theorem_3_16_of_norm_le` and
  `LiuRoostaInexactNewtonMR.theorem_3_16_acute`.
* **Condition 2** (typo). The text before it reads $\theta \le 1 - \tilde\nu$; the condition
  $1 - \tilde\nu \le \theta$ is the correct one.
* **§3.3** (typo). The bound $\varepsilon \le (1 - \rho)\gamma/(2 - \rho)$ should be
  $\varepsilon \le (1 - \rho)\gamma/(3 - \rho)$.
* **Algorithm 3.1** (reading). The line search returns a step that is at most $1$ and at least
  every $\beta \le 1$ for which (3.4) holds on $[0, \beta]$.
* **Generalization.** $\mathbb{R}^d$ is replaced by a finite-dimensional inner product space.
  Theorem 2.3, Lemma 2.4 and Lemma 3.1 are proved for an arbitrary vector $g$, with the
  null-space component $\|g - P_{\operatorname{range} H}g\|$ in place of $\sqrt{1 - \nu}\|g\|$.

## Not formalized

* Examples 1 and 2 of §2 (illustrations of Assumption 5; Example 2 is probabilistic) and the
  motivating bounds (2.2)–(2.5).
* Remarks 3.2 and 3.7, which are informal.
* Table 1, the complexity comparison of §3.3, and the numerical experiments of §4.
-/
