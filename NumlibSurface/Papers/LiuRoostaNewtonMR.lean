/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.LiuRoostaNewtonMR.AppendixA
import NumlibSurface.Papers.LiuRoostaNewtonMR.Section01
import NumlibSurface.Papers.LiuRoostaNewtonMR.Section02
import NumlibSurface.Papers.LiuRoostaNewtonMR.Section03

set_option linter.style.longLine false in
/-!
# Liu and Roosta, *A Newton-MR algorithm with complexity guarantees for nonconvex smooth unconstrained optimization*

This library formalizes the paper [liu2023newton] by Y. Liu and F. Roosta (version of
October 2, 2023). The paper minimizes a nonconvex function $f : \mathbb{R}^d \to
\mathbb{R}$ with a Lipschitz continuous Hessian by a line-search Newton-MR method. Each iteration
runs MINRES on $\min_s \|\nabla^2 f(x_k) s + \nabla f(x_k)\|$ until the residual of the previous
iterate has nonpositive curvature, which gives a nonpositive curvature direction, or an inexactness
condition holds, which gives an inexact Newton step. The paper bounds the number of iterations and
of Hessian-vector products needed to reach $\|\nabla f(x)\| \le \varepsilon_g$, and, with a random
start vector when the gradient is small, $\lambda_{\min}(\nabla^2 f(x)) \ge -\varepsilon_H$. The
proofs specialize the backbone modules `Numlib.NumericalLinearAlgebra.Krylov.RelevantSpectrum`,
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.CurvatureSpec`,
`Numlib.Optimization.NewtonMR.Nonconvex`,
`Numlib.Optimization.NewtonMR.Subsolver`, `Numlib.Optimization.NewtonMR.Complexity`,
`Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos` and
`Numlib.MeasureTheory.Constructions.UniformSphere`.

## Coverage

Every numbered definition, assumption, algorithm, lemma, theorem and corollary is formalized:
Definitions 1–4, Assumptions 1–6, Algorithms 1–5, Lemmas 1–13, Theorems 1–6 and Corollaries 1–4.
The displays formalized as declarations of their own are (5), (8), (10), (17), (19)–(26), (28).
Examples 1–2, Remarks 1–4 and Section 4 are not formalized. Seven printed statements are false and
are formalized with a counterexample and a corrected statement: (8), the second sentence of
Theorem 1, item 2 of Theorem 2, Lemma 4, Corollary 1 (when a negative relevant eigenvalue exists),
(19) and (20);
Lemma 6 is false and Corollary 2, which the paper derives from it, is proved directly.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | Definitions 1–3 |
| §2 MINRES: Newton-MR's workhorse | `Section02` | Algorithm 1, (5), (8), Definition 4, (10), Lemmas 1–3, Theorems 1–2, Lemma 4, Corollary 1, Lemmas 5–6, Corollary 2 |
| §3 Newton-MR: algorithms and convergence analysis | `Section03` | Assumptions 1–6, Corollary 3, (17), Algorithms 2–5, Lemmas 7–10, Theorems 3–6, (19)–(24), Corollary 4 |
| Appendix A MINRES: review and further details | `AppendixA` | (25), (26), (28), Lemmas 11–13 |

The module names are relative to `NumlibSurface.Papers.LiuRoostaNewtonMR`.

## Conventions

* A declaration is named for the item that it states: Lemma 7 is `LiuRoostaNewtonMR.lemma_7`,
  Algorithm 4 is `LiuRoostaNewtonMR.algorithm_4`, Assumption 1 is `LiuRoostaNewtonMR.Assumption1`
  and display (22) is `LiuRoostaNewtonMR.equation_22`. A false printed statement is
  `<item>_printed`, its refutation `<item>_counterexample`, and the corrected statement takes the
  item's name. A later part of an item without part labels is numbered: the second sentence of
  Theorem 1 is `LiuRoostaNewtonMR.theorem_1_2`, while the first keeps the name
  `LiuRoostaNewtonMR.theorem_1`.
* The space $\mathbb{R}^d$ is a finite-dimensional real inner product space $E$, with
  $d = \operatorname{finrank} E$. The gradient is `gradient f x`, the Hessian the operator
  `Optimization.hessianOperator f x`, and $\lambda_{\min}(\nabla^2 f(x))$ is
  `minCurvature (iteratedFDeriv ℝ 2 f x)`.
* The Krylov subspace $\mathcal{K}_t(H, g)$ is `Krylov.subspace H g t` (dimension $t$ up to the
  grade). MINRES iterates are minimal-residual iterates (`NewtonMR.iterate`), with residual
  $r_t = -g - H s_t$; $T_t \succ 0$ is `LinearMap.IsStrictlyCopositiveOn H (Krylov.subspace H g t)`.
* Step sizes are the largest steps satisfying the line-search conditions, as in the analysis.
* "With probability" refers to `MeasureTheory.Measure.uniformSphere E` for the random vector
  $\tilde g$ and to `MeasureTheory.Measure.infinitePi` for the sequence of them in Algorithm 5.
* $\mathcal{O}$-bounds are stated with explicit counts.

## Deviations from the source

**§1–§2**
* **Definition 1** (reading). The grade is also defined, as $0$, for $g = 0$. See
  `LiuRoostaNewtonMR.definition_1`.
* **Definition 3** (reading). The restriction $(\varepsilon_g, \varepsilon_H) \in (0, 1)^2$ is not
  part of the definition. See `LiuRoostaNewtonMR.definition_3`.
* **Algorithm 1** (reading). Formalized by its specification: the iterates are minimal-residual
  iterates and the NPC test is $r_{t-1} \ne 0 \wedge \langle r_{t-1}, H r_{t-1}\rangle \le 0$; when
  $g \in \operatorname{Range}(H)$ the solver stops with SOL at the grade, where the printed loop
  would read an undefined Lanczos vector, and for $g = 0$ it returns $(\mathrm{SOL}, 0)$ after one
  iteration, where the printed $v_1 = 0/0$ is undefined. See `LiuRoostaNewtonMR.algorithm_1` and
  `LiuRoostaNewtonMR.algorithm_1_zero`.
* **(5)** (generalization). The inequality $\langle s_t, H g\rangle \le -\|H s_t\|^2/2$ of §2.1
  holds with equality. See `LiuRoostaNewtonMR.equation_5`.
* **(8)** (correction). $\langle d, H g\rangle \le 0$ fails for an NPC direction found at the
  first iteration ($d = -g$); it holds for SOL and for NPC after the first iteration. See
  `LiuRoostaNewtonMR.equation_8_counterexample` and `LiuRoostaNewtonMR.equation_8`.
* **Definition 4, (9), (11)** (typo). "$g \nsubseteq \mathcal{E}_\lambda$" means "$g$ is not
  orthogonal to $\mathcal{E}_\lambda$"; index typos in (9a), (9d) and (11). See
  `LiuRoostaNewtonMR.definition_4`.
* **Lemma 1** (generalization). The implicit assumption $g \ne 0$ is dropped; both sides are $0$
  for $g = 0$. See `LiuRoostaNewtonMR.lemma_1`.
* **Theorem 1, second sentence** (correction). $\psi_- \ge 1$ does not imply strict detection
  ($H = \operatorname{diag}(1, -1)$, $g = (1, 1)$). See
  `LiuRoostaNewtonMR.theorem_1_2_counterexample` and `LiuRoostaNewtonMR.theorem_1_2`.
* **Theorem 2, item 2** (correction). $H \succ 0$ is never detected; the item holds for singular
  $H \succeq 0$. See `LiuRoostaNewtonMR.theorem_2_2_counterexample` and
  `LiuRoostaNewtonMR.theorem_2_2`.
* **Lemma 4** (correction). The rate is in $\kappa$, not $\sqrt\kappa$: one polynomial must serve
  both signs. See `LiuRoostaNewtonMR.lemma_4_counterexample` and `LiuRoostaNewtonMR.lemma_4`.
* **Corollary 1** (correction). False when a negative relevant eigenvalue exists; it assumes
  $\psi_- = 0$ (and $\psi_+ = 0$ for the mirror statement). See
  `LiuRoostaNewtonMR.corollary_1_counterexample` and `LiuRoostaNewtonMR.corollary_1`.
* **Lemma 3** (generalization). For every $t$, not only $t \le \mathfrak g$. See
  `LiuRoostaNewtonMR.lemma_3`.
* **Lemma 5** (generalization). $\|U^\top H U\|$ may be any upper bound $L$. See
  `LiuRoostaNewtonMR.lemma_5`.
* **Lemma 6 and (15)** (correction). False; no corrected form is used. See
  `LiuRoostaNewtonMR.lemma_6_printed` and `LiuRoostaNewtonMR.lemma_6_counterexample`.
* **Corollary 2** (generalization). The threshold has $4\kappa_j$ in place of $4(\kappa_j + 1)$;
  the corollary is proved without Lemma 6. See `LiuRoostaNewtonMR.corollary_2`.

**§3 and Appendix A**
* **Assumptions 1 and 3** (reading). Stated on the sublevel set $\{f \le f(x_0)\}$, which contains
  every iterate. See `LiuRoostaNewtonMR.Assumption1`.
* **Corollary 3** (generalization). The restriction $1 \le t \le \mathfrak g$ is not needed. See
  `LiuRoostaNewtonMR.corollary_3`.
* **Algorithm 4** (reading). The step is the largest one satisfying (17), which Algorithms 2 and 3
  need not return. See `LiuRoostaNewtonMR.algorithm_4`.
* **Lemma 7** (typo). $c_0$ is the value derived in the proof, not the printed expression. See
  `LiuRoostaNewtonMR.lemma_7`.
* **Lemmas 7–10** (reading). $L_H > 0$, and $f \ge f_{low}$ for the existence of the largest
  step. See `LiuRoostaNewtonMR.lemma_7`.
* **Lemma 9** (generalization). Assumption 1 is not needed. See `LiuRoostaNewtonMR.lemma_9`.
* **Theorem 3** (reading). "After at most $K$ iterations" is $k \le \lceil K\rceil$; $f^\star$ is
  any lower bound $f_{low}$. See `LiuRoostaNewtonMR.theorem_3`.
* **Assumption 5** (reading, typo). The premises "if $\psi_+ \ge 1$" are part of the cases; in (i),
  "$1 \le j \le \psi_+$" is "$1 \le i \le \psi_+$". See `LiuRoostaNewtonMR.Assumption5`.
* **Assumption 5** (reading). The bound on $\nu$ is strict, since at equality (20) divides by
  zero. The printed (20) fails under the printed Assumption 5. See
  `LiuRoostaNewtonMR.Assumption5Corrected` and `LiuRoostaNewtonMR.equation_20_counterexample`.
* **(19)** (correction). False: the printed count can be nonpositive. The count derived from
  Corollary 2, at least $1$, is stated; the printed constants are not established and no
  counterexample to them is known. See `LiuRoostaNewtonMR.equation_19_counterexample` and
  `LiuRoostaNewtonMR.equation_19`.
* **(20)** (correction). False; the corrected count has rate $L_g/\mu$ in case (i), and in case
  (ii) unless $\psi_- = 0$, and the cap is $\mathfrak g + 1$. See
  `LiuRoostaNewtonMR.equation_20_counterexample` and `LiuRoostaNewtonMR.equation_20`.
* **Theorem 4** (reading). The $\mathcal{O}$-bound is an explicit count, and it is only
  $\tilde{\mathcal{O}}(\varepsilon_g^{-3/2})$, since an NPC call may cost as much as a SOL call.
  See `LiuRoostaNewtonMR.theorem_4`.
* **Algorithm 5** (reading). The random vectors are the entries of a sequence of unit vectors,
  $\operatorname{Sign}(0) = 1$, and the step is the largest one satisfying (21). See
  `LiuRoostaNewtonMR.algorithm_5`.
* **Lemma 10** (typo). $c_4$ has no minus sign. See `LiuRoostaNewtonMR.lemma_10`.
* **Lemma 10** (generalization). $\lambda_{\min}(\nabla^2 f(x_k)) \le -\varepsilon_H$ is not
  needed. See `LiuRoostaNewtonMR.lemma_10`.
* **Theorems 5 and 6, Corollary 4** (reading). "With probability" refers to the outer measure of
  the event; the bounds are explicit counts. See `LiuRoostaNewtonMR.theorem_5`.
* **(22), (24), Theorem 6 and Corollary 4** (correction). The bound $\|\nabla^2 f(x)\| \le L_g$ on
  the full Hessian is a hypothesis; Assumption 1 only bounds the relevant eigenvalues, so the
  printed proofs do not establish the printed forms. No counterexample is known. See
  `LiuRoostaNewtonMR.equation_22`.
* **Theorem 6** (correction). The proof bounds every second-order iteration by $T_L$, which (22)
  only covers when $\lambda_{\min} \le -\varepsilon_H$; the statement assumes a gap condition at
  the points with $\|\nabla f(x)\| \le \varepsilon_g$. No counterexample is known without it.
  See `LiuRoostaNewtonMR.theorem_6`.
* **(23), (24) and Corollary 4** (correction). Only (23) with the extra factor $1/\sqrt{1 - \nu}$ is
  proved (the printed bound, from the exact density, is believed true and no counterexample is
  known), so $T_P$ has $\frac{4c(d)^2}{\delta^2}$ in place of $\frac{4c(d)^2}{\delta^2} - 1$. See
  `LiuRoostaNewtonMR.equation_23` and `LiuRoostaNewtonMR.equation_24`.
* **(25), (26)** (reading). The Lanczos process starts at $v_1 = -g/\|g\|$ as in Algorithm 1;
  (26) then reads $\|\tilde\beta_1 e_1 - \bar T_t y\|$. See `LiuRoostaNewtonMR.equation_26`.
* **Lemma 11** (generalization). (29a) holds for all $i \ne t$, not only $1 \le i \le \mathfrak g$.
  See `LiuRoostaNewtonMR.lemma_11`.
* **Lemma 12** (typo). "$T_t \not\succ 0$" is "$T_k \not\succ 0$". See `LiuRoostaNewtonMR.lemma_12`.
* **Lemma 13** (reading). "As long as (30) has not been detected" is the hypothesis that (7) fails
  at the iterations $1, \dots, t$. See `LiuRoostaNewtonMR.lemma_13`.

## Not formalized

* **Examples 1–2.** Numerical illustrations.
* **(12).** The expansion of the Krylov vectors in the eigenvectors; it is used through
  `Krylov.aeval_apply_eq_sum`.
* **(13)–(15).** Not stated separately: (13) and (14) enter the statement of Corollary 2, and (15)
  rests on the false Lemma 6.
* **Remarks 1–4.** No statement beyond the cited results; the iteration count after Lemma 5 and
  the comparison in Remark 3 rest on the false Lemma 4 and are superseded by `equation_20`.
* **Section 4.** Numerical experiments.
-/
