/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.ModelBased.TaylorModel

set_option linter.style.longLine false in
/-!
# Cartis, Hauser, Liu, Welzel and Zhu, *Efficient implementation of third-order tensor methods with adaptive regularization for unconstrained optimization*

Index of the surface library of [cartis2026efficient] (Mathematical Programming Computation,
2026). The paper studies the adaptive-regularization method ARp for $p \ge 3$, mainly AR3,
numerically, and proposes a Taylor choice of $\sigma_0$ (§2), an interpolation-based update of
$\sigma_k$ extending [gould2012updating] to $p \ge 2$ (§3), and a pre-rejection of trial steps
based on persistent and transient minimizers of the regularized subproblem (§4).

## Coverage

Besides Algorithm 1.1 and Procedures 1.2, 3.1, 3.2, 4.1 and 4.2, the paper has 14 numbered items:
Definitions 1–3, Theorems 1–3, Corollary 1, Remarks 1–5 and Examples 1–2. Formalized: all definitions, theorems,
the corollary, the five remarks, Example 2, the algorithm and the five procedures (as relations
with their provable properties), the AR$p$ variants of Table 1, the displays (1)–(3), (5)–(29),
(31), (33)–(44), (48)–(49), (53)–(54), (TC.a), (TC.r), (TC.g), footnotes 8, 10 and 11, and the
unnumbered mathematical claims of §1.1 (complexity of AR$p$-Simple with (TC.r)), §2
($\sigma_0 \le L_p/p!$), §2.1.1 (the Powell singular function MGH13), §3.1, §4.1, §4.2 (AR1, a
transient AR2 curve, Figure 6), §4.3 (uniqueness of the persistent curve, the worked example) and
§4.4.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | (1), (2), Algorithm 1.1, Procedure 1.2, (TC.a), (TC.r), AR$p$-Simple and its complexity |
| §2 The initial regularization parameter | `Section02` | (3), the bound $\sigma_0 \le L_p/p!$, MGH13, footnote 8 |
| §3 An interpolation-based update | `Section03` | (5)–(18), Procedures 3.1–3.2, AR$p$-Interp, footnote 10 |
| §4 A pre-rejection framework | `Section04` | index of §4.1–§4.6 |
| §4.1 | `Section04.Discontinuity` | Example 2, AR1/AR2/AR3 subproblem claims |
| §4.2 | `Section04.Persistence` | Definitions 1–3, Theorems 1–2, footnote 11 |
| §4.3 | `Section04.OneDimensional` | (19)–(25), Theorem 3, Corollary 1, Remarks 1–2 |
| §4.4–§4.5 | `Section04.PreRejection` | Procedure 4.1, (26)–(28), Remarks 3–5 |
| §4.6 | `Section04.BGMS` | Procedure 4.2, (29) |
| Appendix A | `AppendixA` | (31), (33)–(40) |
| Appendix B | `AppendixB` | (41)–(44), (48)–(49), (53), (54) |
| Appendix E | `AppendixE` | (TC.g) |

## Backbone

* `Numlib.Optimization.Subproblem.Model` (additions): the model
  $t + \frac{\sigma}{p+1}\|s\|^{p+1}$ of any $t$ (`Subproblem.regularized`), its derivative, and
  the bridge to `Subproblem.regModel`; `Numlib.Optimization.ModelBased.TaylorModel` (addition): the
  bridge to the book model `Optimization.regularizedModel` (weight $p!\,\sigma$).
* `Numlib.Optimization.Subproblem.MinimizerCurve` (new): regularized minimizers, minimizer curves,
  persistence, the general Theorem 1, Zorn extension to maximal curves, AR1.
* `Numlib.Optimization.Subproblem.MinimizerCurve.Univariate` (new): Theorem 3, Corollary 1,
  Remark 1, (19)–(27), footnote 10, uniqueness of the persistent curve.
* `Numlib.Optimization.Subproblem.MinimizerCurve.Quadratic` (new): Theorem 2 for every order
  $p + 1 \ge 3$, with a globally persistent curve.
* `Numlib.Optimization.ModelBased.InterpolationUpdate` (new): (5)–(18) and Procedure 3.2.
* `Numlib.Optimization.ModelBased.PreRejection` (new): directional persistence, Procedure 4.1's
  test, (28).
* `Numlib.LinearAlgebra.Multilinear.Polarization` (new): a symmetric multilinear map is determined
  by its diagonal; applied to derivatives in `Numlib.Analysis.Calculus.MultivariateTaylor.Basic`
  and to footnote 8 in `Numlib.Optimization.Optimality.Unconstrained`.
* Additions to `Numlib.Analysis.Calculus.MultivariateTaylor.Basic` (the Taylor sum on a ray),
  `Numlib.Analysis.Calculus.MultivariateTaylor.DerivBound` (the growth of its gradient) and
  `Numlib.Optimization.Subproblem.Regularization` (the global AR2 minimizer is a descent
  direction).
* `Numlib.Optimization.ModelBased.TaylorRegularizationRun` (change): `Optimization.ARpParams` asks
  only $\theta_i > 0$, so AR$p$-Simple may use any $\theta > 0$; the bounds $\theta_i \le 1$ of
  [cartis2022evaluation] are fields of the book's `CartisGouldToint.Chapter04.ARpParams`.
* Reused: `Optimization.IsARpRun` and `Optimization.ARUpdate` (complexity of AR$p$-Simple), the
  Taylor remainder bounds, `Subproblem.isMinOn_regModel_iff`, the secular-function theory.

## Conventions

* Theorem 3 is `CartisHauserLiuWelzelZhu.theorem_3`, display (15)–(17) is `eq_15_17`, Procedure
  4.1 is `procedure_4_1`, (TC.r) is `tc_r`; a printed false statement is `<name>_printed` with its
  refutation `<name>_counterexample`. All declarations are in the namespace
  `CartisHauserLiuWelzelZhu`.
* $E$ is a finite-dimensional real inner product space (the paper's $\mathbb{R}^d$), except in
  (29) and Appendix A, which use coordinates (`EuclideanSpace ℝ (Fin d)`, `Fin d → ℝ`).
* The model is $m^p_{x,\sigma}(s) = t^p_x(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$, which is the model
  `Optimization.regularizedModel` of [cartis2022evaluation] with weight $p!\,\sigma$; the weight
  $\sigma$ of the local-convergence paper of Welzel, Liu, Hauser and Cartis (model
  $t^p_x(s) + \sigma\|s\|^{p+1}$) is the book weight $(p+1)!\,\sigma$, so a weight $\sigma$ here is
  $\sigma/(p+1)$ there.

## Deviations from the source

* **Remark after Definition 2** (correction): holds only for $\sigma > 0$.
* **Theorem 2** (correction): false for $\sigma = 0$; stated for $\sigma > 0$. (Generalization:
  every order $p + 1 \ge 3$, globally persistent curve.)
* **§4.4, directional transience of non-descent steps** (correction): true for
  $\nabla f(x_k)^\top s_k > 0$, false for $= 0$.
* **(17)** (typo): the sign of the first term.
* **(53)** (typo): $H + \lambda_* I$ for $H - \lambda_* I$; **(54)** (typo): a missing minus sign.
* **(40)** (correction): the two cases disagree by $1$ on $y = 0$ and the first evaluates $g$
  outside its domain; a $-1$ is missing in the first argument of $g$.
* **(34)** (reading): uniqueness among polynomials of degree $\le 7$; $q_{60}$ has degree 5.
* **Footnote 8** (reading): the third derivative vanishes on the null space of the Hessian (all
  three arguments in it), by polarization; it need not vanish when one argument leaves it.
* **Theorem 1** (generalization): every minimizer curve, general $t$ with polynomial gradient
  growth. **Theorem 3** (generalization): odd multiplicity for the simple root.
* **Remark 5** (generalization): $\sigma \ge L_p/p!$ suffices.
* (15) ⇔ (9) (reading): needs a positive model decrease, which the statement assumes.
* (36), (37)–(39), Procedures 3.2, 4.1, 4.2 (readings): see the module descriptions.

## Not formalized

* §2.1 (except the properties of MGH13), §3.2, §4.5, §5, §6, §7, §8, Appendices C, D, F and the
  numerical parts of Appendix E:
  numerical experiments, performance profiles (4), convergence dot plots, benchmarks and
  wall-clock studies.
* Example 1 and Figure 1: an experiment (the smoothness claims for its functions (37)–(40) are
  formalized in `AppendixA`; the location of the hairpin minimizer is not precise).
* (30) and (32): random test instances without a mathematical claim. Tables 2 and 3: software
  capabilities and memory.
* (S1)–(S3): design heuristics. Footnote 9 and the remarks on the literature (which updates are
  known to have optimal complexity): statements about other papers.
* Footnote 1: notation. Remark 1's "generic polynomials have simple roots": not used.
* Figures 7c–7d: the polynomial is not specified.
* The citations of §1 (optimality of the ARp bound [10, 15], $p$-th order local rate [21]) and of
  Remark 5 and §4.1 ("any local minimizer retains the optimal complexity" [15]): results of other
  papers, outside this one (the local rates are the subject of the Welzel–Liu–Hauser–Cartis
  surface).
-/
