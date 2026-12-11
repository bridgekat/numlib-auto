/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.Linter.Style
import NumlibSurface.Papers.LiuMilzarekRoosta.AppendixA
import NumlibSurface.Papers.LiuMilzarekRoosta.AppendixB
import NumlibSurface.Papers.LiuMilzarekRoosta.Section01
import NumlibSurface.Papers.LiuMilzarekRoosta.Section02
import NumlibSurface.Papers.LiuMilzarekRoosta.Section03
import NumlibSurface.Papers.LiuMilzarekRoosta.Section03.ComplexSymmetric
import NumlibSurface.Papers.LiuMilzarekRoosta.Section03.Hermitian

set_option linter.style.longLine false in
/-!
# Liu, Milzarek and Roosta, *Obtaining pseudoinverse solutions with MINRES*

This library formalizes the mathematical results of the paper [liu2025obtaining] by Y. Liu,
A. Milzarek and F. Roosta (SIAM Journal on Matrix Analysis and Applications 46, 2025). For a
Hermitian or complex-symmetric $A \in \mathbb{C}^{d\times d}$ and $b \in \mathbb{C}^d$, MINRES
minimizes $\|b - Ax\|$ over Krylov (respectively Saunders) subspaces. On an incompatible system
its final iterate $x_g$ is a least-squares solution but not in general the pseudoinverse solution
$A^\dagger b$. The paper shows that the minimum-norm (MN) refinement
$x_g - \frac{\langle r_g, x_g\rangle}{\|r_g\|^2} r_g$, with $\bar r_g$ in the complex-symmetric
case, equals $A^\dagger b$, and that at every step it is an orthogonal projection of $x_t$. It
then develops preconditioned MINRES with a singular positive semidefinite preconditioner
$M = SS^*$, which is MINRES on $S^*AS$ (respectively $S^\top AS$), and transfers the refinement.
The proofs specialize `Numlib.Analysis.InnerProductSpace.LeastSquares`,
`Numlib.Analysis.InnerProductSpace.Conjugation`, `Numlib.NumericalLinearAlgebra.Krylov.Saunders`
and the modules `Basic`, `Residual`, `Hermitian`, `Pseudoinverse`, `ComplexSymmetric`,
`Subpreconditioned` and `Subpreconditioned.ComplexSymmetric` of
`Numlib.NumericalLinearAlgebra.Krylov.MINRES`, together with
`Numlib.NumericalLinearAlgebra.Krylov.Singular` and
`Numlib.LinearAlgebra.GeneralizedInverse.Matrix`.

## Coverage

The paper has 34 numbered results: Definitions 1.1–1.2; Lemmas 2.1, 2.6, 2.8, 3.1–3.5 and
B.1–B.5; Theorems 2.2, 2.7, 3.7 and 3.9; Remarks 2.3, 3.6, A.1, A.2 and B.6; Propositions 2.4 and
2.9; Corollaries 2.5, 3.8 and 3.10; Example 3.0.1 and Fact 3.0.1; and Algorithms 2.1, 3.1 and
3.2. All are planned except Remark A.1, together with the displays (1.1)–(1.2), (2.1)–(2.5),
(3.2)–(3.20), (A.1)–(A.4), (B.1)–(B.9), the unnumbered first display of Appendix B, the update
formulas of Appendix A, the sanity check $M = A^\dagger$ of §3.1 and the equivalence of
Algorithms 3.1 and 3.2. Where a printed statement is false, the library states it as a
proposition, proves its negation by an explicit counterexample, and proves a corrected
statement. The numerical experiments of §4 (and the empirical Remark 4.1) and the conclusions of
§5 are out of scope.

## Contents

| Source | Module | Subject |
|---|---|---|
| §1 Introduction | `Section01` | (1.1), Definitions 1.1 and 1.2 |
| §2 Pseudoinverse solutions in MINRES | `Section02` | Algorithm 2.1, Lemmas 2.1, 2.6, 2.8, Theorems 2.2, 2.7, Remark 2.3, Propositions 2.4, 2.9, Corollary 2.5, (2.4) |
| §3 Pseudoinverse solutions in preconditioned MINRES | `Section03` | Example 3.0.1, (3.2), Fact 3.0.1 |
| §3.1 Preconditioned Hermitian systems | `Section03.Hermitian` | (3.4)–(3.20), Lemmas 3.1–3.5, Remark 3.6, Theorem 3.7, Corollary 3.8, Algorithms 3.1 and 3.2 |
| §3.2 Preconditioned complex-symmetric systems | `Section03.ComplexSymmetric` | Theorem 3.9 and the display after it, Corollary 3.10, Algorithm 3.2 (complex-symmetric column) |
| Appendix A | `AppendixA` | (A.1)–(A.4), Remark A.2, the updates |
| Appendix B | `AppendixB` | Algorithm 3.1 (complex-symmetric column), (B.1)–(B.9), Lemmas B.1–B.5, Remark B.6 |

## Conventions

* Theorem 2.2 is `LiuMilzarekRoosta.theorem_2_2`, equation (3.20) is `LiuMilzarekRoosta.eq_3_20`,
  Lemma B.1 is `LiuMilzarekRoosta.lemma_B_1`, and a statement printed in the source that is false
  is `LiuMilzarekRoosta.<name>_printed`, with its refutation
  `LiuMilzarekRoosta.<name>_counterexample`.
  All declarations are in the namespace `LiuMilzarekRoosta`.
* $A$ is `A : Matrix (Fin d) (Fin d) ℂ`, vectors are in `EuclideanSpace ℂ (Fin d)`, the operator
  of $A$ is `Matrix.toEuclideanLin A`, $\bar x$ is `EuclideanSpace.conj x`, and $A^\dagger$ is
  `Matrix.pinv A`. Complex symmetry is the hypothesis `Aᵀ = A`; for the operator it is
  `LinearMap.IsComplexSymmetric EuclideanSpace.conj (Matrix.toEuclideanLin A)`
  (`Matrix.isComplexSymmetric_toEuclideanLin_iff`), and $\bar A$ is `A.map star`.
* Krylov and Lanczos indices are those of the paper ($t \ge 1$, $v_1 = b/\|b\|$); the backbone
  vectors are $0$-based, so $v_t$ is `Arnoldi.vec A b (t - 1)` (Hermitian) or
  `Saunders.vec EuclideanSpace.conj A b (t - 1)` (complex symmetric). The vectors of the MINRES
  recurrences, `MINRES.v` and `Krylov.csMinres.v`, carry the paper's index, with $v_0 = 0$.
* The MN refinement $x - \frac{\langle u, x\rangle}{\|u\|^2}u$ is `Krylov.mnRefine ℂ u x`; it is
  $x$ for $u = 0$.

## Deviations from the source

**Section 1.**

* **Definition 1.2** (reading). The grade is positive only for $b \ne 0$. See
  `LiuMilzarekRoosta.definition_1_2`.

**Section 2.**

* **Equation (2.4)** (correction). The sum of the two Krylov subspaces is direct only for $t$ up to
  the grade. See `LiuMilzarekRoosta.eq_2_4`.
* **Equation (2.4)** (generalization). The sum formula holds for every $A$, not only
  complex-symmetric $A$. See `LiuMilzarekRoosta.eq_2_4`.
* **Algorithm 2.1** (reading). The loop is replaced by its recurrences up to the grade, where it
  stops, and both returns are the refinement of $x_g$. See `LiuMilzarekRoosta.algorithm_2_1`.
* **Theorems 2.2 and 2.7, Corollary 2.5, Propositions 2.4 and 2.9** (generalization). The theorems
  hold for every minimal-residual iterate at a step $m \ge g$; the propositions hold for every $A$
  and $t$. See `LiuMilzarekRoosta.theorem_2_2`.
* **Lemma 2.8** (reading). $\gamma_{t+1}$, $\delta_{t+2}$ are the entries before the reflection,
  and $v_{g+1} = 0$ is proved. See `LiuMilzarekRoosta.lemma_2_8`.

**Section 3.**

* **Example 3.0.1** (reading). The formulas hold for every real $b$; $M^{1/2}$ is positive
  definite iff $b > 1$. See `LiuMilzarekRoosta.example_3_0_1`.
* **Fact 3.0.1** (reading). (3.3a)–(3.3c) are stated for every $S$, without the factors of (3.2).
  See `LiuMilzarekRoosta.fact_3_0_1`.
* **Lemma 3.5** (correction). The span of $\hat r_0, \dots, \hat r_{t-1}$ is only contained in
  $\mathcal{K}_t(MA, Mb)$; equality fails when MINRES stagnates. See
  `LiuMilzarekRoosta.lemma_3_5`.
* **The sanity check $M = A^\dagger$** (reading). It needs $A \succeq 0$ and $A^\dagger b \ne 0$.
  See `LiuMilzarekRoosta.sanity_check_pinv`.
* **Theorems 3.7 and 3.9, Corollary 3.10, (3.18)** (typo). Swapped equation references, a wrong
  theorem reference, and $\check r_t p$ for $\check r_{t-1}$. See `LiuMilzarekRoosta.theorem_3_7`.
* **Algorithm 3.1** (reading). The loop is replaced by its recurrences, which stop at $\tilde g$;
  at $\beta_{t+1} = 0$, $\hat r_t = 0$ follows from $s_t = 0$, and the division of $z_{t+1}$ by
  $\beta_{t+1} = 0$ in $\check r_t$ gives $0$, consistent since $\tilde r_{\tilde g} = 0$; and
  $\beta_0 = 0$ instead of $\beta_0 = \beta_1$. See `LiuMilzarekRoosta.algorithm_3_1`.
* **Corollary 3.8** (reading). $\hat r_{\tilde g} = 0$ is part of the conclusion, and the identity
  $S(S^*AS)^\dagger S^* = A^\dagger$ of the proof is stated. See `LiuMilzarekRoosta.corollary_3_8`.
* **Corollary 3.10** (reading). The identity $S(S^\top AS)^\dagger S^\top = A^\dagger$ of the
  proof is stated. See `LiuMilzarekRoosta.corollary_3_10`.
* **Algorithm 3.2, complex-symmetric column** (correction). $\hat r_t = \bar S\tilde r_t$, not
  $S\tilde r_t$, as for Algorithm 3.1; with the printed vector the equivalence of Algorithms 3.1
  and 3.2 fails. See `LiuMilzarekRoosta.algorithm_3_1_cs_eq_algorithm_3_2_cs_counterexample`.
* **Algorithm 3.2, complex-symmetric column, and the display after Theorem 3.9**
  (generalization). As for the Hermitian column and (3.20). See
  `LiuMilzarekRoosta.theorem_3_9_step`.
* **Remark 3.6** (reading). That the vectors depend on $M$ only is true by construction. See
  `LiuMilzarekRoosta.remark_3_6`.
* **Remark 3.6** (typo). $\check r_{-1} \triangleq 0$ for $\check r_0 = b$, and $d_t$ for
  $\breve d_t$ in the first list of memberships. See `LiuMilzarekRoosta.remark_3_6`.
* **(3.4), (3.7), Lemmas 3.1–3.4, (3.13)–(3.15), (3.20), Algorithm 3.2** (generalization). The
  recurrences, memberships and identities with the MINRES quantities of $(\tilde A, \tilde b)$
  hold for every $t$, not only $1 \le t \le \tilde g$; (3.4) holds for every $M$, (3.7) and
  Lemma 3.1 for every $A$, and (3.20) also when $\hat r_t = 0$. The span identities of Lemma 3.2,
  (3.16), (3.17b), $PP^*\check r_t = PP^* r_t$ and the minimality (3.5) keep $t \le \tilde g$. See
  `LiuMilzarekRoosta.eq_3_14`.

**Appendices.**

* **(A.1)–(A.2)** (generalization). No hypothesis $b \ne 0$ is needed; for $b = 0$ the grade is
  $0$. See `LiuMilzarekRoosta.eq_A_2`.
* **(A.4), Remark A.2** (reading). $s_i = \beta_{i+1}/\gamma^{[2]}_i$ where $\gamma^{[2]}_i \ne 0$,
  and $k$ for $t$ in the display after (A.4); Remark A.2 is read for MINRES on a Hermitian matrix.
  See `LiuMilzarekRoosta.eq_A_4`.
* **Updates of Appendix A** (typo, generalization). $D_t \in \mathbb{C}^{d \times t}$, not
  $\mathbb{C}^{m \times t}$; the updates hold for every $t$, not only $t < g$. See
  `LiuMilzarekRoosta.updates`.
* **Algorithm 3.1, complex-symmetric column** (correction). The initialization is
  $\hat r_0 = \bar w_1$, not $\hat r_0 = w_1$; with the printed one the membership
  $\hat r_0 \in \bar M\mathcal{S}_1(AM, b)$ of Remark B.6 fails. See
  `LiuMilzarekRoosta.remark_B_6_counterexample`.
* **Algorithm 3.1, complex-symmetric column** (reading). As for the Hermitian column. See
  `LiuMilzarekRoosta.algorithm_3_1_cs`.
* **First display of Appendix B** (correction). Both printed expressions,
  $\mathcal{S}_t(\bar MA, \bar Mb)$ and $\bar S\mathcal{S}_t(\tilde A, \tilde b)$, are the
  conjugates of the search space $M\mathcal{S}_t(\bar A\bar M, \bar b)$. See
  `LiuMilzarekRoosta.appendix_B_display`.
* **Lemma B.2** (correction). $z_{\tilde g + 1} \in \operatorname{Null}(\bar M)$, not
  $\operatorname{Null}(M)$. See `LiuMilzarekRoosta.lemma_B_2_counterexample`.
* **Lemma B.5** (correction). As Lemma 3.5. See `LiuMilzarekRoosta.lemma_B_5`.
* **Lemmas B.1 and B.4, (B.9)** (typo). $\tilde b$ for $b$ in the proof of Lemma B.1, swapped
  references in Lemma B.4, $\check r_t p$ for $\check r_{t-1}$. See `LiuMilzarekRoosta.lemma_B_4`.
* **Remark B.6** (reading). As Remark 3.6. See `LiuMilzarekRoosta.remark_B_6`.
* **(B.2), Lemmas B.1–B.4, (B.6)–(B.8a)** (generalization). As in §3.1; (B.2) and Lemma B.1 hold
  for every $A$. See `LiuMilzarekRoosta.eq_B_7`.

## Not formalized

* **The Takagi factorization of §2.2.** It is replaced by
  $(\operatorname{range} A)^\perp = \overline{\ker A}$. See `LiuMilzarekRoosta.theorem_2_7`.
* **The claim of §2.1 on (1.2a)–(1.2c).** It is cited from the literature. See
  `Krylov.IsMinResidualIterate.exists_generalizedInverse`.
* **Remark A.1.** It is a pointer to the literature.
-/
