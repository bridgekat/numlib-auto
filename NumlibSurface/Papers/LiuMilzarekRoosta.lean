/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.Linter.Style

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
and the modules `Basic`, `Residual`, `Hermitian`, `Pseudoinverse`, `ComplexSymmetric`, `Subpreconditioned` and
`Subpreconditioned.ComplexSymmetric` of `Numlib.NumericalLinearAlgebra.Krylov.MINRES`, together
with `Numlib.NumericalLinearAlgebra.Krylov.Singular` and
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
| §3.2 Preconditioned complex-symmetric systems | `Section03.ComplexSymmetric` | Theorem 3.9, Corollary 3.10, Algorithms 3.1 and 3.2 |
| Appendix A | `AppendixA` | (A.1)–(A.4), Remark A.2, the updates |
| Appendix B | `AppendixB` | (B.1)–(B.9), Lemmas B.1–B.5, Remark B.6 |

## Conventions

* Theorem 2.2 is `LiuMilzarekRoosta.theorem_2_2`, equation (3.20) is `LiuMilzarekRoosta.eq_3_20`,
  Lemma B.1 is `LiuMilzarekRoosta.lemma_B_1`, and a statement printed in the source that is false
  is `LiuMilzarekRoosta.<name>_printed`, with its refutation `LiuMilzarekRoosta.<name>_counterexample`.
  All declarations are in the namespace `LiuMilzarekRoosta`.
* $A$ is `A : Matrix (Fin d) (Fin d) ℂ`, vectors are in `EuclideanSpace ℂ (Fin d)`, the operator
  of $A$ is `Matrix.toEuclideanLin A`, $\bar x$ is `EuclideanSpace.conj x`, and $A^\dagger$ is
  `Matrix.pinv A`. Complex symmetry $A^\top = A$ is
  `LinearMap.IsComplexSymmetric EuclideanSpace.conj (toEuclideanLin A)`.
* Krylov and Lanczos indices are those of the paper ($t \ge 1$, $v_1 = b/\|b\|$); the backbone
  vectors are $0$-based, so $v_t$ is `Arnoldi.vec A b (t - 1)` (Hermitian) or
  `Saunders.vec EuclideanSpace.conj A b (t - 1)` (complex symmetric).
* The MN refinement $x - \frac{\langle u, x\rangle}{\|u\|^2}u$ is `Krylov.mnRefine u x`; it is $x$
  for $u = 0$.

## Deviations from the source

**Section 1.**

* **Definition 1.2** (reading). The grade is positive only for $b \ne 0$. See
  `LiuMilzarekRoosta.definition_1_2`.

**Section 2.**

* **Equation (2.4)** (correction). The sum of the two Krylov subspaces is direct only for $t$ up to
  the grade. See `LiuMilzarekRoosta.eq_2_4`.
* **Theorems 2.2 and 2.7, Propositions 2.4 and 2.9** (generalization). The theorems hold for every
  minimal-residual iterate at the grade; the propositions hold for every $A$ and $t$. See
  `LiuMilzarekRoosta.theorem_2_2`.
* **The Takagi factorization of §2.2** (not formalized). It is replaced by
  $(\operatorname{range} A)^\perp = \overline{\ker A}$. See `LiuMilzarekRoosta.theorem_2_7`.

**Section 3.**

* **Example 3.0.1** (reading). The formulas hold for every real $b$; $M^{1/2}$ is positive
  definite iff $b > 1$. See `LiuMilzarekRoosta.example_3_0_1`.
* **Lemma 3.5** (correction). The span of $\hat r_0, \dots, \hat r_{t-1}$ is only contained in
  $\mathcal{K}_t(MA, Mb)$; equality fails when MINRES stagnates. See
  `LiuMilzarekRoosta.lemma_3_5`.
* **The sanity check $M = A^\dagger$** (hypothesis). It needs $A \succeq 0$ and $A^\dagger b \ne 0$.
  See `LiuMilzarekRoosta.sanity_check_pinv`.
* **Theorems 3.7 and 3.9, Corollary 3.10, (3.18)** (typo). Swapped equation references, a wrong
  theorem reference, and $\check r_t p$ for $\check r_{t-1}$. See `LiuMilzarekRoosta.theorem_3_7`.
* **Algorithm 3.1** (reading). The division by $\beta_{t+1} = 0$ at termination is harmless. See
  `LiuMilzarekRoosta.algorithm_3_1`.

**Appendices.**

* **Remark A.1** (not formalized). It is a pointer to the literature.
* **First display of Appendix B** (correction). The search space is
  $M\mathcal{S}_t(\bar A\bar M, \bar b)$, not its conjugate $\mathcal{S}_t(\bar MA, \bar Mb)$. See
  `LiuMilzarekRoosta.appendix_B_display`.
* **Lemma B.5** (correction). As Lemma 3.5. See `LiuMilzarekRoosta.lemma_B_5`.
* **Appendix B, Lemmas B.1 and B.4, (B.9)** (typo). Dimension $m$ for $d$, $\tilde b$ for $b$,
  swapped references, $\check r_t p$ for $\check r_{t-1}$. See `LiuMilzarekRoosta.lemma_B_4`.
-/
