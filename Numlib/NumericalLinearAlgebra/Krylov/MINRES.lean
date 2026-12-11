/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Basic
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.ComplexSymmetric
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.CurvatureSpec
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Hermitian
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Minors
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Monotonicity
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.NonpositiveCurvature
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Pseudoinverse
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Residual
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Subpreconditioned
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Subpreconditioned.ComplexSymmetric

/-!
# The MINRES method of Paige and Saunders

This module imports the modules about the MINRES method of [paige1975solution] as a recurrence,
and adds no declaration. MINRES runs a tridiagonal three-term process, factors the tridiagonal
matrix $\hat T_t$ as $Q_t \hat T_t = [R_t; 0]$ with symmetric $2 \times 2$ reflectors, and updates
the iterate and the residual through directions $d_t$, in the form of Algorithm 2.1 of
[liu2022minres] and Algorithm 2.1 of [liu2025obtaining].

## Contents

| Module | Subject |
|---|---|
| `Basic` | the scalar and vector recurrences and the QR factorization of $\hat T_t$ |
| `Residual` | correctness for orthonormal three-term relations, residual recurrence |
| `Hermitian` | the Lanczos instance: Algorithm 2.1 of [liu2022minres], (3.2), the grade |
| `NonpositiveCurvature` | nonpositive curvature detection: §3.1 and Lemma A.1 of [liu2022minres] |
| `Minors` | trailing minors $p_{(k,l)}$, $q_{(k,l)}$ (Theorem 3.7), the expansion of $d_k$ |
| `Monotonicity` | monotonicity before NPC: Lemmas A.3, A.5–A.8, Theorems 3.8, 3.11 |
| `CurvatureSpec` | curvature facts for minimal-residual iterates, as used by Newton-MR |
| `ComplexSymmetric` | the minimal-residual iterates over conjugated Saunders subspaces |
| `Pseudoinverse` | the minimum-norm refinement and the pseudoinverse solution |
| `Subpreconditioned` | singular positive semidefinite preconditioners $M = SS^*$ |
| `Subpreconditioned.ComplexSymmetric` | the same for complex-symmetric systems |

The module names are relative to `Numlib.NumericalLinearAlgebra.Krylov.MINRES`. Other modules
about MINRES are `Numlib.NumericalLinearAlgebra.Krylov.Singular` (singular and incompatible
systems, in the Givens convention of `Numlib.NumericalLinearAlgebra.Krylov.Hessenberg`),
`Numlib.NumericalLinearAlgebra.Krylov.Monotonicity` (the positive definite case) and
`Numlib.NumericalLinearAlgebra.Krylov.Convergence.MinRes`.
-/
