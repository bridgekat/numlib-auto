/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.GouldSimoncini.Section03.ObjectiveDecrease
import NumlibSurface.Papers.GouldSimoncini.Section03.Residual
import NumlibSurface.Papers.GouldSimoncini.Section03.Comments

set_option linter.style.longLine false in
/-!
# Gould and Simoncini, Section 3: Error bounds

Section 3 of [gould2020error] bounds the errors of the Krylov subspace iterates $x_k$ of the
trust-region subproblem (1.1) and the regularization subproblem (1.2). Section 3.1 bounds the
decrease of the objective, $q(x_k) - q(x_*)$, by a linear rate in $k$; Section 3.2 bounds the
gradient of the Lagrangian $r_k = g + H x_k + \mu_k x_k$ through the Lanczos process and the decay
of the entries of the inverse of a banded matrix; Section 3.3 compares these bounds with those of
the conjugate gradient method and derives two further residual estimates.

## Contents

| Source | Module | Subject |
|---|---|---|
| §3.1 Bounds on the decrease of the objective functions | `Section03.ObjectiveDecrease` | Theorem 3.1, Corollary 3.2, (3.5), (3.7), footnote 3 |
| §3.2 Bounds on the decrease of the gradients of the objective functions | `Section03.Residual` | (3.8)–(3.19), Lemma 3.3, Theorem 3.4, Corollaries 3.5–3.8, footnote 4 |
| §3.3 Comments | `Section03.Comments` | (3.31)–(3.35), the CG residual bound, $\kappa_m \le \kappa_*$ |
-/
