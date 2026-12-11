/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section03.Review
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section03.ExactUpdates
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section03.InexactUpdates
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section03.Comparison

set_option linter.style.longLine false in
/-!
# Liu and Roosta, Section 3: Newton-MR with Hessian approximations

This module is the index of Section 3 of [liu2021convergence]: Newton-MR with an approximate
Hessian $\tilde H_k$ in place of $H(x_k)$, with exact directions $p_k = -\tilde H_k^\dagger g_k$
and with inexact directions computed by MINRES-QLP. It imports one module per subsection.

## Contents

| Source | Module | Subject |
|---|---|---|
| §3.1 Newton-MR algorithm: review | `Section03.Review` | (3.1)–(3.4), Algorithm 3.1 |
| §3.2.1 Exact updates | `Section03.ExactUpdates` | Lemmas 3.1 and 3.3, (3.5), Theorem 3.4, Corollaries 3.5–3.6, Theorem 3.8, Corollary 3.9, Remark 3.10 |
| §3.2.2 Inexact updates | `Section03.InexactUpdates` | Condition 2, (3.7), Lemmas 3.11–3.14, Definition 3.15, Theorems 3.16 and 3.18, Remarks 3.17 and 3.19 |
| §3.3 Comparison with subsampled Newton method | `Section03.Comparison` | the strongly convex specialization |
-/
