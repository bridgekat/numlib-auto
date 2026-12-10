/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section04.Discontinuity
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section04.Persistence
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section04.OneDimensional
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section04.PreRejection
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section04.BGMS

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, Section 4: A pre-rejection framework

Section 4 of [cartis2026efficient] studies how the local minimizers of the regularized model
$m_{t,\sigma}(s) = t(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$ of a Taylor expansion $t$ move as the
weight $\sigma$ changes. Minimizers on curves that survive as $\sigma \to \infty$ (persistent
minimizers) follow the local descent of $t$; the others (transient minimizers) exist only for
small $\sigma$ and are rejected by the pre-rejection test of §4.4. In one dimension the persistent
minimizers form an interval that is computed from the roots of two polynomials (Theorem 3). The
general theory is in `Numlib.Optimization.Subproblem.MinimizerCurve` and its submodules
`Numlib.Optimization.Subproblem.MinimizerCurve.Univariate` and
`Numlib.Optimization.Subproblem.MinimizerCurve.Quadratic`; the test along a ray is in
`Numlib.Optimization.ModelBased.PreRejection`.

## Contents

| Source | Module | Subject |
|---|---|---|
| §4.1 | `Section04.Discontinuity` | Example 2, the AR1, AR2 and AR3 subproblems |
| §4.2 | `Section04.Persistence` | Definitions 1–3, Theorems 1–2, Figure 6, footnote 11 |
| §4.3 | `Section04.OneDimensional` | (19)–(25), Theorem 3, Corollary 1, Remarks 1–2 |
| §4.4–§4.5 | `Section04.PreRejection` | Procedure 4.1, (26)–(28), Remarks 3–5, Figure 8b |
| §4.6 | `Section04.BGMS` | Procedure 4.2, (29) |
-/
