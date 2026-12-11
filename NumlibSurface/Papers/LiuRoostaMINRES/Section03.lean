/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.LiuRoostaMINRES.Section03.Monotonicity
import NumlibSurface.Papers.LiuRoostaMINRES.Section03.NonpositiveCurvature

set_option linter.style.longLine false in
/-!
# Liu and Roosta, Section 3: MINRES: Main properties

This module collects Section 3 of [liu2022minres]: the detection of nonpositive curvature by
MINRES, with the certificates for $T_k \succ 0$ and $A \succeq 0$ and the positivity of the
trailing minors of $T_k$ and $S_k$ (§3.1), and the monotonicity properties of the iterates before
nonpositive curvature is detected (§3.2).

## Contents

| Source | Module | Subject |
|---|---|---|
| §3.1 Nonpositive curvature detection | `Section03.NonpositiveCurvature` | Lemma 3.1, (3.2)–(3.3), Remark 3.2, Theorem 3.3, Lemma 3.4, Theorem 3.5, Remark 3.6, (3.4)–(3.7), Theorem 3.7 |
| §3.2 Monotonicity properties | `Section03.Monotonicity` | Theorem 3.8, Remarks 3.9–3.10, Theorem 3.11, Remark 3.12 |
-/
