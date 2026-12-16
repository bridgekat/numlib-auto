/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.SpecialFunctions.Log.Bounds
import NumlibSurface.Texts.Ye.Chapter02.Section03

/-!
# Ye, Section 3.1: Proximity to analytic center

The analytic-center proximity measures are Euclidean norms of scaled residuals of the equations
$x_j s_j = 1$. The dual measure fits a primal vector to fixed slacks and the primal measure fits
slacks to a fixed primal vector [ye1997interior].

## Main definitions

* `Ye.dualCenterPrimalFit` is the primal least-squares fit to a dual slack.
* `Ye.dualCenterProximity` is the norm of its residual.
* `Ye.primalCenterProximity` is the norm of the residual using the dual least-squares fit.
* `Ye.primalDualCenterProximity` is the norm of the paired residual.

## Main results

* Lemma 3.1, `Ye.lemma_3_1`. The logarithmic remainder is bounded by a squared Euclidean norm.

* Theorem 3.2 compares residuals and controls the distance to the analytic center. Its four
  parts are in `NumlibSurface.Texts.Ye.Chapter03.Section01.Proximity` and
  `NumlibSurface.Texts.Ye.Chapter03.Section01.RelativeErrors`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (3.3)** of [ye1997interior]. For a positive slack vector $s$ and a full-row-rank
matrix $A$, the primal fit $x(s)$ minimizes $\|Sx-e\|_2$ subject to $Ax=0$, where
$S=\operatorname{diag}(s)$ and $e$ is the vector of ones. The formula uses the inverse of
$A S^{-2} A^T$. -/
noncomputable def dualCenterPrimalFit [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (s : n → ℝ) : n → ℝ :=
  let D : Matrix n n ℝ := Matrix.diagonal fun j ↦ (s j)⁻¹
  let B := A * D
  D *ᵥ ((1 - Bᵀ * (B * Bᵀ)⁻¹ * B) *ᵥ fun _ ↦ 1)

omit [Fintype m] in
/-- **Equation (3.7)** of [ye1997interior]. The **primal-dual center proximity** of the pair
$(x,s)$ is the Euclidean norm of $(x_j s_j - 1)_j$. -/
noncomputable def primalDualCenterProximity (x s : n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun j ↦ x j * s j - 1) : EuclideanSpace ℝ n)‖

/-- **Equations (3.1)–(3.3)** of [ye1997interior]. The **dual center proximity** at a
positive slack $s$ is the Euclidean norm of the residual of its primal fit. -/
noncomputable def dualCenterProximity [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (s : n → ℝ) : ℝ :=
  primalDualCenterProximity (dualCenterPrimalFit A s) s

/-- **Equations (3.4)–(3.6)** of [ye1997interior]. The **primal center proximity** at a
positive vector $x$ with $Ax=0$ is the Euclidean norm of $Xs(x)-e$, where $s(x)$ is the
least-squares slack fit. -/
noncomputable def primalCenterProximity [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (c x : n → ℝ) : ℝ :=
  primalDualCenterProximity x (primalSlackProjection A c x)

omit [Fintype m] in
/-- **Lemma 3.1** of [ye1997interior]. For a finite real vector $d$ with sup norm
$\|d\|_\infty<1$, the logarithm sum satisfies
$$\sum_i d_i-\frac{\|d\|_2^2}{2(1-\|d\|_\infty)}
\leq\sum_i\log(1+d_i)\leq\sum_i d_i.$$
The sup norm is the norm on the function space and the Euclidean norm is the norm on
the corresponding `EuclideanSpace`. -/
theorem lemma_3_1 (d : n → ℝ) (hd : ‖d‖ < 1) :
    (∑ j, d j) - ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ ^ 2 / (2 * (1 - ‖d‖)) ≤
        ∑ j, Real.log (1 + d j) ∧
      (∑ j, Real.log (1 + d j)) ≤ ∑ j, d j := by
  simpa only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    using Real.sum_log_one_add_bounds d hd

end Ye
