/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import NumlibSurface.Texts.Ye.Chapter02.Section02

/-!
# Ye, Section 2.3: Primal and primal-dual potential functions

The primal analytic potential is invariant under positive scaling of vectors in the nullspace of
the inequality matrix. The primal-dual potential measures how evenly the complementarity products
$x_j s_j$ are distributed [ye1997interior].

## Main definitions

* `Ye.primalAnalyticCone` is the strictly positive part of the nullspace of $A$.
* `Ye.primalAnalyticPotential` is the Karmarkar potential of the homogeneous primal problem.
* `Ye.primalSlackProjection` gives the center of the enclosing ellipsoid of the slack slice.
* `Ye.primalCoordinateEllipsoid` gives this enclosing ellipsoid.
* `Ye.analyticPrimalDualPotential` is the primal-dual potential of the analytic center problem.

## Main results

* `Ye.analyticPrimalDualPotential_min` gives the lower bound and its equality condition.

The containing-ellipsoid volume and Theorem 2.12 are in
`NumlibSurface.Texts.Ye.Chapter02.Section03.PrimalEllipsoid`.

## Deviations from the source

* **§2.3.1, the projection $s(x)$** (typo). The source minimizes over the slack polytope; the
  printed formula minimizes over the affine slack set. See `Ye.primalSlackProjection`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Section 2.3.1** of [ye1997interior]. The strict primal cone of the inequality system is
$\{x>0:Ax=0\}$. -/
def primalAnalyticCone (A : Matrix m n ℝ) : Set (n → ℝ) :=
  {x | A *ᵥ x = 0 ∧ ∀ j, 0 < x j}

omit [Fintype m] in
/-- **Equation (2.8)** of [ye1997interior]. The **primal analytic potential** at $x>0$ with
$c^T x>0$ equals $n\log(c^T x)-\sum_j\log x_j$. -/
noncomputable def primalAnalyticPotential (c x : n → ℝ) : ℝ :=
  Fintype.card n * Real.log (c ⬝ᵥ x) - dualAnalyticPotential x

/-- **Section 2.3.1** of [ye1997interior]. At a positive primal vector $x$ with $X=\mathrm{diag}(x)$
and full-row-rank $A$, the projection of zero onto the scaled affine slack set $X\mathcal A$ has
unscaled slack $s(x)=c-A^Ty(x)$, where $y(x)=(A X^2 A^T)^{-1}A X^2 c$. The formula uses the
nonsingular matrix inverse.

**Typo.** The source minimizes $\|Xs\|$ over the slack polytope $\mathcal S_\Omega$, but the
printed formula and the orthogonality relation after it are those of the affine slack set
$\mathcal A_\Omega$, which is used here. -/
noncomputable def primalSlackProjection [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (c x : n → ℝ) : n → ℝ :=
  let X2 : Matrix n n ℝ := Matrix.diagonal fun j ↦ x j ^ 2
  polytopeSlack A c ((A * X2 * Aᵀ)⁻¹ *ᵥ ((A * X2) *ᵥ c))

/-- **Section 2.3.1** of [ye1997interior]. The containing ellipsoid associated with $x>0$
has center $s(x)$ and consists of slacks $t$ with $\|X(t-s(x))\|_2\leq c^T x$. -/
noncomputable def primalCoordinateEllipsoid [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (c x : n → ℝ) : Set (n → ℝ) :=
  {t | ‖(WithLp.toLp 2 (fun j ↦ x j * (t j - primalSlackProjection A c x j)) :
    EuclideanSpace ℝ n)‖ ≤ c ⬝ᵥ x}

omit [Fintype m] in
/-- **Equation (2.12)** of [ye1997interior]. The **primal-dual analytic potential** equals
$n\log(x^T s)-\sum_j \log(x_j s_j)$ for positive vectors $x,s$. -/
noncomputable def analyticPrimalDualPotential (x s : n → ℝ) : ℝ :=
  Fintype.card n * Real.log (x ⬝ᵥ s) - dualAnalyticPotential (fun j ↦ x j * s j)

omit [Fintype m] in
/-- **Section 2.3.2** of [ye1997interior]. For positive vectors $x,s$ in positive dimension $n$,
the primal-dual analytic potential is bounded below by $n\log n$. Equality holds precisely when
all products $x_j s_j$ equal their mean $(x^T s)/n$. -/
theorem analyticPrimalDualPotential_min [Nonempty n] {x s : n → ℝ}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) :
    let N : ℝ := Fintype.card n
    N * Real.log N ≤ analyticPrimalDualPotential x s ∧
      (analyticPrimalDualPotential x s = N * Real.log N ↔
        ∀ j, x j * s j = (x ⬝ᵥ s) / N) := by
  let N : ℝ := Fintype.card n
  let a : ℝ := (x ⬝ᵥ s) / N
  let z : n → ℝ := fun j ↦ x j * s j
  have hN : 0 < N := by
    change 0 < (Fintype.card n : ℝ)
    positivity
  have hz (j : n) : 0 < z j := mul_pos (hx j) (hs j)
  have hgap : 0 < x ⬝ᵥ s := Finset.sum_pos (fun j _ ↦ hz j) Finset.univ_nonempty
  have ha : 0 < a := div_pos hgap hN
  have htotal : ∑ j, (z j / a - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (x ⬝ᵥ s) / a - N = 0
    dsimp only [a]
    field_simp [hgap.ne', hN.ne']
    ring
  have hl : (∑ j : n, Real.log a) = N * (Real.log (x ⬝ᵥ s) - Real.log N) := by
    simp only [a, N, Real.log_div hgap.ne' hN.ne', Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hle := Real.sum_log_sub_sum_log_le_sum_div_sub_one (fun _ ↦ ha) hz
  change (∑ j, Real.log (z j)) - (∑ j : n, Real.log a) ≤ ∑ j, (z j / a - 1) at hle
  rw [htotal, hl] at hle
  change N * Real.log N ≤ analyticPrimalDualPotential x s ∧ _
  constructor
  · unfold analyticPrimalDualPotential dualAnalyticPotential
    change N * Real.log N ≤ N * Real.log (x ⬝ᵥ s) - ∑ j, Real.log (z j)
    linarith
  · constructor
    · intro heq
      by_contra! hne
      have hneq : z ≠ (fun _ ↦ a) := Function.ne_iff.mpr hne
      have hlt := Real.sum_log_sub_sum_log_lt_sum_div_sub_one (fun _ ↦ ha) hz hneq
      change (∑ j, Real.log (z j)) - (∑ j : n, Real.log a) < ∑ j, (z j / a - 1) at hlt
      rw [htotal, hl] at hlt
      change N * Real.log (x ⬝ᵥ s) - ∑ j, Real.log (z j) = N * Real.log N at heq
      linarith
    · intro heq
      change ∀ j, z j = a at heq
      change N * Real.log (x ⬝ᵥ s) - ∑ j, Real.log (z j) = N * Real.log N
      simp only [heq]
      rw [hl]
      ring

end Ye
