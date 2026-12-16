/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.AffineScaling.SmallStep
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 4.6: The small affine-scaling step

In [ye1997interior], the Dikin ellipsoid describes the Euclidean trust region in coordinates scaled
by a positive center. The small affine-scaling step minimizes the objective over its intersection
with the affine primal equations.

## Main definitions

* `Ye.dikinEllipsoid` is the ellipsoid at a positive center.
* `Ye.affineScalingSmallStep` is the update in Equation (4.29).

## Main results

* `Ye.dikinEllipsoid_subset_positiveOrthant` proves positivity and exhibits boundary contacts
  at radius one.
* `Ye.affineScalingSmallStep_minimizes` proves that the update solves the ball-constrained
  linear subproblem and gives its objective decrease.

## Deviations from the source

* **§4.6, Dikin ellipsoid** (correction). The source places the Dikin ellipsoid of radius
  $\alpha\le1$ in the interior of the orthant; at $\alpha=1$ it meets the boundary, and strict
  containment holds for $\alpha<1$. Counterexample: the last part of
  `Ye.dikinEllipsoid_subset_positiveOrthant`.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **§4.6** of [ye1997interior]. The Dikin ellipsoid of radius $\alpha$ centered at a positive
point $x$ consists of trial points $u$ with $\|X^{-1}(u-x)\|_2\le\alpha$. -/
def dikinEllipsoid (x : n → ℝ) (α : ℝ) : Set (n → ℝ) :=
  InteriorPoint.dikinEllipsoid x α

/-- **§4.6** of [ye1997interior]. A Dikin ellipsoid lies in the strictly positive orthant for a
radius strictly below one and in the closed nonnegative orthant for radius one. At radius one it
meets the hyperplane $u_i=0$ for any coordinate $i$.

**Correction.** The source calls the Dikin ellipsoid of radius $\alpha\le1$ a coordinate-aligned
ellipsoid contained in the interior of the positive orthant. The last part of this theorem is
the counterexample at $\alpha=1$: the ellipsoid contains a point with $u_i=0$. -/
theorem dikinEllipsoid_subset_positiveOrthant {x : n → ℝ} {α : ℝ}
    (hx : ∀ i, 0 < x i) (hα : α ≤ 1) :
    dikinEllipsoid x α ⊆ {u | 0 ≤ u} ∧
      (α < 1 → dikinEllipsoid x α ⊆ positiveOrthant n) ∧
      ∀ i, ∃ u ∈ dikinEllipsoid x 1, u i = 0 := by
  obtain ⟨hclosed, hopen⟩ := InteriorPoint.dikinEllipsoid_subset_positiveOrthant hx hα
  exact ⟨hclosed, hopen, InteriorPoint.dikinEllipsoid_exists_zero_coordinate hx⟩

/-- **Equation (4.29)** of [ye1997interior]. The short affine-scaling step uses the scaled
least-squares residual $p$ to move by $-\alpha Xp/\|p\|_2$. -/
noncomputable def affineScalingSmallStep [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (α : ℝ) (x : n → ℝ) : n → ℝ :=
  InteriorPoint.affineScalingSmallStep P.A P.c α x

/-- **§4.6** of [ye1997interior]. The short affine-scaling step minimizes $c^T(u-x)$ subject to
$A(u-x)=0$ on the Dikin ellipsoid, with decrease $\alpha\|p\|_2$. -/
theorem affineScalingSmallStep_minimizes [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) {x : n → ℝ} {α : ℝ} (hα : 0 ≤ α) (hx : x ∈ P.primalInterior) :
    let S := dikinEllipsoid x α ∩ {u | P.A *ᵥ (u - x) = 0}
    let u := affineScalingSmallStep P α x
    u ∈ S ∧ IsMinOn (fun v => P.primalObjective (v - x)) S u ∧
      P.primalObjective (u - x) =
        -α * ‖WithLp.toLp 2 (InteriorPoint.affineScalingResidual P.A P.c x)‖ :=
  InteriorPoint.affineScalingSmallStep_minimizes P.A P.c x hα (P.mem_primalInterior.mp hx).2

end Ye
