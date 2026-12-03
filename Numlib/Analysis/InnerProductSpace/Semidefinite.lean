/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Positive semidefinite plus operators

A real linear operator is positive semidefinite plus when its quadratic form is nonnegative
and a vector where the form vanishes lies in the kernel. Such a vector is orthogonal to the
range. The operator may be nonsymmetric.
-/

namespace LinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A real linear endomorphism $A$ is **positive semidefinite plus** if
$\langle Ax,x\rangle\ge 0$ for every $x$ and $Ax=0$ whenever $\langle Ax,x\rangle=0$.
This is the positivity class used by [facchinei2003finite]. -/
def IsPosSemidefPlus (A : V →ₗ[ℝ] V) : Prop :=
  (∀ x, 0 ≤ inner ℝ (A x) x) ∧ ∀ x, inner ℝ (A x) x = 0 → A x = 0

/-- The quadratic form of a positive semidefinite plus endomorphism is nonnegative. -/
theorem IsPosSemidefPlus.inner_apply_self_nonneg {A : V →ₗ[ℝ] V}
    (hA : A.IsPosSemidefPlus) (x : V) : 0 ≤ inner ℝ (A x) x :=
  hA.1 x

/-- Every zero of the quadratic form of a positive semidefinite plus endomorphism is in its
kernel. -/
theorem IsPosSemidefPlus.apply_eq_zero_of_inner_apply_self_eq_zero {A : V →ₗ[ℝ] V}
    (hA : A.IsPosSemidefPlus) {x : V} (hx : inner ℝ (A x) x = 0) : A x = 0 :=
  hA.2 x hx

/-- If the quadratic form of a positive semidefinite plus endomorphism $A$ vanishes at
$d$, then $d$ is orthogonal to the range of $A$. The quadratic form along $z+td$ is affine
in $t$ because $Ad=0$, and its nonnegativity forces its slope to vanish. -/
theorem IsPosSemidefPlus.inner_apply_eq_zero {A : V →ₗ[ℝ] V} (hA : A.IsPosSemidefPlus)
    {d : V} (hd : inner ℝ (A d) d = 0) (z : V) : inner ℝ (A z) d = 0 := by
  have hz : A d = 0 := hA.apply_eq_zero_of_inner_apply_self_eq_zero hd
  by_contra h
  let t : ℝ := (-inner ℝ (A z) z - 1) / inner ℝ (A z) d
  have hnonneg := hA.inner_apply_self_nonneg (t • d + z)
  simp only [map_add, map_smul, hz, smul_zero, zero_add, inner_add_right,
    real_inner_smul_right] at hnonneg
  dsimp only [t] at hnonneg
  rw [div_mul_cancel₀ _ h] at hnonneg
  linarith

end LinearMap
