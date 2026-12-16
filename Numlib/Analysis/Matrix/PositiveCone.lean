/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Convex.Cone.Pointed
import Numlib.Analysis.Matrix.PosDef

/-!
# The positive semidefinite cone

The positive semidefinite matrices form a cone. A positive definite matrix
has strictly positive trace pairing with every nonzero member of this cone.
-/

namespace Matrix

/-- The cone of positive semidefinite real matrices. -/
def posSemidefCone (n : Type*) [Fintype n] : PointedCone ℝ (Matrix n n ℝ) where
  carrier := {X | X.PosSemidef}
  zero_mem' := PosSemidef.zero
  add_mem' := fun hX hY ↦ hX.add hY
  smul_mem' r X hX := by
    change ((r : ℝ) • X).PosSemidef
    exact hX.smul r.val_nonneg

@[simp] theorem mem_posSemidefCone {n : Type*} [Fintype n] {X : Matrix n n ℝ} :
    X ∈ posSemidefCone n ↔ X.PosSemidef :=
  Iff.rfl

/-- The trace pairing of a nonzero positive semidefinite matrix with a
positive definite matrix is strictly positive. -/
theorem PosSemidef.trace_mul_pos_of_posDef {n : Type*} [Fintype n]
    {S X : Matrix n n ℝ} (hS : S.PosSemidef) (hne : S ≠ 0) (hX : X.PosDef) :
    0 < trace (S * X) := by
  classical
  refine lt_of_le_of_ne (hS.trace_mul_nonneg hX.posSemidef) fun h ↦ hne ?_
  have hSX : S * X = 0 := (hS.trace_mul_eq_zero_iff hX.posSemidef).mp h.symm
  exact hX.isUnit.mul_right_cancel (hSX.trans (zero_mul X).symm)

end Matrix
