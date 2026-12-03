/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Convex.Cone.Pointed
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Projection onto convex cones

The Euclidean or Hilbert-space metric projection onto a closed convex cone
commutes with multiplication by a nonnegative scalar.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projection onto a nonempty closed convex cone commutes with nonnegative scaling. -/
theorem bestApprox_pointedCone_nonneg_smul (C : PointedCone ℝ E)
    (hcl : IsClosed (C : Set E)) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    bestApprox (C : Set E) (t • x) = t • bestApprox (C : Set E) x := by
  obtain rfl | ht := ht.eq_or_lt
  · simpa only [zero_smul] using
      bestApprox_eq_self_of_mem C.convex (C.zero_mem : (0 : E) ∈ C)
  let y := bestApprox (C : Set E) x
  have h := isBestApprox_bestApprox_of_isClosed ⟨0, C.zero_mem⟩ hcl C.convex x
  apply IsBestApprox.bestApprox_eq C.convex
  refine ⟨C.smul_mem ht.le h.1, fun z hz ↦ ?_⟩
  have htz : t⁻¹ • z ∈ C := C.smul_mem (inv_nonneg.2 ht.le) hz
  calc
    ‖t • x - t • y‖ = t * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
    _ ≤ t * ‖x - t⁻¹ • z‖ := mul_le_mul_of_nonneg_left (h.2 _ htz) ht.le
    _ = ‖t • (x - t⁻¹ • z)‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    _ = ‖t • x - z‖ := by rw [smul_sub, smul_inv_smul₀ ht.ne']
