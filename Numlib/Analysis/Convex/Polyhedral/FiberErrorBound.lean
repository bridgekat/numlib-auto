/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Convex.Polyhedral.ErrorBound
import Numlib.Analysis.Convex.Polyhedral.Calculus
import Numlib.Analysis.Convex.Polyhedral.Tangent

/-!
# Error bound for linear fibers on a polyhedron

Hoffman's bound for linear equalities and inequalities yields a constant
uniform over the consistent right hand sides of a linear fiber.
-/

open Set Metric

namespace ConvexAnalysis.Polyhedral

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Distance from a feasible point to a nonempty fiber is bounded by a constant
times the error in its linear image. The constant is independent of the fiber. -/
theorem exists_pos_exists_mem_fiber_dist_le {C : Set E} (hC : Polyhedral C) (A : E →L[ℝ] H) :
    ∃ L > (0 : ℝ), ∀ v, ({x ∈ C | A x = v}).Nonempty → ∀ x ∈ C,
      ∃ y ∈ C, A y = v ∧ dist x y ≤ L * ‖A x - v‖ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ := FiniteDimensional.completeSpace ℝ H
  obtain ⟨m, a, b, hCeq⟩ := hC.exists_inner_halfspaces
  let B := stdOrthonormalBasis ℝ H
  obtain ⟨L, hL, hbound⟩ :=
    exists_pos_infDist_linearConstraints_le a (fun j => A.adjoint (B j))
  refine ⟨L, hL, fun v hne x hx => ?_⟩
  have heq : {y ∈ C | A y = v} = {y | (∀ i, inner ℝ y (a i) ≤ b i) ∧
      ∀ j, inner ℝ y (A.adjoint (B j)) = inner ℝ v (B j)} := by
    ext y
    have hy : y ∈ C ↔ ∀ i, inner ℝ y (a i) ≤ b i := by rw [hCeq]; rfl
    simp only [mem_ofPred_eq, A.adjoint_inner_right, hy]
    refine and_congr_right fun _ => ⟨fun he j => he ▸ rfl, fun he => ?_⟩
    apply B.repr.injective
    apply WithLp.ofLp_injective 2
    funext j
    simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm (B j)] using he j
  have hx' : ∀ i, inner ℝ x (a i) ≤ b i := by
    rw [hCeq] at hx
    exact hx
  have hD := hC.inter ((polyhedral_singleton v).comap A.toLinearMap)
  obtain ⟨y, hy⟩ := exists_isBestApprox_of_isClosed hne hD.isClosed hD.convex x
  refine ⟨y, hy.1.1, hy.1.2, ?_⟩
  rw [dist_eq_norm, (isBestApprox_iff_norm_sub_eq_infDist hy.1).mp hy, heq]
  refine hbound b _ (heq ▸ hne) x _ (norm_nonneg _) (fun i => ?_) (fun j => ?_)
  · exact ((sub_nonpos.mpr (hx' i))).trans (norm_nonneg _)
  · rw [A.adjoint_inner_right, ← inner_sub_left]
    simpa only [B.orthonormal.norm_eq_one j, mul_one] using abs_real_inner_le_norm (A x - v) (B j)

end ConvexAnalysis.Polyhedral
