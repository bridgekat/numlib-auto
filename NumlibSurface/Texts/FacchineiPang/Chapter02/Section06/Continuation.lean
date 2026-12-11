/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Continuation
import NumlibSurface.Texts.FacchineiPang.Chapter02.Section05

/-!
# Nonlinear complementarity under bounded regularization

Theorem 2.6.1 of [facchinei2003finite] gives a solution when all positive
regularizations by a copositive $R_0$ matrix have a bounded union of solutions.
-/

open Bornology Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 2.6.1** of [facchinei2003finite]. If a copositive $R_0$ reference matrix
gives a bounded union of positively regularized solution sets, the original
continuous complementarity problem on the closed convex cone is solvable. -/
theorem theorem_2_6_1 (K : PointedCone ℝ E) (hcl : IsClosed (K : Set E)) (F : E → E)
    (hF : ContinuousOn F (K : Set E))
    (h : ∃ M : Matrix (Fin n) (Fin n) ℝ, definition_2_5_1_a (K : Set E) M ∧
      isRZeroPair (K : Set E) M ∧
      IsBounded (⋃ (t : ℝ) (_ : 0 < t),
        {x | definition_1_1_2 (K : Set E) (fun y => F y + t • M.toEuclideanLin y) x})) :
    ∃ x, definition_1_1_2 (K : Set E) F x := by
  obtain ⟨M, hM, hR, hB⟩ := h
  change AffineVI.kernel (K : Set E) M.toEuclideanLin = {0} at hR
  rw [AffineVI.kernel_eq_cpKernel K hcl] at hR
  exact Complementarity.exists_isSolution_of_bounded_regularizations K hcl hF
    M.toEuclideanLin.continuous_of_finiteDimensional.continuousOn hM
    (fun x hx => mem_singleton_iff.mp (hR ▸ (show x ∈ AffineVI.cpKernel (K : Set E)
      M.toEuclideanLin from hx))) hB

end FacchineiPang.Chapter02
