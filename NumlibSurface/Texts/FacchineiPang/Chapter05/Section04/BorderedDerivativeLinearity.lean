/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.BorderedDerivativeLinearity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The fixed bordered system criterion for differentiability
-/

namespace FacchineiPang.Chapter05

/-- **Theorem 5.4.13(e) ⇒ (a)** of [facchinei2003finite], for a given
Bouligand differentiable branch and the single fixed bordered KKT system
specified in condition (e). -/
theorem theorem_5_4_13_differentiable_of_fixed_bordered_system
    {n m : ℕ} {ι : Type*} [Finite ι]
    {u D : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin m)} (hB : HasBouligandDerivativeAt u D p)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ ι →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ ι)
    (R : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ ι)
    (h : ∀ d, ∃ ell, H (D d, ell) = R d ∧
      ∀ z, H z = R d → z = (D d, ell)) :
    DifferentiableAt ℝ u p := by
  let := Fintype.ofFinite ι
  exact Constrained.HasBouligandDerivativeAt.differentiableAt_of_fixed_bordered_system hB H R h

end FacchineiPang.Chapter05
