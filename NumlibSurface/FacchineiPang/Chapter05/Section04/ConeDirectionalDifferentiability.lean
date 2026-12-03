/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ConeDirectionalDifferentiability

/-!
# The Lagrangian range condition for differentiability
-/

open Constrained ConvexAnalysis Set

namespace FacchineiPang.Chapter05

/-- The differentiability equivalences of **Corollary 5.4.14** of
[facchinei2003finite], with the range condition on the primal Lagrangian
Jacobian $L$ used by the directional AVI. The directional model uses the
parameter Jacobian $B$, and its representation and uniqueness are explicit. -/
theorem corollary_5_4_14_of_lagrangian_range
    {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    {u D : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hK : Convex ℝ K) (hx : IsVariationalInequalitySolution F 0 0 K x)
    (hB : HasBouligandDerivativeAt u D p)
    (C : PointedCone ℝ (EuclideanSpace ℝ (Fin n)))
    (hC : (C : Set (EuclideanSpace ℝ (Fin n))) = criticalConeAt K x (-F x))
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hRange : ∀ w ∈ C, L w ∈ Set.range B)
    (hModel : ∀ d,
      IsVariationalInequalitySolution (fun z => B d + L z) 0 0 (C : Set _) (D d) ∧
      ∀ w, IsVariationalInequalitySolution (fun z => B d + L z) 0 0 (C : Set _) w → w = D d) :
    (DifferentiableAt ℝ u p ↔
      ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin n)), criticalConeAt K x (-F x) = S) ∧
      (DifferentiableAt ℝ u p ↔ IsNondegenerateVISolution K F x) := by
  have h := differentiableAt_iff_directional_cone_is_submodule hB C L B hRange hModel
  rw [hC] at h
  exact ⟨h, h.trans (isNondegenerateVISolution_iff_criticalConeAt_submodule hK hx).1.symm⟩

end FacchineiPang.Chapter05
