/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.DifferentiableBranchActive

/-!
# First-order equalities for a differentiable solution branch
-/

open Constrained Filter Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

/-- The differentiability implication in **Theorem 5.4.13** of
[facchinei2003finite]. All active constraints are equalities to first
order in every direction, so all base multipliers are directionally optimal. -/
theorem theorem_5_4_13_active_equalities_of_hasFDerivAt
    {ι : Type*} [Fintype ι] {n m : ℕ}
    {g : ι → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {p₀ : EuclideanSpace ℝ (Fin m)} (f : EuclideanSpace ℝ (Fin n))
    (hu : HasFDerivAt u L p₀) (hg : ∀ i, DifferentiableAt ℝ (g i) (u p₀, p₀))
    (hfeas : ∀ᶠ q in 𝓝 p₀, ∀ i, g i (u q, q) ≤ 0)
    (dp : EuclideanSpace ℝ (Fin m)) :
    let I := {i | g i (u p₀, p₀) = 0}
    let a := fun i => partialGradient (g i) (u p₀, p₀)
    let b := fun i => fderiv ℝ (g i) (u p₀, p₀) (0, dp)
    (∀ i ∈ I, ⟪a i, L dp⟫ + b i = 0) ∧
      directionalCriticalMultipliers I a b f = inequalityMultiplierSet I a f := by
  dsimp only
  have h (i : ι) (hi : g i (u p₀, p₀) = 0) :=
    active_linearization_eq_zero_of_hasFDerivAt_feasible_branch
      hu (hg i) hi (hfeas.mono fun _ h => h i) dp
  exact ⟨h, directionalCriticalMultipliers_eq_of_active_linearization_eq_zero _ _ _ f (L dp) h⟩

end FacchineiPang.Chapter05
