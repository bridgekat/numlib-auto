/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained

/-!
# The Abadie constraint qualification

Every positive tangent vector to a set given by differentiable constraints lies in the
linearization cone. Abadie's constraint qualification requires equality of these cones
at a feasible point.
-/

namespace Constrained

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linearization cone consists of directions annihilated by the equality derivatives and
mapped to nonpositive values by the active inequality derivatives. -/
def linearizationCone (h' : ι → E → E →L[ℝ] ℝ) (g : κ → E → ℝ)
    (g' : κ → E → E →L[ℝ] ℝ) (x : E) : Set E :=
  {d | (∀ i, h' i x d = 0) ∧ ∀ j ∈ activeSet g x, g' j x d ≤ 0}

/-- Membership in the linearization cone is the pair of linearized constraint conditions. -/
@[simp] theorem mem_linearizationCone_iff {h' : ι → E → E →L[ℝ] ℝ} {g : κ → E → ℝ}
    {g' : κ → E → E →L[ℝ] ℝ} {x d : E} :
    d ∈ linearizationCone h' g g' x ↔ (∀ i, h' i x d = 0) ∧
      ∀ j ∈ activeSet g x, g' j x d ≤ 0 :=
  Iff.rfl

/-- The Abadie constraint qualification at a feasible point means that the positive tangent
cone to the feasible set equals the linearization cone. -/
def IsAbadiePoint (h : ι → E → ℝ) (h' : ι → E → E →L[ℝ] ℝ) (g : κ → E → ℝ)
    (g' : κ → E → E →L[ℝ] ℝ) (x : E) : Prop :=
  x ∈ feasible h g ∧ posTangentConeAt (feasible h g) x = linearizationCone h' g g' x

/-- An Abadie point is feasible and its tangent cone is the linearization cone. -/
theorem isAbadiePoint_iff {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ} {g : κ → E → ℝ}
    {g' : κ → E → E →L[ℝ] ℝ} {x : E} :
    IsAbadiePoint h h' g g' x ↔
      x ∈ feasible h g ∧ posTangentConeAt (feasible h g) x = linearizationCone h' g g' x :=
  Iff.rfl

/-- A tangent direction to a differentiable feasible set satisfies the linearized equality
constraints and the linearized active inequality constraints. -/
theorem posTangentConeAt_subset_linearizationCone {h : ι → E → ℝ}
    {h' : ι → E → E →L[ℝ] ℝ} {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E}
    (hx : x ∈ feasible h g) (hh : ∀ i, HasFDerivAt (h i) (h' i x) x)
    (hg : ∀ j, HasFDerivAt (g j) (g' j x) x) :
    posTangentConeAt (feasible h g) x ⊆ linearizationCone h' g g' x := by
  intro d hd
  refine mem_linearizationCone_iff.mpr ⟨fun i => ?_, fun j hj => ?_⟩
  · have hconstant (y : E) (hy : y ∈ feasible h g) : h i y = h i x :=
      ((mem_feasible.mp hy).1 i).trans ((mem_feasible.mp hx).1 i).symm
    have hmin : IsMinOn (h i) (feasible h g) x := fun y hy => (hconstant y hy).ge
    have hmax : IsMaxOn (h i) (feasible h g) x := fun y hy => (hconstant y hy).le
    exact le_antisymm (hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos (hh i).hasFDerivWithinAt hd)
      (hmin.isLocalMinOn.hasFDerivWithinAt_nonneg (hh i).hasFDerivWithinAt hd)
  · have hmax : IsMaxOn (g j) (feasible h g) x := by
      intro y hy
      rw [mem_activeSet.mp hj]
      exact (mem_feasible.mp hy).2 j
    exact hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos (hg j).hasFDerivWithinAt hd

/-- At a differentiable feasible point, Abadie's condition is equivalent to the inclusion of the
linearization cone in the positive tangent cone. -/
theorem isAbadiePoint_iff_linearizationCone_subset {h : ι → E → ℝ}
    {h' : ι → E → E →L[ℝ] ℝ} {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E}
    (hx : x ∈ feasible h g) (hh : ∀ i, HasFDerivAt (h i) (h' i x) x)
    (hg : ∀ j, HasFDerivAt (g j) (g' j x) x) :
    IsAbadiePoint h h' g g' x ↔
      linearizationCone h' g g' x ⊆ posTangentConeAt (feasible h g) x := by
  rw [isAbadiePoint_iff]
  refine ⟨fun h => h.2.ge, fun hs => ⟨hx, ?_⟩⟩
  exact Set.Subset.antisymm (posTangentConeAt_subset_linearizationCone hx hh hg) hs

end Constrained
