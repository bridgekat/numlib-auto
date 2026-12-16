/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 1.3.8: Semidefinite optimality and unboundedness

For feasible primal and dual points, objective equality is equivalent to a
zero matrix complementarity product and certifies both optima. Unboundedness
on one side forces infeasibility on the other.
This is §1.3.8 of [ye1997interior].
-/

open Matrix Set

namespace Ye.SemidefiniteProgram

variable {m n : Type*} [Fintype m] [Fintype n] (P : SemidefiniteProgram m n)

/-- The primal feasible matrices minimizing the primal objective. -/
def primalOptimal : Set (Matrix n n ℝ) :=
  {X ∈ P.primalFeasible | IsMinOn P.primalObjective P.primalFeasible X}

/-- The dual feasible pairs maximizing the dual objective. -/
def dualOptimal : Set ((m → ℝ) × Matrix n n ℝ) :=
  {ys ∈ P.dualFeasible | IsMaxOn P.dualObjective P.dualFeasible ys}

/-- The extended-real infimum of feasible primal objective values. -/
noncomputable def primalValue : EReal :=
  ⨅ X ∈ P.primalFeasible, (P.primalObjective X : EReal)

/-- The extended-real supremum of feasible dual objective values. -/
noncomputable def dualValue : EReal :=
  ⨆ ys ∈ P.dualFeasible, (P.dualObjective ys : EReal)

variable {P}

/-- **§1.3.8** of [ye1997interior]. For a feasible pair the objectives agree
exactly when the product of the primal matrix and the dual slack vanishes. -/
theorem objective_eq_iff_mul_eq_zero {X : Matrix n n ℝ}
    {ys : (m → ℝ) × Matrix n n ℝ} (hX : X ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible) :
    P.primalObjective X = P.dualObjective ys ↔ X * ys.2 = 0 := by
  have hS : ys.2.PosSemidef := hy.1
  have hXp : X.PosSemidef := hX.1
  rw [← sub_eq_zero, dualityGap_eq_matrixInner hX hy, matrixInner,
    hS.isHermitian.isSymm.eq, trace_mul_comm]
  exact hXp.trace_mul_eq_zero_iff hS

/-- **Corollary 1.19** of [ye1997interior], sufficient condition.
A primal and dual feasible pair with vanishing complementarity product
attains both optima. -/
theorem optimal_of_mul_eq_zero {X : Matrix n n ℝ}
    {ys : (m → ℝ) × Matrix n n ℝ} (hX : X ∈ P.primalFeasible) (hy : ys ∈ P.dualFeasible)
    (hcomp : X * ys.2 = 0) :
    X ∈ P.primalOptimal ∧ ys ∈ P.dualOptimal := by
  have he := (objective_eq_iff_mul_eq_zero hX hy).mpr hcomp
  refine ⟨⟨hX, isMinOn_iff.mpr ?_⟩, ⟨hy, isMaxOn_iff.mpr ?_⟩⟩
  · intro W hW
    rw [he]
    exact sdp_weak_duality_theorem_1_18 hW hy
  · intro zs hz
    rw [← he]
    exact sdp_weak_duality_theorem_1_18 hX hz

/-- **Theorem 1.20** of [ye1997interior], primal unboundedness.
If the primal value is minus infinity, the dual feasible set is empty. -/
theorem dualFeasible_eq_empty_of_primalValue_eq_bot (h : P.primalValue = ⊥) :
    P.dualFeasible = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ys hy
  have hlower : (P.dualObjective ys : EReal) ≤ P.primalValue :=
    le_iInf₂ fun X hX ↦ EReal.coe_le_coe_iff.mpr (sdp_weak_duality_theorem_1_18 hX hy)
  rw [h] at hlower
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hlower)

/-- **Theorem 1.20** of [ye1997interior], dual unboundedness.
If the dual value is plus infinity, the primal feasible set is empty. -/
theorem primalFeasible_eq_empty_of_dualValue_eq_top (h : P.dualValue = ⊤) :
    P.primalFeasible = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro X hX
  have hupp : P.dualValue ≤ (P.primalObjective X : EReal) :=
    iSup₂_le fun ys hy ↦ EReal.coe_le_coe_iff.mpr (sdp_weak_duality_theorem_1_18 hX hy)
  rw [h] at hupp
  exact EReal.coe_ne_top _ (top_le_iff.mp hupp)

end Ye.SemidefiniteProgram
