/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveRun

/-!
# Ye, Section 5.1: Nonattainment in the dual line search of Algorithm 5.1

Step 2 of Algorithm 5.1 of [ye1997interior] takes a minimizer of the potential over the strictly
feasible dual trials. This module shows that the minimizer need not exist, for the one-variable
problem of minimizing $x$ subject to $x = 1$, $x \ge 0$.

## Main results

* `Ye.selectivePotentialSearch_nonattainment`: the potential has no minimizer on the strictly
  feasible dual line of Algorithm 5.1 for this problem.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

/-- The strictly feasible one-variable problem $x=1$, with objective $x$,
has no global minimum on Algorithm 5.1's strictly feasible dual line.
The positive tolerance exit covers this case. -/
theorem selectivePotentialSearch_nonattainment :
    let P : LinearProgram Unit Unit := ⟨1, 1, 1⟩
    let x : Unit → ℝ := 1
    let ys : (Unit → ℝ) × (Unit → ℝ) := (0, 1)
    let D := selectivePotentialSearchDomain P x x (1 : Matrix Unit Unit ℝ) 1
    let f := fun z ↦ lpPrimalDualPotential 1 x (selectivePotentialDualTrial P x x 1 z 1).2
    x ∈ P.primalInterior ∧ ys ∈ P.dualInterior ∧
      (1 : Matrix Unit Unit ℝ) = (selectiveNormalMatrix P.A x)⁻¹ ∧
      LinearIndependent ℝ P.A ∧ D.Nonempty ∧ ¬∃ z ∈ D, IsMinOn f D z := by
  intro P x ys D f
  have hx : x ∈ P.primalInterior := by
    exact P.mem_primalInterior.mpr ⟨one_mulVec _, fun i ↦ zero_lt_one⟩
  have hys : ys ∈ P.dualInterior := by
    refine P.mem_dualInterior.mpr ⟨?_, fun i ↦ zero_lt_one⟩
    change (1 : Matrix Unit Unit ℝ)ᵀ *ᵥ 0 + 1 = 1
    rw [mulVec_zero, zero_add]
  have hK : (1 : Matrix Unit Unit ℝ) = (selectiveNormalMatrix P.A x)⁻¹ := by
    change 1 = ((1 : Matrix Unit Unit ℝ) * diagonal (1 : Unit → ℝ) *
      diagonal (1 : Unit → ℝ) * (1 : Matrix Unit Unit ℝ)ᵀ)⁻¹
    simp
  have hA : LinearIndependent ℝ P.A := Matrix.linearIndependent_row_iff_isUnit.mpr isUnit_one
  have hs (z : ℝ) (i : Unit) : (selectivePotentialDualTrial P x x 1 z 1).2 i = (1 - z) / 2 := by
    cases i
    norm_num [selectivePotentialDualTrial, P, x, LinearProgram.primalObjective, dotProduct,
      transpose_one, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hD (z : ℝ) : z ∈ D ↔ z < 1 := by
    change z ∈ selectivePotentialSearchDomain P x x 1 1 ↔ _
    rw [mem_selectivePotentialSearchDomain_iff]
    simp only [hs, forall_const]
    constructor <;> intro h <;> linarith only [h]
  have hf (z : ℝ) : f z = Real.log ((1 - z) / 2) := by
    simp [f, lpPrimalDualPotential, dualAnalyticPotential, x, dotProduct, hs]
    ring
  refine ⟨hx, hys, hK, hA, ⟨0, (hD 0).mpr zero_lt_one⟩, ?_⟩
  rintro ⟨z, hz, hmin⟩
  let z' := (z + 1) / 2
  have hz₁ := (hD z).mp hz
  have hz' : z' ∈ D := (hD z').mpr (by dsimp only [z']; linarith only [hz₁])
  have hlow : f z' < f z := by
    rw [hf, hf]
    apply Real.log_lt_log
    · dsimp only [z']; linarith only [hz₁]
    · dsimp only [z']; linarith only [hz₁]
  exact hlow.not_ge (isMinOn_iff.mp hmin z' hz')

end Ye
