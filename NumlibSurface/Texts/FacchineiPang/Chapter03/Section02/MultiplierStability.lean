/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.MultiplierStability
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section02.ConstraintQualification

/-!
# Multiplier existence, boundedness and stability

Proposition 3.2.1 of [facchinei2003finite] relates Mangasarian–Fromovitz to existence
and boundedness of VI multipliers, and establishes the persistence of the
qualification and a uniform multiplier bound on nearby solutions.
-/

open Set Filter Constrained
open FacchineiPang.Chapter01
open scoped Topology

namespace FacchineiPang.Chapter03

variable {n p m : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 3.2.1(b)** of [facchinei2003finite]. At a solution, the
Mangasarian–Fromovitz qualification is equivalent to having a nonempty bounded
set of multipliers. -/
theorem proposition_3_2_1_b {h : Fin p → Rⁿ → ℝ} {g : Fin m → Rⁿ → ℝ}
    {F : Rⁿ → Rⁿ} {x : Rⁿ} (hs : definition_1_1_1 (equation_1_3_4 h g) F x)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (equation_1_3_4 h g) x) :
    SatisfiesMFCQ h g x ↔
      (viKKTMultiplierSet h g F x).Nonempty ∧ Bornology.IsBounded (viKKTMultiplierSet h g F x) :=
  isMFCQPoint_iff_kktMultiplierSet_nonempty_bounded hs hh hg hF

/-- **Proposition 3.2.1(d)** of [facchinei2003finite]. The Mangasarian–Fromovitz
qualification persists at nearby feasible points. At nearby solutions, the set
of multipliers is nonempty and every multiplier pair satisfies a common bound. -/
theorem proposition_3_2_1_d {h : Fin p → Rⁿ → ℝ} {g : Fin m → Rⁿ → ℝ}
    {F : Rⁿ → Rⁿ} {x : Rⁿ} (hq : SatisfiesMFCQ h g x)
    (hh : ∀ i, ContDiffAt ℝ 1 (h i) x) (hg : ∀ j, ContDiffAt ℝ 1 (g j) x)
    (hF : ContinuousWithinAt F (equation_1_3_4 h g) x) :
    ∃ N ∈ 𝓝 x, ∃ c > 0,
      (∀ y ∈ equation_1_3_4 h g ∩ N, SatisfiesMFCQ h g y) ∧
      ∀ y ∈ N, definition_1_1_1 (equation_1_3_4 h g) F y →
        (viKKTMultiplierSet h g F y).Nonempty ∧ ∀ u ∈ viKKTMultiplierSet h g F y, ‖u‖ ≤ c := by
  obtain ⟨c, hc, hN⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded hh hg hF
  refine ⟨_, hN, c, hc, fun y hy => ?_, fun y hy hyVI => ?_⟩
  · exact hy.2.1 hy.1
  · exact ⟨hy.2.1 hyVI, hy.2.2⟩

end FacchineiPang.Chapter03
