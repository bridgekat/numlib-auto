/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.SmallSublevels

/-!
# Bounded small sublevels of the Fischer–Burmeister merit

Source: [facchinei2003finite], Volume II, Exercise 9.5.17, printed page 882.
-/

open Bornology Complementarity Filter Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Exercise 9.5.17. A nonempty bounded solution set for a continuous
P₀ field gives a bounded positive merit sublevel and bounded
asymptotically minimizing sequences. -/
theorem exercise_9_5_17 {F : E → E} (hF : Continuous F)
    (hP : ProductVI.IsPZeroOn F univ) (hne : {x | IsNonlinearSolution F x}.Nonempty)
    (hB : IsBounded {x | IsNonlinearSolution F x}) :
    (∃ η > (0 : ℝ), IsBounded {x | fischerBurmeisterMerit F x ≤ η}) ∧
      ∀ x : ℕ → E, Tendsto (fun k ↦ fischerBurmeisterMerit F (x k)) atTop (𝓝 0) →
        IsBounded (range x) := by
  obtain ⟨η, hη, hS⟩ := exists_pos_isBounded_fischerBurmeisterMerit_sublevel hF hP hne hB
  exact ⟨⟨η, hη, hS⟩, fun _ ↦ isBounded_range_of_tendsto_fischerBurmeisterMerit_zero hη hS⟩

end FacchineiPang.Chapter09
