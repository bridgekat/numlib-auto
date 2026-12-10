/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.NonnegativePenaltyBounds

/-!
# Bounded sublevel sets on the orthant

Source: [facchinei2003finite], Volume II, Exercise 9.5.11, printed page 880.
-/

open Complementarity Set

namespace FacchineiPang.Chapter09

/-- Exercise 9.5.11. Every sublevel set of the constrained merit is
bounded for a monotone field with a strictly feasible point. -/
theorem exercise_9_5_11 {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hmono : IsMonotoneOperatorOn F univ)
    (hstrict : ∃ u ∈ nonnegOrthant (Fin n), ∀ i, 0 < F u i) (η : ℝ) :
    Bornology.IsBounded {x ∈ nonnegOrthant (Fin n) | orthantMerit F x ≤ η} := by
  obtain ⟨u, hu, hFu⟩ := hstrict
  exact isBounded_sublevel_orthantMerit_of_monotone hmono hu hFu η

end FacchineiPang.Chapter09
