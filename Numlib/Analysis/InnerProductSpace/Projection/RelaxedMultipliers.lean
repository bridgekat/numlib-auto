/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.NewtonApproximation

/-!
# Projection KKT multipliers with relaxed active constraints
-/

open Filter Set Topology

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Fintype κ]

/-- The KKT multipliers of the metric projection onto inequality constraints. -/
noncomputable def projectionMultiplierSet (g : κ → E → ℝ) (x : E) : Set (κ → ℝ) :=
  let p := bestApprox (inequalityFeasible g) x
  {l | (∀ j, 0 ≤ l j) ∧ (∀ j ∉ activeSet g p, l j = 0) ∧
    ∑ j, l j • gradient (g j) p = x - p}

/-- The constraints with a positive multiplier for at least one projection KKT vector. -/
def stronglyActiveProjectionConstraints (g : κ → E → ℝ) (x : E) : Set κ :=
  {j | ∃ l ∈ projectionMultiplierSet g x, 0 < l j}

/-- The KKT multipliers after shifting the right-hand sides so that the
strongly active base constraints also bind at the new projection. -/
noncomputable def relaxedProjectionMultiplierSet (g : κ → E → ℝ) (x y : E) : Set (κ → ℝ) :=
  let p := bestApprox (inequalityFeasible g) y
  {l | (∀ j, 0 ≤ l j) ∧
    (∀ j ∉ activeSet g p ∪ stronglyActiveProjectionConstraints g x, l j = 0) ∧
    ∑ j, l j • gradient (g j) p = y - p}

/-- The existence predicate is the nonemptiness of the original multiplier set. -/
theorem projectionMultiplierSet_nonempty_iff (g : κ → E → ℝ) (x : E) :
    (projectionMultiplierSet g x).Nonempty ↔ HasProjectionMultiplier g x := Iff.rfl

/-- Every original multiplier is a multiplier of the relaxed problem. -/
theorem projectionMultiplierSet_subset_relaxed (g : κ → E → ℝ) (x y : E) :
    projectionMultiplierSet g y ⊆ relaxedProjectionMultiplierSet g x y := by
  rintro l ⟨hpos, hzero, hsum⟩
  exact ⟨hpos, fun j hj ↦ hzero j (fun h ↦ hj (Or.inl h)), hsum⟩

/-- The relaxed and original KKT multiplier sets agree at the base. -/
theorem relaxedProjectionMultiplierSet_self (g : κ → E → ℝ) (x : E) :
    relaxedProjectionMultiplierSet g x x = projectionMultiplierSet g x := by
  refine subset_antisymm ?_ (projectionMultiplierSet_subset_relaxed g x x)
  rintro l ⟨hpos, hzero, hsum⟩
  refine ⟨hpos, fun j hj ↦ hzero j ?_, hsum⟩
  rintro (ha | ⟨w, hw, hp⟩)
  · exact hj ha
  · exact hp.ne' (hw.2.1 j hj)

/-- The relaxed multipliers exist near a point whenever original ones do. -/
theorem eventually_nonempty_relaxedProjectionMultiplierSet (g : κ → E → ℝ) (x : E)
    (hM : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    ∀ᶠ y in 𝓝 x, (relaxedProjectionMultiplierSet g x y).Nonempty := by
  filter_upwards [hM] with y hy
  exact ((projectionMultiplierSet_nonempty_iff g y).mpr hy).mono
    (projectionMultiplierSet_subset_relaxed g x y)

end Constrained
