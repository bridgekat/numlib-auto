/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultipliers

/-!
# Convergent selections of relaxed projection multipliers
-/

open Filter Metric Set Topology

namespace Constrained

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Fintype κ] {g : κ → E → ℝ} {x : E}

/-- For each input, the relaxed multiplier set is closed. -/
theorem isClosed_relaxedProjectionMultiplierSet (g : κ → E → ℝ) (x y : E) :
    IsClosed (relaxedProjectionMultiplierSet g x y) := by
  let p := bestApprox (inequalityFeasible g) y
  let A := activeSet g p ∪ stronglyActiveProjectionConstraints g x
  have h : relaxedProjectionMultiplierSet g x y =
      (⋂ j, {l | 0 ≤ l j}) ∩
        ((⋂ j ∈ Aᶜ, {l | l j = 0}) ∩ {l | ∑ j, l j • gradient (g j) p = y - p}) := by
    ext l
    simp [relaxedProjectionMultiplierSet, A, p]
  rw [h]
  exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
    ((isClosed_biInter fun j _ ↦ isClosed_eq (continuous_apply j) continuous_const).inter
      (isClosed_eq (continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).smul continuous_const) continuous_const))

/-- If the distance from a fixed multiplier to the locally nonempty relaxed sets tends to
zero, nearest multipliers give a convergent local selection. -/
theorem exists_tendsto_relaxedProjectionMultiplier {l : κ → ℝ}
    (hne : ∀ᶠ y in 𝓝 x, (relaxedProjectionMultiplierSet g x y).Nonempty)
    (hlim : Tendsto (fun y ↦ infDist l (relaxedProjectionMultiplierSet g x y))
      (𝓝 x) (𝓝 0)) :
    ∃ w : E → κ → ℝ, (∀ᶠ y in 𝓝 x, w y ∈ relaxedProjectionMultiplierSet g x y) ∧
      Tendsto w (𝓝 x) (𝓝 l) := by
  classical
  let w (y : E) : κ → ℝ :=
    if hy : (relaxedProjectionMultiplierSet g x y).Nonempty then
      ((isClosed_relaxedProjectionMultiplierSet g x y).exists_infDist_eq_dist hy l).choose
    else l
  have hw (y : E) (hy : (relaxedProjectionMultiplierSet g x y).Nonempty) :
      w y ∈ relaxedProjectionMultiplierSet g x y ∧
        infDist l (relaxedProjectionMultiplierSet g x y) = dist l (w y) := by
    dsimp only [w]
    rw [dite_eq_left hy]
    exact ((isClosed_relaxedProjectionMultiplierSet g x y).exists_infDist_eq_dist hy l).choose_spec
  refine ⟨w, hne.mono (fun y hy ↦ (hw y hy).1), Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hne, hlim.eventually_lt_const hε] with y hy hlt
  rw [dist_comm, ← (hw y hy).2]
  exact hlt

end Constrained
