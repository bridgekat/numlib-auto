/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Normed.Module.VariationalErrorBound

/-!
# Ekeland's variational principle and weak sharp minima

Theorems 6.5.1 and 6.5.2 of [facchinei2003finite]. The second theorem
requires a nonempty feasible set, as its minimizer conclusion requires.
-/

open ErrorBound Metric Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 6.5.1** of [facchinei2003finite]. An approximate minimizer
lies within ε/δ of a strict minimizer of a distance-perturbed objective. -/
theorem theorem_6_5_1 {S : Set E} {f : E → ℝ} (hS : IsClosed S)
    (hf : ContinuousOn f S) (hb : BddBelow (f '' S)) {u : E} (hu : u ∈ S)
    {ε δ : ℝ} (hδ : 0 < δ) (hε : f u ≤ sInf (f '' S) + ε) :
    ∃ z ∈ S ∩ closedBall u (ε / δ), f z ≤ f u ∧
      ∀ y ∈ S, y ≠ z → f z < f y + δ * ‖z - y‖ := by
  obtain ⟨z, hz, hzu, hstrict⟩ := exists_ekeland_point hS hf hb hu hδ
  have hfz : sInf (f '' S) ≤ f z := csInf_le hb (mem_image_of_mem f hz)
  have hd : dist z u ≤ ε / δ := (le_div_iff₀ hδ).mpr (by linarith only [hzu, hε, hfz])
  refine ⟨z, ⟨hz, mem_closedBall.mpr hd⟩,
    le_trans (le_add_of_nonneg_right (mul_nonneg hδ.le dist_nonneg)) hzu, ?_⟩
  intro y hy hne
  simpa only [dist_eq_norm] using hstrict y hy hne

/-- **Theorem 6.5.2** of [facchinei2003finite]. Takahashi descent and weak
sharp minima are equivalent on a nonempty closed feasible set. -/
theorem theorem_6_5_2 {S : Set E} {f : E → ℝ} (hS : IsClosed S) (hne : S.Nonempty)
    (hf : ContinuousOn f S) (hb : BddBelow (f '' S)) {c : ℝ} (hc : 0 < c) :
    HasWeakSharpMinimaOn S f c ↔
      ∀ x ∈ S, sInf (f '' S) < f x →
        ∃ y ∈ S, y ≠ x ∧ f y + c * ‖x - y‖ ≤ f x := by
  simpa only [dist_eq_norm] using hasWeakSharpMinimaOn_iff_descent hS hne hf hb hc

end FacchineiPang.Chapter06
