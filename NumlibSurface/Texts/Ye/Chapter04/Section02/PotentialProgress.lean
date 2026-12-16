/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section02.CentralSectionProgress
import NumlibSurface.Texts.Ye.Chapter04.Section02.RepeatedSlacks

/-!
# Ye, Section 4.2: Potential decrease under a repeated objective cut

The objective cut of [ye1997interior] translates the repeated constraints together.
The logarithmic tangent bound at the old analytic center converts this translation into
a decrease of the dual analytic potential.

## Main results

* Lemma 4.6, `Ye.lemma_4_6`. The repeated cut reduces the maximum potential by
  at least $\sqrt n\,\eta(1-\eta)$.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The bound from **Lemma 4.6** of [ye1997interior] holds for every strictly
feasible dual point after the objective-level cut. -/
theorem dualPathFollowing_potential_le [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {z η : ℝ} {y ya yNext : m → ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hs : ∀ j, 0 < repeatedObjectiveSlack P z y j)
    (hη : dualCenterProximity (lpObjectiveLevelMatrix P n) (repeatedObjectiveSlack P z y) ≤ η)
    (ha : IsDualAnalyticCenter (lpObjectiveLevelMatrix P n) (lpObjectiveLevelCost P n z) ya)
    (hNext : ∀ j, 0 < repeatedObjectiveSlack P
      (dualPathFollowingThreshold P (1 - η / Real.sqrt (Fintype.card n : ℝ)) z y) yNext j) :
    let N := Real.sqrt (Fintype.card n : ℝ)
    let zNext := dualPathFollowingThreshold P (1 - η / N) z y
    dualAnalyticPotential (repeatedObjectiveSlack P zNext yNext) ≤
      dualAnalyticPotential (repeatedObjectiveSlack P z ya) - N * (η * (1 - η)) := by
  intro N zNext
  let β := 1 - η / N
  let A := lpObjectiveLevelMatrix P n
  let c := lpObjectiveLevelCost P n z
  let cNext := lpObjectiveLevelCost P n zNext
  let s := polytopeSlack A c y
  let sa := polytopeSlack A c ya
  let xa : (n ⊕ n) → ℝ := fun j ↦ (sa j)⁻¹
  have hN : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hβ : 1 - β = η / N := sub_sub_cancel _ _
  have hrow := linearIndependent_lpObjectiveLevelMatrix (k := n) P hA
  rw [repeatedObjectiveSlack_eq_polytopeSlack] at hs hη hNext
  obtain ⟨i⟩ := ‹Nonempty n›
  have hratio : 1 - η ≤ s (.inr i) / sa (.inr i) :=
    dualCenterProximity_slack_ratio_ge_one_sub A hrow hs ha hη hη₁ (.inr i)
  have hdot : xa ⬝ᵥ (cNext - c) =
      -((Fintype.card n : ℝ) * (1 - β) * (s (.inr i) / sa (.inr i))) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Pi.sub_apply, cNext, c, lpObjectiveLevelCost, Sum.elim_inl, sub_self,
      mul_zero, Finset.sum_const_zero, zero_add]
    have h (j : n) : xa (.inr j) * (-zNext - -z) =
        -((1 - β) * (s (.inr i) / sa (.inr i))) := by
      have hcut : -zNext - -z = -((1 - β) * s (.inr i)) := by
        have hsobj : s (.inr i) = P.b ⬝ᵥ y - z :=
          congrFun (polytopeSlack_lpObjectiveLevel (k := n) P z y) (.inr i)
        rw [hsobj]
        change -(P.b ⬝ᵥ y - β * (P.b ⬝ᵥ y - z)) - -z =
          -((1 - β) * (P.b ⬝ᵥ y - z))
        ring
      rw [hcut]
      change (sa (.inr i))⁻¹ * (-((1 - β) * s (.inr i))) = _
      rw [div_eq_mul_inv]
      ring
    simp only [Sum.elim_inr, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hscale : (Fintype.card n : ℝ) * (1 - β) = N * η := by
    have hN₂ : N ^ 2 = Fintype.card n := Real.sq_sqrt (by positivity)
    rw [hβ, ← hN₂]
    field_simp [hN.ne']
  have hdrop : xa ⬝ᵥ (cNext - c) ≤ -(N * (η * (1 - η))) := by
    rw [hdot, hscale, neg_le_neg_iff]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hratio (mul_nonneg hN.le hη₀)
  have hupper := dualAnalyticPotential_sub_le_rhs_change ha hNext
  change dualAnalyticPotential (polytopeSlack A cNext yNext) -
    dualAnalyticPotential sa ≤ xa ⬝ᵥ (cNext - c) at hupper
  simp only [repeatedObjectiveSlack_eq_polytopeSlack]
  linarith only [hupper, hdrop]

/-- **Lemma 4.6** of [ye1997interior]. Taking $\delta=\eta(1-\eta)$, the new
maximum analytic potential is at most the old value minus $\sqrt n\,\delta$. -/
theorem lemma_4_6 [Nonempty n] (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {z η : ℝ} {y ya yaNext : m → ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hs : ∀ j, 0 < repeatedObjectiveSlack P z y j)
    (hη : dualCenterProximity (lpObjectiveLevelMatrix P n) (repeatedObjectiveSlack P z y) ≤ η)
    (ha : IsDualAnalyticCenter (lpObjectiveLevelMatrix P n) (lpObjectiveLevelCost P n z) ya)
    (haNext : IsDualAnalyticCenter (lpObjectiveLevelMatrix P n) (lpObjectiveLevelCost P n
      (dualPathFollowingThreshold P (1 - η / Real.sqrt (Fintype.card n : ℝ)) z y)) yaNext) :
    let N := Real.sqrt (Fintype.card n : ℝ)
    let zNext := dualPathFollowingThreshold P (1 - η / N) z y
    0 < η * (1 - η) ∧
      dualAnalyticPotential (repeatedObjectiveSlack P zNext yaNext) ≤
        dualAnalyticPotential (repeatedObjectiveSlack P z ya) - N * (η * (1 - η)) := by
  exact ⟨mul_pos hη₀ (sub_pos.mpr hη₁),
    dualPathFollowing_potential_le P hA hη₀.le hη₁ hs hη ha
      (repeatedObjectiveSlack_eq_polytopeSlack P _ _ ▸ haNext.positive_slack)⟩

end Ye
