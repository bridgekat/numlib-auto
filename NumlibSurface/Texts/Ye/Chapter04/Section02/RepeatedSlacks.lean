/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section01.ObjectiveLevel
import NumlibSurface.Texts.Ye.Chapter03.Section02.Newton

/-!
# Ye, Section 4.2: Repeated objective slacks

The dual path-following method of [ye1997interior] copies the objective slack once per
original variable. A threshold update scales all these slacks by a common positive factor.

## Main definitions

* `Ye.repeatedObjectiveSlack` is the dual slack vector with the objective slack repeated.
* `Ye.dualPathFollowingThreshold` is Step 1 of Algorithm 4.2.

## Main results

* `Ye.dualPathFollowing_primalFit_mem` gives primal feasibility of the normalized fit in Step 2.
* Lemma 4.5, `Ye.lemma_4_5`. The current primal fit bounds proximity after a threshold update.
* `Ye.dualPathFollowing_one_newton_step` restores proximity at most $1/5$ in one Newton step.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Section 4.2** of [ye1997interior]. Repeat the objective slack $b^Ty-z$ once
for each original column of $A$. -/
def repeatedObjectiveSlack (P : LinearProgram m n) (z : ℝ) (y : m → ℝ) : (n ⊕ n) → ℝ :=
  Sum.elim (polytopeSlack P.A P.c y) (fun _ ↦ P.b ⬝ᵥ y - z)

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- The repeated slack is the ordinary slack of the augmented inequality system. -/
theorem repeatedObjectiveSlack_eq_polytopeSlack (P : LinearProgram m n) (z : ℝ) (y : m → ℝ) :
    repeatedObjectiveSlack P z y =
      polytopeSlack (lpObjectiveLevelMatrix P n) (lpObjectiveLevelCost P n z) y :=
  (polytopeSlack_lpObjectiveLevel P z y).symm

/-- Step 1 of Algorithm 4.2 in [ye1997interior] moves the objective level so that
the objective slack is multiplied by $\beta$ at the current dual point. -/
def dualPathFollowingThreshold (P : LinearProgram m n) (β z : ℝ) (y : m → ℝ) : ℝ :=
  P.b ⬝ᵥ y - β * (P.b ⬝ᵥ y - z)

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- The threshold update leaves the original slacks fixed and scales every added slack. -/
theorem repeatedObjectiveSlack_threshold (P : LinearProgram m n) (β z : ℝ) (y : m → ℝ) :
    repeatedObjectiveSlack P (dualPathFollowingThreshold P β z y) y =
      Sum.elim (polytopeSlack P.A P.c y) (fun _ ↦ β * (P.b ⬝ᵥ y - z)) := by
  funext j
  cases j <;> simp [repeatedObjectiveSlack, dualPathFollowingThreshold]

/-- The repeated coordinates of the fitted primal vector agree because the corresponding
slacks and columns of the constraint matrix agree. -/
theorem repeatedObjectiveSlack_primalFit_inr_eq (P : LinearProgram m n) {z : ℝ}
    {y : m → ℝ} (hs : ∀ j, 0 < repeatedObjectiveSlack P z y j) (i j : n) :
    dualCenterPrimalFit (lpObjectiveLevelMatrix P n) (repeatedObjectiveSlack P z y) (.inr i) =
      dualCenterPrimalFit (lpObjectiveLevelMatrix P n) (repeatedObjectiveSlack P z y) (.inr j) := by
  let A := lpObjectiveLevelMatrix P n
  let s := repeatedObjectiveSlack P z y
  let d := dualAnalyticNewtonDirection A s
  let x := dualCenterPrimalFit A s
  have hs' : s (.inr i) = s (.inr j) := rfl
  have hd : (Aᵀ *ᵥ d) (.inr i) = (Aᵀ *ᵥ d) (.inr j) := rfl
  have hi := dualCenterPrimalFit_residual A hs (.inr i)
  have hj := dualCenterPrimalFit_residual A hs (.inr j)
  change s (.inr i) * x (.inr i) - 1 = (s (.inr i))⁻¹ * (Aᵀ *ᵥ d) (.inr i) at hi
  change s (.inr j) * x (.inr j) - 1 = (s (.inr j))⁻¹ * (Aᵀ *ᵥ d) (.inr j) at hj
  rw [hs', hd] at hi
  exact mul_left_cancel₀ (hs (.inr j)).ne' (sub_left_injective (hi.trans hj.symm))

/-- The normalized fit in Step 2 of Algorithm 4.2 in [ye1997interior] is strictly
primal feasible whenever the strict slack has proximity below one. -/
theorem dualPathFollowing_primalFit_mem [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {z : ℝ} {y : m → ℝ}
    (hs : ∀ j, 0 < repeatedObjectiveSlack P z y j)
    (hη : dualCenterProximity (lpObjectiveLevelMatrix P n) (repeatedObjectiveSlack P z y) < 1)
    (j : n) :
    let x' := dualCenterPrimalFit (lpObjectiveLevelMatrix P n) (repeatedObjectiveSlack P z y)
    (fun i ↦ x' (.inl i) / ((Fintype.card n : ℝ) * x' (.inr j))) ∈ P.primalInterior := by
  intro x'
  let A := lpObjectiveLevelMatrix P n
  have hrow := linearIndependent_lpObjectiveLevelMatrix (k := n) P hA
  have hx := dualCenterPrimalFit_pos A hs hη
  have hker := dualCenterPrimalFit_mulVec_eq_zero A hrow hs
  have hsum : ∑ i : n, x' (.inr i) = (Fintype.card n : ℝ) * x' (.inr j) := by
    have h (i : n) : x' (.inr i) = x' (.inr j) :=
      repeatedObjectiveSlack_primalFit_inr_eq P hs i j
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  exact primalInterior_of_lpObjectiveLevel P hker hx

omit [DecidableEq n] in
private theorem one_le_sqrt_card [Nonempty n] : 1 ≤ Real.sqrt (Fintype.card n : ℝ) := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card n)

/-- **Lemma 4.5** of [ye1997interior]. The current primal fit remains a positive
homogeneous vector and has residual at most $\eta+\eta(1+\eta)$ after the cut. -/
theorem lemma_4_5 [Nonempty n] (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {z η : ℝ} {y : m → ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hs : ∀ j, 0 < repeatedObjectiveSlack P z y j)
    (hη : dualCenterProximity (lpObjectiveLevelMatrix P n) (repeatedObjectiveSlack P z y) ≤ η) :
    let β := 1 - η / Real.sqrt (Fintype.card n : ℝ)
    let zNext := dualPathFollowingThreshold P β z y
    let sNext := repeatedObjectiveSlack P zNext y
    (∀ j, 0 < sNext j) ∧ ∃ x : (n ⊕ n) → ℝ, (∀ j, 0 < x j) ∧
      lpObjectiveLevelMatrix P n *ᵥ x = 0 ∧
      primalDualCenterProximity x sNext ≤ η + η * (1 + η) := by
  intro β zNext sNext
  let A := lpObjectiveLevelMatrix P n
  let s := repeatedObjectiveSlack P z y
  let x := dualCenterPrimalFit A s
  let N := Real.sqrt (Fintype.card n : ℝ)
  have hN₁ : 1 ≤ N := one_le_sqrt_card
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hβ₀ : 0 < β := sub_pos.mpr ((div_lt_one hN).mpr (hη₁.trans_le hN₁))
  have hβ₁ : β ≤ 1 := sub_le_self _ (div_nonneg hη₀ hN.le)
  have hrow := linearIndependent_lpObjectiveLevelMatrix (k := n) P hA
  have ht : 0 < P.b ⬝ᵥ y - z := hs (.inr (Classical.choice ‹Nonempty n›))
  have hNext : sNext = Sum.elim (polytopeSlack P.A P.c y) (fun _ ↦ β * (P.b ⬝ᵥ y - z)) :=
    repeatedObjectiveSlack_threshold P β z y
  refine ⟨?_, x, dualCenterPrimalFit_pos A hs (hη.trans_lt hη₁),
    dualCenterPrimalFit_mulVec_eq_zero A hrow hs, ?_⟩
  · rw [hNext]
    rintro (j | j)
    · exact hs (.inl j)
    · exact mul_pos hβ₀ ht
  let r : EuclideanSpace ℝ (n ⊕ n) := WithLp.toLp 2 (fun j ↦ x j * s j - 1)
  let w : EuclideanSpace ℝ (n ⊕ n) := WithLp.toLp 2 (fun j ↦ x j * (sNext j - s j))
  have hr : ‖r‖ ≤ η := hη
  have hu (j : n ⊕ n) : x j * s j ≤ 1 + η := by
    have hcoord : x j * s j - 1 ≤ η :=
      (le_abs_self _).trans ((PiLp.norm_apply_le r j).trans hr)
    linarith
  obtain ⟨j⟩ := ‹Nonempty n›
  let a := x (.inr j) * (P.b ⬝ᵥ y - z) * (β - 1)
  have hw (i : n) : w (.inr i) = a := by
    change x (.inr i) * (sNext (.inr i) - s (.inr i)) = a
    rw [hNext]
    change x (.inr i) * (β * (P.b ⬝ᵥ y - z) - (P.b ⬝ᵥ y - z)) = a
    have heq : x (.inr i) = x (.inr j) := repeatedObjectiveSlack_primalFit_inr_eq P hs i j
    rw [heq]
    dsimp [a]
    ring
  have hw₀ (i : n) : w (.inl i) = 0 := by
    change x (.inl i) * (sNext (.inl i) - s (.inl i)) = 0
    rw [hNext]
    change x (.inl i) * (s (.inl i) - s (.inl i)) = 0
    rw [sub_self, mul_zero]
  have hnorm : ‖w‖ = N * |a| := by
    rw [PiLp.norm_eq_of_L2]
    simp only [Fintype.sum_sum_type, hw₀, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, zero_add, hw, Real.norm_eq_abs, sq_abs,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤
        Fintype.card n), Real.sqrt_sq_eq_abs, N]
  have ha : |a| ≤ (1 + η) * (1 - β) := by
    have hx := dualCenterPrimalFit_pos A hs (hη.trans_lt hη₁) (.inr j)
    have hp : 0 ≤ x (.inr j) * s (.inr j) := mul_nonneg hx.le ht.le
    have h := mul_le_mul_of_nonneg_right (hu (.inr j)) (sub_nonneg.mpr hβ₁)
    have ha_eq : a = -(x (.inr j) * s (.inr j) * (1 - β)) := by
      dsimp [a, s, repeatedObjectiveSlack]
      ring
    rw [ha_eq, abs_neg, abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr hβ₁))]
    exact h
  have hβ : N * (1 - β) = η := by
    change N * (1 - (1 - η / N)) = η
    rw [sub_sub_cancel, mul_comm, div_mul_cancel₀ _ hN.ne']
  have hmove : ‖w‖ ≤ η * (1 + η) := by
    calc
      ‖w‖ = N * |a| := hnorm
      _ ≤ N * ((1 + η) * (1 - β)) := mul_le_mul_of_nonneg_left ha hN.le
      _ = (N * (1 - β)) * (1 + η) := by ring
      _ = η * (1 + η) := by rw [hβ]
  have heq : WithLp.toLp 2 (fun j ↦ x j * sNext j - 1) = r + w := by
    ext j
    change x j * sNext j - 1 = (x j * s j - 1) + x j * (sNext j - s j)
    ring
  unfold primalDualCenterProximity
  rw [heq]
  exact (norm_add_le r w).trans (add_le_add hr hmove)

/-- **Section 4.2** of [ye1997interior]. For $\eta=1/5$, one full dual Newton step
after the threshold update restores the proximity bound. -/
theorem dualPathFollowing_one_newton_step [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {z : ℝ} {y : m → ℝ}
    (hs : ∀ j, 0 < repeatedObjectiveSlack P z y j)
    (hη : dualCenterProximity (lpObjectiveLevelMatrix P n)
      (repeatedObjectiveSlack P z y) ≤ 1 / 5) :
    let zNext := dualPathFollowingThreshold P (1 - (1 / 5) / Real.sqrt (Fintype.card n : ℝ)) z y
    let yNext := dualAnalyticNewtonStep (lpObjectiveLevelMatrix P n)
      (lpObjectiveLevelCost P n zNext) y
    (∀ j, 0 < repeatedObjectiveSlack P zNext yNext j) ∧
      dualCenterProximity (lpObjectiveLevelMatrix P n) (repeatedObjectiveSlack P zNext yNext) ≤
        1 / 5 := by
  intro zNext yNext
  let A := lpObjectiveLevelMatrix P n
  let c := lpObjectiveLevelCost P n zNext
  have hrow := linearIndependent_lpObjectiveLevelMatrix (k := n) P hA
  obtain ⟨hsNext, x, -, hker, hprox⟩ := lemma_4_5 P hA (by norm_num) (by norm_num) hs hη
  change (∀ j, 0 < repeatedObjectiveSlack P zNext y j) at hsNext
  change primalDualCenterProximity x (repeatedObjectiveSlack P zNext y) ≤
    1 / 5 + (1 / 5) * (1 + 1 / 5) at hprox
  rw [repeatedObjectiveSlack_eq_polytopeSlack] at hsNext hprox
  have hb : dualCenterProximity A (polytopeSlack A c y) ≤ 11 / 25 := by
    exact (dualCenterProximity_le_primalDualCenterProximity A hrow hsNext hker).trans
      (hprox.trans (by norm_num))
  have hnewton := theorem_3_3 A hrow
    (show y ∈ strictAnalyticPolytope A c from hsNext) (hb.trans_lt (by norm_num))
  simp only [repeatedObjectiveSlack_eq_polytopeSlack]
  refine ⟨hnewton.1, hnewton.2.trans ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  exact hsq.trans (by norm_num)

end Ye
