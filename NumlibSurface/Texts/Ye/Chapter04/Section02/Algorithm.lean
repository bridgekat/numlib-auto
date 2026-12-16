/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section02.PotentialProgress

/-!
# Ye, Section 4.2: Dual path-following iterations

Algorithm 4.2 of [ye1997interior] advances a dual objective threshold and re-centers
after each active cut. Its printed primal–dual gap test governs the trajectory.
The implementation uses the source's choice $\eta=1/5$, for which one Newton
step suffices.

## Main definitions

* `Ye.DualPathFollowingState` records an objective level and its approximate dual center.
* `Ye.dualPathFollowingRun` is the tolerance-guarded trajectory.

## Main results

* `Ye.DualPathFollowingState.gap_bounds` compares the primal–dual gap with the objective slack.
* `Ye.DualPathFollowingState.advance_threshold_contracts` bounds the distance of the new
  objective level to the optimum.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

/-- An iterate of Algorithm 4.2 with positive repeated slacks and proximity at most $1/5$. -/
structure DualPathFollowingState (P : LinearProgram m n) where
  level : ℝ
  dual : m → ℝ
  positive_slack : ∀ j, 0 < repeatedObjectiveSlack P level dual j
  proximity_le : dualCenterProximity (lpObjectiveLevelMatrix P n)
    (repeatedObjectiveSlack P level dual) ≤ 1 / 5

namespace DualPathFollowingState

variable {P : LinearProgram m n}

/-- The homogeneous least-squares primal fit in Step 2 of Algorithm 4.2. -/
noncomputable def fit (q : DualPathFollowingState P) : (n ⊕ n) → ℝ :=
  dualCenterPrimalFit (lpObjectiveLevelMatrix P n) (repeatedObjectiveSlack P q.level q.dual)

/-- Division by the sum of the added coordinates gives the original primal vector. -/
noncomputable def primal (q : DualPathFollowingState P) : n → ℝ :=
  fun j ↦ q.fit (.inl j) / ∑ i : n, q.fit (.inr i)

/-- The primal objective minus the current dual objective is the gap in the tolerance test. -/
noncomputable def gap (q : DualPathFollowingState P) : ℝ :=
  P.primalObjective q.primal - P.b ⬝ᵥ q.dual

/-- The excess of the primal objective above the current objective threshold. -/
noncomputable def levelGap (q : DualPathFollowingState P) : ℝ :=
  P.primalObjective q.primal - q.level

omit [Nonempty n] in
/-- The fitted homogeneous primal vector is positive at every certified state. -/
theorem fit_pos (q : DualPathFollowingState P) : ∀ j, 0 < q.fit j :=
  dualCenterPrimalFit_pos _ q.positive_slack (q.proximity_le.trans_lt (by norm_num))

/-- The original primal vector is strictly feasible. -/
theorem primal_mem (q : DualPathFollowingState P) (hA : LinearIndependent ℝ P.A) :
    q.primal ∈ P.primalInterior := by
  have hrow := linearIndependent_lpObjectiveLevelMatrix (k := n) P hA
  have hker := dualCenterPrimalFit_mulVec_eq_zero _ hrow q.positive_slack
  exact primalInterior_of_lpObjectiveLevel P hker q.fit_pos

omit [Nonempty n] in
/-- The original dual pair is strictly feasible. -/
theorem dual_mem (q : DualPathFollowingState P) :
    (q.dual, polytopeSlack P.A P.c q.dual) ∈ P.dualInterior := by
  apply P.mem_dualInterior.mpr
  refine ⟨?_, fun j ↦ q.positive_slack (.inl j)⟩
  simp [polytopeSlack]

/-- The objective slack is strictly positive. -/
theorem level_lt (q : DualPathFollowingState P) : q.level < P.b ⬝ᵥ q.dual := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact sub_pos.mp (q.positive_slack (.inr i))

omit [Nonempty n] in
/-- The corrector normalization agrees with division by $n$ times any added coordinate. -/
theorem primal_eq (q : DualPathFollowingState P) (i : n) :
    q.primal = fun j ↦ q.fit (.inl j) / ((Fintype.card n : ℝ) * q.fit (.inr i)) := by
  have h (k : n) : q.fit (.inr k) = q.fit (.inr i) :=
    repeatedObjectiveSlack_primalFit_inr_eq P q.positive_slack k i
  have hsum : ∑ k : n, q.fit (.inr k) = (Fintype.card n : ℝ) * q.fit (.inr i) := by
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  funext j
  change q.fit (.inl j) / (∑ k : n, q.fit (.inr k)) = _
  rw [hsum]

omit [Nonempty n] in
/-- Each complementarity product of the augmented fit lies in $[4/5,6/5]$. -/
theorem fit_product_bounds (q : DualPathFollowingState P) (j : n ⊕ n) :
    (4 / 5 : ℝ) ≤ q.fit j * repeatedObjectiveSlack P q.level q.dual j ∧
      q.fit j * repeatedObjectiveSlack P q.level q.dual j ≤ 6 / 5 := by
  let r : EuclideanSpace ℝ (n ⊕ n) := WithLp.toLp 2
    (fun j ↦ q.fit j * repeatedObjectiveSlack P q.level q.dual j - 1)
  have hnorm : ‖r‖ ≤ 1 / 5 := q.proximity_le
  have hi : |q.fit j * repeatedObjectiveSlack P q.level q.dual j - 1| ≤ 1 / 5 :=
    (PiLp.norm_apply_le r j).trans hnorm
  obtain ⟨hlo, hhi⟩ := abs_le.mp hi
  constructor <;> linarith

/-- At a centered iterate the true LP gap is between $2/3$ and $3/2$ times the
objective slack. The two sums of fitted complementarity products have the same number
of coordinates. -/
theorem gap_bounds (q : DualPathFollowingState P) (hA : LinearIndependent ℝ P.A) :
    (2 / 3) * (P.b ⬝ᵥ q.dual - q.level) ≤ q.gap ∧
      q.gap ≤ (3 / 2) * (P.b ⬝ᵥ q.dual - q.level) := by
  let s := repeatedObjectiveSlack P q.level q.dual
  let σ := P.b ⬝ᵥ q.dual - q.level
  let t := ∑ i : n, q.fit (.inr i)
  let U := ∑ i : n, q.fit (.inl i) * s (.inl i)
  let V := ∑ i : n, q.fit (.inr i) * s (.inr i)
  have ht : 0 < t := Finset.sum_pos (fun i _ ↦ q.fit_pos (.inr i)) Finset.univ_nonempty
  have hV : V = t * σ := by
    simp only [V, t, Finset.sum_mul]
    rfl
  have hU : q.gap = U / t := by
    have h := P.dualityGap_eq_dotProduct (q.primal_mem hA).1 q.dual_mem.1
    change q.gap = q.primal ⬝ᵥ polytopeSlack P.A P.c q.dual at h
    dsimp only [U]
    rw [h, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change q.fit (.inl i) / t * s (.inl i) = (q.fit (.inl i) * s (.inl i)) / t
    ring
  have hbounds (f : n → n ⊕ n) :
      (Fintype.card n : ℝ) * (4 / 5) ≤ ∑ i, q.fit (f i) * s (f i) ∧
        ∑ i, q.fit (f i) * s (f i) ≤ (Fintype.card n : ℝ) * (6 / 5) := by
    constructor
    · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (q.fit_product_bounds (f i)).1)
    · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (q.fit_product_bounds (f i)).2)
  have ⟨hUlo, hUhi⟩ := hbounds Sum.inl
  have ⟨hVlo, hVhi⟩ := hbounds Sum.inr
  change _ ≤ U at hUlo
  change U ≤ _ at hUhi
  change _ ≤ V at hVlo
  change V ≤ _ at hVhi
  change (2 / 3) * σ ≤ q.gap ∧ q.gap ≤ (3 / 2) * σ
  rw [hU]
  constructor
  · apply (le_div_iff₀ ht).2
    nlinarith only [hV, hVhi, hUlo]
  · apply (div_le_iff₀ ht).2
    nlinarith only [hV, hVlo, hUhi]

/-- The threshold gap is at most $5/2$ times the true LP gap. -/
theorem levelGap_le_gap (q : DualPathFollowingState P) (hA : LinearIndependent ℝ P.A) :
    q.levelGap ≤ (5 / 2) * q.gap := by
  have h := (q.gap_bounds hA).1
  unfold levelGap gap at *
  linarith only [h]

/-- One active iteration takes the objective cut and a full dual Newton step. -/
noncomputable def advance (q : DualPathFollowingState P) (hA : LinearIndependent ℝ P.A) :
    DualPathFollowingState P :=
  let z := dualPathFollowingThreshold P (1 - (1 / 5) / Real.sqrt (Fintype.card n : ℝ))
    q.level q.dual
  let y := dualAnalyticNewtonStep (lpObjectiveLevelMatrix P n) (lpObjectiveLevelCost P n z) q.dual
  let h := dualPathFollowing_one_newton_step P hA q.positive_slack q.proximity_le
  ⟨z, y, h.1, h.2⟩

/-- The active cut adds $(b^Ty-z)/(5\sqrt n)$ to the objective threshold. -/
theorem advance_level (q : DualPathFollowingState P) (hA : LinearIndependent ℝ P.A) :
    (q.advance hA).level = q.level +
      ((1 / 5) / Real.sqrt (Fintype.card n : ℝ)) * (P.b ⬝ᵥ q.dual - q.level) := by
  simp only [advance, dualPathFollowingThreshold]
  ring

/-- The cuts retain the max-potential decrease of Lemma 4.6. -/
theorem advance_potential_le (q : DualPathFollowingState P) (hA : LinearIndependent ℝ P.A)
    {ya yaNext : m → ℝ}
    (ha : IsDualAnalyticCenter (lpObjectiveLevelMatrix P n)
      (lpObjectiveLevelCost P n q.level) ya)
    (haNext : IsDualAnalyticCenter (lpObjectiveLevelMatrix P n)
      (lpObjectiveLevelCost P n (q.advance hA).level) yaNext) :
    dualAnalyticPotential (repeatedObjectiveSlack P (q.advance hA).level yaNext) ≤
      dualAnalyticPotential (repeatedObjectiveSlack P q.level ya) -
        Real.sqrt (Fintype.card n : ℝ) * (4 / 25) := by
  have h := (lemma_4_6 P hA (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num)
    q.positive_slack q.proximity_le ha haNext).2
  simpa only [advance, show (1 / 5 : ℝ) * (1 - 1 / 5) = 4 / 25 by norm_num] using h

/-- The objective threshold contracts its distance to the optimum by at least
$2/(25\sqrt n)$ in each active step. -/
theorem advance_threshold_contracts (q : DualPathFollowingState P)
    (hA : LinearIndependent ℝ P.A) {zStar : ℝ} (hz : zStar ≤ P.primalObjective q.primal) :
    zStar - (q.advance hA).level ≤
      (1 - (2 / 25) / Real.sqrt (Fintype.card n : ℝ)) * (zStar - q.level) := by
  let σ := P.b ⬝ᵥ q.dual - q.level
  let N := Real.sqrt (Fintype.card n : ℝ)
  have hN : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hg := (q.gap_bounds hA).2
  have hwidth : zStar - q.level ≤ (5 / 2) * σ := by
    unfold gap at hg
    linarith only [hg, hz, show σ = P.b ⬝ᵥ q.dual - q.level from rfl]
  have h := mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ (2 / 25) / N)
  have he : (2 / 25) / N * ((5 / 2) * σ) = (1 / 5) / N * σ := by ring
  rw [he] at h
  rw [q.advance_level]
  change zStar - (q.level + ((1 / 5) / N) * σ) ≤ (1 - (2 / 25) / N) * (zStar - q.level)
  linarith only [h]

end DualPathFollowingState

/-- **Algorithm 4.2** of [ye1997interior] with proximity bound $1/5$. The run takes an active
iteration exactly when the current primal–dual gap exceeds the tolerance. It is constant after
the first terminal iterate. -/
noncomputable def dualPathFollowingRun {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (ε : ℝ) (q₀ : DualPathFollowingState P) : ℕ → DualPathFollowingState P
  | 0 => q₀
  | k + 1 =>
    let q := dualPathFollowingRun hA ε q₀ k
    if ε < q.gap then q.advance hA else q

/-- The run starts with the supplied approximate center. -/
@[simp] theorem dualPathFollowingRun_zero {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (ε : ℝ) (q₀ : DualPathFollowingState P) :
    dualPathFollowingRun hA ε q₀ 0 = q₀ := rfl

/-- An iterate above the tolerance performs exactly one cut and corrector. -/
theorem dualPathFollowingRun_succ_of_gap_gt {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (q₀ : DualPathFollowingState P) (k : ℕ)
    (hk : ε < (dualPathFollowingRun hA ε q₀ k).gap) :
    dualPathFollowingRun hA ε q₀ (k + 1) = (dualPathFollowingRun hA ε q₀ k).advance hA := by
  rw [dualPathFollowingRun, ite_eq_left hk]

/-- Once the tolerance is met, the run retains the accepted iterate. -/
theorem dualPathFollowingRun_succ_of_gap_le {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (q₀ : DualPathFollowingState P) (k : ℕ)
    (hk : (dualPathFollowingRun hA ε q₀ k).gap ≤ ε) :
    dualPathFollowingRun hA ε q₀ (k + 1) = dualPathFollowingRun hA ε q₀ k := by
  rw [dualPathFollowingRun, ite_eq_right (not_lt_of_ge hk)]

end Ye
