/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousCondition
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousDenseRun

/-!
# Ye, Section 5.3.2: Theorem 5.10 and Corollary 5.11 for the dense implementation

Theorem 5.10 of [ye1997interior] states that the homogeneous algorithm with termination generates a
strictly self-complementary solution of (HSDP) in $O(\sqrt n(\log c(A, b, c) + \log n))$ iterations
and $O(n^3(\log c(A, b, c) + \log n))$ operations, and Corollary 5.11 turns it into optimal
solutions of (LP) and (LD) or an infeasibility certificate. This module proves both for the counted
dense implementation, with the termination test at every iterate, at cubic cost per iterate.

## Main results

* Theorem 5.10, `Ye.theorem_5_10_dense_arithmetic`: a strictly self-complementary solution within
  the condition-based iteration bound.
* Corollary 5.11, `Ye.corollary_5_11_dense_arithmetic`: an optimal pair or an infeasibility
  certificate.

## Deviations from the source

* **Theorem 5.10 and Corollary 5.11** (reading). The condition number $c(A, b, c)$ is
  `Ye.homogeneousAffineCorrectionCondition`, and the termination test projects onto the predicted
  face at every iterate. See `Ye.theorem_5_10_dense_arithmetic`.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev hsdSupportSize (m n : Type*) [Fintype m] [Fintype n] :=
  max (Fintype.card (HomogeneousSupportRow m n)) (Fintype.card (HomogeneousSupportColumn m n))

/-- Test the dense face correction against the exact homogeneous feasibility
and complementarity conditions, charging the arithmetic of the test. -/
noncomputable def homogeneousDenseExactProbe (P : LinearProgram m n)
    (q : HomogeneousSelfDualPoint m n) : Option (HomogeneousSelfDualPoint m n) × ℕ := by
  classical
  let out := homogeneousDenseSupportCorrection P (homogeneousSelfDualOffsets P 1 0 1)
    (homogeneousTerminationPartition q) q
  exact (out.1.filter (fun z ↦ decide (IsHomogeneousTerminationSolution P z)),
    out.2 + 8 * hsdSupportSize m n ^ 3)

/-- Exact success of a dense face test is a strict homogeneous solution. -/
theorem homogeneousDenseExactProbe_sound {P : LinearProgram m n}
    {q z : HomogeneousSelfDualPoint m n} (h : (homogeneousDenseExactProbe P q).1 = some z) :
    IsHomogeneousTerminationSolution P z := by
  classical
  unfold homogeneousDenseExactProbe at h
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp h).2

private theorem homogeneousDenseExactProbe_eq [Nonempty n] (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (k : ℕ) :
    (homogeneousDenseExactProbe P (homogeneousFixedPredictorCorrectorRun P hA k).1).1 =
      homogeneousAffineCorrectionTest P hA k := by
  classical
  simp only [homogeneousDenseExactProbe, homogeneousAffineCorrectionTest,
    homogeneousDenseSupportCorrection_eq]

private theorem homogeneousDenseExactProbe_operations_le (P : LinearProgram m n)
    (q : HomogeneousSelfDualPoint m n) :
    (homogeneousDenseExactProbe P q).2 ≤ 44 * hsdSupportSize m n ^ 3 := by
  have h := homogeneousDenseSupportCorrection_operations_le P
    (homogeneousSelfDualOffsets P 1 0 1) (homogeneousTerminationPartition q) q
  change _ ≤ 36 * hsdSupportSize m n ^ 3 at h
  change _ + 8 * hsdSupportSize m n ^ 3 ≤ _
  linarith only [h]

/-- The dense exact algorithm stores the current interior point, a validated
exit point when available, and the arithmetic spent so far. -/
structure HomogeneousDenseExactState (m n : Type*) where
  /-- Current interior candidate. -/
  candidate : Option (HomogeneousSelfDualPoint m n)
  /-- Validated exact exit point. -/
  solution : Option (HomogeneousSelfDualPoint m n)
  /-- Arithmetic operations and comparisons performed. -/
  operations : ℕ

/-- Run the dense homogeneous method and test each visited point. The run
retains its first validated solution and stops charging work on acceptance. -/
noncomputable def homogeneousDenseExactRun [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) : ℕ → HomogeneousDenseExactState m n
  | 0 =>
    let q := homogeneousSelfDualUnitStart m n
    let out := homogeneousDenseExactProbe P q
    ⟨some q, out.1, out.2⟩
  | k + 1 =>
    let prev := homogeneousDenseExactRun P k
    if prev.solution.isSome then prev else
      match prev.candidate with
      | none => prev
      | some q =>
        let step := homogeneousDensePredictorCorrectorStep P
          (homogeneousSelfDualOffsets P 1 0 1) q
        match step.1 with
        | none => ⟨none, none, prev.operations + step.2⟩
        | some p =>
          let out := homogeneousDenseExactProbe P p
          ⟨some p, out.1, prev.operations + step.2 + out.2⟩

private theorem homogeneousDenseExactRun_sound [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (k : ℕ) :
    ∀ z, (homogeneousDenseExactRun P k).solution = some z →
      IsHomogeneousTerminationSolution P z := by
  induction k with
  | zero => exact fun _ h ↦ homogeneousDenseExactProbe_sound h
  | succ k ih =>
    intro z h
    rw [homogeneousDenseExactRun] at h
    dsimp only at h
    split at h
    · exact ih z h
    · split at h
      · exact ih z h
      · split at h
        · cases h
        · exact homogeneousDenseExactProbe_sound h

private theorem homogeneousDenseExactRun_candidate [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) (k : ℕ) :
    (homogeneousDenseExactRun P k).solution = none →
      (homogeneousDenseExactRun P k).candidate =
        some (homogeneousFixedPredictorCorrectorRun P hA k).1 ∧
      homogeneousAffineCorrectionTest P hA k = none := by
  induction k with
  | zero =>
    intro h
    refine ⟨rfl, ?_⟩
    rw [← homogeneousDenseExactProbe_eq P hA 0]
    exact h
  | succ k ih =>
    intro h
    let prev := homogeneousDenseExactRun P k
    have hp : prev.solution = none := by
      cases hs : prev.solution with
      | none => rfl
      | some z =>
        have he : (homogeneousDenseExactRun P (k + 1)).solution = prev.solution := by
          rw [homogeneousDenseExactRun]
          change (if prev.solution.isSome then prev else _).solution = prev.solution
          rw [ite_eq_left (by simp [hs])]
        rw [he, hs] at h
        cases h
    obtain ⟨hc, _⟩ := ih hp
    have hg : (homogeneousSelfDualOffsets P 1 0 1).gap ≠ 0 := by
      rw [homogeneousSelfDualOffsets_unitStart]
      positivity
    have hstep := homogeneousDensePredictorCorrectorStep_eq hA hg
      (homogeneousFixedPredictorCorrectorRun P hA k).property
      (homogeneousFixedPredictorCorrectorRun_step P hA k)
    have hout : homogeneousDenseExactRun P (k + 1) =
        let q := (homogeneousFixedPredictorCorrectorRun P hA (k + 1)).1
        ⟨some q, (homogeneousDenseExactProbe P q).1,
          prev.operations + (homogeneousDensePredictorCorrectorStep P
            (homogeneousSelfDualOffsets P 1 0 1)
              (homogeneousFixedPredictorCorrectorRun P hA k).1).2 +
            (homogeneousDenseExactProbe P q).2⟩ := by
      rw [homogeneousDenseExactRun]
      dsimp only
      change (if prev.solution.isSome then prev else _) = _
      rw [ite_eq_right (by simp [hp]), hc]
      dsimp only
      rw [hstep]
    rw [hout] at h ⊢
    exact ⟨rfl, (homogeneousDenseExactProbe_eq P hA (k + 1)).symm.trans h⟩

/-- The exact dense algorithm reaches a certified strict homogeneous solution
within the previously established logarithmic budget. -/
theorem homogeneousDenseExactRun_accepts [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) {z : HomogeneousSelfDualPoint m n}
    (hz : IsHomogeneousTerminationSolution P z) :
    ∃ k ≤ homogeneousAffineCorrectionIterationBound (Fintype.card (n ⊕ Unit))
        (homogeneousAffineCorrectionCondition P z),
      ∃ q, (homogeneousDenseExactRun P k).solution = some q ∧
        IsHomogeneousTerminationSolution P q := by
  obtain ⟨k, hk, q, hq⟩ := homogeneousAffineCorrectionTest_accepts P hA hz
  cases h : (homogeneousDenseExactRun P k).solution with
  | none =>
    rw [(homogeneousDenseExactRun_candidate P hA k h).2] at hq
    cases hq
  | some w => exact ⟨k, hk, w, h, homogeneousDenseExactRun_sound P k w h⟩

/-- The dense exact run charges every direction computation and every
successful or unsuccessful correction attempted before stopping. -/
theorem homogeneousDenseExactRun_operations_le [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (k : ℕ) :
    (homogeneousDenseExactRun P k).operations ≤ 138 * hsdSupportSize m n ^ 3 * (k + 1) := by
  let D := hsdSupportSize m n
  have hs : Fintype.card ((m ⊕ Unit) ⊕ (n ⊕ Unit)) ≤ D := by
    apply le_trans _ (le_max_right _ _)
    change Fintype.card ((m ⊕ Unit) ⊕ (n ⊕ Unit)) ≤
      Fintype.card (((m ⊕ Unit) ⊕ (n ⊕ Unit)) ⊕ (n ⊕ Unit))
    simpa only [Fintype.card_sum] using Nat.le_add_right
      (Fintype.card ((m ⊕ Unit) ⊕ (n ⊕ Unit))) (Fintype.card (n ⊕ Unit))
  have hs' (q : HomogeneousSelfDualPoint m n) :
      (homogeneousDensePredictorCorrectorStep P (homogeneousSelfDualOffsets P 1 0 1) q).2 ≤
        94 * D ^ 3 := by
    refine (homogeneousDensePredictorCorrectorStep_operations_le P _ q).trans ?_
    gcongr
  have hp (q : HomogeneousSelfDualPoint m n) :
      (homogeneousDenseExactProbe P q).2 ≤ 44 * D ^ 3 :=
    homogeneousDenseExactProbe_operations_le P q
  induction k with
  | zero =>
    simp only [homogeneousDenseExactRun, zero_add, mul_one]
    change _ ≤ 138 * D ^ 3
    linarith only [hp (homogeneousSelfDualUnitStart m n)]
  | succ k ih =>
    change (homogeneousDenseExactRun P k).operations ≤ 138 * D ^ 3 * (k + 1) at ih
    change _ ≤ 138 * D ^ 3 * (k + 1 + 1)
    rw [homogeneousDenseExactRun]
    dsimp only
    have hK : 138 * D ^ 3 * (k + 1 + 1) = 138 * D ^ 3 * (k + 1) + 138 * D ^ 3 := by ring
    rw [hK]
    split
    · exact ih.trans (Nat.le_add_right _ _)
    · split
      · exact ih.trans (Nat.le_add_right _ _)
      · rename_i q hq
        split
        · exact Nat.add_le_add ih ((hs' q).trans (by omega))
        · rename_i p hp'
          linarith only [ih, hs' q, hp p]

/-- **Theorem 5.10** of [ye1997interior], dense simultaneous-correction implementation. Every
probe and every Newton direction is counted, with cubic cost per visited
iterate. The iteration bound is the explicit condition-based square-root
logarithmic budget.

**Reading.** The source leaves the condition number $c(A, b, c)$ unspecified. Here it is
`Ye.homogeneousAffineCorrectionCondition` of a strictly self-complementary solution. The
termination step tests a simultaneous affine correction onto the predicted face at every
iterate; the two-case weighted projection of the source is
`Ye.homogeneousFixedPredictorCorrectorRun_weighted_exact`. -/
theorem theorem_5_10_dense_arithmetic [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) {z : HomogeneousSelfDualPoint m n}
    (hz : IsHomogeneousTerminationSolution P z) :
    ∃ k ≤ homogeneousAffineCorrectionIterationBound (Fintype.card n + 1)
        (homogeneousAffineCorrectionCondition P z),
      ∃ q, (homogeneousDenseExactRun P k).solution = some q ∧
        IsHomogeneousTerminationSolution P q ∧
        (homogeneousDenseExactRun P k).operations ≤ 17250 * (Fintype.card n + 1) ^ 3 * (k + 1) := by
  obtain ⟨k, hk, q, hq, hq'⟩ := homogeneousDenseExactRun_accepts P hA hz
  refine ⟨k, ?_, q, hq, hq', (homogeneousDenseExactRun_operations_le P k).trans ?_⟩
  · simpa only [Fintype.card_sum, Fintype.card_unit] using hk
  have hrow : Fintype.card m ≤ Fintype.card n := by
    simpa [Module.finrank_pi_fintype] using hA.fintype_card_le_finrank
  have hs : hsdSupportSize m n ≤ 5 * (Fintype.card n + 1) := by
    apply max_le
    · simp only [HomogeneousSupportRow, Fintype.card_sum, Fintype.card_unit]
      omega
    · simp only [HomogeneousSupportColumn, Fintype.card_sum, Fintype.card_unit]
      omega
  calc
    _ ≤ 138 * (5 * (Fintype.card n + 1)) ^ 3 * (k + 1) := by gcongr
    _ = _ := by ring

/-- **Corollary 5.11** of [ye1997interior], dense simultaneous-correction implementation.
The counted exact run recovers an optimal primal–dual pair or certifies
primal or dual infeasibility. -/
theorem corollary_5_11_dense_arithmetic [DecidableEq m] [DecidableEq n] [Nonempty n]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) {z : HomogeneousSelfDualPoint m n}
    (hz : IsHomogeneousTerminationSolution P z) :
    ∃ k ≤ homogeneousAffineCorrectionIterationBound (Fintype.card n + 1)
        (homogeneousAffineCorrectionCondition P z),
      ∃ q, (homogeneousDenseExactRun P k).solution = some q ∧
        (homogeneousDenseExactRun P k).operations + 8 * (Fintype.card n + 1) ≤
          17258 * (Fintype.card n + 1) ^ 3 * (k + 1) ∧
        ((0 < q.tau ∧ q.tau⁻¹ • q.x ∈ P.primalOptimal ∧
          (q.tau⁻¹ • q.y, q.tau⁻¹ • q.s) ∈ P.dualOptimal) ∨
          (P.Aᵀ *ᵥ q.y ≤ 0 ∧ 0 < P.b ⬝ᵥ q.y) ∨
          (P.A *ᵥ q.x = 0 ∧ 0 ≤ q.x ∧ P.c ⬝ᵥ q.x < 0)) := by
  obtain ⟨k, hk, q, hq, hstrict, hwork⟩ := theorem_5_10_dense_arithmetic P hA hz
  refine ⟨k, hk, q, hq, ?_, ?_⟩
  · let N := Fintype.card n + 1
    have hN : 1 ≤ N := by omega
    have hN' : N ≤ N ^ 3 := by
      have h₁ := Nat.mul_le_mul_left N hN
      have h₂ := Nat.mul_le_mul_left (N ^ 2) hN
      nlinarith only [h₁, h₂]
    have hK : N ^ 3 ≤ N ^ 3 * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    change _ ≤ 17250 * N ^ 3 * (k + 1) at hwork
    change _ + 8 * N ≤ 17258 * N ^ 3 * (k + 1)
    linarith only [hwork, hN', hK]
  · by_cases ht : 0 < q.tau
    · exact Or.inl ⟨ht, homogeneousSelfDual_recover hstrict.1 hstrict.2.1 ht⟩
    · have hκ : 0 < q.kappa := by
        have hp := hstrict.2.2 (Sum.inr ())
        change 0 < q.tau + q.kappa at hp
        linarith only [hp, le_of_not_gt ht]
      exact Or.inr (homogeneousSelfDual_certificate hstrict.1 hstrict.2.1 hκ)

end Ye
