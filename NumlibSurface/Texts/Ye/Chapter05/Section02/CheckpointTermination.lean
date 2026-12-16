/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Sqrt
import NumlibSurface.Texts.Ye.Chapter05.Section02.Termination

/-!
# Ye, Section 5.2.2: Scheduling exact termination tests

The projection test of Section 5.2.2 of [ye1997interior] costs as much as one iteration. Testing
only every $\lfloor\sqrt n\rfloor$ iterations of the predictor–corrector algorithm keeps the
iteration order of Theorem 5.4 and keeps the number of tests logarithmic. The count includes every
failed test and the first successful one.

## Main results

* Theorem 5.4, `Ye.theorem_5_4_checkpointed_predictorCorrector`: at most
  $4\max(\log(g_0/\epsilon), 0) + 3$ tests are performed, and the first success is at most one
  period beyond the iteration bound.
-/

open Matrix

namespace Ye

/-- The positive integer part of the square root is the period between projection tests. -/
def lpProjectionCheckpointPeriod (N : ℕ) : ℕ := max 1 (Nat.sqrt N)

/-- In positive dimension the testing period is within a factor of two of `√N`. -/
theorem lpProjectionCheckpointPeriod_bounds {N : ℕ} (hN : 0 < N) :
    (lpProjectionCheckpointPeriod N : ℝ) ≤ Real.sqrt N ∧
      Real.sqrt N ≤ 2 * (lpProjectionCheckpointPeriod N : ℝ) := by
  let b := Nat.sqrt N
  have hb : 1 ≤ b := Nat.sqrt_pos.mpr hN
  have hNb : lpProjectionCheckpointPeriod N = b := max_eq_right hb
  have h₁ : (b : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have h₂ : (N : ℝ) < ((b : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' N
  have h₃ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [hNb]
  constructor
  · exact (Real.le_sqrt (by positivity) (by positivity)).2 h₁
  · have hr : Real.sqrt N < (b : ℝ) + 1 := (Real.sqrt_lt (by positivity) (by positivity)).2 h₂
    linarith only [hr, h₃]

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

/-- The predictor–corrector run keeps its state after reaching the specified tolerance. -/
theorem predictorCorrectorRun_eq_of_gap_le (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A)
    {ε : ℝ} (hε : 0 < ε) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) {k l : ℕ} (hkl : k ≤ l)
    (hk : (predictorCorrectorRun P hA hε q₀ hq₀ k).gap ≤ ε) :
    predictorCorrectorRun P hA hε q₀ hq₀ l = predictorCorrectorRun P hA hε q₀ hq₀ k := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l _ ih =>
    rcases predictorCorrectorRun_succ_iteration P hA hε q₀ hq₀ l with hs | hs
    · exact hs.2.trans ih
    · exact (hs.1.not_ge (ih.symm ▸ hk)).elim

/-- **Theorem 5.4** of [ye1997interior], with checkpointed projection tests.
At most `4 max(log(g₀/ε), 0) + 3` tests are performed, including failures.
The first success is at most one checkpoint period beyond the gap iteration bound. -/
theorem theorem_5_4_checkpointed_predictorCorrector
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4))
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {j | 0 < x j}) :
    let N : ℝ := Fintype.card n
    let b := lpProjectionCheckpointPeriod (Fintype.card n)
    let ε := lpProjectionTolerance P I (3 / (4 * N))
    let L := Real.log (q₀.gap / ε)
    let K := ⌈2 * Real.sqrt N * L⌉₊
    ∃ hε : 0 < ε,
      let q := predictorCorrectorRun P hA hε q₀ hq₀
      ∃ j, j * b ≤ K + b ∧ (j + 1 : ℝ) ≤ 4 * max L 0 + 3 ∧
        ∃ p, lpTryExactTermination (q (j * b)) = some p ∧
          P.strictlyComplementary p.1 p.2 ∧ (↑I : Set n) = {i | 0 < p.1 i} ∧
          ∀ i < j, lpTryExactTermination (q (i * b)) = none := by
  classical
  intro N b ε L K
  have hn : 0 < Fintype.card n := Fintype.card_pos
  let β := 3 / (4 * N)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hA' : Function.Injective P.Aᵀ.mulVec := by
    change Function.Injective fun y : m → ℝ ↦ P.Aᵀ *ᵥ y
    simpa only [mulVec_transpose] using Matrix.vecMul_injective_of_linearIndependent hA
  have hε : 0 < ε := lpProjectionTolerance_pos q₀ hA' h I hβ
  let q := predictorCorrectorRun P hA hε q₀ hq₀
  obtain ⟨k, hk, hgap⟩ := theorem_4_18 P hA hε q₀ hq₀
  change k ≤ K at hk
  have hb : 1 ≤ b := le_max_left _ _
  let j₀ := k / b + 1
  have h₁ : k ≤ j₀ * b := by
    have he := Nat.div_add_mod k b
    have hm := Nat.mod_lt k (zero_lt_one.trans_le hb)
    rw [show j₀ * b = b * (k / b) + b by dsimp [j₀]; ring]
    omega
  have h₂ : j₀ * b ≤ k + b := by
    simpa only [j₀, Nat.add_mul, one_mul] using Nat.add_le_add_right (Nat.div_mul_le_self k b) b
  have hstop : (q (j₀ * b)).gap ≤ ε := by
    change (predictorCorrectorRun P hA hε q₀ hq₀ (j₀ * b)).gap ≤ ε
    rw [predictorCorrectorRun_eq_of_gap_le P hA hε q₀ hq₀ h₁ hgap]
    exact hgap
  obtain ⟨p, hp, _, _⟩ := lpTryExactTermination_success (q (j₀ * b)) hA' h I hI hβ
    (lpSupportBalance_of_centralNeighborhoodTwo (lemma_4_16 P hA hε q₀ hq₀ _)) hstop
  let E (i : ℕ) := ∃ p, lpTryExactTermination (q (i * b)) = some p
  have hex : ∃ i, E i := ⟨j₀, p, hp⟩
  let j := Nat.find hex
  have hj : j ≤ j₀ := Nat.find_min' hex ⟨p, hp⟩
  obtain ⟨p', hp'⟩ := Nat.find_spec hex
  have hjIt : j * b ≤ K + b :=
    (Nat.mul_le_mul_right b hj).trans (h₂.trans (Nat.add_le_add_right hk b))
  have hbReal : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have htwo := (lpProjectionCheckpointPeriod_bounds hn).2
  have hL : 0 ≤ max L 0 := le_max_right _ _
  have hK : (K : ℝ) ≤ 2 * Real.sqrt N * max L 0 + 1 := by
    have hcap := mul_le_mul_of_nonneg_left (le_max_left L 0)
      (show 0 ≤ 2 * Real.sqrt N by positivity)
    have hh := Nat.ceil_mono hcap
    exact (show (K : ℝ) ≤ (⌈2 * Real.sqrt N * max L 0⌉₊ : ℝ) by exact_mod_cast hh).trans
      (Nat.ceil_lt_add_one (by positivity)).le
  have hIt : (j : ℝ) * b ≤ (K : ℝ) + b := by exact_mod_cast hjIt
  have hSc : 2 * Real.sqrt N * max L 0 ≤ 4 * (b : ℝ) * max L 0 := by
    exact mul_le_mul_of_nonneg_right (by linarith only [htwo]) hL
  have hCount : (j + 1 : ℝ) ≤ 4 * max L 0 + 3 := by
    have hJ : (j : ℝ) ≤ 4 * max L 0 + 2 := by
      have hmul : (j : ℝ) * b ≤ (4 * max L 0 + 2) * b := by
        nlinarith only [hK, hIt, hSc, hbReal]
      exact le_of_mul_le_mul_right hmul (by linarith only [hbReal])
    linarith only [hJ]
  have hctr := lpTryExactTermination_sound hp'
  have hsupp : (↑I : Set n) = {i | 0 < p'.1 i} := by
    have he := (P.strict_complementarity_theorem_1_14 ⟨x, h.1⟩ ⟨ys, h.2.1⟩).2 h hctr
    exact hI.trans he.1
  refine ⟨hε, j, hjIt, hCount, p', hp', hctr, hsupp, fun i hi ↦ ?_⟩
  cases he : lpTryExactTermination (q (i * b)) with
  | none => rfl
  | some out => exact (Nat.find_min hex hi ⟨out, he⟩).elim

end Ye
