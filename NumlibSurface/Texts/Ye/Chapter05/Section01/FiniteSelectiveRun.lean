/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveComplexity

/-!
# Ye, Section 5.1: A finite trial rule for the selectively scaled potential algorithm

A variant of Algorithm 5.1 of [ye1997interior] that replaces the dual line search by a single
residual test at the current objective: a small residual accepts the dual trial, and a large
residual accepts the fixed primal step. This module defines the variant, which also saves the most
recent pair with balanced products, and proves that it decreases the potential by a uniform amount
above the tolerance and obeys the reset bound of Lemma 5.1.

## Main definitions

* `Ye.finiteSelectivePointStep`: one iteration of the finite trial rule.
* `Ye.finiteSelectiveRun`: the run with its cached inverse and saved balanced pair.

## Main results

* `Ye.finiteSelectiveRun_updateCount_le`: the number of rank-one resets obeys the amortized bound of
  Algorithm 5.1.
* `Ye.finiteSelectiveRun_firstExit`: the run reaches the tolerance within the potential budget of
  Algorithm 5.1.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]

private abbrev l2 {ι : Type*} (u : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 u

/-- The product lower bound maintained at dual trial points. -/
noncomputable def selectiveTrialBalance (n : Type*) [Fintype n] : ℝ :=
  1 / (2 * (Fintype.card n : ℝ))

omit [DecidableEq m] in
/-- A small residual at the incumbent dual objective produces a balanced
dual trial, in addition to giving fixed potential descent. -/
theorem selectivePotentialDualTrial_product_balance {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) (d : n → ℝ) (K : Matrix m m ℝ)
    (hsmall : ‖l2 (selectivePotentialResidual P q.x d K (P.dualObjective q.ys)
      (Real.sqrt (Fintype.card n : ℝ)))‖ <
        selectivePotentialResidualThreshold (Fintype.card n)) :
    let trial := selectivePotentialDualTrial P q.x d K (P.dualObjective q.ys)
      (Real.sqrt (Fintype.card n : ℝ))
    ∀ i, selectiveTrialBalance n * (q.x ⬝ᵥ trial.2) ≤ q.x i * trial.2 i := by
  intro trial i
  let N : ℝ := Fintype.card n
  let ρ := Real.sqrt N
  let g := q.gap
  let μ := (q.x ⬝ᵥ trial.2) / N
  have hN : 0 < N := by dsimp [N]; positivity
  have hg := q.gap_pos
  have hNg : N * (g / N) = g := mul_div_cancel₀ _ hN.ne'
  change ‖l2 (fun i ↦ ((N + ρ) / g) * (q.x i * trial.2 i) - 1)‖ <
    selectivePotentialResidualThreshold (Fintype.card n) at hsmall
  rw [← hNg] at hsmall
  obtain ⟨hpos, hcent, _⟩ := InteriorPoint.centered_of_small_scaledGradient
    (fun i ↦ q.x i * trial.2 i) (div_pos hg hN) (by
      simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs,
        selectivePotentialResidualThreshold] using hsmall)
  have hμ := div_pos (Finset.sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty) hN
  change 0 < μ at hμ
  have hc : ‖l2 (fun j ↦ q.x j * trial.2 j - μ)‖ < (43 / 100 : ℝ) * μ := by
    simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs,
      μ, dotProduct] using hcent
  have he : |q.x i * trial.2 i - μ| ≤ ‖l2 (fun j ↦ q.x j * trial.2 j - μ)‖ :=
    by simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (l2 (fun j ↦ q.x j * trial.2 j - μ)) i
  have hl := (abs_le.mp (he.trans hc.le)).1
  have h : selectiveTrialBalance n * (q.x ⬝ᵥ trial.2) = μ / 2 := by
    change 1 / (2 * N) * (q.x ⬝ᵥ trial.2) = (q.x ⬝ᵥ trial.2) / N / 2
    field_simp [hN.ne']
  rw [h]
  linarith only [hl, hμ.le]

/-- An iteration checks just the residual at the current objective.
A small residual accepts only the dual trial, while a large residual
accepts only the fixed primal trial. The flag records a new balanced pair. -/
noncomputable def finiteSelectivePointStep {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (s : SelectivePotentialState P) :
    Bool × PrimalDualPotentialState P := by
  classical
  let q := s.point
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  let z := P.dualObjective q.ys
  exact if q.gap ≤ ε then (false, q)
    else if h : ‖l2 (selectivePotentialResidual P q.x s.scale s.inverse z ρ)‖ <
      selectivePotentialResidualThreshold (Fintype.card n) then
        (true, ⟨q.x, selectivePotentialDualTrial P q.x s.scale s.inverse z ρ,
          q.primalInterior, (selectivePotentialDualTrial_decreases q s.scale s.inverse h).1⟩)
      else
        (false, ⟨selectivePotentialPrimalStep P q.x s.scale s.inverse z ρ (1 / 4), q.ys,
          (selectivePotentialPrimalStep_bounds s.scale_pos s.scale_retained
            (Real.sqrt_nonneg _) (by norm_num) (by norm_num) s.inverse_eq
            (isUnit_lpScaledGram_det_of_linearIndependent P hA s.scale_pos)).1, q.dualInterior⟩)

/-- The finite trial never increases potential. Above tolerance, either
branch improves it by at least the constant of the selective primal step. -/
theorem finiteSelectivePointStep_potential {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (s : SelectivePotentialState P) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    let r := (finiteSelectivePointStep hA ε s).2
    r.potential ρ ≤ s.point.potential ρ ∧
      (ε < s.point.gap → r.potential ρ ≤ s.point.potential ρ - 9 / 250) := by
  classical
  dsimp only
  dsimp only [finiteSelectivePointStep]
  split_ifs with hstop hs
  · exact ⟨le_rfl, fun hh ↦ (not_lt_of_ge hstop hh).elim⟩
  · have h := (selectivePotentialDualTrial_decreases s.point s.scale s.inverse hs).2
    exact ⟨h.trans (sub_le_self _ (by norm_num)), fun _ ↦ h.trans (by linarith)⟩
  · have h := selectivePotentialPrimalTrial_decreases s.point s.scale_pos s.scale_retained
      s.inverse_eq (isUnit_lpScaledGram_det_of_linearIndependent P hA s.scale_pos) (le_of_not_gt hs)
    exact ⟨h.trans (sub_le_self _ (by norm_num)), fun _ ↦ h⟩

/-- A flagged transition is balanced and leaves the primal variables
unchanged. An unflagged transition leaves the dual pair unchanged. -/
theorem finiteSelectivePointStep_balance {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (s : SelectivePotentialState P) :
    let r := finiteSelectivePointStep hA ε s
    (r.1 = true → r.2.x = s.point.x ∧
      ∀ i, selectiveTrialBalance n * r.2.gap ≤ r.2.x i * r.2.ys.2 i) ∧
      (r.1 = false → r.2.ys = s.point.ys) := by
  classical
  dsimp only
  dsimp only [finiteSelectivePointStep]
  split_ifs with hstop hsmall
  · simp
  · refine ⟨fun _ ↦ ⟨rfl, fun i ↦ ?_⟩, by simp⟩
    rw [PrimalDualPotentialState.gap_eq_dotProduct]
    exact selectivePotentialDualTrial_product_balance s.point s.scale s.inverse hsmall i
  · simp

/-- The relative primal displacement is at most one quarter, including
the dual-only and stopped branches where it vanishes. -/
theorem finiteSelectivePointStep_relativeNorm_le {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (s : SelectivePotentialState P) :
    ‖l2 (fun i ↦ ((finiteSelectivePointStep hA ε s).2.x i - s.point.x i) / s.scale i)‖ ≤
      1 / 4 := by
  classical
  dsimp only [finiteSelectivePointStep]
  split_ifs with hstop hs
  · simp [← Pi.zero_def]
  · simp [← Pi.zero_def]
  · exact (selectivePotentialPrimalStep_bounds s.scale_pos s.scale_retained
      (Real.sqrt_nonneg _) (by norm_num) (by norm_num) s.inverse_eq
      (isUnit_lpScaledGram_det_of_linearIndependent P hA s.scale_pos)).2.1


/-- The finite-trial run carries the current cache and the most recent
balanced pair, initialized with the supplied starting pair. -/
noncomputable def finiteSelectiveRun {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (q₀ : PrimalDualPotentialState P) :
    ℕ → SelectivePotentialState P × PrimalDualPotentialState P :=
  Nat.rec (selectivePotentialStart q₀, q₀) fun _ s ↦
    let nxt := finiteSelectivePointStep hA ε s.1
    (selectivePotentialRefresh hA s.1 nxt.2, if nxt.1 then nxt.2 else s.2)

/-- A balanced start gives a balanced saved pair sharing the current dual
variables. The saved primal point is itself a point of the run. -/
theorem finiteSelectiveRun_savedPair {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (q₀ : PrimalDualPotentialState P)
    (hb : ∀ i, selectiveTrialBalance n * q₀.gap ≤ q₀.x i * q₀.ys.2 i) (k : ℕ) :
    let r := finiteSelectiveRun hA ε q₀
    (r k).2.ys = (r k).1.point.ys ∧
      (∀ i, selectiveTrialBalance n * (r k).2.gap ≤ (r k).2.x i * (r k).2.ys.2 i) ∧
      ∃ j ≤ k, (r k).2 = (r j).1.point := by
  intro r
  induction k with
  | zero => exact ⟨rfl, hb, 0, le_rfl, rfl⟩
  | succ k ih =>
    let nxt := finiteSelectivePointStep hA ε (r k).1
    have hs := finiteSelectivePointStep_balance hA ε (r k).1
    change (if nxt.1 then nxt.2 else (r k).2).ys = nxt.2.ys ∧
      (∀ i, selectiveTrialBalance n * (if nxt.1 then nxt.2 else (r k).2).gap ≤
        (if nxt.1 then nxt.2 else (r k).2).x i * (if nxt.1 then nxt.2 else (r k).2).ys.2 i) ∧
      ∃ j ≤ k + 1, (if nxt.1 then nxt.2 else (r k).2) = (r j).1.point
    cases h : nxt.1 with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨hy, hp, j, hj, hpoint⟩ := ih
      exact ⟨hy.trans (hs.2 h).symm, hp, j, hj.step, hpoint⟩
    | true =>
      simp only [ite_true]
      exact ⟨True.intro, (hs.1 h).2, k + 1, le_rfl, rfl⟩

/-- The finite-trial run is nonincreasing in potential, including after the
requested stopping tolerance. -/
theorem finiteSelectiveRun_potential_mono {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (q₀ : PrimalDualPotentialState P) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    Antitone fun k ↦ (finiteSelectiveRun hA ε q₀ k).1.point.potential ρ := by
  intro ρ
  exact antitone_nat_of_succ_le fun k ↦
    (finiteSelectivePointStep_potential hA ε (finiteSelectiveRun hA ε q₀ k).1).1

/-- The total count of rank-one resets obeys the same amortized bound as
Algorithm 5.1 with a line search. -/
theorem finiteSelectiveRun_updateCount_le {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (ε : ℝ) (q₀ : PrimalDualPotentialState P) (k : ℕ) :
    let q := finiteSelectiveRun hA ε q₀
    (∑ j ∈ Finset.range k, ((selectivePotentialResetIndices
      (q j).1 (q (j + 1)).1.point).card : ℝ)) ≤
      (11 / 4 : ℝ) * (k : ℝ) * Real.sqrt (Fintype.card n : ℝ) := by
  classical
  intro q
  let x (j : ℕ) := (q j).1.point.x
  have hd (j : ℕ) : (q j).1.scale = selectiveDiagonalUpdate x j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext i
      change (selectivePotentialRefresh hA (q j).1 (q (j + 1)).1.point).scale i = _
      rw [selectivePotentialRefresh_scale, ih, selectiveDiagonalUpdate,
        InteriorPoint.selectiveScale]
  have hreset (j : ℕ) : selectivePotentialResetIndices (q j).1 (q (j + 1)).1.point =
      InteriorPoint.scalingUpdateIndices (1 / 10) x j := by
    unfold selectivePotentialResetIndices InteriorPoint.scalingUpdateIndices
    rw [hd]
    rfl
  have h := (lemma_5_1 x (fun j i ↦ (q j).1.point.primalInterior.2 i)).2 k
  have hs :
      (∑ j ∈ Finset.range k,
        ‖l2 (fun i ↦ (x (j + 1) i - x j i) / selectiveDiagonalUpdate x j i)‖) ≤
      (k : ℝ) * (1 / 4) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, (1 / 4 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← hd]
        exact finiteSelectivePointStep_relativeNorm_le hA ε (q j).1
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hreset]
  exact h.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))

/-- The finite run reaches its first acceptable gap within the same
potential budget as the line-search variant. -/
theorem finiteSelectiveRun_firstExit {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) :
    let q := finiteSelectiveRun hA ε q₀
    ∃ k ≤ ⌈rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)⌉₊,
      (q k).1.point.gap ≤ ε ∧ ∀ j < k, ε < (q j).1.point.gap := by
  classical
  intro q
  let N := (Fintype.card n : ℝ)
  let ρ := Real.sqrt N
  let δ : ℝ := 9 / 250
  let budget := rankOnePotentialIterationBudget q₀ ε
  let K := ⌈budget / δ⌉₊
  have hδ : 0 < δ := by norm_num [δ]
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by dsimp [N]; positivity)
  have hbudget : q₀.potential ρ = N * Real.log N + ρ * Real.log ε + budget := by
    change q₀.potential ρ = _ + (q₀.potential ρ - N * Real.log N - ρ * Real.log ε)
    ring
  have hK : budget ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hex : ∃ k ≤ K, (q k).1.point.gap ≤ ε := by
    by_contra! hnone
    have hdesc (k : ℕ) (hk : k ≤ K) :
        (q k).1.point.potential ρ ≤ q₀.potential ρ - (k : ℝ) * δ := by
      induction k with
      | zero =>
        change q₀.potential ρ ≤ q₀.potential ρ - (0 : ℕ) * δ
        simp
      | succ k ih =>
        have hk' := (Nat.le_succ k).trans hk
        have hstep : (q (k + 1)).1.point.potential ρ ≤ (q k).1.point.potential ρ - δ :=
          (finiteSelectivePointStep_potential hA ε (q k).1).2 (hnone k hk')
        have ih' := ih hk'
        push_cast
        linarith only [hstep, ih']
    have hlast := (q K).1.point.potential_eq_barrierExcess_add_log_gap ρ
    have hbar := (q K).1.point.barrierExcess_nonneg
    have hlog := mul_lt_mul_of_pos_left (Real.log_lt_log hε (hnone K le_rfl)) hρ
    linarith only [hdesc K le_rfl, hlast, hbar, hlog, hbudget, hK]
  obtain ⟨j, hj, hgap⟩ := hex
  let h : ∃ k, (q k).1.point.gap ≤ ε := ⟨j, hgap⟩
  exact ⟨Nat.find h, (Nat.find_min' h hgap).trans hj, Nat.find_spec h,
    fun i hi ↦ lt_of_not_ge (Nat.find_min h hi)⟩

end Ye
