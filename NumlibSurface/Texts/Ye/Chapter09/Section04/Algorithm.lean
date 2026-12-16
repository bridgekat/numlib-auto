/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.LowerEstimate

/-!
# Ye, Section 9.4.1: The exact-solve potential-reduction loop

A high scaled residual drives the potential down. A low residual
gives the KKT exit, and a small objective ratio gives the primal exit.

## Deviations from the source

* **Algorithm 9.3** (typo). The printed loop condition is the stopping test; the loop runs while
  both tests fail. See `Ye.algorithm_9_3`.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **Algorithm 9.3** of [ye1997interior]. The prescribed value of
the potential weight $n+ρ$ for relative tolerance $ε$. -/
noncomputable def indefiniteQpWeight (n : Type*) [Fintype n] (ε : ℝ) : ℝ :=
  2 * (Fintype.card n : ℝ) ^ 2 * ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) / ε

/-- The gap relative to the initial gap in **Algorithm 9.3** of [ye1997interior]. -/
noncomputable def indefiniteQpObjectiveRatio (Q : Matrix n n ℝ)
    (c x₀ x : n → ℝ) (z : ℝ) : ℝ :=
  (quadraticProgramObjective Q c x - z) / (quadraticProgramObjective Q c x₀ - z)

/-- The normalized radius-times-multiplier test in **Algorithm 9.3** of [ye1997interior]. -/
noncomputable def indefiniteQpResidualRatio (Q : Matrix n n ℝ)
    (c x : n → ℝ) (ν z μ : ℝ) : ℝ :=
  (ν / (quadraticProgramObjective Q c x - z)) * (μ * (1 / 4))

private def exactBallStep [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (c x d : n → ℝ)
    (y : m → ℝ) (ν z μ : ℝ) : Prop :=
  indefiniteQpBallStep (A * diagonal x) (indefiniteQpScaledHessian Q x)
    (indefiniteQpScaledGradient Q c x (quadraticProgramObjective Q c x - z) ν) d (1 / 4) μ y

/-- **Algorithm 9.3** of [ye1997interior]. An exact-solve run takes a ball step while the residual
ratio is at least $3/4$ and the objective ratio is at least $ε$. At the first stopping iteration
`k`, a small objective ratio returns `x k`, and a small residual returns its trial.

**Typo.** The source prints the loop condition as "while $\frac{n+\rho}{\Delta^k}\|p^k\| < 3/4$ or
$\frac{q(x^k)-z}{q(x^0)-z} < \epsilon$", which are the two stopping tests. The loop continues while
both tests fail, as the analysis of Theorems 9.26 and 9.27 requires. -/
def algorithm_9_3 [Fintype m] [DecidableEq n]
    (Q : Matrix n n ℝ) (A : Matrix m n ℝ) (c xhat : n → ℝ)
    (x d : ℕ → n → ℝ) (y : ℕ → m → ℝ) (μ : ℕ → ℝ) (ε : ℝ) (k : ℕ) : Prop :=
  let ν := indefiniteQpWeight n ε
  let z := indefiniteQpLowerEstimate Q c (x 0) xhat
  (∀ j < k,
    exactBallStep Q A c (x j) (d j) (y j) ν z (μ j) ∧
      x (j + 1) = indefiniteQpTrial (x j) (d j) ∧
      ε ≤ indefiniteQpObjectiveRatio Q c (x 0) (x j) z ∧
      3 / 4 ≤ indefiniteQpResidualRatio Q c (x j) ν z (μ j)) ∧
    (indefiniteQpObjectiveRatio Q c (x 0) (x k) z < ε ∨
      exactBallStep Q A c (x k) (d k) (y k) ν z (μ k) ∧
        indefiniteQpResidualRatio Q c (x k) ν z (μ k) < 3 / 4)

private theorem approx_of_objectiveRatio_le
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {c x₀ x : n → ℝ}
    {z ε : ℝ} (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx₀ : x₀ ∈ quadraticProgramFeasible A b) (hx : x ∈ quadraticProgramFeasible A b)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hz : z ≤ quadraticProgramMinValue Q A b c)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hgap₀ : 0 < quadraticProgramObjective Q c x₀ - z)
    (h : indefiniteQpObjectiveRatio Q c x₀ x z ≤ ε) :
    IsApproxQuadraticMinimizer Q A b c x ε := by
  have hgapLe := (div_le_iff₀ hgap₀).mp h
  obtain ⟨_, Y, _, hmax, hval⟩ := quadraticProgram_min_and_max ⟨x₀, hx₀⟩ hbd Q c
  have hmax₀ : quadraticProgramObjective Q c x₀ ≤ quadraticProgramMaxValue Q A b c :=
    hval ▸ isMaxOn_iff.mp hmax x₀ hx₀
  refine ⟨hx, hrange, (div_le_iff₀ (sub_pos.mpr hrange)).mpr ?_⟩
  nlinarith only [hgapLe, mul_nonneg (sub_nonneg.mpr hε') (sub_nonneg.mpr hz),
    mul_nonneg hε (sub_nonneg.mpr hmax₀)]

private theorem objectiveRatio_lt_of_strict_budget
    {Q : Matrix n n ℝ} {c x₀ x : n → ℝ} {ν z ε : ℝ}
    (hpos₀ : ∀ j, 0 < x₀ j) (hpos : ∀ j, 0 < x j)
    (hν : 0 < ν) (hε : 0 < ε)
    (hgap₀ : 0 < quadraticProgramObjective Q c x₀ - z)
    (hgap : 0 < quadraticProgramObjective Q c x - z)
    (hbound : ∀ j, x j ≤ ((Fintype.card n : ℝ) + 1) * x₀ j)
    (hpot : indefiniteQpPotential Q c x ν z - indefiniteQpPotential Q c x₀ ν z <
      ν * Real.log ε - (Fintype.card n : ℝ) * Real.log ((Fintype.card n : ℝ) + 1)) :
    indefiniteQpObjectiveRatio Q c x₀ x z < ε := by
  have hbarrier := indefiniteQpBarrier_lower hpos₀ hpos hbound
  simp_rw [Real.log_div (hpos₀ _).ne' (hpos _).ne'] at hbarrier
  rw [Finset.sum_sub_distrib] at hbarrier
  unfold indefiniteQpPotential at hpot
  have hlog : Real.log (quadraticProgramObjective Q c x - z) -
      Real.log (quadraticProgramObjective Q c x₀ - z) < Real.log ε := by
    by_contra! he
    nlinarith only [hbarrier, hpot, mul_nonneg hν.le (sub_nonneg.mpr he)]
  rw [← Real.log_div hgap.ne' hgap₀.ne'] at hlog
  exact (Real.log_lt_log_iff (div_pos hgap hgap₀) hε).mp hlog

/-- **Algorithm 9.3** of [ye1997interior]. An exact-solve trajectory
has a first stopping index by the stated potential budget. The
objective test returns a relative minimizer, and the residual test
returns the trial with recovered KKT multipliers. The trajectory
hypotheses describe the ball solves before testing either exit. -/
theorem algorithm_9_3_exists_terminal [Fintype m] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {b : m → ℝ}
    {c xhat : n → ℝ} {x d : ℕ → n → ℝ} {y : ℕ → m → ℝ} {μ : ℕ → ℝ} {ε : ℝ} {K : ℕ}
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx₀ : x 0 ∈ quadraticProgramFeasible A b) (hpos₀ : ∀ j, 0 < x 0 j)
    (hxhat : xhat ∈ quadraticProgramFeasible A b)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hout : quadraticProgramFeasible A b ⊆
      indefiniteQpCoordinateEllipsoid A b (x 0) (Fintype.card n)) :
    let z := indefiniteQpLowerEstimate Q c (x 0) xhat
    let ν := indefiniteQpWeight n ε
    z ≤ quadraticProgramMinValue Q A b c →
    (∀ k ≤ K, 0 < quadraticProgramObjective Q c (x k) - z) →
    (∀ k ≤ K, indefiniteQpBallStep (A * diagonal (x k)) (indefiniteQpScaledHessian Q (x k))
      (indefiniteQpScaledGradient Q c (x k) (quadraticProgramObjective Q c (x k) - z) ν)
      (d k) (1 / 4) (μ k) (y k)) →
    (∀ k < K, x (k + 1) = indefiniteQpTrial (x k) (d k)) →
    ν * (-Real.log ε) +
      (Fintype.card n : ℝ) * Real.log ((Fintype.card n : ℝ) + 1) < (K : ℝ) * (5 / 96) →
    ∃ k ≤ K, algorithm_9_3 Q A c xhat x d y μ ε k ∧
      ((indefiniteQpObjectiveRatio Q c (x 0) (x k) z < ε ∧
        IsApproxQuadraticMinimizer Q A b c (x k) ε) ∨
      (indefiniteQpResidualRatio Q c (x k) ν z (μ k) < 3 / 4 ∧
        IsApproxQuadraticKKTPoint Q A b c (indefiniteQpTrial (x k) (d k)) (y k)
          (Q *ᵥ indefiniteQpTrial (x k) (d k) + c - Aᵀ *ᵥ y k) ε)) := by
  classical
  dsimp only
  set z := indefiniteQpLowerEstimate Q c (x 0) xhat with hzdef
  set ν := indefiniteQpWeight n ε with hνdef
  intro hz hgap hstep htrial hbudget
  have hν : 0 < ν := by rw [hνdef, indefiniteQpWeight]; positivity
  let stop := fun k ↦ indefiniteQpObjectiveRatio Q c (x 0) (x k) z < ε ∨
    indefiniteQpResidualRatio Q c (x k) ν z (μ k) < 3 / 4
  have hstate (k : ℕ) (hk : k ≤ K) :
      x k ∈ quadraticProgramFeasible A b ∧ ∀ j, 0 < x k j := by
    induction k with
    | zero => exact ⟨hx₀, hpos₀⟩
    | succ k ih =>
      have hk' : k < K := Nat.lt_of_succ_le hk
      obtain ⟨hf, hp⟩ := ih hk'.le
      rw [htrial k hk']
      exact indefiniteQpTrial_feasible hf hp (by norm_num) (hstep k hk'.le).1
  have hexists : ∃ k, k ≤ K ∧ stop k := by
    by_contra! hc
    have hdec (k : ℕ) (hk : k ≤ K) :
        indefiniteQpPotential Q c (x k) ν z - indefiniteQpPotential Q c (x 0) ν z ≤
          -(k : ℝ) * (5 / 96) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < K := Nat.lt_of_succ_le hk
        have hmeasure := le_of_not_gt (fun h ↦ hc k hk'.le (Or.inr h))
        have hdrop := indefiniteQpPotential_step_le_const hQ (hstate k hk'.le).2 hν
          (hgap k hk'.le) ((htrial k hk') ▸ hgap (k + 1) hk) (hstep k hk'.le) hmeasure
        rw [← htrial k hk'] at hdrop
        have hprev := ih hk'.le
        push_cast
        linarith only [hdrop, hprev]
    obtain ⟨hf, hp⟩ := hstate K le_rfl
    have hlt := objectiveRatio_lt_of_strict_budget hpos₀ hp hν hε (hgap 0 (Nat.zero_le _))
      (hgap K le_rfl) (indefiniteQpCoordinateEllipsoid_coord_le hpos₀ (hout hf))
      (by linarith only [hdec K le_rfl, hbudget])
    exact hc K le_rfl (Or.inl hlt)
  let k := Nat.find hexists
  obtain ⟨hk, hstop⟩ := Nat.find_spec hexists
  have hbefore (j : ℕ) (hj : j < k) : ¬ stop j := fun hs ↦
    Nat.find_min hexists hj ⟨hj.le.trans hk, hs⟩
  refine ⟨k, hk, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have hjK := hj.trans_le hk
    exact ⟨hstep j hjK.le, htrial j hjK, le_of_not_gt (fun h ↦ hbefore j hj (Or.inl h)),
      le_of_not_gt (fun h ↦ hbefore j hj (Or.inr h))⟩
  · exact hstop.imp_right fun h ↦ ⟨hstep k hk, h⟩
  · obtain ⟨hf, hp⟩ := hstate k hk
    rcases hstop with hrs | hms
    · exact Or.inl ⟨hrs, approx_of_objectiveRatio_le hbd hx₀ hf hε.le hε' hz hrange
        (hgap 0 (Nat.zero_le _)) hrs.le⟩
    · refine Or.inr ⟨hms, ?_⟩
      have hsmall : μ k * (1 / 4) < (quadraticProgramObjective Q c (x k) - z) / ν := by
        let Δ := quadraticProgramObjective Q c (x k) - z
        have hΔ : 0 < Δ := hgap k hk
        change (ν / Δ) * (μ k * (1 / 4)) < 3 / 4 at hms
        apply (lt_div_iff₀ hν).mpr
        have h := (div_mul_eq_mul_div ν Δ (μ k * (1 / 4))) ▸ hms
        have hm := (div_lt_iff₀ hΔ).mp h
        nlinarith only [hm, hΔ]
      have hparam : 2 * (Fintype.card n : ℝ) ^ 2 *
          ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) ≤ ε * ν := by
        apply le_of_eq
        rw [hνdef, indefiniteQpWeight]
        field_simp
      exact theorem_9_27 hbd hf hp hx₀ hxhat hν hε (by norm_num) hrange hparam
        (hgap k hk) (hstep k hk) hsmall

end Ye
