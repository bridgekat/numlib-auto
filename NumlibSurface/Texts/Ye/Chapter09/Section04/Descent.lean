/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section01.Proximity
import NumlibSurface.Texts.Ye.Chapter09.Section04.Approximation
import NumlibSurface.Texts.Ye.Chapter09.Section04.BallStep

/-!
# Ye, Section 9.4.1: Potential decrease for the indefinite quadratic step

The log barrier remainder and the shifted multiplier bound yield the
fixed potential decrease used in Theorem 9.26.
-/

open Matrix Set WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **§9.4.1** of [ye1997interior]. The full trial adds the scaled
coordinate step multiplied by the diagonal of the current point. -/
def indefiniteQpTrial [DecidableEq n] (x d : n → ℝ) : n → ℝ :=
  x + diagonal x *ᵥ d

private theorem indefiniteQpTrial_apply [DecidableEq n] (x d : n → ℝ) (j : n) :
    indefiniteQpTrial x d j = x j * (1 + d j) := by
  simp [indefiniteQpTrial, mulVec_diagonal]
  ring

/-- **Equation (9.35)** of [ye1997interior]. A scaled feasible displacement
of radius below one preserves the equality constraints and strict positivity. -/
theorem indefiniteQpTrial_feasible [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x d : n → ℝ} {α : ℝ} (hx : x ∈ quadraticProgramFeasible A b)
    (hpos : ∀ j, 0 < x j) (hα : α < 1)
    (hd : d ∈ indefiniteQpScaledFeasible (A * diagonal x) α) :
    indefiniteQpTrial x d ∈ quadraticProgramFeasible A b ∧
      ∀ j, 0 < indefiniteQpTrial x d j := by
  have heq : A *ᵥ indefiniteQpTrial x d = b := by
    rw [indefiniteQpTrial, mulVec_add, hx.1, mulVec_mulVec, hd.1, add_zero]
  have hp (j : n) : 0 < indefiniteQpTrial x d j := by
    rw [indefiniteQpTrial_apply]
    have hj : |d j| ≤ α := (PiLp.norm_apply_le (toLp 2 d) j).trans hd.2
    exact mul_pos (hpos j) (by linarith only [hα, (abs_le.mp hj).1])
  exact ⟨⟨heq, fun j ↦ (hp j).le⟩, hp⟩

/-- **Equations (9.35) and (9.43)** of [ye1997interior]. The scaled
quadratic model equals the trial objective change minus its linear barrier term. -/
theorem indefiniteQpScaledObjective_eq [DecidableEq n] (Q : Matrix n n ℝ)
    (hQ : Q.IsSymm) (c x d : n → ℝ) (Δ ν : ℝ) :
    quadraticProgramObjective (indefiniteQpScaledHessian Q x)
        (indefiniteQpScaledGradient Q c x Δ ν) d =
      quadraticProgramObjective Q c (indefiniteQpTrial x d) -
        quadraticProgramObjective Q c x - Δ / ν * ∑ j, d j := by
  let D := diagonal x
  let u := D *ᵥ d
  let H := toEuclideanCLM (n := n) (𝕜 := ℝ) Q
  have hs : (H : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hQ)
  have he := Subproblem.quadModel_add (g := toLp 2 c) hs (toLp 2 x) (toLp 2 u)
  simp only [← toLp_add, H, euclideanQuadModel_eq_quadraticProgramObjective] at he
  simp only [toEuclideanCLM_toLp, ← toLp_add, EuclideanSpace.inner_toLp_toLp, star_trivial] at he
  have hD : Dᵀ = D := diagonal_transpose x
  have hdot (a b : n → ℝ) : a ⬝ᵥ (D *ᵥ b) = (D *ᵥ a) ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hD]
  have hquad : d ⬝ᵥ ((D * Q * D) *ᵥ d) = u ⬝ᵥ (Q *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hdot]
  have hlin : (D *ᵥ (Q *ᵥ x + c)) ⬝ᵥ d = u ⬝ᵥ (c + Q *ᵥ x) := by
    rw [dotProduct_comm, hdot, add_comm (Q *ᵥ x) c]
  have hone : (1 : n → ℝ) ⬝ᵥ d = ∑ j, d j := by simp [dotProduct]
  change quadraticProgramObjective (D * Q * D) (D *ᵥ (Q *ᵥ x + c) - (Δ / ν) • 1) d = _
  rw [show indefiniteQpTrial x d = x + u from rfl, he]
  simp only [quadraticProgramObjective, hquad, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    hlin, hone, dotProduct_comm (Q *ᵥ u) u]
  ring

/-- **Equation (9.35)** of [ye1997interior]. On a scaled ball of radius
below one, the potential change is at most the scaled quadratic model
plus the logarithmic barrier remainder. -/
theorem indefiniteQpPotential_trial_le [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    {c x d : n → ℝ} {ν z α : ℝ} (hx : ∀ j, 0 < x j)
    (hν : 0 < ν) (hgap : 0 < quadraticProgramObjective Q c x - z)
    (hgap' : 0 < quadraticProgramObjective Q c (indefiniteQpTrial x d) - z)
    (hα : α < 1) (hd : ‖(toLp 2 d : EuclideanSpace ℝ n)‖ ≤ α) :
    let Δ := quadraticProgramObjective Q c x - z
    indefiniteQpPotential Q c (indefiniteQpTrial x d) ν z - indefiniteQpPotential Q c x ν z ≤
      (ν / Δ) * quadraticProgramObjective (indefiniteQpScaledHessian Q x)
        (indefiniteQpScaledGradient Q c x Δ ν) d + α ^ 2 / (2 * (1 - α)) := by
  let Δ := quadraticProgramObjective Q c x - z
  let Δ' := quadraticProgramObjective Q c (indefiniteQpTrial x d) - z
  have hα₀ : 0 ≤ α := (norm_nonneg _).trans hd
  have hdcoord (j : n) : |d j| ≤ α := (PiLp.norm_apply_le (toLp 2 d) j).trans hd
  have hj (j : n) : 0 < 1 + d j := by linarith only [(abs_le.mp (hdcoord j)).1, hα]
  have hlog (j : n) :
      Real.log (indefiniteQpTrial x d j) = Real.log (x j) + Real.log (1 + d j) := by
    rw [indefiniteQpTrial_apply, Real.log_mul (hx j).ne' (hj j).ne']
  have hpi : ‖d‖ ≤ α := (pi_norm_le_iff_of_nonneg hα₀).mpr hdcoord
  have hs := (lemma_3_1 d (hpi.trans_lt hα)).1
  have hrem : ‖(toLp 2 d : EuclideanSpace ℝ n)‖ ^ 2 / (2 * (1 - ‖d‖)) ≤
      α ^ 2 / (2 * (1 - α)) := by
    apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hd _)
    · positivity
    · linarith only [hpi]
  have hΔ₀ : 0 < Δ := hgap
  have hΔ₁ : 0 < Δ' := hgap'
  have hΔ : Real.log Δ' - Real.log Δ ≤ (Δ' - Δ) / Δ := by
    calc
      _ = Real.log (Δ' / Δ) := (Real.log_div hΔ₁.ne' hΔ₀.ne').symm
      _ ≤ Δ' / Δ - 1 := Real.log_le_sub_one_of_pos (div_pos hΔ₁ hΔ₀)
      _ = _ := by
        have hq := (sub_div Δ' Δ Δ).symm
        rwa [div_self hΔ₀.ne'] at hq
  have hmodel := indefiniteQpScaledObjective_eq Q hQ c x d Δ ν
  have hcancel : (ν / Δ) * (Δ / ν) = 1 := by field_simp [hΔ₀.ne', hν.ne']
  have hmul : ν * (Real.log Δ' - Real.log Δ) ≤ (ν / Δ) *
      (quadraticProgramObjective Q c (indefiniteQpTrial x d) -
        quadraticProgramObjective Q c x) := by
    calc
      _ ≤ ν * ((Δ' - Δ) / Δ) := mul_le_mul_of_nonneg_left hΔ hν.le
      _ = _ := by dsimp [Δ, Δ']; ring
  simp only [indefiniteQpPotential, hlog, Finset.sum_add_distrib]
  change ν * Real.log Δ' - (_ + _) - (ν * Real.log Δ - _) ≤
    (ν / Δ) * quadraticProgramObjective (indefiniteQpScaledHessian Q x)
      (indefiniteQpScaledGradient Q c x Δ ν) d + α ^ 2 / (2 * (1 - α))
  rw [hmodel, mul_sub, ← mul_assoc (ν / Δ) (Δ / ν), hcancel, one_mul]
  linarith only [hs, hrem, hmul]

/-- **Equation (9.41)** of [ye1997interior]. A successful ball step gives
an explicit bound on the potential change in terms of its residual norm. -/
theorem indefiniteQpPotential_step_le [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {c x d : n → ℝ}
    {ν z α μ : ℝ} {y : m → ℝ} (hx : ∀ j, 0 < x j)
    (hν : 0 < ν) (hgap : 0 < quadraticProgramObjective Q c x - z)
    (hgap' : 0 < quadraticProgramObjective Q c (indefiniteQpTrial x d) - z)
    (hα : α < 1)
    (hstep : indefiniteQpBallStep (A * diagonal x) (indefiniteQpScaledHessian Q x)
      (indefiniteQpScaledGradient Q c x (quadraticProgramObjective Q c x - z) ν)
      d α μ y) :
    indefiniteQpPotential Q c (indefiniteQpTrial x d) ν z - indefiniteQpPotential Q c x ν z ≤
      -(α / 2) * (ν / (quadraticProgramObjective Q c x - z)) * (μ * α) +
        α ^ 2 / (2 * (1 - α)) := by
  have h := indefiniteQpPotential_trial_le hQ hx hν hgap hgap' hα hstep.1.2
  have hm := indefiniteQpBallStep_model_le hstep
  have hμ := mul_le_mul_of_nonneg_left hm (div_nonneg hν.le hgap.le)
  calc
    _ ≤ _ := h
    _ ≤ (ν / (quadraticProgramObjective Q c x - z)) * (- μ * α ^ 2 / 2) +
          α ^ 2 / (2 * (1 - α)) := add_le_add hμ (le_refl _)
    _ = _ := by ring

/-- At radius $1/4$, a normalized residual at least $3/4$ makes the
potential decrease by at least $5/96$, as used in Theorem 9.26. -/
theorem indefiniteQpPotential_step_le_const [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {c x d : n → ℝ}
    {ν z μ : ℝ} {y : m → ℝ} (hx : ∀ j, 0 < x j)
    (hν : 0 < ν) (hgap : 0 < quadraticProgramObjective Q c x - z)
    (hgap' : 0 < quadraticProgramObjective Q c (indefiniteQpTrial x d) - z)
    (hstep : indefiniteQpBallStep (A * diagonal x) (indefiniteQpScaledHessian Q x)
      (indefiniteQpScaledGradient Q c x (quadraticProgramObjective Q c x - z) ν)
      d (1 / 4) μ y)
    (hmeasure : 3 / 4 ≤ (ν / (quadraticProgramObjective Q c x - z)) * (μ * (1 / 4))) :
    indefiniteQpPotential Q c (indefiniteQpTrial x d) ν z - indefiniteQpPotential Q c x ν z ≤
      -(5 / 96) := by
  have h := indefiniteQpPotential_step_le hQ hx hν hgap hgap' (by norm_num) hstep
  norm_num at h
  linarith only [h, hmeasure]

/-- **Theorem 9.26** of [ye1997interior]. If every step of a finite run
has the stated minimum normalized residual, the final point is an
$ε$-minimizer once the accumulated decrease reaches the potential budget.
The initial coordinate bound is the one obtained from the outer ellipsoid. -/
theorem theorem_9_26 [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x d : ℕ → n → ℝ} {y : ℕ → m → ℝ} {μ : ℕ → ℝ} {ν z ε : ℝ} {K : ℕ}
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx₀ : x 0 ∈ quadraticProgramFeasible A b) (hpos₀ : ∀ j, 0 < x 0 j)
    (hν : 0 < ν) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hz : z ≤ quadraticProgramMinValue Q A b c)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hgap : ∀ k ≤ K, 0 < quadraticProgramObjective Q c (x k) - z)
    (houter : ∀ w ∈ quadraticProgramFeasible A b,
      ∀ j, w j ≤ ((Fintype.card n : ℝ) + 1) * x 0 j)
    (htrial : ∀ k < K, x (k + 1) = indefiniteQpTrial (x k) (d k))
    (hstep : ∀ k < K, indefiniteQpBallStep (A * diagonal (x k))
      (indefiniteQpScaledHessian Q (x k))
      (indefiniteQpScaledGradient Q c (x k) (quadraticProgramObjective Q c (x k) - z) ν)
      (d k) (1 / 4) (μ k) (y k))
    (hmeasure : ∀ k < K,
      3 / 4 ≤ (ν / (quadraticProgramObjective Q c (x k) - z)) * (μ k * (1 / 4)))
    (hbudget : ν * (-Real.log ε) + (Fintype.card n : ℝ) * Real.log ((Fintype.card n : ℝ) + 1) ≤
      (K : ℝ) * (5 / 96)) :
    IsApproxQuadraticMinimizer Q A b c (x K) ε := by
  have hstate (k : ℕ) (hk : k ≤ K) :
      x k ∈ quadraticProgramFeasible A b ∧ (∀ j, 0 < x k j) ∧
      indefiniteQpPotential Q c (x k) ν z - indefiniteQpPotential Q c (x 0) ν z ≤
        -(k : ℝ) * (5 / 96) := by
    induction k with
    | zero => exact ⟨hx₀, hpos₀, by simp⟩
    | succ k ih =>
      have hlt : k < K := Nat.lt_of_succ_le hk
      obtain ⟨hf, hp, hdec⟩ := ih hlt.le
      have hs := hstep k hlt
      have hnew := indefiniteQpTrial_feasible hf hp (by norm_num) hs.1
      have hdrop := indefiniteQpPotential_step_le_const hQ hp hν (hgap k hlt.le)
        ((htrial k hlt) ▸ hgap (k + 1) hk) hs (hmeasure k hlt)
      rw [← htrial k hlt] at hnew hdrop
      refine ⟨hnew.1, hnew.2, ?_⟩
      push_cast
      linarith only [hdec, hdrop]
  obtain ⟨hxK, hposK, hpotK⟩ := hstate K le_rfl
  refine indefiniteQpPotential_barrierBudget hbd hx₀ hxK hpos₀ hposK hν hε hε' hz hrange
    (hgap 0 (Nat.zero_le _)) (hgap K le_rfl) (houter _ hxK) ?_
  linarith only [hbudget, hpotK]

end Ye
