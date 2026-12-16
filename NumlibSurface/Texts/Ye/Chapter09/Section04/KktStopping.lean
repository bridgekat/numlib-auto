/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.Descent

/-!
# Ye, Section 9.4.2: The small-residual KKT stopping test

The scaled residual gives positivity of the reconstructed dual slack.
The Euclidean bound on its sum gives an explicit complementarity gap.
-/

open Matrix Set WithLp
open scoped RealInnerProductSpace

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **Equation (9.42)** of [ye1997interior]. The quadratic lower estimate
extrapolates the inner-ball improvement by the square of the dimension. -/
noncomputable def indefiniteQpLowerEstimate (Q : Matrix n n ℝ) (c x₀ xhat : n → ℝ) : ℝ :=
  quadraticProgramObjective Q c x₀ - (Fintype.card n : ℝ) ^ 2 *
    (quadraticProgramObjective Q c x₀ - quadraticProgramObjective Q c xhat)

private theorem indefiniteQp_gap_le_range_sq [Nonempty n] {Q : Matrix n n ℝ}
    {A : Matrix m n ℝ} {b : m → ℝ} {c x x₀ xhat : n → ℝ}
    (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx : x ∈ quadraticProgramFeasible A b) (hx₀ : x₀ ∈ quadraticProgramFeasible A b)
    (hxhat : xhat ∈ quadraticProgramFeasible A b) :
    quadraticProgramObjective Q c x - indefiniteQpLowerEstimate Q c x₀ xhat ≤
      (Fintype.card n : ℝ) ^ 2 *
        (quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c) := by
  obtain ⟨⟨_, _, hmin, hminVal⟩, _, _, hmax, hmaxVal⟩ :=
    quadraticProgram_min_and_max ⟨x, hx⟩ hbd Q c
  have h₁ : quadraticProgramObjective Q c x ≤ quadraticProgramMaxValue Q A b c :=
    hmaxVal ▸ isMaxOn_iff.mp hmax x hx
  have h₂ : quadraticProgramObjective Q c x₀ ≤ quadraticProgramMaxValue Q A b c :=
    hmaxVal ▸ isMaxOn_iff.mp hmax x₀ hx₀
  have h₃ : quadraticProgramMinValue Q A b c ≤ quadraticProgramObjective Q c xhat :=
    hminVal ▸ isMinOn_iff.mp hmin xhat hxhat
  have hdim : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  unfold indefiniteQpLowerEstimate
  have hdim₂ : 0 ≤ (Fintype.card n : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith only [h₁, mul_nonneg hdim₂ (sub_nonneg.mpr h₂),
    mul_nonneg (sq_nonneg (Fintype.card n : ℝ)) (sub_nonneg.mpr h₃)]

private theorem dotProduct_le_sqrt_card_mul_norm (u : n → ℝ) :
    (∑ j, u j) ≤ Real.sqrt (Fintype.card n : ℝ) * ‖(toLp 2 u : EuclideanSpace ℝ n)‖ := by
  let e : n → ℝ := 1
  have he : ‖(toLp 2 e : EuclideanSpace ℝ n)‖ = Real.sqrt (Fintype.card n : ℝ) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [← dotProduct_self_eq_norm_sq, Real.sq_sqrt (by positivity)]
    simp [e, dotProduct]
  have h := abs_real_inner_le_norm (toLp 2 e : EuclideanSpace ℝ n) (toLp 2 u)
  rw [he, EuclideanSpace.inner_toLp_toLp, star_trivial] at h
  simpa only [e, dotProduct, Pi.one_apply, mul_one] using (le_abs_self _).trans h

/-- **Theorem 9.27** and **§9.4.3**, case (A), of [ye1997interior].
For any ball-feasible trial, a small actual stationarity residual gives
positive slack and the relative KKT guarantee. The multiplier conditions
are needed only to verify the residual for an exact ball solution. -/
theorem indefiniteQpTrial_approxKKT_of_residual_lt [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {c x d : n → ℝ} {y : m → ℝ}
    {ν α ε z R : ℝ} (hx : x ∈ quadraticProgramFeasible A b) (hpos : ∀ j, 0 < x j)
    (hν : 0 < ν) (hε : 0 < ε) (hα : α < 1) (hR : 0 < R)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hparam : 2 * R * ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) ≤ ε * ν)
    (hΔ : 0 < quadraticProgramObjective Q c x - z)
    (hΔle : quadraticProgramObjective Q c x - z ≤
      R * (quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c))
    (hd : d ∈ indefiniteQpScaledFeasible (A * diagonal x) α)
    (hsmall : let Δ := quadraticProgramObjective Q c x - z
      ‖(toLp 2 (indefiniteQpScaledHessian Q x *ᵥ d + indefiniteQpScaledGradient Q c x Δ ν -
        (A * diagonal x)ᵀ *ᵥ y) : EuclideanSpace ℝ n)‖ < Δ / ν) :
    let s := Q *ᵥ indefiniteQpTrial x d + c - Aᵀ *ᵥ y
    (∀ j, 0 < s j) ∧ IsApproxQuadraticKKTPoint Q A b c (indefiniteQpTrial x d) y s ε := by
  let Δ := quadraticProgramObjective Q c x - z
  let e : n → ℝ := 1
  let x' := indefiniteQpTrial x d
  let s := Q *ᵥ x' + c - Aᵀ *ᵥ y
  let r := (ν / Δ) • (diagonal x *ᵥ s) - e
  let p := indefiniteQpScaledHessian Q x *ᵥ d +
    indefiniteQpScaledGradient Q c x Δ ν - (A * diagonal x)ᵀ *ᵥ y
  let N : ℝ := Fintype.card n
  have hΔ₀ : 0 < Δ := hΔ
  have hx' := indefiniteQpTrial_feasible hx hpos hα hd
  have he : p = diagonal x *ᵥ s - (Δ / ν) • e :=
    indefiniteQp_scaledResidual_eq Q A c x d y Δ ν
  have hscale : (ν / Δ) * (Δ / ν) = 1 := by field_simp [hΔ₀.ne', hν.ne']
  have hr : r = (ν / Δ) • p := by
    rw [he, smul_sub, smul_smul, hscale, one_smul]
  have hrnorm : ‖(toLp 2 r : EuclideanSpace ℝ n)‖ < 1 := by
    rw [hr, toLp_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hν.le hΔ₀.le)]
    calc
      _ < (ν / Δ) * (Δ / ν) := mul_lt_mul_of_pos_left hsmall (div_pos hν hΔ₀)
      _ = _ := hscale
  have hrcoord (j : n) : r j = (ν / Δ) * (x j * s j) - 1 := by
    simp [r, e, mulVec_diagonal]
  have hs (j : n) : 0 < s j := by
    have ha : |r j| < 1 := (PiLp.norm_apply_le (toLp 2 r) j).trans_lt hrnorm
    have hh : 0 < (ν / Δ) * (x j * s j) := by
      have h := (abs_lt.mp ha).1
      rw [hrcoord] at h
      linarith only [h]
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hh (div_pos hν hΔ₀).le) (hpos j).le
  have hdual : QuadraticProgramDualFeasible Q A c x' y s := by
    refine ⟨?_, fun j ↦ (hx'.2 j).le, fun j ↦ (hs j).le⟩
    change Aᵀ *ᵥ y + (Q *ᵥ x' + c - Aᵀ *ᵥ y) = Q *ᵥ x' + c
    abel
  have hrsum : (∑ j, r j) = (ν / Δ) * (x ⬝ᵥ s) - N := by
    simp [hrcoord, dotProduct, N, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum : (ν / Δ) * (x ⬝ᵥ s) ≤ N + Real.sqrt N := by
    have h := dotProduct_le_sqrt_card_mul_norm r
    rw [hrsum] at h
    have hle := mul_le_mul_of_nonneg_left hrnorm.le (Real.sqrt_nonneg N)
    change (ν / Δ) * (x ⬝ᵥ s) - N ≤
      Real.sqrt N * ‖(toLp 2 r : EuclideanSpace ℝ n)‖ at h
    linarith only [h, hle]
  have hsumn : x ⬝ᵥ s ≤ (Δ / ν) * (N + Real.sqrt N) := by
    have h := mul_le_mul_of_nonneg_left hsum (div_nonneg hΔ₀.le hν.le)
    rw [← mul_assoc, mul_comm (Δ / ν) (ν / Δ), hscale, one_mul] at h
    exact h
  have hx's : x' ⬝ᵥ s ≤ 2 * (x ⬝ᵥ s) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcoord : x' j = x j * (1 + d j) := by
      simp [x', indefiniteQpTrial, mulVec_diagonal]
      ring
    rw [hcoord]
    have hdu : d j ≤ α := (le_abs_self _).trans
      ((PiLp.norm_apply_le (toLp 2 d) j).trans hd.2)
    calc
      _ = (1 + d j) * (x j * s j) := by ring
      _ ≤ 2 * (x j * s j) := mul_le_mul_of_nonneg_right
        (by linarith only [hdu, hα]) (mul_nonneg (hpos j).le (hs j).le)
  have hrange' : 0 < quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c :=
    sub_pos.mpr hrange
  refine ⟨hs, hx'.1, hdual, hrange, (div_le_iff₀ hrange').mpr ?_⟩
  have hbound : 2 * (N + Real.sqrt N) / ν ≤ ε / R := by
    apply (le_div_iff₀ hR).mpr
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hν).mpr (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hparam)
  calc
    _ ≤ 2 * (x ⬝ᵥ s) := hx's
    _ ≤ 2 * ((Δ / ν) * (N + Real.sqrt N)) := mul_le_mul_of_nonneg_left hsumn (by norm_num)
    _ = Δ * (2 * (N + Real.sqrt N) / ν) := by ring
    _ ≤ Δ * (ε / R) := mul_le_mul_of_nonneg_left hbound hΔ₀.le
    _ ≤ (R * _) * (ε / R) :=
      mul_le_mul_of_nonneg_right hΔle (div_nonneg hε.le hR.le)
    _ = _ := by field_simp [hR.ne']

/-- **Theorem 9.27** of [ye1997interior]. When the normalized scaled
residual is below one, the scaled trial and the recovered dual slack
form an $ε$-KKT point. The dimension-dependent weight and lower estimate
are the ones of §9.4.2. -/
theorem theorem_9_27 [Fintype m] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {c x x₀ xhat d : n → ℝ} {y : m → ℝ}
    {ν α ε μ : ℝ} (hbd : Bornology.IsBounded (quadraticProgramFeasible A b))
    (hx : x ∈ quadraticProgramFeasible A b) (hpos : ∀ j, 0 < x j)
    (hx₀ : x₀ ∈ quadraticProgramFeasible A b) (hxhat : xhat ∈ quadraticProgramFeasible A b)
    (hν : 0 < ν) (hε : 0 < ε) (hα : α < 1)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hparam : 2 * (Fintype.card n : ℝ) ^ 2 *
        ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) ≤ ε * ν)
    (hΔ : 0 < quadraticProgramObjective Q c x - indefiniteQpLowerEstimate Q c x₀ xhat)
    (hstep : indefiniteQpBallStep (A * diagonal x) (indefiniteQpScaledHessian Q x)
      (indefiniteQpScaledGradient Q c x
        (quadraticProgramObjective Q c x - indefiniteQpLowerEstimate Q c x₀ xhat) ν) d α μ y)
    (hsmall : μ * α <
      (quadraticProgramObjective Q c x - indefiniteQpLowerEstimate Q c x₀ xhat) / ν) :
    IsApproxQuadraticKKTPoint Q A b c (indefiniteQpTrial x d) y
      (Q *ᵥ indefiniteQpTrial x d + c - Aᵀ *ᵥ y) ε := by
  have hΔle := indefiniteQp_gap_le_range_sq (Q := Q) (c := c) hbd hx hx₀ hxhat
  have hR : 0 < (Fintype.card n : ℝ) ^ 2 := by positivity
  refine (indefiniteQpTrial_approxKKT_of_residual_lt (y := y) hx hpos hν hε hα hR hrange
    hparam hΔ hΔle hstep.1 ?_).2
  dsimp only
  rw [indefiniteQpBallStep_residual_norm hstep]
  exact hsmall

end Ye
