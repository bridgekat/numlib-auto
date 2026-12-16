/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section04.Algorithm

/-!
# Ye, Section 9.4.3: Bounds for the approximate ball solve

The exact solution bounds the multiplier search interval. An approximate
shift can certify KKT directly or yield a sufficient model decrease.

## Deviations from the source

* **Equation (9.44)** (typo). The printed tolerance lacks the factor $\epsilon$. See
  `Ye.indefiniteQpWeight_shiftAllowance_eq`.
-/

open Matrix Set WithLp
open scoped RealInnerProductSpace

namespace Ye

variable {m n : Type*} [Fintype n]

/-- **Equation (9.43)** of [ye1997interior]. The shift upper factor
multiplies the current primal objective gap. -/
noncomputable def indefiniteQpBallShiftUpperFactor (n : Type*) [Fintype n] (ε α : ℝ) : ℝ :=
  let N : ℝ := Fintype.card n
  2 / α ^ 2 + ε / (α * N * Real.sqrt N * (N + Real.sqrt N))

private theorem sum_le_sqrt_card_mul_norm (u : n → ℝ) :
    (∑ j, u j) ≤ Real.sqrt (Fintype.card n : ℝ) * ‖(toLp 2 u : EuclideanSpace ℝ n)‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun _ ↦ (1 : ℝ))
  apply le_of_sq_le_sq (b := Real.sqrt (Fintype.card n : ℝ) *
    ‖(toLp 2 u : EuclideanSpace ℝ n)‖)
  · rw [mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
    simpa only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.norm_eq_abs, sq_abs, mul_comm] using h
  · positivity

private theorem multiplier_le_of_objective_lower [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {c x d : n → ℝ} {y : m → ℝ}
    {ν z α μ : ℝ} (hν : 0 < ν) (hα : 0 < α) (hΔ : 0 ≤ quadraticProgramObjective Q c x - z)
    (hz : z ≤ quadraticProgramObjective Q c (indefiniteQpTrial x d))
    (hstep : indefiniteQpBallStep (A * diagonal x) (indefiniteQpScaledHessian Q x)
      (indefiniteQpScaledGradient Q c x (quadraticProgramObjective Q c x - z) ν) d α μ y) :
    μ ≤ (2 / α ^ 2 + 2 * Real.sqrt (Fintype.card n : ℝ) / (ν * α)) *
      (quadraticProgramObjective Q c x - z) := by
  let Δ := quadraticProgramObjective Q c x - z
  let N : ℝ := Fintype.card n
  have hmodel := indefiniteQpBallStep_model_le hstep
  rw [indefiniteQpScaledObjective_eq Q hQ] at hmodel
  have hsum := (sum_le_sqrt_card_mul_norm d).trans
    (mul_le_mul_of_nonneg_left hstep.1.2 (Real.sqrt_nonneg N))
  have hscaled := mul_le_mul_of_nonneg_left hsum (div_nonneg hΔ hν.le)
  change (Δ / ν) * (∑ j, d j) ≤ (Δ / ν) * (Real.sqrt N * α) at hscaled
  have hc : μ * α ^ 2 / 2 ≤ Δ + (Δ / ν) * (Real.sqrt N * α) := by
    dsimp [Δ] at ⊢ hscaled
    linarith only [hmodel, hscaled, hz]
  calc
    _ = (μ * α ^ 2 / 2) * (2 / α ^ 2) := by field_simp
    _ ≤ (Δ + (Δ / ν) * (Real.sqrt N * α)) * (2 / α ^ 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp [hα.ne', hν.ne']; ring

/-- **Equation (9.43)** of [ye1997interior]. The potential weight gives
the dimension-dependent upper bound for the exact shift. -/
theorem indefiniteQpBallStep_multiplier_le [Fintype m] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {c x d : n → ℝ} {y : m → ℝ}
    {ε z α μ : ℝ} (hε : 0 < ε) (hα : 0 < α) (hΔ : 0 ≤ quadraticProgramObjective Q c x - z)
    (hz : z ≤ quadraticProgramObjective Q c (indefiniteQpTrial x d))
    (hstep : indefiniteQpBallStep (A * diagonal x) (indefiniteQpScaledHessian Q x)
      (indefiniteQpScaledGradient Q c x (quadraticProgramObjective Q c x - z)
        (indefiniteQpWeight n ε)) d α μ y) :
    μ ≤ indefiniteQpBallShiftUpperFactor n ε α * (quadraticProgramObjective Q c x - z) := by
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by positivity
  have hS : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hν : 0 < indefiniteQpWeight n ε := by unfold indefiniteQpWeight; positivity
  have h := multiplier_le_of_objective_lower hQ hν hα hΔ hz hstep
  have he : 2 * Real.sqrt N / (indefiniteQpWeight n ε * α) =
      ε / (α * N * Real.sqrt N * (N + Real.sqrt N)) := by
    change 2 * Real.sqrt N / ((2 * N ^ 2 * (N + Real.sqrt N) / ε) * α) = _
    field_simp [hN.ne', hS.ne', hα.ne', hε.ne', (add_pos hN hS).ne']
    nlinarith only [Real.sq_sqrt hN.le]
  rw [show (Fintype.card n : ℝ) = N from rfl, he] at h
  exact h

/-- **Equation (9.43)** of [ye1997interior]. The upper factor is at most
$34$ at radius $1/4$ and tolerance at most one. -/
theorem indefiniteQpBallShiftUpperFactor_le_34 [Nonempty n] {ε : ℝ} (hε : ε ≤ 1) :
    indefiniteQpBallShiftUpperFactor n ε (1 / 4) ≤ 34 := by
  let N : ℝ := Fintype.card n
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ Fintype.card n
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := n))
  have hS : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN
  have hNS : 1 ≤ N * Real.sqrt N := by
    simpa using mul_le_mul hN hS zero_le_one (zero_le_one.trans hN)
  have hsum : 2 ≤ N + Real.sqrt N := by linarith only [hN, hS]
  have hd : 2 ≤ N * Real.sqrt N * (N + Real.sqrt N) := by
    simpa using mul_le_mul hNS hsum (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hNS)
  have hden : 0 < (1 / 4 : ℝ) * N * Real.sqrt N * (N + Real.sqrt N) := by positivity
  have hdiv : ε / ((1 / 4 : ℝ) * N * Real.sqrt N * (N + Real.sqrt N)) ≤ 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hε, hd]
  change 2 / (1 / 4 : ℝ) ^ 2 + ε / ((1 / 4 : ℝ) * N * Real.sqrt N * (N + Real.sqrt N)) ≤ 34
  norm_num
  linarith only [hdiv]

/-- **§9.4.3**, case (A), of [ye1997interior]. A feasible right-shifted
solve satisfying the corrected allowance in Equation (9.44) yields
a relative KKT point. -/
theorem indefiniteQpApproxTrial_approxKKT [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {c x d : n → ℝ} {y : m → ℝ}
    {ν ε z R μstar μ : ℝ} (hx : x ∈ quadraticProgramFeasible A b) (hpos : ∀ j, 0 < x j)
    (hν : 0 < ν) (hε : 0 < ε) (hR : 0 < R) (hmu : 0 ≤ μstar) (hshift : μstar ≤ μ)
    (hrange : quadraticProgramMinValue Q A b c < quadraticProgramMaxValue Q A b c)
    (hparam : 2 * R * ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) ≤ ε * ν)
    (hd : d ∈ indefiniteQpScaledFeasible (A * diagonal x) (1 / 4)) :
    let Δ := quadraticProgramObjective Q c x - z
    0 < Δ → Δ ≤ R * (quadraticProgramMaxValue Q A b c - quadraticProgramMinValue Q A b c) →
    μstar * (1 / 4) < 3 * Δ / (4 * ν) →
    μ - μstar ≤ Δ / ν →
    (indefiniteQpScaledHessian Q x + μ • (1 : Matrix n n ℝ)) *ᵥ d -
      (A * diagonal x)ᵀ *ᵥ y = -indefiniteQpScaledGradient Q c x Δ ν →
    let s := Q *ᵥ indefiniteQpTrial x d + c - Aᵀ *ᵥ y
    (∀ j, 0 < s j) ∧ IsApproxQuadraticKKTPoint Q A b c (indefiniteQpTrial x d) y s ε := by
  dsimp only
  set Δ := quadraticProgramObjective Q c x - z
  intro hΔ hΔle hsmall hallow hstat
  have hμ : 0 ≤ μ := hmu.trans hshift
  refine indefiniteQpTrial_approxKKT_of_residual_lt hx hpos hν hε (by norm_num) hR
    hrange hparam hΔ hΔle hd ?_
  dsimp only
  have hres :
      indefiniteQpScaledHessian Q x *ᵥ d + indefiniteQpScaledGradient Q c x Δ ν -
        (A * diagonal x)ᵀ *ᵥ y = -μ • d := by
    rw [add_mulVec, smul_mulVec, one_mulVec] at hstat
    have hh := congrArg (fun u : n → ℝ ↦ u + indefiniteQpScaledGradient Q c x Δ ν) hstat
    simp only [neg_add_cancel] at hh
    rw [neg_smul]
    conv_lhs =>
      rw [show indefiniteQpScaledHessian Q x *ᵥ d + indefiniteQpScaledGradient Q c x Δ ν -
        (A * diagonal x)ᵀ *ᵥ y =
        (indefiniteQpScaledHessian Q x *ᵥ d + μ • d - (A * diagonal x)ᵀ *ᵥ y +
          indefiniteQpScaledGradient Q c x Δ ν) - μ • d by abel, hh, zero_sub]
  rw [hres, toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hμ]
  have he : 3 * Δ / (4 * ν) = (3 / 4) * (Δ / ν) := by ring
  rw [he] at hsmall
  exact (mul_le_mul_of_nonneg_left hd.2 hμ).trans_lt (by linarith only [hsmall, hallow])

/-- **Equation (9.45)** of [ye1997interior]. A feasible trial within
the allowed model error still decreases the potential by at least $2/96$. -/
theorem indefiniteQpPotential_approxStep_le [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {A : Matrix m n ℝ} {c x dstar d : n → ℝ}
    {y : m → ℝ} {ν z μ : ℝ} (hpos : ∀ j, 0 < x j) (hν : 0 < ν)
    (hgap : 0 < quadraticProgramObjective Q c x - z)
    (hgap' : 0 < quadraticProgramObjective Q c (indefiniteQpTrial x d) - z) :
    let Δ := quadraticProgramObjective Q c x - z
    let H := indefiniteQpScaledHessian Q x
    let g := indefiniteQpScaledGradient Q c x Δ ν
    indefiniteQpBallStep (A * diagonal x) H g dstar (1 / 4) μ y →
    3 / 4 ≤ (ν / Δ) * (μ * (1 / 4)) →
    d ∈ indefiniteQpScaledFeasible (A * diagonal x) (1 / 4) →
    quadraticProgramObjective H g d - quadraticProgramObjective H g dstar ≤
      (1 / 4 : ℝ) ^ 2 * μ / 6 →
    indefiniteQpPotential Q c (indefiniteQpTrial x d) ν z -
      indefiniteQpPotential Q c x ν z ≤ -(2 / 96) := by
  dsimp only
  set Δ := quadraticProgramObjective Q c x - z
  set H := indefiniteQpScaledHessian Q x
  set g := indefiniteQpScaledGradient Q c x Δ ν
  intro hstep hmeasure hd herr
  have hmodel := indefiniteQpBallStep_model_le hstep
  have hq : quadraticProgramObjective H g d ≤ -(1 / 4 : ℝ) ^ 2 * μ / 3 := by
    norm_num at hmodel herr ⊢
    linarith only [hmodel, herr]
  have hraw := indefiniteQpPotential_trial_le hQ hpos hν hgap hgap' (by norm_num) hd.2
  change _ ≤ (ν / Δ) * quadraticProgramObjective H g d + _ at hraw
  have hmul := mul_le_mul_of_nonneg_left hq (div_nonneg hν.le hgap.le)
  norm_num at hraw hmul hmeasure ⊢
  linarith only [hraw, hmul, hmeasure]

/-- **Equation (9.44)** of [ye1997interior], with the corrected factor of $ε$. The right-shift
allowance at radius $1/4$ equals this quantity.

**Typo.** The source prints $\epsilon' \le \Delta^k/(2n^2(n+\sqrt n))$ in (9.44), without the factor
$\epsilon$. The requirement $\Delta^k/(4(n+\rho)\alpha)$ stated before it, with $\alpha = 1/4$ and
$n+\rho = 2n^2(n+\sqrt n)/\epsilon$, equals $\epsilon\Delta^k/(2n^2(n+\sqrt n))$, as in (9.46) and
(9.47). -/
theorem indefiniteQpWeight_shiftAllowance_eq [Nonempty n] {ε : ℝ} (hε : 0 < ε)
    (Δ : ℝ) :
    Δ / indefiniteQpWeight n ε =
      ε * Δ / (2 * (Fintype.card n : ℝ) ^ 2 *
        ((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ))) := by
  unfold indefiniteQpWeight
  field_simp

/-- **Equations (9.44), (9.46), and (9.47)** of [ye1997interior]. The
last tolerance satisfies the requirements for the KKT case and for
both model-error cases. The number of null coordinates is positive. -/
theorem indefiniteQpShiftTolerance_sufficient [Nonempty n] {ε Δ : ℝ} (hε : 0 < ε)
    (hΔ : 0 ≤ Δ) {r : ℕ} (hr : 0 < r) :
    let N : ℝ := Fintype.card n
    let ν := indefiniteQpWeight n ε
    let η := ε * Δ / (52 * N ^ 2 * (N + Real.sqrt N) * Real.sqrt r)
    η ≤ Δ / ν ∧ η ≤ Δ / (24 * ν) ∧ η * (1 + 12 * Real.sqrt r) ≤ Δ / (2 * ν) := by
  dsimp only
  set N := (Fintype.card n : ℝ)
  set ν := indefiniteQpWeight n ε
  set S := Real.sqrt (r : ℝ)
  have hν : 0 < ν := by unfold ν indefiniteQpWeight; positivity
  have hS : 1 ≤ S := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast Nat.succ_le_of_lt hr
    simpa [S] using Real.sqrt_le_sqrt hr'
  have hS' : 0 < S := zero_lt_one.trans_le hS
  have he : ε * Δ / (52 * N ^ 2 * (N + Real.sqrt N) * S) = (Δ / ν) / (26 * S) := by
    have hN : 0 < N := by positivity
    have hNS : 0 < N + Real.sqrt N := by positivity
    change _ = (Δ / (2 * N ^ 2 * (N + Real.sqrt N) / ε)) / (26 * S)
    field_simp [hN.ne', hNS.ne', hS'.ne', hε.ne']
    ring
  rw [he]
  have hB : 0 ≤ Δ / ν := div_nonneg hΔ hν.le
  have hden : 0 < 26 * S := by positivity
  have h₁ : (1 : ℝ) ≤ 26 * S := by linarith only [hS]
  have h₂ : (24 : ℝ) ≤ 26 * S := by linarith only [hS]
  have h₃ : (1 + 12 * S) * 2 ≤ 26 * S := by linarith only [hS]
  refine ⟨(div_le_iff₀ hden).mpr ?_, ?_, ?_⟩
  · nlinarith only [mul_nonneg hB (sub_nonneg.mpr h₁)]
  · calc
      _ ≤ (Δ / ν) / 24 := div_le_div_of_nonneg_left hB (by norm_num) h₂
      _ = _ := by ring
  · calc
      _ = ((Δ / ν) * (1 + 12 * S)) / (26 * S) := by ring
      _ ≤ (Δ / ν) / 2 := by
        apply (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)).mpr
        nlinarith only [mul_nonneg hB (sub_nonneg.mpr h₃)]
      _ = _ := by ring

end Ye
