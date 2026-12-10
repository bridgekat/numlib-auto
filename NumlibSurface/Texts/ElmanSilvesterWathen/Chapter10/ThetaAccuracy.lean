/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter10.TimeAccuracy

/-!
# Elman, Silvester and Wathen, Chapter 10: Local consistency of the implicit theta schemes

On a fixed solenoidal spatial semidiscretization, the mass-inverted viscous operator is linear and
the convection operator is bilinear. The local momentum defects use the endpoint velocity for
backward Euler and the endpoint average for the midpoint methods. The bounds apply to insertion of
an exact trajectory, with the source evaluated at the corresponding time. This material accompanies
Chapter 10 of [elman2014finite].
-/

noncomputable section

namespace ElmanSilvesterWathen.Chapter10

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b M₁ M₂ M₃ : ℝ} {u u' u'' u''' : ℝ → E}

private theorem midpoint_mem (hab : a ≤ b) : (a + b) / 2 ∈ Icc a b :=
  ⟨by linarith, by linarith⟩

/-- Backward Euler's increment defect is bounded by $M_2 k^2/2$ for a
trajectory whose second derivative has norm at most $M_2$ on the step. -/
theorem backwardEuler_increment_defect_le (hab : a ≤ b)
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hu' : ∀ s ∈ Icc a b, HasDerivWithinAt u' (u'' s) (Icc a b) s)
    (h₂ : ∀ s ∈ Icc a b, ‖u'' s‖ ≤ M₂) :
    ‖u b - u a - (b - a) • u' b‖ ≤ M₂ * (b - a) ^ 2 / 2 := by
  rw [show u b - u a - (b - a) • u' b = -(u a - u b - (a - b) • u' b) by module,
    norm_neg]
  exact norm_sub_sub_smul_le_mul_sq_div_two' hab hu hu' h₂

/-- A bounded acceleration controls the error between the endpoint average
and the true midpoint velocity by $M_2 k^2/8$. -/
theorem thetaMidpoint_average_error_le (hab : a ≤ b)
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hu' : ∀ s ∈ Icc a b, HasDerivWithinAt u' (u'' s) (Icc a b) s)
    (h₂ : ∀ s ∈ Icc a b, ‖u'' s‖ ≤ M₂) :
    ‖thetaInterpolant (1 / 2 : ℝ) (u a) (u b) - u ((a + b) / 2)‖ ≤
      M₂ * (b - a) ^ 2 / 8 := by
  let m := (a + b) / 2
  have hm : m ∈ Icc a b := midpoint_mem hab
  have hleft : Icc a m ⊆ Icc a b := Icc_subset_Icc_right hm.2
  have hright : Icc m b ⊆ Icc a b := Icc_subset_Icc_left hm.1
  let r₀ := u a - u m - (a - m) • u' m
  let r₁ := u b - u m - (b - m) • u' m
  have h₀ : ‖r₀‖ ≤ M₂ * (m - a) ^ 2 / 2 :=
    norm_sub_sub_smul_le_mul_sq_div_two' hm.1
      (fun s hs => (hu s (hleft hs)).mono hleft)
      (fun s hs => (hu' s (hleft hs)).mono hleft) (fun s hs => h₂ s (hleft hs))
  have h₁ : ‖r₁‖ ≤ M₂ * (b - m) ^ 2 / 2 :=
    norm_sub_sub_smul_le_mul_sq_div_two hm.2
      (fun s hs => (hu s (hright hs)).mono hright)
      (fun s hs => (hu' s (hright hs)).mono hright) (fun s hs => h₂ s (hright hs))
  have hrep : thetaInterpolant (1 / 2 : ℝ) (u a) (u b) - u m =
      (1 / 2 : ℝ) • (r₀ + r₁) := by
    simp only [thetaInterpolant, r₀, r₁, m]
    module
  rw [hrep, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖r₀‖ + ‖r₁‖) := by gcongr; exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (M₂ * (m - a) ^ 2 / 2 + M₂ * (b - m) ^ 2 / 2) := by gcongr
    _ = _ := by dsimp [m]; ring

/-- Midpoint quadrature of the exact time derivative has increment defect at
most $M_3 k^3/24$. The second-order Taylor terms cancel at the midpoint. -/
theorem thetaMidpoint_increment_defect_le (hab : a ≤ b)
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hu' : ∀ s ∈ Icc a b, HasDerivWithinAt u' (u'' s) (Icc a b) s)
    (hu'' : ∀ s ∈ Icc a b, HasDerivWithinAt u'' (u''' s) (Icc a b) s)
    (h₃ : ∀ s ∈ Icc a b, ‖u''' s‖ ≤ M₃) :
    ‖u b - u a - (b - a) • u' ((a + b) / 2)‖ ≤ M₃ * (b - a) ^ 3 / 24 := by
  let m := (a + b) / 2
  let Y : ℕ → ℝ → E
    | 0 => u
    | 1 => u'
    | 2 => u''
    | _ => u'''
  have hY : ∀ n < 3, ∀ s ∈ Icc a b, HasDerivWithinAt (Y n) (Y (n + 1) s) (Icc a b) s := by
    intro n hn
    interval_cases n
    · exact hu
    · exact hu'
    · exact hu''
  let r (t : ℝ) := u t - (u m + (t - m) • u' m + ((t - m) ^ 2 / 2) • u'' m)
  have hr (t : ℝ) (ht : t ∈ Icc a b) : ‖r t‖ ≤ M₃ * |t - m| ^ 3 / 6 := by
    have h := norm_sub_sum_smul_le (y := Y) (K := M₃) 3 hY h₃ (midpoint_mem hab) ht
    norm_num [r, Y, Finset.sum_range_succ, Nat.factorial] at h ⊢
    exact h
  have heq : u b - u a - (b - a) • u' m = r b - r a := by
    simp only [r, m]
    module
  have hleft : |a - m| = (b - a) / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (midpoint_mem hab).1)]
    ring
  have hright : |b - m| = (b - a) / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (midpoint_mem hab).2)]
    ring
  rw [heq]
  calc
    _ ≤ ‖r b‖ + ‖r a‖ := norm_sub_le _ _
    _ ≤ M₃ * |b - m| ^ 3 / 6 + M₃ * |a - m| ^ 3 / 6 :=
      add_le_add (hr b (right_mem_Icc.mpr hab)) (hr a (left_mem_Icc.mpr hab))
    _ = _ := by rw [hleft, hright]; ring

/-- The mass-inverted momentum defect multiplied by the step length. The
operator `A` includes viscosity, and `C wind stage` is the convection with the
specified wind. The caller supplies the datum at the stage time. -/
def thetaMomentumStepDefect (A : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E) (k : ℝ)
    (old next stage wind force : E) : E :=
  next - old + k • (A stage + C wind stage - force)

/-- For a nonzero time step, multiplying the reduced momentum residual by
the time step gives the increment defect. -/
theorem thetaMomentumStepDefect_eq_smul_rate (A : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E)
    {k : ℝ} (hk : k ≠ 0) (old next stage wind force : E) :
    thetaMomentumStepDefect A C k old next stage wind force =
      k • (k⁻¹ • (next - old) + A stage + C wind stage - force) := by
  simp only [thetaMomentumStepDefect, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hk, one_smul]
  module

/-- **Algorithm 10.3**, $\theta=1$, of [elman2014finite]. Inserting the
exact reduced momentum equation at the new time gives the backward Euler
step defect with constant $M_2/2$. -/
theorem backwardEuler_theta_defect_le (A : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E)
    (force : E) (hab : a ≤ b)
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hu' : ∀ s ∈ Icc a b, HasDerivWithinAt u' (u'' s) (Icc a b) s)
    (h₂ : ∀ s ∈ Icc a b, ‖u'' s‖ ≤ M₂)
    (hEq : u' b + A (u b) + C (u b) (u b) = force) :
    ‖thetaMomentumStepDefect A C (b - a) (u a) (u b) (u b) (u b) force‖ ≤
      M₂ * (b - a) ^ 2 / 2 := by
  rw [thetaMomentumStepDefect, ← hEq]
  have heq : A (u b) + C (u b) (u b) - (u' b + A (u b) + C (u b) (u b)) = -u' b := by
    abel
  rw [heq, smul_neg, ← sub_eq_add_neg]
  exact backwardEuler_increment_defect_le hab hu hu' h₂

private theorem norm_convection_le (C : E →L[ℝ] E →L[ℝ] E) (w v : E) :
    ‖C w v‖ ≤ ‖C‖ * ‖w‖ * ‖v‖ :=
  ((C w).le_opNorm v).trans (mul_le_mul_of_nonneg_right (C.le_opNorm w) (norm_nonneg _))

private theorem norm_midpoint_le {U : ℝ} {x y : E} (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ U) :
    ‖thetaInterpolant (1 / 2 : ℝ) x y‖ ≤ U := by
  have heq : thetaInterpolant (1 / 2 : ℝ) x y = (1 / 2 : ℝ) • (x + y) := by
    simp only [thetaInterpolant]
    module
  rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have h := (norm_add_le x y).trans (add_le_add hx hy)
  linarith

private theorem norm_nonlinear_stage_sub_le (A : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E)
    {v w : E} {U : ℝ} (hv : ‖v‖ ≤ U) (hw : ‖w‖ ≤ U) :
    ‖(A v + C v v) - (A w + C w w)‖ ≤ (‖A‖ + 2 * ‖C‖ * U) * ‖v - w‖ := by
  have h₂ : C v (v - w) = C v v - C v w := (C v).map_sub v w
  have h₃ : C (v - w) w = C v w - C w w := by rw [map_sub]; rfl
  rw [show (A v + C v v) - (A w + C w w) = A (v - w) + C v (v - w) + C (v - w) w by
    rw [A.map_sub, h₂, h₃]
    abel]
  calc
    _ ≤ (‖A (v - w)‖ + ‖C v (v - w)‖) + ‖C (v - w) w‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖A‖ * ‖v - w‖ + ‖C‖ * U * ‖v - w‖ + ‖C‖ * ‖v - w‖ * U := by
      have c₁ := norm_convection_le C v (v - w)
      have c₂ := norm_convection_le C (v - w) w
      exact add_le_add (add_le_add (A.le_opNorm _) (c₁.trans (by gcongr)))
        (c₂.trans (by gcongr))
    _ = _ := by ring

/-- **Algorithm 10.3**, $\theta=1/2$, of [elman2014finite]. Fully implicit
midpoint evaluates both arguments of convection at the endpoint average.
On the fixed reduced spatial space its exact-trajectory step defect is at
most $k^3 [M_3/24 + (\|A\| + 2\|C\|U)M_2/8]$. -/
theorem implicit_theta_formal_order (A : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E)
    (force : E) (hab : a ≤ b) {U : ℝ}
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hu' : ∀ s ∈ Icc a b, HasDerivWithinAt u' (u'' s) (Icc a b) s)
    (hu'' : ∀ s ∈ Icc a b, HasDerivWithinAt u'' (u''' s) (Icc a b) s)
    (hU : ∀ s ∈ Icc a b, ‖u s‖ ≤ U)
    (h₂ : ∀ s ∈ Icc a b, ‖u'' s‖ ≤ M₂)
    (h₃ : ∀ s ∈ Icc a b, ‖u''' s‖ ≤ M₃)
    (hEq : let m := (a + b) / 2; u' m + A (u m) + C (u m) (u m) = force) :
    let stage := thetaInterpolant (1 / 2 : ℝ) (u a) (u b)
    ‖thetaMomentumStepDefect A C (b - a) (u a) (u b) stage stage force‖ ≤
      (M₃ / 24 + (‖A‖ + 2 * ‖C‖ * U) * M₂ / 8) * (b - a) ^ 3 := by
  let m := (a + b) / 2
  let stage := thetaInterpolant (1 / 2 : ℝ) (u a) (u b)
  let defect := u b - u a - (b - a) • u' m
  let spatial := (A stage + C stage stage) - (A (u m) + C (u m) (u m))
  change u' m + A (u m) + C (u m) (u m) = force at hEq
  change ‖thetaMomentumStepDefect A C (b - a) (u a) (u b) stage stage force‖ ≤ _
  rw [show thetaMomentumStepDefect A C (b - a) (u a) (u b) stage stage force =
      defect + (b - a) • spatial by
    rw [thetaMomentumStepDefect, ← hEq]
    simp only [defect, spatial]
    module]
  have hstep := thetaMidpoint_increment_defect_le hab hu hu' hu'' h₃
  have hstage := thetaMidpoint_average_error_le hab hu hu' h₂
  have hUm := hU m (midpoint_mem hab)
  have hU₀ := norm_midpoint_le (hU a (left_mem_Icc.mpr hab)) (hU b (right_mem_Icc.mpr hab))
  have hspat := norm_nonlinear_stage_sub_le A C hU₀ hUm
  have hU_nonneg := (norm_nonneg _).trans hUm
  have hL : 0 ≤ ‖A‖ + 2 * ‖C‖ * U := by positivity
  calc
    _ ≤ ‖defect‖ + (b - a) * ‖spatial‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hab)] using
        norm_add_le defect ((b - a) • spatial)
    _ ≤ M₃ * (b - a) ^ 3 / 24 +
          (b - a) * ((‖A‖ + 2 * ‖C‖ * U) * (M₂ * (b - a) ^ 2 / 8)) :=
      add_le_add hstep (mul_le_mul_of_nonneg_left
        (hspat.trans (mul_le_mul_of_nonneg_left hstage hL)) (sub_nonneg.mpr hab))
    _ = _ := by ring

/-- **Algorithm 10.4** of [elman2014finite]. On equal adjacent steps,
extrapolating across half of the new step produces the Simo–Armero wind. -/
theorem thetaMidpoint_extrapolation_formula {k : ℝ} (hk : 0 < k) (prev old : E) :
    equation_10_31 k (k / 2) prev old = (3 / 2 : ℝ) • old - (1 / 2 : ℝ) • prev := by
  have hr : (k / 2) / k = 1 / 2 := by field_simp [hk.ne']
  rw [equation_10_31, hr]
  norm_num

/-- Freezing the wind at the old endpoint gives a first-order error at the
true midpoint, bounded by $M_1 k/2$. -/
theorem thetaMidpoint_frozen_wind_error_le (hab : a ≤ b)
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (h₁ : ∀ s ∈ Icc a b, ‖u' s‖ ≤ M₁) :
    ‖u a - u ((a + b) / 2)‖ ≤ M₁ * (b - a) / 2 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hu
    (fun s hs => h₁ s (Ico_subset_Icc_self hs)) _ (midpoint_mem hab)
  rw [norm_sub_rev] at h
  convert h using 1
  ring

/-- The linear-in-step bound for the frozen wind is attained on the affine
trajectory $u(t)=t,v$. -/
theorem thetaMidpoint_frozen_wind_error_affine (hab : a ≤ b) (v : E) :
    ‖a • v - ((a + b) / 2) • v‖ = (b - a) / 2 * ‖v‖ := by
  rw [← sub_smul, show a - (a + b) / 2 = -((b - a) / 2) by ring, norm_smul, norm_neg,
    Real.norm_of_nonneg (by linarith : 0 ≤ (b - a) / 2)]

/-- **Algorithm 10.4** of [elman2014finite]. On equal adjacent steps the
extrapolated wind approximates the true midpoint to $3 M_2 k^2/8$. -/
theorem simoArmero_midpoint_wind_error_le (hab : a < b)
    (hu : ∀ s ∈ Icc (2 * a - b) b, HasDerivWithinAt u (u' s) (Icc (2 * a - b) b) s)
    (hu' : ∀ s ∈ Icc (2 * a - b) b, HasDerivWithinAt u' (u'' s) (Icc (2 * a - b) b) s)
    (h₂ : ∀ s ∈ Icc (2 * a - b) b, ‖u'' s‖ ≤ M₂) :
    ‖(3 / 2 : ℝ) • u a - (1 / 2 : ℝ) • u (2 * a - b) - u ((a + b) / 2)‖ ≤
      3 * M₂ * (b - a) ^ 2 / 8 := by
  let m := (a + b) / 2
  have hm : m ∈ Icc a b := midpoint_mem hab.le
  have hsub : Icc (2 * a - b) m ⊆ Icc (2 * a - b) b := Icc_subset_Icc_right hm.2
  have h := endpoint_tr_extrapolation_error (a := 2 * a - b) (b := a) (c := m)
    (by linarith) hm.1 (fun s hs => (hu s (hsub hs)).mono hsub)
    (fun s hs => (hu' s (hsub hs)).mono hsub) (fun s hs => h₂ s (hsub hs))
  rw [show a - (2 * a - b) = b - a by ring,
    show m - a = (b - a) / 2 by dsimp [m]; ring,
    thetaMidpoint_extrapolation_formula (sub_pos.mpr hab)] at h
  refine h.trans_eq ?_
  dsimp [m]
  ring

/-- Replacing the wind changes exactly the first argument of convection in
the reduced momentum defect. -/
theorem thetaMomentumStepDefect_sub_wind (A : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E)
    (k : ℝ) (old next stage wind referenceWind force : E) :
    thetaMomentumStepDefect A C k old next stage wind force -
      thetaMomentumStepDefect A C k old next stage referenceWind force =
        k • C (wind - referenceWind) stage := by
  have hC : C (wind - referenceWind) stage = C wind stage - C referenceWind stage := by
    rw [map_sub]
    rfl
  simp only [thetaMomentumStepDefect, hC]
  module

private theorem norm_thetaMomentumStepDefect_le_of_wind
    (A : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E) {k U δ : ℝ}
    (hk : 0 ≤ k) (old next stage wind force : E)
    (hU : ‖stage‖ ≤ U) (hδ : ‖wind - stage‖ ≤ δ) :
    ‖thetaMomentumStepDefect A C k old next stage wind force‖ ≤
      ‖thetaMomentumStepDefect A C k old next stage stage force‖ + k * (‖C‖ * δ * U) := by
  let x := thetaMomentumStepDefect A C k old next stage wind force
  let y := thetaMomentumStepDefect A C k old next stage stage force
  change ‖x‖ ≤ ‖y‖ + _
  have hδ_nonneg := (norm_nonneg _).trans hδ
  calc
    ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
    _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
    _ = ‖y‖ + k * ‖C (wind - stage) stage‖ := by
      change ‖y‖ + ‖thetaMomentumStepDefect A C k old next stage wind force -
        thetaMomentumStepDefect A C k old next stage stage force‖ = _
      rw [thetaMomentumStepDefect_sub_wind, norm_smul, Real.norm_of_nonneg hk]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((norm_convection_le C _ _).trans (by gcongr)) hk)

/-- **Section 10.2.2** of [elman2014finite]. With the old wind the midpoint
step has an additional quadratic defect bounded by $\|C\| U M_1 k^2/2$. -/
theorem frozenWind_midpoint_theta_defect_le (A : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E)
    (force : E) (hab : a ≤ b) {U : ℝ}
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hu' : ∀ s ∈ Icc a b, HasDerivWithinAt u' (u'' s) (Icc a b) s)
    (hu'' : ∀ s ∈ Icc a b, HasDerivWithinAt u'' (u''' s) (Icc a b) s)
    (hU : ∀ s ∈ Icc a b, ‖u s‖ ≤ U)
    (h₁ : ∀ s ∈ Icc a b, ‖u' s‖ ≤ M₁)
    (h₂ : ∀ s ∈ Icc a b, ‖u'' s‖ ≤ M₂)
    (h₃ : ∀ s ∈ Icc a b, ‖u''' s‖ ≤ M₃)
    (hEq : let m := (a + b) / 2; u' m + A (u m) + C (u m) (u m) = force) :
    let stage := thetaInterpolant (1 / 2 : ℝ) (u a) (u b)
    ‖thetaMomentumStepDefect A C (b - a) (u a) (u b) stage (u a) force‖ ≤
      (M₃ / 24 + (‖A‖ + 2 * ‖C‖ * U) * M₂ / 8) * (b - a) ^ 3 +
        ‖C‖ * U * M₁ * (b - a) ^ 2 / 2 := by
  let stage := thetaInterpolant (1 / 2 : ℝ) (u a) (u b)
  have hUs := norm_midpoint_le (hU a (left_mem_Icc.mpr hab)) (hU b (right_mem_Icc.mpr hab))
  have hw : ‖u a - stage‖ ≤ M₁ * (b - a) / 2 := by
    have heq : u a - stage = (1 / 2 : ℝ) • (u a - u b) := by
      simp only [stage, thetaInterpolant]
      module
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), norm_sub_rev]
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hu
      (fun s hs => h₁ s (Ico_subset_Icc_self hs)) b (right_mem_Icc.mpr hab)
    linarith
  refine (norm_thetaMomentumStepDefect_le_of_wind A C (sub_nonneg.mpr hab) _ _ _ _ _
    hUs hw).trans ?_
  have h := implicit_theta_formal_order A C force hab hu hu' hu'' hU h₂ h₃ hEq
  refine (add_le_add h le_rfl).trans_eq ?_
  ring

/-- On an affine exact trajectory the frozen wind contributes exactly
$-k^2 C(v,U)/2$ to the step defect. The force is the exact momentum datum
at the average stage $U$, and $v$ is the constant time derivative. -/
theorem frozenWind_midpoint_theta_defect_affine (A : E →L[ℝ] E)
    (C : E →L[ℝ] E →L[ℝ] E) (a b : ℝ) (x v : E) :
    let old := x + a • v
    let next := x + b • v
    let stage := thetaInterpolant (1 / 2 : ℝ) old next
    let force := v + A stage + C stage stage
    thetaMomentumStepDefect A C (b - a) old next stage old force =
      (-(b - a) ^ 2 / 2) • C v stage := by
  let old := x + a • v
  let next := x + b • v
  let stage := thetaInterpolant (1 / 2 : ℝ) old next
  let force := v + A stage + C stage stage
  change thetaMomentumStepDefect A C (b - a) old next stage old force = _
  have hinc : next - old = (b - a) • v := by
    change x + b • v - (x + a • v) = _
    module
  have hw : old - stage = (-(b - a) / 2) • v := by
    change x + a • v - thetaInterpolant (1 / 2 : ℝ) (x + a • v) (x + b • v) = _
    simp only [thetaInterpolant]
    module
  have h0 : thetaMomentumStepDefect A C (b - a) old next stage stage force = 0 := by
    unfold thetaMomentumStepDefect
    rw [hinc]
    change (b - a) • v + (b - a) • (A stage + C stage stage -
      (v + A stage + C stage stage)) = 0
    module
  have h := thetaMomentumStepDefect_sub_wind A C (b - a) old next stage old stage force
  rw [h0, sub_zero, hw, map_smul, smul_apply, smul_smul] at h
  rw [h]
  congr 1
  ring

/-- **Algorithm 10.4** of [elman2014finite]. The extrapolated midpoint
scheme has cubic step defect on equal adjacent steps. The added constant
$\|C\| U M_2/2$ accounts for the extrapolated wind. -/
theorem simoArmero_theta_defect_le (A : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E)
    (force : E) (hab : a < b) {U : ℝ}
    (hu : ∀ s ∈ Icc (2 * a - b) b, HasDerivWithinAt u (u' s) (Icc (2 * a - b) b) s)
    (hu' : ∀ s ∈ Icc (2 * a - b) b, HasDerivWithinAt u' (u'' s) (Icc (2 * a - b) b) s)
    (hu'' : ∀ s ∈ Icc a b, HasDerivWithinAt u'' (u''' s) (Icc a b) s)
    (hU : ∀ s ∈ Icc a b, ‖u s‖ ≤ U)
    (h₂ : ∀ s ∈ Icc (2 * a - b) b, ‖u'' s‖ ≤ M₂)
    (h₃ : ∀ s ∈ Icc a b, ‖u''' s‖ ≤ M₃)
    (hEq : let m := (a + b) / 2; u' m + A (u m) + C (u m) (u m) = force) :
    let stage := thetaInterpolant (1 / 2 : ℝ) (u a) (u b)
    let wind := (3 / 2 : ℝ) • u a - (1 / 2 : ℝ) • u (2 * a - b)
    ‖thetaMomentumStepDefect A C (b - a) (u a) (u b) stage wind force‖ ≤
      (M₃ / 24 + (‖A‖ + 2 * ‖C‖ * U) * M₂ / 8 + ‖C‖ * U * M₂ / 2) * (b - a) ^ 3 := by
  let m := (a + b) / 2
  let stage := thetaInterpolant (1 / 2 : ℝ) (u a) (u b)
  let wind := (3 / 2 : ℝ) • u a - (1 / 2 : ℝ) • u (2 * a - b)
  have hsub : Icc a b ⊆ Icc (2 * a - b) b := Icc_subset_Icc_left (by linarith)
  have hu₀ s (hs : s ∈ Icc a b) := (hu s (hsub hs)).mono hsub
  have hu₁ s (hs : s ∈ Icc a b) := (hu' s (hsub hs)).mono hsub
  have h₂₀ s (hs : s ∈ Icc a b) := h₂ s (hsub hs)
  have hUs := norm_midpoint_le (hU a (left_mem_Icc.mpr hab.le)) (hU b (right_mem_Icc.mpr hab.le))
  have hw : ‖wind - stage‖ ≤ M₂ * (b - a) ^ 2 / 2 := by
    calc
      _ ≤ ‖wind - u m‖ + ‖stage - u m‖ := by
        rw [show wind - stage = (wind - u m) - (stage - u m) by abel]
        exact norm_sub_le _ _
      _ ≤ 3 * M₂ * (b - a) ^ 2 / 8 + M₂ * (b - a) ^ 2 / 8 := add_le_add
        (simoArmero_midpoint_wind_error_le hab hu hu' h₂)
        (thetaMidpoint_average_error_le hab.le hu₀ hu₁ h₂₀)
      _ = _ := by ring
  refine (norm_thetaMomentumStepDefect_le_of_wind A C (sub_nonneg.mpr hab.le) _ _ _ _ _
    hUs hw).trans ?_
  have h := implicit_theta_formal_order A C force hab.le hu₀ hu₁ hu'' hU h₂₀ h₃ hEq
  refine (add_le_add h le_rfl).trans_eq ?_
  ring

end ElmanSilvesterWathen.Chapter10
