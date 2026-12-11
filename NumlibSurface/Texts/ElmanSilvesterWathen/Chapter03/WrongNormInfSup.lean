/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.ContinuousPressureTest

/-!
# Elman, Silvester and Wathen, Chapter 3: The wrong-norm route to discrete inf–sup stability

This module accompanies Chapter 3 of [elman2014finite]. The volume L² norm of the physical velocity
values.
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

/-- The volume L² norm of the physical velocity values. -/
noncomputable def stokesVelocityVolumeNorm {n : ℕ} {Ω : Opens (FlowSpace n)}
    (v : StokesVelocity Ω) : ℝ :=
  Real.sqrt (∑ i : Fin n, ‖weakDeriv (v i) 0‖ ^ 2)

/-- **Remark 3.17** of [elman2014finite]. The wrong-norm condition
(3.140), a velocity inverse estimate, and the weak pressure bound
(3.137) give a uniform standard inf–sup bound. The output constant
depends only on the three input bounds and the weak lower coefficient. -/
theorem remark_3_17 {Ω : Opens (FlowSpace 2)}
    (Xh : Submodule ℝ (StokesVelocity Ω)) (Qh : Set (SobolevEuclidean 2 1 2 Ω))
    {h c₁ c₂ γ C : ℝ} (hh : 0 < h) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hγ : 0 < γ) (hC : 0 ≤ C)
    (hInv : ∀ v : Xh, h * ‖v‖ ≤ C * stokesVelocityVolumeNorm (v : StokesVelocity Ω))
    (hWeak : ∀ p ∈ Qh, c₁ * ‖weakDeriv p 0‖ - c₂ * h * gradNorm p ≤
      ‖(stokesPressureForm Ω (weakDeriv p 0)).comp Xh.subtypeL‖)
    (hWrong : ∀ p ∈ Qh, γ * gradNorm p ≤
      ⨆ v : Xh, stokesPressureForm Ω (weakDeriv p 0) v / stokesVelocityVolumeNorm (v :
      StokesVelocity Ω)) :
    0 < c₁ / (1 + c₂ * C / γ) ∧ ∀ p ∈ Qh,
      (c₁ / (1 + c₂ * C / γ)) * ‖weakDeriv p 0‖ ≤
        ‖(stokesPressureForm Ω (weakDeriv p 0)).comp Xh.subtypeL‖ := by
  have hden : 0 < 1 + c₂ * C / γ :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (div_nonneg (mul_nonneg hc₂ hC) hγ.le))
  refine ⟨div_pos hc₁ hden, fun p hp => ?_⟩
  let B := (stokesPressureForm Ω (weakDeriv p 0)).comp Xh.subtypeL
  have hquot : γ * gradNorm p ≤ (C / h) * ‖B‖ := by
    refine (hWrong p hp).trans (ciSup_le fun v => ?_)
    let m := stokesVelocityVolumeNorm (v : StokesVelocity Ω)
    have hm : 0 ≤ m := Real.sqrt_nonneg _
    change B v / m ≤ (C / h) * ‖B‖
    by_cases hz : m = 0
    · rw [hz, div_zero]
      positivity
    apply (div_le_iff₀ (lt_of_le_of_ne hm (Ne.symm hz))).mpr
    have hvol : ‖v‖ ≤ (C / h) * m := by
      have hv : h * ‖v‖ ≤ C * m := hInv v
      have hEq : (C / h) * m = (C * m) / h := by ring
      rw [hEq]
      exact (le_div_iff₀ hh).mpr ((mul_comm ‖v‖ h).trans_le hv)
    calc
      _ ≤ ‖B v‖ := le_abs_self _
      _ ≤ ‖B‖ * ‖v‖ := B.le_opNorm v
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hvol (norm_nonneg B) using 1
        ring
  have hgrad : c₂ * h * gradNorm p ≤ (c₂ * C / γ) * ‖B‖ := by
    have hg := (le_div_iff₀ hγ).mpr ((mul_comm (gradNorm p) γ).trans_le hquot)
    calc
      _ ≤ c₂ * h * (((C / h) * ‖B‖) / γ) :=
        mul_le_mul_of_nonneg_left hg (mul_nonneg hc₂ hh.le)
      _ = _ := by field_simp [hh.ne', hγ.ne']
  have hweak : c₁ * ‖weakDeriv p 0‖ - c₂ * h * gradNorm p ≤ ‖B‖ := hWeak p hp
  change (c₁ / (1 + c₂ * C / γ)) * ‖weakDeriv p 0‖ ≤ ‖B‖
  rw [show c₁ / (1 + c₂ * C / γ) * ‖weakDeriv p 0‖ =
      c₁ * ‖weakDeriv p 0‖ / (1 + c₂ * C / γ) by ring]
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hweak, hgrad]

end ElmanSilvesterWathen.Chapter03
