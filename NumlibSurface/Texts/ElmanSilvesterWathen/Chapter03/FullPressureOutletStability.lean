/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section03

/-!
# Elman, Silvester and Wathen, Chapter 3: Full-pressure stability with an outlet flux test

This module accompanies Chapter 3 of [elman2014finite]. For mixed essential and natural data the
constant-pressure coefficient is controlled by one bounded velocity test with nonzero net flux. A
mean-zero bound on a zero-flux subspace then gives a full-pressure bound. The resulting constant is
uniform over the spaces and over the outlet test.
-/

namespace ElmanSilvesterWathen.Chapter03

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {n : ℕ} (Ω : Opens (FlowSpace n))
  [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace n)))]

set_option maxHeartbeats 4800000 in
-- Restriction of the pressure row uses two velocity subtypes and the ambient L² projection.
/-- For mixed essential and natural data the constant-pressure coefficient
is controlled by one bounded velocity test with nonzero net flux. A
mean-zero bound on a zero-flux subspace then gives a full-pressure bound.
The resulting constant is uniform over the spaces and over the outlet test. -/
theorem stokesFullPressureInfSup_of_constantTest {β δ K : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∃ γ > 0, ∀ (X₀ X : Submodule ℝ (StokesVelocity Ω))
      (Q : Submodule ℝ (StokesPressure Ω)) (_hX : X₀ ≤ X)
      (_hone : stokesConstantPressure Ω ∈ Q)
      (_hzero : ∀ v : X₀, stokesPressureForm Ω (stokesConstantPressure Ω) v = 0)
      (_hβ₀ : ∀ p : (Q ⊓ stokesMeanZeroPressure Ω : Submodule ℝ (StokesPressure Ω)),
        β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp X₀.subtypeL‖)
      (w : X) (_hw : ‖w‖ ≤ K)
      (_hflux : δ ≤ ‖stokesPressureForm Ω (stokesConstantPressure Ω) w‖) (p : Q),
      γ * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL‖ := by
  let c := stokesConstantPressure Ω
  let B := ‖stokesPressureForm Ω‖
  let M := β⁻¹ + ‖c‖ * (K / δ) * (1 + B * β⁻¹)
  have hM : 0 < M := by dsimp only [M, B]; positivity
  refine ⟨M⁻¹, inv_pos.mpr hM, ?_⟩
  intro X₀ X Q hX hone hzero hβ₀ w hw hflux p
  let a := ⟪c, (p : StokesPressure Ω)⟫_ℝ / ⟪c, c⟫_ℝ
  let r := stokesPressureMeanZeroProjection Ω (p : StokesPressure Ω)
  let D := (stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL
  have hr : r = (p : StokesPressure Ω) - a • c := rfl
  have hQr : r ∈ Q := hr ▸
    (show (p : StokesPressure Ω) - a • c ∈ Q from Q.sub_mem p.property (Q.smul_mem a hone))
  let r₀ : (Q ⊓ stokesMeanZeroPressure Ω : Submodule ℝ (StokesPressure Ω)) :=
    ⟨r, hQr, stokesPressureMeanZeroProjection_mem Ω _⟩
  have hsmall : ‖(stokesPressureForm Ω r).comp X₀.subtypeL‖ ≤ ‖D‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D)
    intro v
    change ‖stokesPressureForm Ω r v‖ ≤ ‖D‖ * ‖v‖
    rw [hr, map_sub, sub_apply, map_smul, smul_apply, hzero v, smul_zero, sub_zero]
    exact D.le_opNorm (Submodule.inclusion hX v)
  have hrNorm : ‖r‖ ≤ β⁻¹ * ‖D‖ := by
    have h := (hβ₀ r₀).trans hsmall
    change β * ‖r‖ ≤ ‖D‖ at h
    rw [inv_mul_eq_div, le_div_iff₀ hβ, mul_comm]
    exact h
  have hsplit : a • c = (p : StokesPressure Ω) - r := by rw [hr, sub_sub_cancel]
  have ha : ‖a‖ ≤ (K / δ) * (1 + B * β⁻¹) * ‖D‖ := by
    have h : ‖a‖ * δ ≤ ((‖D‖ + B * ‖r‖) * K) := calc
      _ ≤ ‖a‖ * ‖stokesPressureForm Ω c w‖ :=
        mul_le_mul_of_nonneg_left hflux (norm_nonneg a)
      _ = ‖stokesPressureForm Ω (a • c) w‖ := by
        rw [map_smul, smul_apply, smul_eq_mul, norm_mul]
      _ ≤ ‖D w‖ + ‖stokesPressureForm Ω r w‖ := by
        rw [hsplit, map_sub, sub_apply]
        exact norm_sub_le _ _
      _ ≤ ‖D‖ * ‖w‖ + (B * ‖r‖) * ‖w‖ :=
        add_le_add (D.le_opNorm w) ((stokesPressureForm Ω).le_opNorm₂ r (w : StokesVelocity Ω))
      _ = (‖D‖ + B * ‖r‖) * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by dsimp only [B]; positivity)
    have hh := h.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrNorm (by dsimp only [B]; positivity))) hK)
    have ht := (le_div_iff₀ hδ).mpr hh
    convert ht using 1; ring
  have hp : ‖p‖ ≤ M * ‖D‖ := by
    change ‖(p : StokesPressure Ω)‖ ≤ _
    calc
      _ = ‖r + a • c‖ := congrArg norm (by rw [hsplit, add_sub_cancel])
      _ ≤ ‖r‖ + ‖a • c‖ := norm_add_le _ _
      _ ≤ β⁻¹ * ‖D‖ + ‖c‖ * ((K / δ) * (1 + B * β⁻¹) * ‖D‖) := by
        rw [norm_smul, mul_comm ‖a‖]
        exact add_le_add hrNorm (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
      _ = M * ‖D‖ := by dsimp only [M]; ring
  change M⁻¹ * ‖p‖ ≤ ‖D‖
  rwa [inv_mul_eq_div, div_le_iff₀ hM, mul_comm]

end
end ElmanSilvesterWathen.Chapter03
