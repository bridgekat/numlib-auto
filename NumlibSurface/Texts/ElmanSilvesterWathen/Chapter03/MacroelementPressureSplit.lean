/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.Section04

/-!
# Elman, Silvester and Wathen, Chapter 3: Inf–sup assembly from local and coarse pressure tests

This module accompanies Chapter 3 of [elman2014finite]. The orthogonal pressure split turns a
fluctuation test and an exact coarse pressure test into a uniform pressure inf–sup lower bound. The
projection acts in the ambient volume pressure space, which also contains the coarse piecewise
constants. A prescribed upper bound on the pressure-form norm gives a constant shared by all such
domains.
-/

namespace ElmanSilvesterWathen.Chapter03

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

variable {d : ℕ} (Ω : Opens (FlowSpace d))

set_option maxHeartbeats 3200000 in
-- The pressure projection, pressure row and velocity test use different subtypes.
/-- **Equations (3.127)–(3.129)** of [elman2014finite]. The orthogonal
pressure split turns a fluctuation test and an exact coarse pressure
test into a uniform pressure inf–sup lower bound. The projection acts
in the ambient volume pressure space, which also contains the coarse
piecewise constants. A prescribed upper bound on the pressure-form norm
gives a constant shared by all such domains. -/
theorem macroelementInfSup_uniform_of_pressureSplit
    (d : ℕ) {γ C₀ C₁ B : ℝ} (hγ : 0 < γ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ β > 0, ∀ (Ω : Opens (FlowSpace d)), ‖stokesPressureForm Ω‖ ≤ B →
      ∀ (X : Submodule ℝ (StokesVelocity Ω)) (Q A : Submodule ℝ (StokesPressure Ω))
      [CompleteSpace A],
      (∀ p : Q, ∃ v : X,
        let r := (p : StokesPressure Ω) - A.starProjection p
        ‖v‖ ≤ C₀ * ‖r‖ ∧
          γ * ‖r‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v) →
      (∀ p : Q, ∃ w : X,
        let q := A.starProjection (p : StokesPressure Ω)
        ‖w‖ ≤ C₁ * ‖q‖ ∧ stokesPressureForm Ω q w = ‖q‖ ^ 2) →
      ∀ p : Q, β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL‖ := by
  let D := B * C₁
  let δ := 2 * γ / (1 + D ^ 2)
  have hδ : 0 < δ := (div_pos (by positivity) (by positivity))
  let K := C₀ + δ * C₁ + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨δ / (2 * K), div_pos hδ (by positivity), ?_⟩
  intro Ω hB X Q A _ hlocal hcoarse p
  have hB₀ : 0 ≤ B := (norm_nonneg (stokesPressureForm Ω)).trans hB
  let F := (stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL
  by_cases hp : p = 0
  · simp only [hp, norm_zero, mul_zero]
    exact norm_nonneg _
  have hpPos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  let q := A.starProjection (p : StokesPressure Ω)
  let r := (p : StokesPressure Ω) - q
  have hsplit : r + q = (p : StokesPressure Ω) := sub_add_cancel _ _
  have horth : ⟪r, q⟫_ℝ = 0 :=
    A.starProjection_inner_eq_zero p q (A.starProjection_apply_mem p)
  have hnorm : ‖p‖ ^ 2 = ‖r‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [← Submodule.norm_coe, ← hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have hqr : ‖q‖ ≤ ‖p‖ ∧ ‖r‖ ≤ ‖p‖ := by
    constructor
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      linarith only [hnorm, sq_nonneg ‖r‖]
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      linarith only [hnorm, sq_nonneg ‖q‖]
  obtain ⟨v, hv, hvPair⟩ := hlocal p
  obtain ⟨w, hw, hwPair⟩ := hcoarse p
  change ‖v‖ ≤ C₀ * ‖r‖ at hv
  change ‖w‖ ≤ C₁ * ‖q‖ at hw
  change γ * ‖r‖ ^ 2 ≤ F v at hvPair
  change stokesPressureForm Ω q w = ‖q‖ ^ 2 at hwPair
  let z := v + δ • w
  have hzNorm : ‖z‖ ≤ K * ‖p‖ := by
    have hz : ‖z‖ ≤ ‖v‖ + δ * ‖w‖ := by
      exact (norm_add_le v (δ • w)).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg hδ.le])
    refine hz.trans (calc
      _ ≤ C₀ * ‖r‖ + δ * (C₁ * ‖q‖) :=
        add_le_add hv (mul_le_mul_of_nonneg_left hw hδ.le)
      _ ≤ C₀ * ‖p‖ + δ * (C₁ * ‖p‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hqr.2 hC₀)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqr.1 hC₁) hδ.le)
      _ ≤ K * ‖p‖ := by
        dsimp only [K]
        nlinarith only [norm_nonneg p])
  have hrw : -(D * ‖q‖ * ‖r‖) ≤ stokesPressureForm Ω r w := by
    have hb : -stokesPressureForm Ω r w ≤ B * ‖r‖ * ‖w‖ :=
      (neg_le_abs _).trans (((stokesPressureForm Ω).le_opNorm₂ r w).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
          (norm_nonneg _)))
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hB₀ (norm_nonneg _)))
    dsimp only [D]
    nlinarith only [hb']
  have hrow : F z = F v + δ * (‖q‖ ^ 2 + stokesPressureForm Ω r w) := by
    have hmap : F w = stokesPressureForm Ω q w + stokesPressureForm Ω r w := by
      change stokesPressureForm Ω (p : StokesPressure Ω) w = _
      rw [← hsplit, map_add, add_apply, add_comm]
    simp only [z, map_add, map_smul, smul_eq_mul, hmap, hwPair]
  have hparameter : δ * (1 + D ^ 2) = 2 * γ := by
    dsimp only [δ]
    exact div_mul_cancel₀ _ (by positivity)
  have hYoung : D * ‖q‖ * ‖r‖ ≤ (‖q‖ ^ 2 + D ^ 2 * ‖r‖ ^ 2) / 2 := by
    nlinarith only [sq_nonneg (‖q‖ - D * ‖r‖)]
  have hgood : (δ / 2) * ‖p‖ ^ 2 ≤ F z := by
    have hcoef : γ - δ / 2 * D ^ 2 = δ / 2 := by nlinarith only [hparameter]
    have hLower : γ * ‖r‖ ^ 2 + δ * (‖q‖ ^ 2 - D * ‖q‖ * ‖r‖) ≤ F z := by
      rw [hrow]
      exact add_le_add hvPair (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrw) hδ.le)
    rw [hnorm]
    refine le_trans ?_ hLower
    have hh := mul_le_mul_of_nonneg_left hYoung hδ.le
    have hcc := congrArg (fun t : ℝ => t * ‖r‖ ^ 2) hcoef
    nlinarith only [hh, hcc]
  have htotal : (δ / 2) * ‖p‖ ^ 2 ≤ ‖F‖ * (K * ‖p‖) :=
    hgood.trans <| (le_abs_self _).trans <| (F.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hzNorm (norm_nonneg _))
  change (δ / (2 * K)) * ‖p‖ ≤ ‖F‖
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * K)]
  have hmul : ((δ / 2) * ‖p‖) * ‖p‖ ≤ (‖F‖ * K) * ‖p‖ := by
    rw [mul_assoc, ← pow_two, mul_assoc (‖F‖)]
    exact htotal
  nlinarith only [le_of_mul_le_mul_right hmul hpPos]

/-- The orthogonal coarse/fluctuation pressure split on a single fixed
domain uses the operator norm of its physical pressure form. -/
theorem macroelementInfSup_of_pressureSplit
    {γ C₀ C₁ : ℝ} (hγ : 0 < γ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ β > 0, ∀ (X : Submodule ℝ (StokesVelocity Ω)) (Q A : Submodule ℝ (StokesPressure Ω))
      [CompleteSpace A],
      (∀ p : Q, ∃ v : X,
        let r := (p : StokesPressure Ω) - A.starProjection p
        ‖v‖ ≤ C₀ * ‖r‖ ∧
          γ * ‖r‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v) →
      (∀ p : Q, ∃ w : X,
        let q := A.starProjection (p : StokesPressure Ω)
        ‖w‖ ≤ C₁ * ‖q‖ ∧ stokesPressureForm Ω q w = ‖q‖ ^ 2) →
      ∀ p : Q, β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL‖ := by
  obtain ⟨β, hβ, h⟩ := macroelementInfSup_uniform_of_pressureSplit d
    (B := ‖stokesPressureForm Ω‖) hγ hC₀ hC₁
  exact ⟨β, hβ, h Ω le_rfl⟩

end
end ElmanSilvesterWathen.Chapter03
