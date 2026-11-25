/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.Section04

/-! # A local quantitative inverse estimate for the steady Navier–Stokes residual -/

open MeasureTheory TopologicalSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter03

noncomputable section

variable {D : Opens (FlowSpace 2)} (E : NavierStokesL4Embedding D)
  {σD : Measure (FlowSpace 2)}
  (traceD : StokesVelocity D →L[ℝ] StokesBoundaryValues σD)
  (Q : Submodule ℝ (StokesPressure D))

local notation "U" => StokesVelocity D
local notation "P" => StokesPressure D
local notation "V₀" => homogeneousVelocitySpace D traceD
local notation "X" => V₀ × Q
local notation "Y" => ((V₀ →L[ℝ] ℝ) × (Q →L[ℝ] ℝ))
local notation "J" => navierStokesWeakJacobian D E traceD Q
local notation "c" => navierStokesConvection D E
local notation "a" => stokesVelocityForm D
local notation "b" => stokesPressureForm D

/-- The weak residual with continuity restricted to the chosen pressure gauge. -/
def navierStokesGaugeResidual (ν : ℝ) (ℓ : U →L[ℝ] ℝ) (uh : U) (ph : P) : Y :=
  let r := navierStokesWeakResidual D E traceD ν ℓ uh ph
  (r.1, r.2.comp Q.subtypeL)

private def quadraticMomentumRemainder (e : V₀) : Y :=
  ((c e e).comp (V₀).subtypeL, 0)

set_option maxHeartbeats 1700000 in
-- Expand the two mixed rows while keeping the Sobolev trace kernel implicit.
/-- An exact weak solution gives a Taylor identity for the signed momentum
and continuity residuals on the same affine trace fibre. -/
theorem navierStokesGaugeResidual_eq_jacobian_sub_quadratic
    {ν : ℝ} {ℓ : U →L[ℝ] ℝ} {g : StokesBoundaryValues σD} {u : U} {p : P}
    (hu : IsWeakNavierStokesForLoad D E traceD g ν ℓ u p) (x : X) :
    navierStokesGaugeResidual E traceD Q ν ℓ (u - (x.1 : U)) (p - (x.2 : P)) =
      J ν u x - quadraticMomentumRemainder E traceD Q x.1 := by
  apply Prod.ext
  · ext v
    have h := hu.2.1 v
    simp only [navierStokesGaugeResidual, quadraticMomentumRemainder, Prod.fst_sub,
      sub_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      navierStokesWeakResidual_momentum, navierStokesWeakJacobian_momentum, map_sub]
    linarith only [h]
  · ext q
    have h := hu.2.2 (q : P)
    simp only [navierStokesGaugeResidual, quadraticMomentumRemainder, Prod.snd_sub,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      navierStokesWeakResidual_continuity, navierStokesWeakJacobian_continuity,
      map_sub, sub_zero, h, zero_sub, neg_neg]

set_option maxHeartbeats 1200000 in
-- The mixed product norm contains Sobolev subtypes and continuous maps.
private theorem norm_quadraticMomentumRemainder_le (x : X) :
    ‖quadraticMomentumRemainder E traceD Q x.1‖ ≤ ‖c‖ * ‖x.1‖ * ‖x‖ := by
  rw [quadraticMomentumRemainder, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖c x.1 x.1 v‖ ≤ ‖c‖ * ‖x.1‖ * ‖x‖ * ‖v‖
  calc
    _ ≤ ‖c x.1 x.1‖ * ‖v‖ := (c x.1 x.1).le_opNorm (v : U)
    _ ≤ ‖c‖ * ‖x.1‖ * ‖x.1‖ * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ ‖c x.1‖ * ‖x.1‖ := (c x.1).le_opNorm (x.1 : U)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm c (x.1 : U)) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity)) (norm_nonneg _)

set_option maxHeartbeats 1400000 in
-- Elaborate the mixed residual norm and its local absorption estimate.
/-- A bound on the inverse at the exact weak solution controls the error by
the nonlinear residual whenever the velocity error satisfies the displayed
quadratic absorption condition. -/
theorem navierStokesGaugeResidual_controls_error
    {ν : ℝ} {ℓ : U →L[ℝ] ℝ} {g : StokesBoundaryValues σD} {u : U} {p : P}
    (hu : IsWeakNavierStokesForLoad D E traceD g ν ℓ u p) {C : ℝ} (hC : 0 ≤ C)
    (hstab : ∀ x : X, ‖x‖ ≤ C * ‖J ν u x‖) (x : X)
    (hsmall : C * ‖c‖ * ‖x.1‖ ≤ 1 / 2) :
    ‖x‖ ≤ 2 * C * ‖navierStokesGaugeResidual E traceD Q ν ℓ (u - (x.1 : U)) (p - (x.2 : P))‖ := by
  let r := navierStokesGaugeResidual E traceD Q ν ℓ (u - (x.1 : U)) (p - (x.2 : P))
  let k := quadraticMomentumRemainder E traceD Q x.1
  have he : r = J ν u x - k :=
    navierStokesGaugeResidual_eq_jacobian_sub_quadratic E traceD Q hu x
  have hJ : J ν u x = r + k := (eq_sub_iff_add_eq.mp he).symm
  have hk : C * ‖k‖ ≤ (1 / 2) * ‖x‖ := by
    calc
      _ ≤ C * (‖c‖ * ‖x.1‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_quadraticMomentumRemainder_le E traceD Q x) hC
      _ = (C * ‖c‖ * ‖x.1‖) * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have htriangle : ‖J ν u x‖ ≤ ‖r‖ + ‖k‖ := by
    rw [hJ]
    exact norm_add_le r k
  have hbound := (hstab x).trans (mul_le_mul_of_nonneg_left htriangle hC)
  rw [mul_add] at hbound
  change ‖x‖ ≤ 2 * C * ‖r‖
  linarith only [hbound, hk]


set_option maxHeartbeats 1100000 in
-- The inverse acts between products of proof-dependent Sobolev subtypes.
/-- A nonsingular weak solution has a neighborhood in which the nonlinear
residual bounds both the velocity and the pressure error. -/
theorem navierStokesGaugeResidual_controls_error_of_nonsingular
    {ν : ℝ} {ℓ : U →L[ℝ] ℝ} {g : StokesBoundaryValues σD} {u : U} {p : P}
    (hu : IsWeakNavierStokesForLoad D E traceD g ν ℓ u p) (hJ : (J ν u).IsInvertible) :
    ∃ δ > 0, ∀ x : X, ‖x.1‖ ≤ δ →
      ‖x‖ ≤ 2 * ‖(J ν u).inverse‖ *
        ‖navierStokesGaugeResidual E traceD Q ν ℓ (u - (x.1 : U)) (p - (x.2 : P))‖ := by
  let C := ‖(J ν u).inverse‖
  let K := C * ‖c‖
  let δ := 1 / (2 * (K + 1))
  have hC : 0 ≤ C := norm_nonneg _
  have hK : 0 ≤ K := mul_nonneg hC (norm_nonneg _)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  refine navierStokesGaugeResidual_controls_error E traceD Q hu hC ?_ x ?_
  · intro y
    have hy := (J ν u).inverse.le_opNorm (J ν u y)
    rw [hJ.inverse_apply_eq.mpr rfl] at hy
    exact hy
  · change K * ‖x.1‖ ≤ 1 / 2
    calc
      _ ≤ (K + 1) * ‖x.1‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ ≤ (K + 1) * δ := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 / 2 := by
        dsimp only [δ]
        field_simp

end
end ElmanSilvesterWathen.Chapter08
