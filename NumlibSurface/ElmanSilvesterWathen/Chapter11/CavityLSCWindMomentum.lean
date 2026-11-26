/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityLSCWindRate
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityPCDSpectrum

/-! # The physical wind perturbation in the reference cavity momentum energy -/

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Chapter10 Matrix MeasureTheory Module
  Set SobolevMultiIndex TopologicalSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
-- Compare the physical convection form to the velocity mass through the inverse estimate.
/-- The normalized physical momentum perturbation is bounded by the step,
the bounded wind norm and the stiffness-to-mass inverse constant. The
reference momentum uses the same mass, timestep and viscosity. -/
theorem boussinesqVelocityMatrix_normalizedWind
    {G : Opens V} {BD : BoundaryData G} {v : Type*} [Fintype v] [DecidableEq v]
    {X : Submodule ℝ (StokesVelocity G)} (φ : Basis v ℝ X)
    (E : NavierStokesL4Embedding G) (D : BoussinesqStepData G)
    (W : EnclosedPCDWind BD)
    (hw : ∀ i, fn (D.wind i) =ᵐ[volume.restrict (G : Set V)] fun x => W.field x i)
    (hk : 0 ≤ D.step) (hν : 0 ≤ D.viscosity) {a : ℝ} (ha : 0 ≤ a)
    (hinv : ∀ x, energy (mixedStokesStiffness G φ) x ≤ a ^ 2 *
      energy (unsteadyVelocityMass G φ) x) :
    let D₀ : BoussinesqStepData G := { D with wind := 0 }
    let F₀ := boussinesqVelocityMatrix E D₀ X φ
    let F := boussinesqVelocityMatrix E D X φ
    F₀.PosDef → ∀ V₀ : Matrix v v ℝ, V₀ᵀ * V₀ = F₀⁻¹ →
      ‖V₀ * (F - F₀) * V₀ᵀ‖ ≤ D.step * ‖W.toLp‖ * a := by
  intro D₀ F₀ F hF₀ V₀ hV₀
  let A := mixedStokesStiffness G φ
  let Q := unsteadyVelocityMass G φ
  let u (x : v → ℝ) : X := φ.equivFun.symm x
  have hQ (x : v → ℝ) : energy Q x = ‖velocityToL2 G (u x)‖ ^ 2 := by
    rw [show Q = unsteadyVelocityMass G φ from rfl, unsteadyVelocityMass_quadratic,
      PiLp.norm_sq_eq_of_L2]
    rfl
  have hA (x : v → ℝ) : energy A x = stokesVelocityForm G (u x) (u x) :=
    boussinesq_basis_form_pair φ (stokesVelocityForm G) x x
  have h₀ (x y : v → ℝ) :
      y ⬝ᵥ (F₀ *ᵥ x) = 2 * boussinesqVelocityMass G (u x) (u y) +
        (D.viscosity * D.step) * stokesVelocityForm G (u x) (u y) := by
    change y ⬝ᵥ (Matrix.of (fun i j => D₀.velocityOperator E (φ j) (φ i)) *ᵥ x) = _
    rw [boussinesq_basis_form_pair φ (D₀.velocityOperator E) x y]
    change 2 * boussinesqVelocityMass G (u x) (u y) +
      (D.viscosity * D.step) * stokesVelocityForm G (u x) (u y) +
      D.step * navierStokesConvection G E 0 (u x) (u y) = _
    simp only [map_zero, zero_apply, mul_zero, add_zero]
  have h₁ (x y : v → ℝ) :
      y ⬝ᵥ (F *ᵥ x) = 2 * boussinesqVelocityMass G (u x) (u y) +
        (D.viscosity * D.step) * stokesVelocityForm G (u x) (u y) +
        D.step * navierStokesConvection G E D.wind (u x) (u y) := by
    change y ⬝ᵥ (Matrix.of (fun i j => D.velocityOperator E (φ j) (φ i)) *ᵥ x) = _
    rw [boussinesq_basis_form_pair]
    rfl
  have hmass (x : v → ℝ) : ‖velocityToL2 G (u x)‖ ≤ √(energy F₀ x) := by
    have hxs : energy F₀ x =
        2 * ‖velocityToL2 G (u x)‖ ^ 2 +
          (D.viscosity * D.step) * stokesVelocityForm G (u x) (u x) := by
      rw [h₀]
      congr 2
      change inner ℝ (velocityToL2 G (u x)) (velocityToL2 G (u x)) = _
      exact real_inner_self_eq_norm_sq _
    have hnonneg := mul_nonneg (mul_nonneg hν hk) (stokesVelocityForm_self_nonneg G (u x))
    have hsq : ‖velocityToL2 G (u x)‖ ^ 2 ≤ energy F₀ x := by
      linarith only [hxs, hnonneg, sq_nonneg ‖velocityToL2 G (u x)‖]
    exact Real.le_sqrt_of_sq_le hsq
  have hgrad (x : v → ℝ) : √(stokesVelocityForm G (u x) (u x)) ≤
      a * √(energy F₀ x) := by
    have hs := hinv x
    change energy A x ≤ a ^ 2 * energy Q x at hs
    rw [hA, hQ, ← mul_pow] at hs
    have hs' := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (mul_nonneg ha (norm_nonneg _))] at hs'
    exact hs'.trans (mul_le_mul_of_nonneg_left (hmass x) ha)
  apply boussinesqRelativeMomentum_norm_le F₀ (F - F₀) V₀ hF₀ hV₀ (by positivity)
  intro x y
  rw [sub_mulVec, dotProduct_sub, h₁, h₀, add_sub_cancel_left, abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ D.step * (‖W.toLp‖ * (√(stokesVelocityForm G (u x) (u x)) *
        ‖velocityToL2 G (u y)‖)) :=
      mul_le_mul_of_nonneg_left (boussinesqVelocityConvection_enclosed_bound E D.wind W hw
        (u x) (u y)) hk
    _ ≤ D.step * (‖W.toLp‖ * ((a * √(energy F₀ x)) * √(energy F₀ y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (hgrad x) (hmass y) (norm_nonneg _) (by positivity)) (norm_nonneg _)) hk
    _ = _ := by ring

end

end ElmanSilvesterWathen.Chapter11
