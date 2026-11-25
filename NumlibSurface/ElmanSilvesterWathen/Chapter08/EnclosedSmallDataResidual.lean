/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.EnclosedSmallDataNewton
import NumlibSurface.ElmanSilvesterWathen.Chapter08.NavierStokesResidualStability

/-! # A data-dependent local residual bound for enclosed flow -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter03 MeasureTheory TopologicalSpace

noncomputable section

variable {Ω : Opens (FlowSpace 2)}
variable [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace 2)))]
variable {B : BoundaryData Ω} (T : B.TraceFamily) (E : NavierStokesL4Embedding Ω)

local notation "T₀" => stokesBoundaryTrace Ω T Set.univ
local notation "Q₀" => stokesMeanZeroPressure Ω
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω

set_option maxHeartbeats 5200000 in
-- The exact residual and the inverse have dependent Sobolev dual coordinates.
/-- Strict (8.17) and continuous Stokes B-stability give a data-dependent local
residual bound on the physical homogeneous trace and pressure gauge. This
is the stability input to a weighted or oscillation-corrected estimator. -/
theorem enclosedNavierStokesGaugeResidual_controls_error_of_strictSmallData
    (hzero : (T₀).ker ≤ stokesZeroBoundaryVelocity Ω)
    (ℓ : U →L[ℝ] ℝ) {ν α β : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hA : ∀ v : (T₀).ker, α * ‖v‖ ^ 2 ≤ stokesVelocityForm Ω v v)
    (hβ : 0 < β) (hB : stokesBStability Ω (T₀).ker Q₀ β)
    (hsmall : optimalConvectionConstant Ω T₀ E * solenoidalForceNorm Ω T₀ ℓ < ν ^ 2)
    {u : U} {p : Q₀} (hu : IsWeakNavierStokesForLoad Ω E T₀ 0 ν ℓ u p) :
    let C := navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ
    let ε := 1 / (2 * (C * ‖navierStokesConvection Ω E‖ + 1))
    0 < ε ∧ ∀ x : (T₀).ker × Q₀, ‖x.1‖ ≤ ε →
      ‖x‖ ≤ 2 * C *
        ‖navierStokesGaugeResidual E T₀ Q₀ ν ℓ (u - (x.1 : U)) ((p : P) - (x.2 : P))‖ := by
  let J := navierStokesWeakJacobian Ω E T₀ Q₀ ν u
  let C := navierStokesSmallDataInverseBound Ω T₀ E ν α β ℓ
  let K := C * ‖navierStokesConvection Ω E‖
  let ε := 1 / (2 * (K + 1))
  obtain ⟨_, hJ, hbound⟩ :=
    enclosedNavierStokesWeakJacobian_inverse_le_of_strictSmallData_of_BStability Ω E T
      hzero ℓ hν hα hA hβ hB hsmall hu
  have hC : 0 ≤ C := (norm_nonneg J.inverse).trans hbound
  have hK : 0 ≤ K := mul_nonneg hC (norm_nonneg _)
  have hstab (x : (T₀).ker × Q₀) : ‖x‖ ≤ C * ‖J x‖ := by
    have hround : J.inverse (J x) = x := hJ.inverse_apply_eq.mpr rfl
    calc
      ‖x‖ = ‖J.inverse (J x)‖ := congrArg norm hround.symm
      _ ≤ ‖J.inverse‖ * ‖J x‖ := J.inverse.le_opNorm (J x)
      _ ≤ C * ‖J x‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  have hε : 0 < ε := one_div_pos.mpr (mul_pos (by norm_num) (by linarith only [hK]))
  refine ⟨hε, fun x hx => ?_⟩
  refine navierStokesGaugeResidual_controls_error E T₀ Q₀ hu hC hstab x ?_
  calc
    K * ‖x.1‖ ≤ (K + 1) * ‖x.1‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ ≤ (K + 1) * ε := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 1 / 2 := by
      dsimp only [ε]
      field_simp

end
end ElmanSilvesterWathen.Chapter08
