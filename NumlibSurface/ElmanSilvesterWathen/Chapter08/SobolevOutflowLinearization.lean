/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter08.FittedStabilizedLinearization
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevOutflowConvection

/-! # Stabilized Oseen and Newton linearizations for outward Sobolev winds -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set TopologicalSpace

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {B : BoundaryData Ω}
variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

local notation "U" => StokesVelocity Ω
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))

set_option maxHeartbeats 2700000 in
-- The Gram pairing retains the nonnegative physical boundary transport energy.
omit [Fintype p] [DecidableEq n] [DecidableEq p] in
private theorem velocityBounds_of_outflow
    (T : B.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    {Γ : Set (FlowSpace d)} (hΓ : MeasurableSet Γ) {X : Submodule ℝ U}
    (φ : Basis n ℝ X) (htrace : X ≤ (stokesBoundaryTrace Ω T Γ).ker)
    (z w : U) (hz : stokesDivergence Ω z = 0)
    (hN : ∀ᵐ x ∂B.σ.restrict Γᶜ, 0 ≤ navierStokesNormalWindTrace T z x)
    {ν δ α κ : ℝ} (hν : 0 < ν) (hδ : 0 ≤ δ) (hα : 0 < α) (hκ : 0 ≤ κ)
    (hphys : ∀ u : X, α * ‖(u : U)‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hNewton : ‖navierStokesConvection Ω E‖ * ‖w‖ ≤ α * δ)
    (hwind : ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * κ) :
    let A := mixedStokesStiffness Ω φ
    let F := ν • A + (vectorConvectionMatrix Ω E φ z + newtonDerivativeMatrix Ω E φ w)
    (∀ x, (ν - δ) * energy A x ≤ energy F x) ∧
    (∀ x y, (y ⬝ᵥ (F *ᵥ x)) ^ 2 ≤ (ν + κ) ^ 2 * energy A x * energy A y) := by
  intro A F
  have hNw : ‖navierStokesConvection Ω E‖ * (‖(0 : U)‖ + ‖w‖) ≤ α * δ := by
    simpa only [norm_zero, zero_add] using hNewton
  have h0 : vectorConvectionMatrix Ω E φ (0 : U) = 0 := by
    ext i j
    simp [vectorConvectionMatrix]
  have hlo := (viscosity_relativeConvection Ω E φ 0 w hν hα hδ hphys hNw).1
  change ∀ x, (ν - δ) * energy A x ≤
    energy (ν • A + (vectorConvectionMatrix Ω E φ 0 + newtonDerivativeMatrix Ω E φ w)) x at hlo
  rw [h0, zero_add] at hlo
  refine ⟨fun x => (hlo x).trans ?_, (viscosity_relativeConvection Ω E φ z w
    hν hα hκ hphys hwind).2⟩
  let u := φ.equivFun.symm x
  have hu : (u : U) = ∑ i, x i • (φ i : U) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (φ.equivFun_symm_apply x)
  have hpair : energy (vectorConvectionMatrix Ω E φ z) x = navierStokesConvection Ω E z u u := by
    rw [hu]
    exact SesqForm.dotProduct_gramMatrix_mulVec_real (navierStokesConvection Ω E z)
      (fun i => (φ i : U)) x x
  have hac : 0 ≤ energy (vectorConvectionMatrix Ω E φ z) x :=
    hpair.symm ▸ navierStokesConvection_self_nonneg_of_outflow T E hd hΓ z u hz
      (htrace u.property) hN
  change energy (ν • A + newtonDerivativeMatrix Ω E φ w) x ≤
    energy (ν • A + (vectorConvectionMatrix Ω E φ z + newtonDerivativeMatrix Ω E φ w)) x
  simp only [add_mulVec, dotProduct_add]
  linarith only [hac]

set_option maxHeartbeats 3200000 in
-- The fixed pressure Schur bound is compared in the same physical bases.
/-- For a weakly solenoidal Sobolev wind with nonnegative outward trace,
the assembled stabilized Oseen matrix is invertible whenever its Stokes
pressure Schur form has a positive mass lower bound. The wind size affects
the lower Schur constant through continuity. For the Newton derivative
the independent second velocity is subject to a viscosity-relative bound. -/
theorem stabilizedLinearization_bounds_of_outflow
    (T : B.TraceFamily) (E : NavierStokesL4Embedding Ω)
    (hd : SobolevEuclidean.HasSmoothDensity d 2 Ω)
    {Γ : Set (FlowSpace d)} (hΓ : MeasurableSet Γ)
    {X : Submodule ℝ U} {Y : Submodule ℝ (StokesPressure Ω)}
    (φ : Basis n ℝ X) (ψ : Basis p ℝ Y) (htrace : X ≤ (stokesBoundaryTrace Ω T Γ).ker)
    (C : Matrix p p ℝ) (z w : U) (hz : stokesDivergence Ω z = 0)
    (hN : ∀ᵐ x ∂B.σ.restrict Γᶜ, 0 ≤ navierStokesNormalWindTrace T z x)
    {ν δ α γ κ Cmax : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hδ : 0 ≤ δ) (hδν : δ < ν) (hκ : 0 ≤ κ)
    (hphys : ∀ u : X, α * ‖(u : U)‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hNewton : ‖navierStokesConvection Ω E‖ * ‖w‖ ≤ α * δ)
    (hwind : ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * κ) :
    let K := stokesMatrixForms Ω φ ψ C
    K.velocity.PosDef → K.pressureMass.PosDef → C.PosSemidef →
    (∀ q, γ * energy K.pressureMass q ≤
        energy (Chapter04.stokesPressureSchur K.velocity K.divergence C) q ∧
      energy (Chapter04.stokesPressureSchur K.velocity K.divergence C) q ≤
        Cmax * energy K.pressureMass q) →
    let Cz := vectorConvectionMatrix Ω E φ z
    let Dw := newtonDerivativeMatrix Ω E φ w
    let F := ν • K.velocity + (Cz + Dw)
    let S := Chapter04.stokesPressureSchur F K.divergence (ν⁻¹ • C)
    IsUnit (stabilizedNewtonMatrix ν K.velocity Cz Dw K.divergence C) ∧
      ∀ q, (((ν - δ) / (ν + κ) ^ 2) * γ) * energy K.pressureMass q ≤ energy S q ∧
        energy S q ≤ (Cmax / (ν - δ)) * energy K.pressureMass q := by
  intro K hA hQ hC hbnd
  obtain ⟨hFlo, hFhi⟩ := velocityBounds_of_outflow T E hd hΓ φ htrace z w hz hN
    (hδ.trans_lt hδν) hδ hα hκ hphys hNewton hwind
  exact stabilizedLinearization_bounds_of_velocityBounds Ω E φ ψ C z w hγ hδ hδν hκ
    hA hQ hC hbnd hFlo hFhi

end

end ElmanSilvesterWathen.Chapter08
