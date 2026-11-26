/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDOseenOuter
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterInexact

/-!
# Fixed inexact outer PCD on a fitted rectangular outlet

The approximate pressure diffusion solve acts on the free auxiliary
coordinates. The prescribed outlet diagonal is applied exactly. The full
physical mass and completed Oseen factor keep their original coordinates.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)
local notation "Vel[" M "," R "," Γ "]" =>
  Fin (finrank ℝ (stokesRectangleQ2MixedTestSpace M T[R] (Γ : Set V)ᶜ))

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedInexactVertexDecEq {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) : DecidableEq M.Vertex := Classical.decEq _

local instance fittedInexactFreeDecidable {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) (Γ : Set V) :
    DecidablePred (fun i : M.Vertex => i.val ∉ closure Γ) := Classical.decPred _

section OneMesh

variable {R : PoissonRectangle} {I : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V}

local notation "J" => fittedMixedPCDFreeVertex M Γ
local notation "K" => fittedOutletTaylorHoodMatrices M Γᶜ
local notation "Q" => StokesMatrixForms.pressureMass K
local notation "n" => Vel[M,R,Γ]

/-- Apply the approximate full mass solve, the completed auxiliary Oseen
factor, and the free diffusion solve with its exact unit outlet action. -/
def fittedMixedPCDInexactPressureApply (hfit : FittedPCDOutlet M Γ) (ν : ℝ)
    (w : Lp V ⊤ μ[R]) (Xf : Matrix J J ℝ) (Qhat : Matrix M.Vertex M.Vertex ℝ) :
    Matrix M.Vertex M.Vertex ℝ :=
  fittedMixedPCDComplete M Γ Xf 1 *
    fittedMixedPCDComplete M Γ (fittedMixedPCDOseen hfit ν w) ν * Qhat

set_option maxHeartbeats 4500000 in
-- Relate the free defect estimate to the original mixed Taylor–Hood mass.
/-- Weighted momentum and mass solve residuals and the free diffusion
mass-norm defect certify fixed inexact GMRES on the physical mixed
saddle system. The pressure solve keeps the outlet reaction action. -/
theorem fittedMixedPCD_inexact_outerGMRES_of_inputs
    (hfit : FittedPCDOutlet M Γ) {ν a δ : ℝ} (hν : 0 < ν) (w : Lp V ⊤ μ[R])
    (X : Matrix n n ℝ) (Xf : Matrix J J ℝ) (Qhat : Matrix M.Vertex M.Vertex ℝ)
    {ev ed em : ℝ} :
    let F₀ := ν • (K).velocity
    let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
    let P₀ := ν⁻¹ • Q
    let P := fittedMixedPCDFullPreconditioner hfit ν w
    let U := CFC.sqrt F₀
    let V₀ := CFC.sqrt P₀
    let S := CFC.sqrt (fittedMixedPCDMass hfit)
    PCDOseenOuterInputs F₀ F (K).divergence P₀ P a δ →
    ‖U⁻¹ * (F * X - 1) * U‖ ≤ ev →
    ‖S * (Xf * fittedMixedPCDLaplacian hfit - 1) * S⁻¹‖ ≤ ed →
    ‖V₀⁻¹ * Q * Qhat * V₀ - 1‖ ≤ em →
    (16 + 192 / a) * (2 * ev) + 16 * (3 * ed + em + (3 * ed) * em) ≤ a / 8 →
    PCDInexactOuterGMRESBound (navierStokesSystemMatrix F (K).divergence 0)
      (pcdOuterNumericalRangeScaling F₀ P₀ a)
      (pcdInexactTriangularApply (K).divergence X
        (fittedMixedPCDInexactPressureApply hfit ν w Xf Qhat))
      (√(1 - a ^ 2 / 4096)) := by
  intro F₀ F P₀ P U V₀ S h hv hd hm htol
  let A := fittedMixedPCDComplete M Γ (fittedMixedPCDLaplacian hfit) 1
  let G := fittedMixedPCDComplete M Γ (fittedMixedPCDOseen hfit ν w) ν
  let Xc := fittedMixedPCDComplete M Γ Xf 1
  have hmass : Q = pcdPressureMass R.cell (poissonQ1MassBasis M) :=
    (fittedOutletTaylorHood_pressureMass M Γᶜ).trans (fittedPCD_pressure_mass_eq_stokes M).symm
  have hprod : IsUnit (Q * G⁻¹ * A) := by
    rw [hmass]
    exact h.pressure_isUnit
  have hA : IsUnit A := isUnit_of_mul_isUnit_right hprod
  have hG : IsUnit G := isUnit_nonsing_inv_iff.mp
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hprod))
  have hQ : IsUnit Q := by
    rw [hmass]
    exact (pcdPressureMass_posDef (poissonQ1MassBasis M)).isUnit
  have hV : IsUnit V₀ := (pcdOuterSqrt_spec h.mass_posDef).1
  have hInv : P⁻¹ = A⁻¹ * G * (Q)⁻¹ := by
    rw [hmass]
    exact pressureConvectionDiffusionPreconditioner_inv _ G A (hmass ▸ hQ) hG hA
  have hD : ‖V₀ * Xc * A * V₀⁻¹ - 1‖ ≤ 3 * ed := by
    dsimp only [V₀, P₀]
    rw [hmass]
    exact fittedMixedPCDComplete_diffusionDefect_norm_le hfit Xf hν hd
  have hR : ‖V₀ * (A⁻¹ * G * (Q)⁻¹) * V₀‖ ≤ 2 := by
    rw [← hInv]
    exact h.pressure_inv_norm_le
  have hP : ‖V₀ * (Xc * G * Qhat - P⁻¹) * V₀‖ ≤ 2 * (3 * ed + em + (3 * ed) * em) := by
    rw [hInv]
    exact pcdInexactPressureApply_normalized_bound A G Q Xc Qhat V₀ hA hQ hV hD hm hR
  exact pcdOuterInexactGMRES_of_factors h X (Xc * G * Qhat)
    (h.velocity_inverse_error_of_residual X hv) hP (by linarith only [htol])

end OneMesh

set_option maxHeartbeats 4600000 in
-- The exact fit on the closed outlet supplies the auxiliary pressure basis.
/-- On a fixed fitted rectangular outlet, the assembled mixed Taylor–Hood
saddle operator has a mesh-uniform weighted outer GMRES rate with fixed
inexact momentum, free diffusion and full pressure mass solves. The
outlet closure and essential complement must both be fitted. -/
theorem fittedMixedPCD_inexact_outerGMRES
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := stokesRectangleOutletSubinterval R k upper a b
    ∃ ε > 0, ∃ β > 0, ∃ Cv > 0, ∃ Cp > 0,
      0 < (1 - √(1 - min 1 (β ^ 2) / 2)) / (8 * (Cv + 3 * Cp)) ∧
      ∀ {I : Type*} [Fintype I] [Nontrivial I]
        (M : PoissonRectangleQ1Mesh R.cell I) (_ref : PoissonRectangleSideRefinement M),
        (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γᶜ →
        M.meshSize ≤ ε → ∀ (hfit : stokesRectangleEssentialBoundaryFitted M (closure Γ)),
        ∀ {ν : ℝ}, 0 < ν → ∀ w : Lp V ⊤ μ[R],
        let s := min 1 (β ^ 2)
        let δ := (Cv + 3 * Cp) * ‖w‖ / ν
        δ ≤ (1 - √(1 - s / 2)) / 8 →
        let fit := fittedPCDOutlet_subinterval R M k upper ha hab hb hfit
        let K := fittedOutletTaylorHoodMatrices M Γᶜ
        let F₀ := ν • K.velocity
        let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
        let Q := K.pressureMass
        let P₀ := ν⁻¹ • Q
        let U := CFC.sqrt F₀
        let V₀ := CFC.sqrt P₀
        let S := CFC.sqrt (fittedMixedPCDMass fit)
        ∀ (X : Matrix Vel[M,R,Γ] Vel[M,R,Γ] ℝ)
          (Xf : Matrix (fittedMixedPCDFreeVertex M Γ) (fittedMixedPCDFreeVertex M Γ) ℝ)
          (Qhat : Matrix M.Vertex M.Vertex ℝ) {ev ed em : ℝ},
          ‖U⁻¹ * (F * X - 1) * U‖ ≤ ev →
          ‖S * (Xf * fittedMixedPCDLaplacian fit - 1) * S⁻¹‖ ≤ ed →
          ‖V₀⁻¹ * Q * Qhat * V₀ - 1‖ ≤ em →
          (16 + 192 / s) * (2 * ev) + 16 * (3 * ed + em + (3 * ed) * em) ≤ s / 8 →
          PCDInexactOuterGMRESBound (navierStokesSystemMatrix F K.divergence 0)
            (pcdOuterNumericalRangeScaling F₀ P₀ s)
            (pcdInexactTriangularApply K.divergence X
              (fittedMixedPCDInexactPressureApply fit ν w Xf Qhat))
            (√(1 - s ^ 2 / 4096)) := by
  intro Γ
  obtain ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, _, _, htol, hmesh⟩ :=
    fittedMixedPCDOseenOuterInputs R k upper ha hab hb hρ
  refine ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, htol, ?_⟩
  intro I _ _ M ref hshape hess hsize hfit ν hν w s δ hw fit K F₀ F Q P₀ U V₀ S
    X Xf Qhat ev ed em hv hd hm hbudget
  exact fittedMixedPCD_inexact_outerGMRES_of_inputs fit hν w X Xf Qhat
    (hmesh M ref hshape hess hsize fit hν w hw) hv hd hm hbudget

end
end ElmanSilvesterWathen.Chapter09
