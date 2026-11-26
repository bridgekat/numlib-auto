/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterInexact
import NumlibSurface.ElmanSilvesterWathen.Chapter09.TriangularEnclosedPCDOuter

/-!
# Fixed inexact outer PCD for enclosed triangular Taylor–Hood

The momentum and auxiliary pressure operators are the physical Galerkin
matrices. The fixed approximate solves act on the original velocity
coordinates and the physical volume-mean pressure quotient.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set TopologicalSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "Q[" T "]" => triangularPCDQuotientMatrix T (triangularPCDMass T)
local notation "p[" T "]" => Fin (finrank ℝ (triangularPCDVolumeGauge T))
local notation "n[" T "," h "]" => Fin (finrank ℝ (stokesTriangleP2Velocity T h))

set_option maxHeartbeats 3600000 in
-- Instantiate the fixed-apply bound in the physical quotient and full velocity bases.
/-- The actual enclosed triangular Taylor–Hood saddle system has a
mesh-uniform weighted outer GMRES rate for fixed inexact inverse
applications with the stated tolerances. The physical Oseen matrix is
used in every outer product and in the residual. -/
theorem triangularPCD_inexact_outerGMRES
    {D : Opens V} [IsFiniteMeasure μ[D]]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ Cᵥ > 0, ∃ Cₚ > 0,
      0 < (1 - √(1 - a / 2)) / (8 * (Cᵥ + Cₚ)) ∧
      ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges),
        (stokesTriangleDualGraph T).Connected → 3 ≤ Fintype.card T.elems →
        (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
        ∀ (W : EnclosedPCDWind (hD.boundaryData hb)) {ν : ℝ}, 0 < ν →
          let δ := (Cᵥ + Cₚ) * ‖W.toLp‖ / ν
          δ ≤ (1 - √(1 - a / 2)) / 8 →
          let F₀ := ν • (stokesTriangleTaylorHoodFullMatrices T hfront).velocity
          let F := triangularPCDVelocityOseen T hfront ν W
          let B := triangularPCDQuotientDivergence T hfront
          let P₀ := ν⁻¹ • Q[T]
          let P := triangularPCDQuotientPreconditioner T ν W
          ∀ (X : Matrix n[T,hfront] n[T,hfront] ℝ) (Y : Matrix p[T] p[T] ℝ) {ev ep : ℝ},
            ‖CFC.sqrt F₀ * (X - F⁻¹) * CFC.sqrt F₀‖ ≤ ev →
            ‖CFC.sqrt P₀ * (Y - P⁻¹) * CFC.sqrt P₀‖ ≤ ep →
            (16 + 192 / a) * ev + 8 * ep ≤ a / 8 →
            PCDInexactOuterGMRESBound (navierStokesSystemMatrix F B 0)
              (pcdOuterNumericalRangeScaling F₀ P₀ a) (pcdInexactTriangularApply B X Y)
              (√(1 - a ^ 2 / 4096)) := by
  obtain ⟨a, ha, Cv, hCv, Cp, hCp, htol, hmesh⟩ :=
    triangularPCD_smallWind_outerInputs hD hb hc hθ hθ'
  refine ⟨a, ha, Cv, hCv, Cp, hCp, htol, ?_⟩
  intro T hfront hconn hcard hangle W ν hν δ hwind F₀ F B P₀ P X Y ev ep hv hp hbudget
  exact pcdOuterInexactGMRES_of_factors
    (hmesh T hfront hconn hcard hangle W hν hwind) X Y hv hp hbudget

section PressureFactors

variable {D : Opens V} (T : Triangulation D) (hfront : T.FrontierSubsetEdges)
  {B : BoundaryData D} (W : EnclosedPCDWind B) (ν : ℝ)

local notation "F₀" =>
  ν • StokesMatrixForms.velocity (stokesTriangleTaylorHoodFullMatrices T hfront)
local notation "F" => triangularPCDVelocityOseen T hfront ν W
local notation "Bq" => triangularPCDQuotientDivergence T hfront
local notation "P₀" => ν⁻¹ • Q[T]
local notation "P" => triangularPCDQuotientPreconditioner T ν W
local notation "Ap" => triangularPCDQuotientMatrix T (triangularPCDLaplacian T)
local notation "Fp" => triangularPCDQuotientMatrix T (triangularPCDOseen T ν W)
local notation "S" => CFC.sqrt P₀

set_option maxHeartbeats 3200000 in
-- Derive the combined pressure error directly for the assembled quotient factors.
/-- The physical triangular operator permits inexact quotient diffusion
and mass solves in addition to the inexact velocity solve. Keeping either
pressure solve exact is allowed by taking its error bound to be zero. -/
theorem triangularPCD_inexact_outerGMRES_pressureFactors
    {a δ : ℝ} (h : PCDOseenOuterInputs F₀ F Bq P₀ P a δ)
    (X : Matrix n[T,hfront] n[T,hfront] ℝ) (Ahat Qhat : Matrix p[T] p[T] ℝ)
    {ev ea em : ℝ}
    (hv : ‖CFC.sqrt F₀ * (X - (F)⁻¹) * CFC.sqrt F₀‖ ≤ ev)
    (ha : ‖S * Ahat * Ap * (S)⁻¹ - 1‖ ≤ ea)
    (hm : ‖(S)⁻¹ * Q[T] * Qhat * S - 1‖ ≤ em)
    (htol : (16 + 192 / a) * ev + 16 * (ea + em + ea * em) ≤ a / 8) :
    PCDInexactOuterGMRESBound (navierStokesSystemMatrix F Bq 0)
      (pcdOuterNumericalRangeScaling F₀ P₀ a)
      (pcdInexactTriangularApply Bq X (Ahat * Fp * Qhat))
      (√(1 - a ^ 2 / 4096)) := by
  have hprod : IsUnit (Q[T] * (Fp)⁻¹ * Ap) := h.pressure_isUnit
  have hAp : IsUnit Ap := isUnit_of_mul_isUnit_right hprod
  have hFp : IsUnit Fp := isUnit_nonsing_inv_iff.mp
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hprod))
  have hQ : IsUnit Q[T] := (triangularPCDQuotientMass_posDef T).isUnit
  have hS : IsUnit S := (pcdOuterSqrt_spec h.mass_posDef).1
  have hInv : (P)⁻¹ = (Ap)⁻¹ * Fp * (Q[T])⁻¹ :=
    pressureConvectionDiffusionPreconditioner_inv Q[T] Fp Ap hQ hFp hAp
  have hnorm : ‖S * ((Ap)⁻¹ * Fp * (Q[T])⁻¹) * S‖ ≤ 2 := by
    rw [← hInv]
    exact h.pressure_inv_norm_le
  have hP : ‖S * (Ahat * Fp * Qhat - (P)⁻¹) * S‖ ≤ 2 * (ea + em + ea * em) := by
    rw [hInv]
    exact pcdInexactPressureApply_normalized_bound Ap Fp Q[T] Ahat Qhat S hAp hQ hS ha hm hnorm
  exact pcdOuterInexactGMRES_of_factors h X _ hv hP (by linarith only [htol])

end PressureFactors

end
end ElmanSilvesterWathen.Chapter09
