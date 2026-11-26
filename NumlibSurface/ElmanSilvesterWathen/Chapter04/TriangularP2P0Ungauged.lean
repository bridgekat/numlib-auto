/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularFortinTransfer
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularJumpStabilization
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TriangularTaylorHoodUngauged

/-! # The enclosed triangular quadratic–constant Stokes pair

The quadratic velocity space and the discontinuous cell-constant pressure
space have one hydrostatic mode in the ungauged system. The pressure
coefficients are the physical values on the mesh cells.
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 EuclideanSpace Filter Matrix MeasureTheory Module Set TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} (M : Triangulation Ω) (hfront : M.FrontierSubsetEdges)

local notation "Q" => stokesTriangleMacroPressure M id
local notation "X" => stokesTriangleP2Velocity M hfront
local notation "n" => Fin (finrank ℝ X)
local notation "E" => M.elems

private theorem cellConstantExpansion_injective :
    Function.Injective (stokesTriangleMacroExpansion M id) := by
  intro a b h
  funext i
  have hne : volume (M.K i) ≠ 0 := by
    intro h
    have hpos := stokesTriangleCellArea_pos M i
    simp [Measure.real, h] at hpos
  let : (ae (volume.restrict (M.K i))).NeBot := ae_restrict_neBot.mpr hne
  have ha := stokesTriangleMacroExpansion_ae M id a i
  have hb := stokesTriangleMacroExpansion_ae M id b i
  obtain ⟨x, hx⟩ := ((h ▸ ha).symm.trans hb).exists
  exact hx

private def triangularCellConstantEquiv : (E → ℝ) ≃ₗ[ℝ] Q :=
  LinearEquiv.ofInjective _ (cellConstantExpansion_injective M)

/-- The physical cell-constant pressure basis of the full triangular pair. -/
def stokesTriangleP2P0FullPressureBasis : Basis E ℝ Q :=
  Basis.ofEquivFun (triangularCellConstantEquiv M).symm

open scoped Classical in
/-- The physical matrix forms of the enclosed ungauged triangular
quadratic-velocity and cell-constant pressure pair. -/
def stokesTriangleP2P0FullMatrices : StokesMatrixForms n E :=
  stokesMatrixForms Ω (stokesTriangleTaylorHoodFullVelocityBasis M hfront)
    (stokesTriangleP2P0FullPressureBasis M) 0

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

/-- The all-ones pressure coefficient assigns pressure one to every cell. -/
theorem stokesTriangleP2P0FullPressureBasis_one :
    ((stokesTriangleP2P0FullPressureBasis M).equivFun.symm (1 : E → ℝ) : StokesPressure Ω) =
      stokesConstantPressure Ω := by
  rw [stokesTriangleP2P0FullPressureBasis, Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  exact stokesTriangleMacroExpansion_one M id

variable (hD : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
  (hc : IsConnected (Ω : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
  (hangle : ∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i))

open scoped Classical in
include hD hb hc hθ hθ' hangle in
/-- The ungauged enclosed triangular quadratic–constant pressure Schur
kernel consists exactly of the constant coefficient line. -/
theorem stokesTriangleP2P0FullSchur_kernel :
    let K := stokesTriangleP2P0FullMatrices M hfront
    K.velocity.PosDef ∧
      (stokesPressureSchur K.velocity K.divergence 0).mulVecLin.ker = ℝ ∙ (1 : E → ℝ) := by
  obtain ⟨β, hβ, hstab⟩ := stokesTriangleP2P0_uniformInfSup_lipschitz hD hb hc hθ hθ'
  exact enclosedStokes_schur_kernel (stokesTriangleTaylorHoodFullVelocityBasis M hfront)
    (stokesTriangleP2P0FullPressureBasis M) hb (hD.traceFamily hb)
    (stokesTriangleP2Velocity_le_zeroBoundary M hfront) 1
    (stokesTriangleP2P0FullPressureBasis_one M) hβ fun p =>
      hstab M hfront hangle ⟨p.val, p.property.1⟩ p.property.2

set_option maxHeartbeats 4500000 in
-- Elaborate the full physical pressure and lifted-load coordinates together.
open scoped Classical in
include hD hb hc hθ hθ' hangle in
/-- The lifted ungauged quadratic–constant load is consistent exactly
when the prescribed velocity lift has zero total outward flux. -/
theorem stokesTriangleP2P0Full_load_iff_zeroFlux
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) :
    let K := stokesTriangleP2P0FullMatrices M hfront
    let φ := stokesTriangleTaylorHoodFullVelocityBasis M hfront
    let ψ := stokesTriangleP2P0FullPressureBasis M
    WithLp.toLp 2 (mixedStokesLoad Ω φ ψ ℓ lift) ∈
      (discreteStokesMatrix K.velocity K.divergence 0).toEuclideanLin.range ↔
        stokesBoundaryFlux Ω (hD.boundaryData hb) (hD.traceFamily hb) lift = 0 := by
  let φ := stokesTriangleTaylorHoodFullVelocityBasis M hfront
  let ψ := stokesTriangleP2P0FullPressureBasis M
  have h := stokesTriangleP2P0FullSchur_kernel M hfront hD hb hc hθ hθ' hangle
  exact enclosedStokes_load_iff_zeroFlux φ ψ (hD.traceFamily hb) PosSemidef.zero h.1 h.2
    (stokesTriangleP2P0FullPressureBasis_one M) ℓ lift

set_option maxHeartbeats 1200000 in
-- The pressure index is the physical finite cell type.
open scoped Classical in
include hD hb hc hθ hθ' hangle in
/-- On a nonempty enclosed mesh the ungauged quadratic–constant triangular
system has one hydrostatic zero eigenvalue. -/
theorem stokesTriangleP2P0Full_inertia [Nonempty E] :
    let K := stokesTriangleP2P0FullMatrices M hfront
    ∃ hHerm : (discreteStokesMatrix K.velocity K.divergence 0).IsHermitian,
      hHerm.inertia = (Fintype.card E - 1, 1, Fintype.card n) := by
  let K := stokesTriangleP2P0FullMatrices M hfront
  have h := stokesTriangleP2P0FullSchur_kernel M hfront hD hb hc hθ hθ' hangle
  have hOne : (1 : E → ℝ) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty E›
    intro he
    exact one_ne_zero (congrFun he i)
  exact ⟨_, stokesMatrix_inertia_enclosed h.1 K.divergence PosSemidef.zero hOne h.2⟩

end

end ElmanSilvesterWathen.Chapter04
