/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodOverlapGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter04.EnclosedStokesUngauged

/-! # The triangular Taylor–Hood hydrostatic mode

On an enclosed fitted triangulation with the three-cell overlap estimate,
the ungauged mixed problem has exactly the constant-pressure mode.
The continuous piecewise affine pressure basis is indexed by physical nodes.
The all-ones pressure coefficient vector therefore gives the homogeneous
pressure kernel and tests the compatibility of the assembled lifted load.
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 EuclideanSpace Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "P" => StokesPressure

variable {Ω : Opens V} (M : Triangulation Ω) (hfront : M.FrontierSubsetEdges)

local notation "Node" =>
  TriangleGlobalNode M (ConformingTriangleElement.node (conformingTriangleP1 M))
local notation "Q" => stokesTriangleP1Pressure M
local notation "X" => stokesTriangleP2Velocity M hfront
local notation "n" => Fin (finrank ℝ X)
local notation "e" => ContinuousLinearMap.toLinearMap
  (fnL ℝ (OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)) 1 2 Ω volume)

/-- The physical pressure basis is the $L^2$ realization of the conforming
piecewise affine nodal basis on the fitted triangulation. -/
def stokesTriangleTaylorHoodFullPressureBasis : Basis Node ℝ Q :=
  (globalNodalBasis (conformingTriangleP1 M)).map
    (Submodule.equivMapOfInjective e (fun _ _ he => fnL_injective he) (M.polySpace 2 1))

/-- A coefficient basis for the quadratic velocity space with homogeneous trace. -/
def stokesTriangleTaylorHoodFullVelocityBasis : Basis n ℝ X := by
  letI := finiteDimensional_stokesTriangleP2Velocity M hfront
  exact Module.finBasis ℝ X

open scoped Classical in
/-- The physical stiffness, divergence, and ungauged pressure mass matrices
for enclosed triangular Taylor–Hood. -/
def stokesTriangleTaylorHoodFullMatrices : StokesMatrixForms n Node :=
  stokesMatrixForms Ω (stokesTriangleTaylorHoodFullVelocityBasis M hfront)
    (stokesTriangleTaylorHoodFullPressureBasis M) 0

variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]

open scoped Classical in
/-- The all-ones coefficient vector in the physical nodal pressure basis
represents constant pressure one. -/
theorem stokesTriangleTaylorHoodFullPressureBasis_one :
    ((stokesTriangleTaylorHoodFullPressureBasis M).equivFun.symm (1 : Node → ℝ) : P Ω) =
      stokesConstantPressure Ω := by
  let b := globalNodalBasis (conformingTriangleP1 M)
  rw [Basis.equivFun_symm_apply]
  change (Q).subtype (∑ j, (1 : ℝ) • stokesTriangleTaylorHoodFullPressureBasis M j) = _
  simp only [one_smul, map_sum]
  change (∑ j, e (b j).val) = _
  rw [← map_sum]
  apply Lp.ext
  change (fun x => e (∑ j, (b j).val) x) =ᵐ[volume.restrict (Ω : Set V)] _
  simp only [ContinuousLinearMap.coe_coe, fnL_apply]
  exact (globalNodalBasis_isPoissonPartitionOfUnity (conformingTriangleP1 M)).trans
    (memLp_const (1 : ℝ)).coeFn_toLp.symm

section Stability

variable (hD : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
  (hc : IsConnected (Ω : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3)
  (hconn : (stokesTriangleDualGraph M).Connected) (hcard : 3 ≤ Fintype.card M.elems)
  (hangle : ∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i))

open scoped Classical in
include hD hb hc hθ hθ' hconn hcard hangle in
/-- On a bounded connected enclosed triangulation satisfying the Taylor–Hood
three-cell cover hypotheses, the ungauged pressure Schur kernel is the
constant coefficient line. The velocity stiffness is positive definite. -/
theorem stokesTriangleTaylorHoodFullSchur_kernel :
    let K := stokesTriangleTaylorHoodFullMatrices M hfront
    K.velocity.PosDef ∧
      (stokesPressureSchur K.velocity K.divergence 0).mulVecLin.ker = ℝ ∙ (1 : Node → ℝ) := by
  obtain ⟨β, hβ, hstab⟩ := stokesTriangleP2P1_uniformInfSup_of_edgeConnected hD hb hc hθ hθ'
  exact enclosedStokes_schur_kernel (stokesTriangleTaylorHoodFullVelocityBasis M hfront)
    (stokesTriangleTaylorHoodFullPressureBasis M) hb (hD.traceFamily hb)
    (stokesTriangleP2Velocity_le_zeroBoundary M hfront) 1
    (stokesTriangleTaylorHoodFullPressureBasis_one M) hβ
    (hstab M hfront hconn hcard hangle)

set_option maxHeartbeats 4500000 in
-- The physical mixed basis and the lifted coefficient load elaborate together.
open scoped Classical in
include hD hb hc hθ hθ' hconn hcard hangle in
/-- The lifted ungauged triangular Taylor–Hood load is consistent if and
only if the velocity lift has zero total outward flux. -/
theorem stokesTriangleTaylorHoodFull_load_iff_zeroFlux
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) :
    let K := stokesTriangleTaylorHoodFullMatrices M hfront
    let φ := stokesTriangleTaylorHoodFullVelocityBasis M hfront
    let ψ := stokesTriangleTaylorHoodFullPressureBasis M
    WithLp.toLp 2 (mixedStokesLoad Ω φ ψ ℓ lift) ∈
      (discreteStokesMatrix K.velocity K.divergence 0).toEuclideanLin.range ↔
        stokesBoundaryFlux Ω (hD.boundaryData hb) (hD.traceFamily hb) lift = 0 := by
  let φ := stokesTriangleTaylorHoodFullVelocityBasis M hfront
  let ψ := stokesTriangleTaylorHoodFullPressureBasis M
  have h := stokesTriangleTaylorHoodFullSchur_kernel M hfront hD hb hc hθ hθ' hconn hcard hangle
  exact enclosedStokes_load_iff_zeroFlux φ ψ (hD.traceFamily hb) PosSemidef.zero h.1 h.2
    (stokesTriangleTaylorHoodFullPressureBasis_one M) ℓ lift

set_option maxHeartbeats 1200000 in
-- Elaborate the physical matrix with its two finite element index types.
open scoped Classical in
include hD hb hc hθ hθ' hconn hcard hangle in
/-- The ungauged enclosed triangular Taylor–Hood matrix has one hydrostatic
zero mode. The negative count is the pressure dimension minus one, and the
positive count is the velocity dimension. -/
theorem stokesTriangleTaylorHoodFull_inertia :
    let K := stokesTriangleTaylorHoodFullMatrices M hfront
    ∃ hHerm : (discreteStokesMatrix K.velocity K.divergence 0).IsHermitian,
      hHerm.inertia = (Fintype.card Node - 1, 1, Fintype.card n) := by
  let K := stokesTriangleTaylorHoodFullMatrices M hfront
  obtain ⟨hA, hKer⟩ :=
    stokesTriangleTaylorHoodFullSchur_kernel M hfront hD hb hc hθ hθ' hconn hcard hangle
  have hnonempty : 0 < Fintype.card M.elems := (by decide : 0 < 3).trans_le hcard
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hnonempty
  have hOne : (1 : Node → ℝ) ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he (triangleGlobalNode M (conformingTriangleP1 M).node i 0))
  exact ⟨_, stokesMatrix_inertia_enclosed hA K.divergence PosSemidef.zero hOne hKer⟩

end Stability

end

end ElmanSilvesterWathen.Chapter04
