/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularMixedTaylorHood
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter04.EnclosedStokesUngauged

/-! # The physical hydrostatic mode of fitted Taylor–Hood -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 EuclideanSpace Matrix MeasureTheory Module Set SobolevMultiIndex
open TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I]
variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable (M : PoissonRectangleQ1Mesh Ω I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local notation "Q" => stokesRectangleQ1PressureSpace M
local notation "X" => stokesRectangleQ2VelocitySpace M
local notation "n" => Fin (finrank ℝ (stokesRectangleQ2VelocitySpace M))

/-- The ungauged pressure field with specified physical $Q_1$ vertex values. -/
def stokesFittedTaylorHoodFullPressureEquiv : (M.Vertex → ℝ) ≃ₗ[ℝ] Q :=
  M.q1NodalInterpolation.trans
    (Submodule.equivMapOfInjective _ (fun _ _ h => fnL_injective h) M.q1Space)

/-- The continuous bilinear pressure basis of the ungauged system. -/
def stokesFittedTaylorHoodFullPressureBasis : Basis M.Vertex ℝ Q :=
  Basis.ofEquivFun (stokesFittedTaylorHoodFullPressureEquiv M).symm

/-- The ungauged fitted Taylor–Hood stiffness, divergence and pressure mass. -/
def stokesFittedTaylorHoodFullMatrices : StokesMatrixForms n M.Vertex :=
  stokesMatrixForms Ω (stokesFittedTaylorHoodVelocityBasis M)
    (stokesFittedTaylorHoodFullPressureBasis M) 0

/-- The all-ones coefficient vector gives the physical constant pressure. -/
theorem stokesFittedTaylorHoodFullPressureBasis_one :
    ((stokesFittedTaylorHoodFullPressureBasis M).equivFun.symm (fun _ => 1) :
      StokesPressure Ω) = stokesConstantPressure Ω := by
  rw [stokesFittedTaylorHoodFullPressureBasis, Basis.equivFun_ofEquivFun,
    LinearEquiv.symm_symm]
  exact stokesFittedTaylorHood_nodal_one M

section Stability

variable [Nontrivial I] (R : PoissonRectangleSideRefinement M)
  (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
  (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (hc : IsConnected (Ω : Set V))
  {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)

set_option maxHeartbeats 4500000 in
-- Use the geometric inf–sup estimate in the mean-zero subspace of the ungauged system.
include R hLipschitz hb hreg hc hρ ha in
/-- The fitted enclosed Taylor–Hood velocity stiffness is positive definite.
The ungauged pressure Schur kernel is exactly the constant coefficient line. -/
theorem stokesFittedTaylorHoodFullSchur_kernel :
    let K := stokesFittedTaylorHoodFullMatrices M
    K.velocity.PosDef ∧
      (stokesPressureSchur K.velocity K.divergence 0).mulVecLin.ker =
        ℝ ∙ (1 : M.Vertex → ℝ) := by
  classical
  obtain ⟨L, hL, G, hG, hRight⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz hb hc
  have hLift (q : stokesMeanZeroPressure Ω) : ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v := by
    refine ⟨G q, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure Ω), stokesDivergence Ω (G q)⟫_ℝ
    have he : stokesDivergence Ω (G q) = (q : StokesPressure Ω) :=
      congrArg Subtype.val (hRight q)
    rw [he, real_inner_self_eq_norm_sq]
    rfl
  obtain ⟨β, hβ, hStable⟩ :=
    stokesRectQ2Q1UniformInfSup_connected Ω hb hreg hc.isPreconnected hρ hL.le hLift
  have hX : X ≤ stokesZeroBoundaryVelocity Ω :=
    fun _ hu a => (hu a).2
  exact enclosedStokes_schur_kernel (stokesFittedTaylorHoodVelocityBasis M)
    (stokesFittedTaylorHoodFullPressureBasis M) hb (hLipschitz.traceFamily hb) hX 1
    (stokesFittedTaylorHoodFullPressureBasis_one M) hβ (hStable M R ha)

set_option maxHeartbeats 6500000 in
-- The coefficient load sums to the trace pairing of the physical constant pressure.
include R hreg hc hρ ha in
/-- The assembled ungauged Stokes system is consistent exactly when the
essential velocity lift has zero total outward flux. -/
theorem stokesFittedTaylorHoodFull_load_iff_zeroFlux
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) :
    let K := stokesFittedTaylorHoodFullMatrices M
    let φ := stokesFittedTaylorHoodVelocityBasis M
    let ψ := stokesFittedTaylorHoodFullPressureBasis M
    let B := hLipschitz.boundaryData hb
    WithLp.toLp 2 (mixedStokesLoad Ω φ ψ ℓ lift) ∈
      (discreteStokesMatrix K.velocity K.divergence 0).toEuclideanLin.range ↔
        stokesBoundaryFlux Ω B (hLipschitz.traceFamily hb) lift = 0 := by
  let φ := stokesFittedTaylorHoodVelocityBasis M
  let ψ := stokesFittedTaylorHoodFullPressureBasis M
  have h := stokesFittedTaylorHoodFullSchur_kernel M R hLipschitz hb hreg hc hρ ha
  exact enclosedStokes_load_iff_zeroFlux φ ψ (hLipschitz.traceFamily hb)
    PosSemidef.zero h.1 h.2 (stokesFittedTaylorHoodFullPressureBasis_one M) ℓ lift

set_option maxHeartbeats 1800000 in
-- A physical vertex witnesses the nonzero hydrostatic coefficient vector.
include R hLipschitz hb hreg hc hρ ha in
/-- The enclosed fitted Taylor–Hood saddle matrix has one zero eigenvalue.
The positive count is the velocity dimension and the negative count is the
pressure dimension minus one. -/
theorem stokesFittedTaylorHoodFull_inertia :
    let K := stokesFittedTaylorHoodFullMatrices M
    ∃ hHerm : (discreteStokesMatrix K.velocity K.divergence 0).IsHermitian,
      hHerm.inertia = (Fintype.card M.Vertex - 1, 1, Fintype.card n) := by
  classical
  let K := stokesFittedTaylorHoodFullMatrices M
  obtain ⟨hA, hKer⟩ := stokesFittedTaylorHoodFullSchur_kernel M R hLipschitz hb hreg hc hρ ha
  have hOne : (1 : M.Vertex → ℝ) ≠ 0 := by
    let i : I := Classical.choice inferInstance
    let v : M.Vertex := ⟨(M.cells i).vertex 0, ⟨(i, 0), rfl⟩⟩
    intro hv
    exact one_ne_zero (congrFun hv v)
  exact ⟨_, stokesMatrix_inertia_enclosed hA K.divergence PosSemidef.zero hOne hKer⟩

end Stability

end
end ElmanSilvesterWathen.Chapter04
