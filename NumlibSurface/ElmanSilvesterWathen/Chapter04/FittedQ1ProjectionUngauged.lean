/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter03.EnclosedQ1Velocity
import NumlibSurface.ElmanSilvesterWathen.Chapter04.EnclosedStokesUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedQ1ProjectionAssembly

/-! # Hydrostatic mode of enclosed pressure-projection stabilized Stokes

The physical cell-average projection stabilizes all full pressure modes
other than constants. The homogeneous velocity space also annihilates
constant pressure, so the Schur kernel and the lifted load compatibility
are exactly the hydrostatic mode and the total outward flux condition.
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 EuclideanSpace Matrix MeasureTheory Module Set TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I]
  [IsFiniteMeasure (volume.restrict (Ω : Set V))]
  (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
  (hI : M.triangulation.InteriorEdgesSubset)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local notation "X" => stokesRectangleQ1VelocityTestSpace M R hI
local notation "n" => Fin (finrank ℝ X)
local notation "ψ" => stokesFittedTaylorHoodFullPressureBasis M
local notation "C" => stokesFittedQ1Q1ProjectionMatrix M ψ

/-- Coefficient basis for the enclosed conforming bilinear velocity test space. -/
def stokesFittedQ1Q1FullVelocityBasis : Basis n ℝ X := by
  letI := finiteDimensional_stokesRectangleQ1VelocityTestSpace M R hI
  exact Module.finBasis ℝ X

local notation "φ" => stokesFittedQ1Q1FullVelocityBasis M R hI

/-- The physical projection-stabilized equal-order matrices in the
full pressure space of the enclosed fitted rectangle mesh. -/
def stokesFittedQ1Q1FullMatrices : StokesMatrixForms n M.Vertex :=
  stokesFittedQ1Q1Matrices M φ ψ

variable (hD : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
  (hc : IsConnected (Ω : Set V))

set_option maxHeartbeats 1800000 in
-- The physical basis identifies the coefficient line in both blocks.
include hD hb hc in
/-- The fitted enclosed projection-stabilized $Q_1$–$Q_1$ Schur kernel is
exactly the coefficient line of the constant pressure. -/
theorem stokesFittedQ1Q1FullSchur_kernel :
    let K := stokesFittedQ1Q1FullMatrices M R hI
    K.velocity.PosDef ∧
      (stokesPressureSchur K.velocity K.divergence C).mulVecLin.ker =
        ℝ ∙ (1 : M.Vertex → ℝ) := by
  classical
  let K := stokesFittedQ1Q1FullMatrices M R hI
  have hcover : frontier (Ω : Set V) ⊆ M.essentialSides (poissonRectangleDirichletSides M R) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hD.interior_closure_eq]
    rfl
  have hX := stokesRectangleQ1VelocityTestSpace_le_zeroBoundary M R hI hcover
  have hA : K.velocity.PosDef := stokesMatrixForms_velocity_posDef_of_zeroTrace Ω hb
    φ ψ C (fun u => hX u.property)
  have hC := stokesFittedQ1Q1ProjectionMatrix_posSemidef M ψ
  have hCker := stokesFittedQ1Q1ProjectionMatrix_nodal_kernel M hc
  have hBOne : K.divergenceᵀ *ᵥ (1 : M.Vertex → ℝ) = 0 := by
    change (mixedStokesDivergence Ω φ ψ)ᵀ *ᵥ (1 : M.Vertex → ℝ) = 0
    rw [← discretePressureKernel_iff_transpose_mulVec Ω φ ψ, mem_discretePressureKernel_iff]
    intro v
    have hOne : ((ψ).equivFun.symm (1 : M.Vertex → ℝ) : StokesPressure Ω) =
        stokesConstantPressure Ω := stokesFittedTaylorHoodFullPressureBasis_one M
    rw [hOne]
    exact (stokesConstantPressure_inner Ω (stokesDivergence Ω v)).trans
      (stokesDivergence_integral_eq_zero_of_fullTrace Ω (hD.traceFamily hb)
        (stokesZeroBoundaryVelocity_le_ker_trace Ω (hD.traceFamily hb) univ (hX v.property)))
  refine ⟨hA, ?_⟩
  ext q
  change (stokesPressureSchur K.velocity K.divergence C *ᵥ q = 0) ↔
    q ∈ ℝ ∙ (1 : M.Vertex → ℝ)
  rw [stokesStabilizedPressureSchur_mulVec_eq_zero_iff hA K.divergence hC,
    ← hCker]
  change (K.divergenceᵀ *ᵥ q = 0 ∧ q ∈ (C).mulVecLin.ker) ↔ q ∈ (C).mulVecLin.ker
  apply and_iff_right_of_imp
  intro hq
  rw [hCker, Submodule.mem_span_singleton] at hq
  obtain ⟨t, rfl⟩ := hq
  rw [mulVec_smul, hBOne, smul_zero]

set_option maxHeartbeats 4500000 in
-- The physical mixed basis and the lifted coefficient load elaborate together.
include hD hb hc in
/-- The assembled lifted projection-stabilized load is compatible exactly
when the prescribed velocity lift has zero total outward flux. -/
theorem stokesFittedQ1Q1Full_load_iff_zeroFlux
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) :
    let K := stokesFittedQ1Q1FullMatrices M R hI
    WithLp.toLp 2 (mixedStokesLoad Ω φ ψ ℓ lift) ∈
      (discreteStokesMatrix K.velocity K.divergence C).toEuclideanLin.range ↔
        stokesBoundaryFlux Ω (hD.boundaryData hb) (hD.traceFamily hb) lift = 0 := by
  have h := stokesFittedQ1Q1FullSchur_kernel M R hI hD hb hc
  exact enclosedStokes_load_iff_zeroFlux φ ψ (hD.traceFamily hb)
    (stokesFittedQ1Q1ProjectionMatrix_posSemidef M ψ) h.1 h.2
    (stokesFittedTaylorHoodFullPressureBasis_one M) ℓ lift

include hD hb hc in
/-- The projection-stabilized enclosed saddle matrix has precisely one
hydrostatic zero eigenvalue, with a negative count of one less than the
pressure dimension. -/
theorem stokesFittedQ1Q1Full_inertia [Nonempty I] :
    let K := stokesFittedQ1Q1FullMatrices M R hI
    ∃ hHerm : (discreteStokesMatrix K.velocity K.divergence C).IsHermitian,
      hHerm.inertia = (Fintype.card M.Vertex - 1, 1, Fintype.card n) := by
  classical
  let K := stokesFittedQ1Q1FullMatrices M R hI
  obtain ⟨hA, hKer⟩ := stokesFittedQ1Q1FullSchur_kernel M R hI hD hb hc
  have hOne : (1 : M.Vertex → ℝ) ≠ 0 := by
    let i : I := Classical.choice inferInstance
    let v : M.Vertex := ⟨(M.cells i).vertex 0, ⟨(i, 0), rfl⟩⟩
    intro hv
    exact one_ne_zero (congrFun hv v)
  exact ⟨_, stokesMatrix_inertia_enclosed hA K.divergence
    (stokesFittedQ1Q1ProjectionMatrix_posSemidef M ψ) hOne hKer⟩

end

end ElmanSilvesterWathen.Chapter04
