/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.OpenNaturalOutletFlux
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularMixedTaylorHood
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedRectangularOutletSchur

/-! # Physical Taylor–Hood Schur intervals on fitted meshes with an open outlet -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module Set TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

private theorem pencilSpectrum_subset_of_quadratic_bounds {p : Type*} [Fintype p] [DecidableEq p]
    {S Q : Matrix p p ℝ} (hQ : Q.PosDef) {l h : ℝ}
    (hbound : ∀ q : p → ℝ, l * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ∧
      q ⬝ᵥ (S *ᵥ q) ≤ h * (q ⬝ᵥ (Q *ᵥ q))) :
    pencilSpectrum S Q ⊆ Icc l h := by
  intro μ hμ
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists S Q μ).mp hμ
  have hmass := hQ.dotProduct_mulVec_pos hq
  rw [star_trivial] at hmass
  obtain ⟨hl, hu⟩ := hbound q
  rw [he, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hmass, le_of_mul_le_mul_right hu hmass⟩

set_option maxHeartbeats 4500000 in
-- The divergence dual and the coefficient matrices use the same full physical pressure.
/-- The full Taylor–Hood Schur pencil on whole-side fitted rectangular
meshes of a bounded connected Lipschitz domain with an exposed natural
region has a mesh-uniform positive lower bound and the upper bound two. -/
theorem stokesRectangularNaturalOutletQ2Q1_uniform_schur
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ2MixedTestSpace M T Γ))
        (ψ : Basis p ℝ (stokesRectangleQ1PressureSpace M)),
        let K := stokesMatrixForms Ω φ ψ 0
        let S := Chapter04.stokesPressureSchur K.velocity K.divergence 0
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ S.PosDef ∧
          pencilSpectrum S K.pressureMass ⊆ Icc (β ^ 2) 2 := by
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨ε, hε, β, hβ, hinf⟩ := stokesRectQ2Q1MixedUniformInfSup_of_openNaturalOutlet
    T hLipschitz hconn hreg hΓ hessential hO hnatural hmeasure hρ
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I _ _ M S hshape hfit hm v p _ _ _ _ φ ψ
  obtain ⟨hA, hQ, hS, hform⟩ := stokesMatrixForms_schur_bounds_of_dual_infSup Ω φ ψ hα hβ
    (fun u => hcoer ⟨u, u.property.2⟩) (hinf M S hshape hfit hm)
  exact ⟨hA, hQ, hS, pencilSpectrum_subset_of_quadratic_bounds hQ hform⟩

set_option maxHeartbeats 4500000 in
-- The degree-two velocity is the actual restricted-trace subspace of the conforming pair.
/-- The full triangular Taylor–Hood Schur pencil has a positive uniform
lower bound on sufficiently fine angle-regular fitted meshes with an
exposed natural region. Its upper constant is two. -/
theorem stokesTriangularNaturalOutletP2P1_uniform_schur
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ ε > 0, ∃ β > 0, ∀ (M : Triangulation Ω),
      3 ≤ Fintype.card M.elems →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex M i)) →
      (∃ edges : Finset (M.elems × Fin 3),
        (∀ e ∈ edges, M.IsBoundaryEdge e.1 e.2) ∧ triangleEssentialEdgeUnion M edges = Γ) →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesTriangleP2MixedVelocity M T Γ))
        (ψ : Basis p ℝ (stokesTriangleP1Pressure M)),
        let K := stokesMatrixForms Ω φ ψ 0
        let S := Chapter04.stokesPressureSchur K.velocity K.divergence 0
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ S.PosDef ∧
          pencilSpectrum S K.pressureMass ⊆ Icc (β ^ 2) 2 := by
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨ε, hε, β, hβ, hinf⟩ := stokesTriangleP2P1Mixed_uniformInfSup_of_openNaturalOutlet
    T hLipschitz hconn hΓ hessential hO hnatural hmeasure hθ hθ'
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro M hcard hshape hfit hm v p _ _ _ _ φ ψ
  obtain ⟨hA, hQ, hS, hform⟩ := stokesMatrixForms_schur_bounds_of_dual_infSup Ω φ ψ hα hβ
    (fun u => hcoer ⟨u, u.property.2⟩) (hinf M hcard hshape hfit hm)
  exact ⟨hA, hQ, hS, pencilSpectrum_subset_of_quadratic_bounds hQ hform⟩

end

end ElmanSilvesterWathen.Chapter04
