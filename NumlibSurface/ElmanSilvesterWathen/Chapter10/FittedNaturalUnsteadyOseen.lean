/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedNaturalOutletSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter08.LipschitzCompactVelocityEmbedding
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FittedMixedQ2VelocityMass
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FittedUnsteadyOseen

/-! # The full-pressure unsteady Oseen limit on fitted exposed natural boundaries -/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Filter Matrix MeasureTheory Module
  Set TopologicalSpace
open scoped Matrix Topology

noncomputable section

local notation "V" => FlowSpace 2

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype
attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 9000000 in
-- The full pressure and the free velocity hats use the same fitted space as the Stokes pencil.
open scoped Classical in
/-- **Section 10.3** of [elman2014finite] for fitted rectangular
Taylor–Hood on bounded connected planar Lipschitz domains with an exposed
natural boundary region. The actual free-node velocity basis gives
mesh-uniform constants $16/25$ and $4$ comparing the zero-step Schur
limit to half the diagonal-mass pressure Laplacian. For each fixed
mesh, viscosity and wind, the unsteady system is invertible at all
sufficiently small step sizes. -/
theorem fittedNaturalOutlet_unsteadyOseen_smallStep_schur
    {Ω : Opens V} (hΩ : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : (hΩ.boundaryData hb).σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hne : (O ∩ frontier (Ω : Set V)).Nonempty) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ E : NavierStokesL4Embedding Ω,
    ∃ η > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ hfit : stokesRectangleEssentialBoundaryFitted M Γ,
      M.meshSize ≤ η →
      ∀ (w : StokesVelocity Ω) (ν : ℝ),
      let φ := fittedMixedQ2VelocityBasis M hΩ hb hΓ hfit
      let ψ := stokesFittedTaylorHoodFullPressureBasis M
      let B := mixedStokesDivergence Ω φ ψ
      let Q := unsteadyVelocityMass Ω φ
      let A := mixedStokesStiffness Ω φ
      let N := vectorConvectionMatrix Ω E φ w
      let L := pressureDivergenceLaplacian (diagonal Q.diag) B
      let C := (2 : ℝ)⁻¹ • pressureDivergenceLaplacian Q B
      Function.Injective Bᵀ.mulVec ∧ L.PosDef ∧
        (∃ ε > 0, ∀ k : ℝ, |k| < ε →
          Function.Injective (unsteadyOseenMatrix Q A N B ν k).mulVec) ∧
        Tendsto (unsteadyOseenSchur Q A N B ν) (𝓝 0) (𝓝 C) ∧
        ∀ q : M.Vertex → ℝ, (16 / 25) * ((q ⬝ᵥ (L *ᵥ q)) / 2) ≤ q ⬝ᵥ (C *ᵥ q) ∧
          q ⬝ᵥ (C *ᵥ q) ≤ 4 * ((q ⬝ᵥ (L *ᵥ q)) / 2) := by
  let tr := hΩ.traceFamily hb
  obtain ⟨E, _⟩ := NavierStokesL4Embedding.exists_compact_ofLipschitzDomain hΩ hb
  have hσ := hΩ.boundaryData_σ_pos_of_isOpen hb hO hne
  obtain ⟨η, hη, β, hβ, hstable⟩ :=
    stokesRectangularNaturalOutletQ2Q1_uniform_schur tr hΩ hconn hΩ.interior_closure_eq
      hΓ hessential hO hnatural hσ.ne' hρ
  refine ⟨E, η, hη, ?_⟩
  intro I _ _ M S ha hfit hm w ν φ ψ B Q A N L C
  have hS : (Chapter04.stokesPressureSchur A B 0).PosDef :=
    (hstable M S ha hfit hm φ ψ).2.2.1
  have hB : Function.Injective Bᵀ.mulVec := by
    intro x y hxy
    apply hS.mulVec_injective
    simp only [Chapter04.stokesPressureSchur, add_zero, ← mulVec_mulVec]
    exact congrArg (fun q => B *ᵥ (A⁻¹ *ᵥ q)) hxy
  have hQ : Q.PosDef := unsteadyVelocityMass_posDef Ω φ
  have hT := unsteadyMassDiagonal_posDef hQ
  have hL : L.PosDef := unsteady_ap_posDef hT B hB
  obtain ⟨ε, hε, hinv⟩ := unsteadyOseen_eventually_isUnit A N B ν hQ hB
  have hInv (k : ℝ) (hk : |k| < ε) : Function.Injective (unsteadyOseenMatrix Q A N B ν k).mulVec :=
    @Matrix.mulVec_injective_of_isUnit _ ℝ _ _ (fun a b => instDecidableEqSum a b) _ (hinv k hk)
  refine ⟨hB, hL, ⟨ε, hε, hInv⟩, small_step_oseen_schur Q A N B ν hQ.isUnit, fun q => ?_⟩
  have hcomp := unsteadyPressureGram_massComparison hQ hT B
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 25 / 16)
    (fittedMixedQ2VelocityMass_diagonalBounds M hΩ hb hΓ hfit) q
  simp only [show (25 / 16 : ℝ)⁻¹ = 16 / 25 by norm_num,
    show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hcomp
  change _ ≤ q ⬝ᵥ (C *ᵥ q) ∧ q ⬝ᵥ (C *ᵥ q) ≤ _
  simp only [C, smul_mulVec, dotProduct_smul, smul_eq_mul]
  constructor
  · convert mul_le_mul_of_nonneg_left hcomp.1 (by norm_num : 0 ≤ (2 : ℝ)⁻¹) using 1
    ring
  · convert mul_le_mul_of_nonneg_left hcomp.2 (by norm_num : 0 ≤ (2 : ℝ)⁻¹) using 1
    ring

end

end ElmanSilvesterWathen.Chapter10
