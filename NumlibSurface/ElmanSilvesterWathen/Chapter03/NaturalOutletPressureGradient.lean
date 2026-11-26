/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedRectangularOutletPressureGradient
import NumlibSurface.ElmanSilvesterWathen.Chapter03.OpenNaturalOutletFlux

/-! # Weighted pressure-gradient stability with a local natural outlet -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section
universe u

local notation "V" => FlowSpace 2

set_option maxHeartbeats 5000000 in
-- The bilinear pressure fluctuation is compared in the physical gradient coefficients.
/-- **Lemma 3.15** of [elman2014finite] for graded fitted rectangular
meshes with a fixed outward natural boundary patch. This version
retains the full pressure norm, including the constant mode. -/
theorem lemma_3_15_rectangularMeshes_naturalOutletPatch_locally_weighted
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {Γ : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (x₀ : V) {r : ℝ} (hr : 0 < r)
    (hnatural : frontier (Ω : Set V) ∩ Metric.ball x₀ r ⊆ Γᶜ)
    (hmeasure : 0 < B.σ (Metric.ball x₀ (r / 2)))
    (k : Fin 2) (s : ℝ) {η : ℝ} (hη : 0 < η)
    (hnormal : ∀ᵐ x ∂B.σ.restrict (Metric.ball x₀ r), η ≤ s * B.ν x k)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ {I : Type u} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ p : SobolevEuclidean 2 1 2 Ω,
        let X := stokesRectangleQ1MixedTestSpace M T Γ
        c₁ * ‖weakDeriv p 0‖ - c₂ * stokesRectangleWeightedPressureGradient M p ≤
          ⨆ v : X, -stokesPressureForm Ω (weakDeriv p 0) v /
            Real.sqrt (stokesVelocityForm Ω v v) := by
  obtain ⟨ε, hε, hε₁, K, hK, δ, hδ, hflux⟩ :=
    stokesQ1_exists_uniform_fluxLift_of_naturalOutletPatch T hΓ
      x₀ hr hnatural hmeasure k s hη hnormal hρ
  exact lemma_3_15_rectangularMeshes_locally_weighted_of_flux T hLipschitz hconn hreg
    hessential hρ hε hε₁ hK hδ @hflux

set_option maxHeartbeats 5000000 in
-- On a uniform square grid the maximum cell size is the common side length.
/-- **Lemma 3.15** of [elman2014finite] for the full-pressure mixed
case. The signed discrete divergence is controlled by the physical
gradient norm. The estimate includes the uniform square grid of the
source, and also applies on suitably fitted rectangular meshes of
a bounded connected Lipschitz domain. -/
theorem lemma_3_15
    {Ω : Opens V} (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : (hLipschitz.boundaryData hb).σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hnonempty : (O ∩ frontier (Ω : Set V)).Nonempty)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    let T := hLipschitz.traceFamily hb
    ∃ ε > 0, ε ≤ 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ {I : Type u} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ p : SobolevEuclidean 2 1 2 Ω,
        let X := stokesRectangleQ1MixedTestSpace M T Γ
        c₁ * ‖weakDeriv p 0‖ - c₂ * M.meshSize * gradNorm p ≤
          ⨆ v : X, -stokesPressureForm Ω (weakDeriv p 0) v /
            Real.sqrt (stokesVelocityForm Ω v v) := by
  intro T
  have hmeasure := hLipschitz.boundaryData_σ_pos_of_isOpen hb hO hnonempty
  obtain ⟨ε, hε, hε₁, K, hK, δ, hδ, hflux⟩ :=
    stokesQ1_exists_uniform_fluxLift_of_openNaturalOutlet T hΓ hO hnatural hmeasure.ne' hρ
  obtain ⟨_, hε', hε'₁, c₁, hc₁, c₂, hc₂, h⟩ :=
    lemma_3_15_rectangularMeshes_locally_weighted_of_flux T hLipschitz hconn hreg
      hessential hρ hε hε₁ hK hδ @hflux
  refine ⟨_, hε', hε'₁, c₁, hc₁, c₂, hc₂, ?_⟩
  intro I _ _ M S hshape hfit hm p X
  refine le_trans ?_ (h M S hshape hfit hm p)
  have hW := mul_le_mul_of_nonneg_left
    (stokesRectangleWeightedPressureGradient_le_meshSize_mul M p) hc₂.le
  rw [mul_assoc]
  linarith only [hW]

end

end ElmanSilvesterWathen.Chapter03
