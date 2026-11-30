/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularOutletTaylorHoodRate
import NumlibSurface.ElmanSilvesterWathen.Chapter03.OpenNaturalOutletFlux
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.BoundarySupport

/-!
# Elman, Silvester and Wathen, Chapter 3: Fitted Taylor–Hood convergence with a local natural outlet patch

This module accompanies Chapter 3 of [elman2014finite]. on a bounded connected planar Lipschitz
domain with a fixed natural outlet patch of positive outward flux. The fitted Taylor–Hood solution
uses the nodal essential trace and includes the physical natural traction load. The pressure
estimate holds in the full volume norm.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 MeasureTheory Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H3to1" => navierStokesVelocityToH1 _ (by decide : 1 ≤ 3)

set_option maxHeartbeats 5700000 in
-- The patch and its flux are fixed as the physical rectangular meshes refine.
/-- **Theorem 3.6** of [elman2014finite] on a bounded connected planar
Lipschitz domain with a fixed natural outlet patch of positive outward
flux. The fitted Taylor–Hood solution uses the nodal essential trace
and includes the physical natural traction load. The pressure estimate
holds in the full volume norm. -/
theorem theorem_3_6_rectangularMeshes_naturalOutletPatch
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
    ∃ ε > 0, ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      stokesRectangleEssentialBoundaryFitted M Γ → M.meshSize ≤ ε →
      ∀ (u : Fin 2 → SobolevEuclidean 2 3 2 Ω) (p : SobolevEuclidean 2 2 2 Ω)
        (wD : StokesBoundaryValues (B.σ.restrict Γ))
        (sN : StokesBoundaryValues (B.σ.restrict Γᶜ))
        (body : StokesVelocity Ω →L[ℝ] ℝ),
      stokesBoundaryTrace Ω T Γ (H3to1 (WithLp.toLp 2 u)) = wD →
      let ℓ := body + stokesWeakLoad Ω (stokesBoundaryTrace Ω T Γᶜ) sN
      (∀ (v : (stokesBoundaryTrace Ω T Γ).ker) (q : StokesPressure Ω),
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a) ∧
        (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) ∧
        (∀ a, (wD a : V → ℝ) =ᵐ[B.σ.restrict Γ] f a) ∧
        let lift := stokesRectangleQ2VelocityInterpolant M f
        ∃! y : StokesDiscretePair Ω (stokesRectangleQ2MixedTestSpace M T Γ)
            (stokesRectangleQ1PressureSpace M),
          mixedStokesGalerkin Ω ℓ lift y.fst y.snd ∧
          stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
            ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * M.meshSize ^ 2 *
              (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
                Real.sqrt (poissonHessianSq p)) := by
  obtain ⟨ε, hε, β, hβ, hinf⟩ := stokesRectQ2Q1MixedUniformInfSup_of_naturalOutletPatch
    T hLipschitz hconn hreg hΓ hessential x₀ hr hnatural hmeasure k s hη hnormal hρ
  obtain ⟨α, hα, hcoer⟩ := stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨C, hC, hrate⟩ := stokesFittedRectangles_secondOrder_of_uniformInfSup T
    hLipschitz hreg Γ hρ hα hβ hcoer
  exact ⟨ε, hε, C, hC, fun M S hshape hfit hm => hrate M S hshape (hinf M S hshape hfit hm)⟩

set_option maxHeartbeats 5700000 in
-- The patch and its flux are fixed as the physical rectangular meshes refine.
/-- **Theorem 3.6** of [elman2014finite] on a bounded connected planar
Lipschitz domain with an exposed open natural boundary region. The
fitted Taylor–Hood solution uses the nodal essential trace
and includes the physical natural traction load. The pressure estimate
holds in the full volume norm. -/
theorem theorem_3_6_rectangularMeshes_openNaturalOutlet
    {Ω : Opens V} (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : (hLipschitz.boundaryData hb).σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hnonempty : (O ∩ frontier (Ω : Set V)).Nonempty)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    let B := hLipschitz.boundaryData hb
    let T := hLipschitz.traceFamily hb
    ∃ ε > 0, ∃ C > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      stokesRectangleEssentialBoundaryFitted M Γ → M.meshSize ≤ ε →
      ∀ (u : Fin 2 → SobolevEuclidean 2 3 2 Ω) (p : SobolevEuclidean 2 2 2 Ω)
        (wD : StokesBoundaryValues (B.σ.restrict Γ))
        (sN : StokesBoundaryValues (B.σ.restrict Γᶜ))
        (body : StokesVelocity Ω →L[ℝ] ℝ),
      stokesBoundaryTrace Ω T Γ (H3to1 (WithLp.toLp 2 u)) = wD →
      let ℓ := body + stokesWeakLoad Ω (stokesBoundaryTrace Ω T Γᶜ) sN
      (∀ (v : (stokesBoundaryTrace Ω T Γ).ker) (q : StokesPressure Ω),
        stokesMixedForms Ω (H3to1 (WithLp.toLp 2 u), weakDeriv p 0) (v, q) = ℓ v) →
      ∃ f : Fin 2 → V → ℝ,
        (∀ a, fn (u a) =ᵐ[volume.restrict (Ω : Set V)] f a) ∧
        (∀ a, ContinuousOn (f a) (closure (Ω : Set V))) ∧
        (∀ a, (wD a : V → ℝ) =ᵐ[B.σ.restrict Γ] f a) ∧
        let lift := stokesRectangleQ2VelocityInterpolant M f
        ∃! y : StokesDiscretePair Ω (stokesRectangleQ2MixedTestSpace M T Γ)
            (stokesRectangleQ1PressureSpace M),
          mixedStokesGalerkin Ω ℓ lift y.fst y.snd ∧
          stokesVelocityGradientNorm (H3to1 (WithLp.toLp 2 u) - (lift + y.fst.val)) +
            ‖weakDeriv p 0 - (y.snd : StokesPressure Ω)‖ ≤ C * M.meshSize ^ 2 *
              (Real.sqrt (∑ a : Fin 2, poissonTopDerivativeSq (u a)) +
                Real.sqrt (poissonHessianSq p)) := by
  intro B T
  have hmeasure : 0 < B.σ O := hLipschitz.boundaryData_σ_pos_of_isOpen hb hO hnonempty
  obtain ⟨ε, hε, β, hβ, hinf⟩ := stokesRectQ2Q1MixedUniformInfSup_of_openNaturalOutlet
    T hLipschitz hconn hreg hΓ hessential hO hnatural hmeasure.ne' hρ
  obtain ⟨α, hα, hcoer⟩ := stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨C, hC, hrate⟩ := stokesFittedRectangles_secondOrder_of_uniformInfSup T
    hLipschitz hreg Γ hρ hα hβ hcoer
  exact ⟨ε, hε, C, hC, fun M S hshape hfit hm => hrate M S hshape (hinf M S hshape hfit hm)⟩

end
end ElmanSilvesterWathen.Chapter03
