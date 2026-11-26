/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedNaturalOutletStabilizedSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter08.LipschitzCompactVelocityEmbedding
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevOutflowLinearization

/-! # Stabilized linearizations with physical exposed outflow -/

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)

set_option maxHeartbeats 4000000 in
-- The full pressure space uses the same outlet trace and cellwise projection as the Stokes bound.
/-- The physical fitted $Q_1$–$Q_1$ with cell-average projection
has uniform full-pressure Oseen and Newton bounds on bounded connected
planar Lipschitz domains with an exposed natural outlet. A solenoidal
outward wind has no smallness restriction. The differentiated velocity
satisfies the stated viscosity-relative bound. -/
theorem stokesRectangularOutletNaturalQ1Q1_linearization_of_outflow
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ E : NavierStokesL4Embedding Ω,
    ∃ ε > 0, ∃ α > 0, ∃ γ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ1MixedTestSpace M T Γ))
        (ψ : Basis p ℝ (stokesRectangleQ1PressureSpace M))
        (z w : StokesVelocity Ω), stokesDivergence Ω z = 0 →
        (∀ᵐ x ∂B.σ.restrict Γᶜ, 0 ≤ navierStokesNormalWindTrace T z x) →
        ∀ {ν δ κ : ℝ}, 0 ≤ δ → δ < ν → 0 ≤ κ →
        ‖navierStokesConvection Ω E‖ * ‖w‖ ≤ α * δ →
        ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * κ →
        let K := stokesFittedQ1Q1Matrices M φ ψ
        let Cz := vectorConvectionMatrix Ω E φ z
        let Dw := newtonDerivativeMatrix Ω E φ w
        let F := ν • K.velocity + (Cz + Dw)
        let L := Chapter04.stokesPressureSchur F K.divergence (ν⁻¹ • K.stabilization)
        IsUnit (stabilizedNewtonMatrix ν K.velocity Cz Dw K.divergence K.stabilization) ∧
          ∀ q,
            (((ν - δ) / (ν + κ) ^ 2) * γ) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (L *ᵥ q) ∧
            q ⬝ᵥ (L *ᵥ q) ≤ (3 / (ν - δ)) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) := by
  obtain ⟨E, _⟩ := NavierStokesL4Embedding.exists_compact_ofLipschitzDomain hLipschitz B.isBounded
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨ε, hε, β, hβ, hStokes⟩ := stokesRectangularNaturalOutletQ1Q1_uniform_schur
    T hLipschitz hconn hΓ hessential hO hnatural hmeasure hρ
  let γ := β ^ 2 / 2
  have hγ : 0 < γ := div_pos (sq_pos_of_pos hβ) (by norm_num)
  refine ⟨E, ε, hε, α, hα, γ, hγ, ?_⟩
  intro I _ _ M S hshape hfit hfine v p _ _ _ _ φ ψ z w hz hnormal ν δ κ hδ hδν hκ hnewton hwind
  have hphys (u : stokesRectangleQ1MixedTestSpace M T Γ) :
      α * ‖(u : StokesVelocity Ω)‖ ^ 2 ≤ stokesVelocityForm Ω u u :=
    hcoer ⟨_, u.property.2⟩
  obtain ⟨hA, hQ, hC, _, hform, _⟩ := by
    exact hStokes M S hshape hfit hfine φ ψ
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω :=
    hLipschitz.hasSmoothDensity B.isBounded ENNReal.ofNat_ne_top
  exact stabilizedLinearization_bounds_of_outflow T E hd hΓ
    φ ψ (fun _ hu => hu.2) (stokesFittedQ1Q1ProjectionMatrix M ψ) z w hz hnormal
    hα hγ hδ hδν hκ hphys hnewton hwind hA hQ hC (Cmax := 3) hform


set_option maxHeartbeats 7200000 in
-- The full pressure space uses the same outlet trace and four-cell jump as the Stokes bound.
/-- The physical fitted $Q_1$–$P_0$ with four-cell jump stabilization
has uniform full-pressure Oseen and Newton bounds on bounded connected
planar Lipschitz domains with an exposed natural outlet. A solenoidal
outward wind has no smallness restriction. The differentiated velocity
satisfies the stated viscosity-relative bound. -/
theorem stokesRectangularOutletNaturalQ1P0_linearization_of_outflow
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ E : NavierStokesL4Embedding Ω,
    ∃ ε > 0, ∃ α > 0, ∃ γ > 0, ∀ {I J : Type*}
      [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {S : PoissonRectangleSideRefinement M}
      (D : StokesRectangleMacroelementPartition (J := J) M S)
      (G : StokesRectangleMacroelementGeometry D), StokesRectangleMacroelementConnectivity G →
      (∀ j, StokesRectangleMacroelementReference
        (id : Fin 4 → Fin 4) (fun i => i + 1) D j) →
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ1MixedTestSpace M T Γ))
        (ψ : Basis p ℝ Q[M])
        (z w : StokesVelocity Ω), stokesDivergence Ω z = 0 →
        (∀ᵐ x ∂B.σ.restrict Γᶜ, 0 ≤ navierStokesNormalWindTrace T z x) →
        ∀ {ν δ κ : ℝ}, 0 ≤ δ → δ < ν → 0 ≤ κ →
        ‖navierStokesConvection Ω E‖ * ‖w‖ ≤ α * δ →
        ‖navierStokesConvection Ω E‖ * (‖z‖ + ‖w‖) ≤ α * κ →
        let K := stokesMatrixForms Ω φ ψ (stokesRectangleQ1P0JumpMatrix D ψ)
        let Cz := vectorConvectionMatrix Ω E φ z
        let Dw := newtonDerivativeMatrix Ω E φ w
        let F := ν • K.velocity + (Cz + Dw)
        let L := Chapter04.stokesPressureSchur F K.divergence (ν⁻¹ • K.stabilization)
        IsUnit (stabilizedNewtonMatrix ν K.velocity Cz Dw K.divergence K.stabilization) ∧
          ∀ q,
            (((ν - δ) / (ν + κ) ^ 2) * γ) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (L *ᵥ q) ∧
            q ⬝ᵥ (L *ᵥ q) ≤ ((2 + ρ ^ 8) / (ν - δ)) * (q ⬝ᵥ (K.pressureMass *ᵥ q)) := by
  obtain ⟨E, _⟩ := NavierStokesL4Embedding.exists_compact_ofLipschitzDomain hLipschitz B.isBounded
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨ε, hε, β, hβ, hStokes⟩ := stokesRectangularNaturalOutletQ1P0_uniform_schur
    T hLipschitz hconn hΓ hessential hO hnatural hmeasure hρ
  let γ := β ^ 2 / 2
  have hγ : 0 < γ := div_pos (sq_pos_of_pos hβ) (by norm_num)
  refine ⟨E, ε, hε, α, hα, γ, hγ, ?_⟩
  intro I J _ _ _ _ M S D G hc refs hshape hfit hfine v p _ _ _ _ φ ψ z w hz hnormal
    ν δ κ hδ hδν hκ hnewton hwind
  have hphys (u : stokesRectangleQ1MixedTestSpace M T Γ) :
      α * ‖(u : StokesVelocity Ω)‖ ^ 2 ≤ stokesVelocityForm Ω u u :=
    hcoer ⟨_, u.property.2⟩
  obtain ⟨hA, hQ, hC, _, hform, _⟩ := hStokes D G hc refs hshape hfit hfine φ ψ
  have hd : SobolevEuclidean.HasSmoothDensity 2 2 Ω :=
    hLipschitz.hasSmoothDensity B.isBounded ENNReal.ofNat_ne_top
  exact stabilizedLinearization_bounds_of_outflow T E hd hΓ
    φ ψ (fun _ hu => hu.2) (stokesRectangleQ1P0JumpMatrix D ψ) z w hz hnormal
    hα hγ hδ hδν hκ hphys hnewton hwind hA hQ hC (Cmax := 2 + ρ ^ 8) hform


end

end ElmanSilvesterWathen.Chapter08
