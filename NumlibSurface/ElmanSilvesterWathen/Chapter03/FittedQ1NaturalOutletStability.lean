/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.RegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1PZeroOutletStability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.OpenNaturalOutletFlux

/-!
# Elman, Silvester and Wathen, Chapter 3: Stabilized bilinear Stokes velocity on fitted domains with an open outlet

This module accompanies Chapter 3 of [elman2014finite]. Projection-stabilized Q₁–Q₁ has mesh-uniform
B-stability on bounded connected planar Lipschitz domains with an exposed natural boundary region.
The aspect-bounded meshes fit the essential frontier, and the pressure is the full physical
continuous bilinear space.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 Chapter08 ContinuousLinearMap EuclideanSpace MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)

private theorem exists_stokesMeanZero_divergenceTest_lipschitzDomain
    {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hconn : IsConnected (Ω : Set V)) :
    ∃ L > 0, ∀ p : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v := by
  obtain ⟨L, hL, G, hGnorm, hG⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz hb hconn
  refine ⟨L, hL, fun p => ⟨G p,
    (G.le_opNorm p).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩⟩
  change ‖p‖ ^ 2 ≤ ⟪(p : StokesPressure Ω), stokesDivergence Ω (G p)⟫_ℝ
  rw [show stokesDivergence Ω (G p) = (p : StokesPressure Ω) from
    congrArg Subtype.val (hG p)]
  exact (real_inner_self_eq_norm_sq (p : StokesPressure Ω)).ge

set_option maxHeartbeats 6500000 in
-- The uniform flux and the enclosed divergence lift act in the physical square-integrable spaces.
/-- Projection-stabilized Q₁–Q₁ has mesh-uniform B-stability on bounded
connected planar Lipschitz domains with an exposed natural boundary
region. The aspect-bounded meshes fit the essential frontier, and the
pressure is the full physical continuous bilinear space. -/
theorem stokesRectQ1Q1_uniform_bStable_of_openNaturalOutlet
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ γ > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      let X := stokesRectangleQ1MixedTestSpace M T Γ
      let Q := stokesRectangleQ1PressureSpace M
      ∀ z : StokesDiscretePair Ω X Q,
        γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω X Q -
          stokesRectanglePressureProjectionPenalty M X Q) z‖ := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨ε, hε, hε₁, K, hK, δ, hδ, hflux⟩ :=
    stokesQ1_exists_uniform_fluxLift_of_openNaturalOutlet T hΓ hO hnatural hmeasure hρ
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨r, hr, hball⟩ := B.isBounded.subset_ball_lt 0 (0 : V)
  obtain ⟨L, hL, hdiv⟩ := exists_stokesMeanZero_divergenceTest_lipschitzDomain
    hLipschitz B.isBounded hconn
  obtain ⟨γ, hγ, hB⟩ := exists_stokesRectangleQ1Projection_mixed_bStable_uniform_of_flux
    T Γ hLipschitz.interior_closure_eq hρ hL.le hr.le hball hK hδ hα hdiv hcoer
  exact ⟨ε, hε, hε₁, γ, hγ, fun M S ha hfit hm => hB M S ha (hflux M ha hfit hm)⟩


set_option maxHeartbeats 10000000 in
-- One uniform flux lift supplies the missing constant-pressure test.
/-- The full pressure is controlled by the mixed weak divergence and four-cell
jump on fine meshes with an exposed natural boundary region and fitted
essential sides. -/
theorem stokesRectQ1PZero_uniform_pressureControl_of_openNaturalOutlet
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    letI := B.isFiniteMeasure_volume_restrict
    ∃ ε > 0, ε ≤ 1 ∧ ∃ β > 0,
      ∀ {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {S : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M S)
      (G : StokesRectangleMacroelementGeometry A), StokesRectangleMacroelementConnectivity G →
      (∀ j, StokesRectangleMacroelementReference
        (id : Fin 4 → Fin 4) (fun i => i + 1) A j) →
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      let X := stokesRectangleQ1MixedTestSpace M T Γ
      ∀ p : Q[M], β * ‖p‖ ≤
        ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp X.subtypeL‖ +
          Real.sqrt (stokesRectangleMacroelementPressureForm A (1 / 4) p p) := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨ε, hε, hε₁, K, hK, δ, hδ, hflux⟩ :=
    stokesQ1_exists_uniform_fluxLift_of_openNaturalOutlet T hΓ hO hnatural hmeasure hρ
  obtain ⟨L, hL, hdiv⟩ := exists_stokesMeanZero_divergenceTest_lipschitzDomain
    hLipschitz B.isBounded hconn
  obtain ⟨β, hβ, hp⟩ := exists_stokesRectangleIdeal_fullPressureControl_of_flux
    T Γ hLipschitz.interior_closure_eq hρ hL.le hK hδ hdiv
  refine ⟨ε, hε, hε₁, β, hβ, ?_⟩
  intro I J _ _ _ _ M S A G hc refs hshape hfit hm X p
  exact hp A G hc refs hshape (hm.trans hε₁) (hflux M hshape hfit hm) p

set_option maxHeartbeats 10000000 in
-- The fine pressure control supplies the mixed form on the two physical subspaces.
/-- The physical ideally stabilized Q₁–P₀ form with coefficient 1/4 is
uniformly B-stable on bounded connected planar Lipschitz domains with
an exposed natural boundary region and fitted four-cell macroelements. -/
theorem stokesRectQ1PZero_uniform_bStable_of_openNaturalOutlet
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    letI := B.isFiniteMeasure_volume_restrict
    ∃ ε > 0, ε ≤ 1 ∧ ∃ γ > 0,
      ∀ {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {S : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M S)
      (G : StokesRectangleMacroelementGeometry A), StokesRectangleMacroelementConnectivity G →
      (∀ j, StokesRectangleMacroelementReference
        (id : Fin 4 → Fin 4) (fun i => i + 1) A j) →
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      let X := stokesRectangleQ1MixedTestSpace M T Γ
      ∀ z : StokesDiscretePair Ω X Q[M],
        γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω X Q[M] -
          scaledIdealNavierStokesPressurePenalty Ω X Q[M] A) z‖ := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨ε, hε, hε₁, β, hβ, hp⟩ :=
    stokesRectQ1PZero_uniform_pressureControl_of_openNaturalOutlet T hLipschitz hconn
      hΓ hO hnatural hmeasure hρ
  obtain ⟨γ, hγ, hstab⟩ := NonlinearGalerkin.exists_mixed_bStable_of_pressure_control
    hα hβ (norm_nonneg (stokesVelocityForm Ω))
  refine ⟨ε, hε, hε₁, γ, hγ, ?_⟩
  intro I J _ _ _ _ M S A G hc refs hshape hfit hm X z
  let Q := Q[M]
  let Vform := (stokesVelocityForm Ω).bilinearComp X.subtypeL X.subtypeL
  let Pform := (stokesPressureForm Ω).bilinearComp Q.subtypeL X.subtypeL
  let C := stokesRectangleMacroelementPressureForm A (1 / 4)
  let Jform := C.bilinearComp Q.subtypeL Q.subtypeL
  have hV : ‖Vform‖ ≤ ‖stokesVelocityForm Ω‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro u
    apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    exact (stokesVelocityForm Ω).le_opNorm₂ (u : StokesVelocity Ω)
      (v : StokesVelocity Ω)
  have hJ (p : Q) : 0 ≤ Jform p p := by
    change 0 ≤ stokesRectangleMacroelementPressureForm A (1 / 4) p p
    rw [stokesRectangleMacroelementPressureForm_apply]
    exact stokesRectangleMacroelementJump_nonneg A (by norm_num) _
  have hα' (u : X) : α * ‖u‖ ^ 2 ≤ Vform u u := hcoer ⟨u, u.property.2⟩
  have hp' (p : Q) : β * ‖p‖ ≤ ‖Pform p‖ + Real.sqrt (Jform p p) :=
    hp A G hc refs hshape hfit hm p
  have hz := hstab Vform Pform Jform hV hα' hJ hp' z
  exact stokesRectangleIdeal_stabilizedMixedForm_eq A X Q z ▸ hz


end
end ElmanSilvesterWathen.Chapter03
