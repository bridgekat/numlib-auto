/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter03.FittedQ1NaturalOutletStability
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedRectangularOutletJumpSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedRectangularOutletProjectionSchur

/-! # Stabilized pressure Schur intervals on fitted exposed natural boundaries -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "Q[" M "]" => LinearMap.range (stokesRectanglePZeroExpansion M)
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term => `($x ⬝ᵥ ($A *ᵥ $x))

set_option maxHeartbeats 7500000 in
-- Transfer the continuous dual pressure bound to an exact physical matrix.
private theorem schur_bounds_of_stabilizedPressureControl {Ω : Opens V}
    {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}
    {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Q) (C : Matrix p p ℝ)
    {α β κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : C.PosSemidef)
    (hcoer : ∀ u : X, α * ‖u‖ ^ 2 ≤ stokesVelocityForm Ω u u)
    (hcontrol : ∀ q : p → ℝ, β * ‖(ψ.equivFun.symm q : StokesPressure Ω)‖ ≤
      ‖(stokesPressureForm Ω (ψ.equivFun.symm q : StokesPressure Ω)).comp X.subtypeL‖ +
        Real.sqrt (energy C q))
    (hupper : ∀ q, energy C q ≤ κ * energy (stokesMatrixForms Ω φ ψ C).pressureMass q) :
    let K := stokesMatrixForms Ω φ ψ C
    let L := Chapter04.stokesPressureSchur K.velocity K.divergence C
    K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ C.PosSemidef ∧ L.PosDef ∧
      (∀ q, (β ^ 2 / 2) * energy K.pressureMass q ≤ energy L q ∧
        energy L q ≤ (2 + κ) * energy K.pressureMass q) ∧
      pencilSpectrum L K.pressureMass ⊆ Icc (β ^ 2 / 2) (2 + κ) := by
  let K := stokesMatrixForms Ω φ ψ C
  let L := Chapter04.stokesPressureSchur K.velocity K.divergence C
  have hA : K.velocity.PosDef := mixedStokesStiffness_posDef Ω φ fun u hu => by
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    exact (mul_pos hα (sq_pos_of_pos hnorm)).trans_le (hcoer u)
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef Ω φ ψ C
  have hlo (q : p → ℝ) : (β ^ 2 / 2) * energy K.pressureMass q ≤ energy L q :=
    stokesMatrixForms_schur_lower_of_pressureControl φ ψ C hA hC hβ.le q (hcontrol q)
  have hhi (q : p → ℝ) : energy L q ≤ (2 + κ) * energy K.pressureMass q := by
    have hdiv := stokesMatrixForms_schur_upper_planar Ω φ ψ C hA q
    change energy (Chapter03.stokesPressureSchur K.velocity K.divergence + C) q ≤ _
    rw [add_mulVec, dotProduct_add, add_mul]
    exact add_le_add hdiv (hupper q)
  have hL : L.PosDef := by
    have hs : L.PosSemidef := by
      simpa only [L, Chapter04.stokesPressureSchur, add_zero] using
        (Chapter04.stokesPressureSchur_posSemidef hA K.divergence).add hC
    refine PosDef.of_dotProduct_mulVec_pos hs.1 fun q hq => ?_
    have hw : 0 < energy K.pressureMass q := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
    exact (mul_pos (div_pos (sq_pos_of_pos hβ) (by norm_num)) hw).trans_le (hlo q)
  refine ⟨hA, hQ, hC, hL, fun q => ⟨hlo q, hhi q⟩, ?_⟩
  intro μ hμ
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists L K.pressureMass μ).mp hμ
  have hw : 0 < energy K.pressureMass q := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hq
  have h₁ := hlo q
  have h₂ := hhi q
  rw [he, dotProduct_smul, smul_eq_mul] at h₁ h₂
  exact ⟨le_of_mul_le_mul_right h₁ hw, le_of_mul_le_mul_right h₂ hw⟩

set_option maxHeartbeats 6500000 in
-- The full pressure expansion uses precisely the jump penalty of the physical partition.
/-- The four-cell stabilized $Q_1$–$P_0$ Schur pencil on a fitted planar
Lipschitz domain with an exposed natural region satisfies a uniform lower
bound in physical pressure mass and the upper constant $2+
ho^8$. -/
theorem stokesRectangularNaturalOutletQ1P0_uniform_schur
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ∃ β > 0, ∀ {I J : Type*}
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
        (ψ : Basis p ℝ Q[M]),
        let C := stokesRectangleQ1P0JumpMatrix D ψ
        let K := stokesMatrixForms Ω φ ψ C
        let L := Chapter04.stokesPressureSchur K.velocity K.divergence C
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ C.PosSemidef ∧ L.PosDef ∧
          (∀ q, (β ^ 2 / 2) * energy K.pressureMass q ≤ energy L q ∧
            energy L q ≤ (2 + ρ ^ 8) * energy K.pressureMass q) ∧
          pencilSpectrum L K.pressureMass ⊆ Icc (β ^ 2 / 2) (2 + ρ ^ 8) := by
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨ε, hε, _, β, hβ, hcontrol⟩ :=
    stokesRectQ1PZero_uniform_pressureControl_of_openNaturalOutlet T hLipschitz hconn
      hΓ hO hnatural hmeasure hρ
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I J _ _ _ _ M S D G hc refs hshape hfit hfine v p _ _ _ _ φ ψ C K L
  apply schur_bounds_of_stabilizedPressureControl φ ψ C hα hβ
    (stokesRectangleQ1P0JumpMatrix_posSemidef D ψ) (fun u => hcoer ⟨u, u.property.2⟩)
  · intro q
    rw [show energy C q = _ from stokesRectangleQ1P0JumpMatrix_pairing D ψ q q]
    exact hcontrol D G hc refs hshape hfit hfine (ψ.equivFun.symm q)
  · intro q
    rw [show energy C q = _ from stokesRectangleQ1P0JumpMatrix_pairing D ψ q q,
      show energy K.pressureMass q = _ from (stokesMatrixForms_quadratic Ω φ ψ C 0 q).2]
    exact stokesRectangleQ1P0_jump_upper D refs
      (fun j => stokesRectangleMacroelementMeanArea_le_cellArea D j (refs j) hρ hshape)
      (ψ.equivFun.symm q)

set_option maxHeartbeats 9000000 in
-- The projected mass and the pressure dual use the same volume space and trace kernel.
/-- Cell-average projected $Q_1$–$Q_1$ on a fitted planar Lipschitz
domain with an exposed natural region has a uniform lower Schur bound
in the full physical pressure mass and the upper constant three. -/
theorem stokesRectangularNaturalOutletQ1Q1_uniform_schur
    {Ω : Opens V} {B : BoundaryData Ω} (T : B.TraceFamily)
    (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γ O : Set V} (hΓ : MeasurableSet Γ) (hessential : B.σ Γ ≠ 0)
    (hO : IsOpen O) (hnatural : frontier (Ω : Set V) ∩ O ⊆ Γᶜ)
    (hmeasure : B.σ O ≠ 0) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ ε > 0, ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γ →
      M.meshSize ≤ ε →
      ∀ {v p : Type*} [Fintype v] [Fintype p] [DecidableEq v] [DecidableEq p]
        (φ : Basis v ℝ (stokesRectangleQ1MixedTestSpace M T Γ))
        (ψ : Basis p ℝ (stokesRectangleQ1PressureSpace M)),
        let C := stokesFittedQ1Q1ProjectionMatrix M ψ
        let K := stokesMatrixForms Ω φ ψ C
        let L := Chapter04.stokesPressureSchur K.velocity K.divergence C
        K.velocity.PosDef ∧ K.pressureMass.PosDef ∧ C.PosSemidef ∧ L.PosDef ∧
          (∀ q, (β ^ 2 / 2) * energy K.pressureMass q ≤ energy L q ∧
            energy L q ≤ 3 * energy K.pressureMass q) ∧
          pencilSpectrum L K.pressureMass ⊆ Icc (β ^ 2 / 2) 3 := by
  let := B.isFiniteMeasure_volume_restrict
  obtain ⟨α, hα, hcoer⟩ :=
    stokesMixedVelocity_coercive T hLipschitz hconn.isPreconnected hessential
  obtain ⟨ε, hε, -, K₀, hK₀, δ, hδ, hflux⟩ :=
    stokesQ1_exists_uniform_fluxLift_of_openNaturalOutlet T hΓ hO hnatural hmeasure hρ
  obtain ⟨r, hr, hball⟩ := B.isBounded.subset_ball_lt 0 (0 : V)
  obtain ⟨L₀, hL₀, G, hGnorm, hG⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz B.isBounded hconn
  have hdiv (p : stokesMeanZeroPressure Ω) : ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L₀ * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : StokesPressure Ω) v := by
    refine ⟨G p, (G.le_opNorm p).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖p‖ ^ 2 ≤ ⟪(p : StokesPressure Ω), stokesDivergence Ω (G p)⟫_ℝ
    rw [show stokesDivergence Ω (G p) = (p : StokesPressure Ω) from congrArg Subtype.val (hG p)]
    exact (real_inner_self_eq_norm_sq (p : StokesPressure Ω)).ge
  obtain ⟨β, hβ, hcontrol⟩ := exists_stokesRectangleQ1Projection_fullPressureControl_uniform_of_flux
    T Γ hLipschitz.interior_closure_eq hρ hL₀.le hr.le hball hK₀ hδ hdiv
  refine ⟨ε, hε, β, hβ, ?_⟩
  intro I _ _ M S hshape hfit hsize v p _ _ _ _ φ ψ C K L
  have hC : C.PosSemidef := stokesFittedQ1Q1ProjectionMatrix_posSemidef M ψ
  have hp (q : p → ℝ) : β * ‖(ψ.equivFun.symm q : StokesPressure Ω)‖ ≤
      ‖(stokesPressureForm Ω (ψ.equivFun.symm q : StokesPressure Ω)).comp
        (stokesRectangleQ1MixedTestSpace M T Γ).subtypeL‖ + Real.sqrt (energy C q) := by
    rw [show energy C q = _ from stokesFittedQ1Q1ProjectionMatrix_pairing M ψ q q]
    exact hcontrol M S hshape (hflux M hshape hfit hsize) (ψ.equivFun.symm q)
  have hCv (q : p → ℝ) : energy C q ≤ 1 * energy K.pressureMass q := by
    have hc := (stokesFittedQ1Q1ProjectionMatrix_le_mass M φ ψ).dotProduct_mulVec_nonneg q
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hc
    rw [one_mul]
    exact hc
  have hbound := schur_bounds_of_stabilizedPressureControl φ ψ C hα hβ hC
    (fun u => hcoer ⟨u, u.property.2⟩) hp hCv
  simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hbound

end

end ElmanSilvesterWathen.Chapter04
