/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDPressureTransport
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedMixedPCDVelocityTransport
import NumlibSurface.ElmanSilvesterWathen.Chapter09.PCDOuterNumericalRange

/-!
# Mesh-uniform physical outer PCD convergence at small wind

The actual Taylor–Hood velocity basis has the essential trace on the
complement of the fixed outlet. The pressure auxiliaries enforce outlet
Dirichlet trace and are completed on the original full pressure array.
The result applies to exact right triangular Oseen preconditioning.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" R "]" => SobolevEuclidean 2 1 2 (PoissonRectangle.cell R)
local notation "B[" R "]" => stokesRectangleEnclosureBoundaryData R
local notation "T[" R "]" => stokesRectangleEnclosureTraceFamily R
local notation "μ[" R "]" => volume.restrict (PoissonRectangle.cell R : Set V)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local instance fittedOseenOuterVertexDecidableEq {R : PoissonRectangle} {I : Type*}
    (M : PoissonRectangleQ1Mesh R.cell I) : DecidableEq M.Vertex := Classical.decEq _

set_option maxHeartbeats 5200000 in
-- Apply the separate pressure and momentum continuity estimates on one fitted mesh.
/-- Scalar trace constants and the physical Stokes Schur interval certify
the shared inputs for the exact and fixed inexact outlet PCD solves. -/
theorem fittedMixedPCDOseenOuterInputs_of_poincare
    {R : PoissonRectangle} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V}
    (hfit : FittedPCDOutlet M Γ) {Cv Cp ν a : ℝ} (hCv₀ : 0 ≤ Cv) (hCp₀ : 0 ≤ Cp)
    (hCv : ∀ u ∈ pcdPressureTestSpace T[R] Γᶜ, ‖u‖ ≤ Cv * gradNorm u)
    (hCp : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ Cp * gradNorm u)
    (hν : 0 < ν) (ha : 0 < a) (ha₁ : a ≤ 1) (w : Lp V ⊤ μ[R])
    (hw : (Cv + 3 * Cp) * ‖w‖ / ν ≤ (1 - Real.sqrt (1 - a / 2)) / 8)
    (hA : (fittedOutletTaylorHoodMatrices M Γᶜ).velocity.PosDef)
    (hQ : (fittedOutletTaylorHoodMatrices M Γᶜ).pressureMass.PosDef)
    (hB : let K := fittedOutletTaylorHoodMatrices M Γᶜ
      let S := Chapter03.stokesPressureSchur K.velocity K.divergence
      ∀ p : M.Vertex → ℝ,
        a * (p ⬝ᵥ (K.pressureMass *ᵥ p)) ≤ p ⬝ᵥ (S *ᵥ p) ∧
        p ⬝ᵥ (S *ᵥ p) ≤ 2 * (p ⬝ᵥ (K.pressureMass *ᵥ p))) :
    let K := fittedOutletTaylorHoodMatrices M Γᶜ
    let F₀ := ν • K.velocity
    let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
    let P₀ := ν⁻¹ • K.pressureMass
    let P := fittedMixedPCDFullPreconditioner hfit ν w
    PCDOseenOuterInputs F₀ F K.divergence P₀ P a ((Cv + 3 * Cp) * ‖w‖ / ν) := by
  intro K F₀ F P₀ P
  let δ := (Cv + 3 * Cp) * ‖w‖ / ν
  have hCpδ : (3 * Cp * ‖w‖) / ν ≤ δ := by
    apply div_le_div_of_nonneg_right _ hν.le
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hCvδ : (Cv * ‖w‖) / ν ≤ δ := by
    apply div_le_div_of_nonneg_right _ hν.le
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hcpWind : Cp * ‖w‖ < ν := by
    have hδ : δ < 1 := hw.trans_lt (by linarith [Real.sqrt_nonneg (1 - a / 2)])
    have hbound := (div_lt_iff₀ hν).mp (hCpδ.trans_lt hδ)
    have hn := mul_nonneg hCp₀ (norm_nonneg w)
    linarith only [hbound, hn]
  have hp : IsUnit P := fittedMixedPCDFullPreconditioner_isUnit hfit hCp₀ hCp w hcpWind
  have hF₀ : F₀.PosDef := hA.smul hν
  have hP₀ : P₀.PosDef := hQ.smul (inv_pos.mpr hν)
  refine ⟨hF₀, hP₀, hp, ha, ha₁, hw, pcdOuter_viscousRayleighBounds hA K.divergence hν hB, ?_, ?_⟩
  · let U := (CFC.sqrt F₀)⁻¹
    change ‖U * (F₀ + fittedMixedPCDVelocityConvection M Γᶜ w) * U - 1‖ ≤ δ
    have hU : U * F₀ * U = 1 := (pcdOuterInverseSqrt_spec hF₀).2.2.1
    rw [Matrix.mul_add, Matrix.add_mul, hU, add_sub_cancel_left]
    exact (fittedMixedPCDVelocityConvection_norm_le M Γᶜ hCv₀ hCv hν w hA).trans hCvδ
  · have hmass : K.pressureMass = pcdPressureMass R.cell (poissonQ1MassBasis M) :=
      (fittedOutletTaylorHood_pressureMass M Γᶜ).trans (fittedPCD_pressure_mass_eq_stokes M).symm
    change ‖CFC.sqrt (ν⁻¹ • K.pressureMass) * P⁻¹ *
      CFC.sqrt (ν⁻¹ • K.pressureMass) - 1‖ ≤ δ
    rw [hmass]
    exact (fittedMixedPCDFullPreconditioner_normalized_inv_sub_one_norm_le hfit hCp₀ hν
      hCp w hcpWind).trans hCpδ

set_option maxHeartbeats 2400000 in
-- Instantiate the exact residual bundle with the shared fitted inputs.
/-- On one fitted mesh the certified scalar traces and Schur comparison
give the exact outer GMRES bound for the pressure and saddle systems. -/
theorem fittedMixedPCDOseenOuter_of_poincare
    {R : PoissonRectangle} {I : Type*} [Fintype I] {M : PoissonRectangleQ1Mesh R.cell I} {Γ : Set V}
    (hfit : FittedPCDOutlet M Γ) {Cv Cp ν a : ℝ} (hCv₀ : 0 ≤ Cv) (hCp₀ : 0 ≤ Cp)
    (hCv : ∀ u ∈ pcdPressureTestSpace T[R] Γᶜ, ‖u‖ ≤ Cv * gradNorm u)
    (hCp : ∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ Cp * gradNorm u)
    (hν : 0 < ν) (ha : 0 < a) (ha₁ : a ≤ 1) (w : Lp V ⊤ μ[R])
    (hw : (Cv + 3 * Cp) * ‖w‖ / ν ≤ (1 - Real.sqrt (1 - a / 2)) / 8)
    (hA : (fittedOutletTaylorHoodMatrices M Γᶜ).velocity.PosDef)
    (hQ : (fittedOutletTaylorHoodMatrices M Γᶜ).pressureMass.PosDef)
    (hB : let K := fittedOutletTaylorHoodMatrices M Γᶜ
      let S := Chapter03.stokesPressureSchur K.velocity K.divergence
      ∀ p : M.Vertex → ℝ,
        a * (p ⬝ᵥ (K.pressureMass *ᵥ p)) ≤ p ⬝ᵥ (S *ᵥ p) ∧
        p ⬝ᵥ (S *ᵥ p) ≤ 2 * (p ⬝ᵥ (K.pressureMass *ᵥ p))) :
    let K := fittedOutletTaylorHoodMatrices M Γᶜ
    let F₀ := ν • K.velocity
    let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
    let P₀ := ν⁻¹ • K.pressureMass
    let P := fittedMixedPCDFullPreconditioner hfit ν w
    PCDOseenOuterGMRESBound F₀ F K.divergence P₀ P a ((Cv + 3 * Cp) * ‖w‖ / ν) := by
  intro K F₀ F P₀ P
  exact (fittedMixedPCDOseenOuterInputs_of_poincare hfit hCv₀ hCp₀ hCv hCp hν ha ha₁ w
    hw hA hQ hB).weightedBounds.1

set_option maxHeartbeats 4500000 in
-- The trace Poincaré numbers and the mixed inf-sup constants precede the mesh choice.
/-- The fitted rectangular outlet geometry supplies the shared Oseen
outer inputs uniformly under the existing mesh and wind thresholds. -/
theorem fittedMixedPCDOseenOuterInputs
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := stokesRectangleOutletSubinterval R k upper a b
    ∃ ε > 0, ∃ β > 0, ∃ Cv > 0, ∃ Cp > 0,
      (∀ u ∈ pcdPressureTestSpace T[R] Γᶜ, ‖u‖ ≤ Cv * gradNorm u) ∧
      (∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ Cp * gradNorm u) ∧
      0 < (1 - Real.sqrt (1 - min 1 (β ^ 2) / 2)) / (8 * (Cv + 3 * Cp)) ∧
      ∀ {I : Type*} [Fintype I] [Nontrivial I]
        (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
        (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γᶜ →
        M.meshSize ≤ ε → ∀ (hfit : FittedPCDOutlet M Γ) {ν : ℝ}, 0 < ν →
        ∀ w : Lp V ⊤ μ[R],
        let s := min 1 (β ^ 2)
        let δ := (Cv + 3 * Cp) * ‖w‖ / ν
        δ ≤ (1 - Real.sqrt (1 - s / 2)) / 8 →
        let K := fittedOutletTaylorHoodMatrices M Γᶜ
        let F₀ := ν • K.velocity
        let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
        let P₀ := ν⁻¹ • K.pressureMass
        let P := fittedMixedPCDFullPreconditioner hfit ν w
        PCDOseenOuterInputs F₀ F K.divergence P₀ P s δ := by
  intro Γ
  obtain ⟨ε, hε, β, hβ, hmesh⟩ := fittedOutletTaylorHood_uniformSchur R k upper ha hab hb hρ
  obtain ⟨_, hΓ, _⟩ := stokesRectangleOutletSubinterval_surfaceFitting R k upper ha hab hb
  have hΓc : 0 < (B[R]).σ Γᶜ :=
    (stokesRectangleOutlet_compl_measure_pos R k upper).trans_le
      (measure_mono (compl_subset_compl.mpr inter_subset_left))
  obtain ⟨Cv, hCv, cv⟩ := exists_fittedMixedPCD_pressure_poincare R hΓc.ne'
  obtain ⟨Cp, hCp, cp⟩ := exists_fittedMixedPCD_pressure_poincare R hΓ.ne'
  have hs : 0 < min 1 (β ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hβ)
  have hθ : Real.sqrt (1 - min 1 (β ^ 2) / 2) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith only [hs])
  refine ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, cv, cp,
    div_pos (sub_pos.mpr hθ) (by positivity), ?_⟩
  intro I _ _ M S hshape hD hsize hfit ν hν w s δ hw
  obtain ⟨hA, hQ, _, hB⟩ := hmesh M S hshape hD hsize
  apply fittedMixedPCDOseenOuterInputs_of_poincare hfit hCv.le hCp.le cv cp hν hs
    (min_le_left _ _) w hw hA hQ
  intro K Schur p
  have hq : 0 ≤ p ⬝ᵥ ((fittedOutletTaylorHoodMatrices M Γᶜ).pressureMass *ᵥ p) := by
    simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg p
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hq).trans (hB p).1, (hB p).2⟩

set_option maxHeartbeats 2800000 in
-- Transfer the uniform geometry certificate to the exact residual bounds.
/-- The actual mixed Taylor–Hood outlet pressure and right saddle solves
have mesh-uniform weighted outer GMRES at sufficiently small physical wind. -/
theorem fittedMixedPCDOseenOuter_gmres
    (R : PoissonRectangle) (k : Fin 2) (upper : Bool) {a b ρ : ℝ}
    (ha : R.coordLower (k + 1) ≤ a) (hab : a < b) (hb : b ≤ R.coordUpper (k + 1))
    (hρ : 1 ≤ ρ) :
    let Γ := stokesRectangleOutletSubinterval R k upper a b
    ∃ ε > 0, ∃ β > 0, ∃ Cv > 0, ∃ Cp > 0,
      (∀ u ∈ pcdPressureTestSpace T[R] Γᶜ, ‖u‖ ≤ Cv * gradNorm u) ∧
      (∀ u ∈ pcdPressureTestSpace T[R] Γ, ‖u‖ ≤ Cp * gradNorm u) ∧
      0 < (1 - Real.sqrt (1 - min 1 (β ^ 2) / 2)) / (8 * (Cv + 3 * Cp)) ∧
      ∀ {I : Type*} [Fintype I] [Nontrivial I]
        (M : PoissonRectangleQ1Mesh R.cell I) (_S : PoissonRectangleSideRefinement M),
        (∀ i, (M.cells i).aspect ≤ ρ) → stokesRectangleEssentialBoundaryFitted M Γᶜ →
        M.meshSize ≤ ε → ∀ (hfit : FittedPCDOutlet M Γ) {ν : ℝ}, 0 < ν →
        ∀ w : Lp V ⊤ μ[R],
        let s := min 1 (β ^ 2)
        let δ := (Cv + 3 * Cp) * ‖w‖ / ν
        δ ≤ (1 - Real.sqrt (1 - s / 2)) / 8 →
        let K := fittedOutletTaylorHoodMatrices M Γᶜ
        let F₀ := ν • K.velocity
        let F := F₀ + fittedMixedPCDVelocityConvection M Γᶜ w
        let P₀ := ν⁻¹ • K.pressureMass
        let P := fittedMixedPCDFullPreconditioner hfit ν w
        PCDOseenOuterGMRESBound F₀ F K.divergence P₀ P s δ := by
  intro Γ
  obtain ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, hv, hp, htol, hmesh⟩ :=
    fittedMixedPCDOseenOuterInputs R k upper ha hab hb hρ
  refine ⟨ε, hε, β, hβ, Cv, hCv, Cp, hCp, hv, hp, htol, ?_⟩
  intro I _ _ M S hshape hD hsize hfit ν hν w s δ hw K F₀ F P₀ P
  exact (hmesh M S hshape hD hsize hfit hν w hw).weightedBounds.1

end
end ElmanSilvesterWathen.Chapter09
