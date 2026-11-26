/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzExtension
import NumlibSurface.ElmanSilvesterWathen.Chapter08.PlanarCompactVelocityEmbedding
import NumlibSurface.ElmanSilvesterWathen.Chapter09.AugmentedOseen
import NumlibSurface.ElmanSilvesterWathen.Chapter09.FittedAugmentedStokesJacobi
import NumlibSurface.ElmanSilvesterWathen.Chapter08.SobolevConvectionGreen

/-!
# Tuned pressure annuli for fitted enclosed Oseen flow

For physical Sobolev winds of bounded H¹ norm and zero weak divergence,
the enclosed rectangular Q₂/Q₁ pair has pressure spectral bounds uniform
in mesh and positive viscosity. The pressure mass is either the full
gauged mass or the physical nodal mass diagonal restricted to that gauge.

## Deviations from the source

The Reynolds-independent pressure bound after (9.80) is specialized to
fitted enclosed rectangular meshes with a prescribed Sobolev wind bound.

## Not formalized

The augmented velocity multigrid estimate requires a specified grid
hierarchy, transfer operators, and smoothers.
-/

open Matrix MeasureTheory Module TopologicalSpace
open scoped ENNReal Matrix

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter08

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "V" => FlowSpace 2

section Assembly

variable {Ω : Opens V} {I : Type*} [Fintype I]
variable (M : PoissonRectangleQ1Mesh Ω I)

local notation "φ" => Chapter04.stokesFittedTaylorHoodVelocityBasis M
local notation "ι" => Fin (finrank ℝ (stokesRectangleQ2VelocitySpace M))

/-- The physical skew transport matrix in the homogeneous fitted Q₂ basis.
The row is the test function and the column is the transported function. -/
def fittedTaylorHoodOseenTransport (E : NavierStokesL4Embedding Ω)
    (z : StokesVelocity Ω) : Matrix ι ι ℝ :=
  fun i j => navierStokesSkewConvection Ω E z (φ j) (φ i)

/-- The physical Oseen velocity block is viscous stiffness plus assembled skew transport. -/
def fittedTaylorHoodOseenVelocity (E : NavierStokesL4Embedding Ω)
    (z : StokesVelocity Ω) (ν : ℝ) : Matrix ι ι ℝ :=
  ν • mixedStokesStiffness Ω φ + fittedTaylorHoodOseenTransport M E z

private theorem fittedTaylorHoodOseenTransport_transpose (E : NavierStokesL4Embedding Ω)
    (z : StokesVelocity Ω) :
    (fittedTaylorHoodOseenTransport M E z)ᵀ = -fittedTaylorHoodOseenTransport M E z :=
  navierStokesSkewConvection_matrix_transpose Ω E z (fun i => (φ i : StokesVelocity Ω))

private theorem velocityBasis_sum {ι' U : Type*} [Fintype ι'] [AddCommGroup U] [Module ℝ U]
    {X : Submodule ℝ U} (basis : Basis ι' ℝ X) (x : ι' → ℝ) :
    (basis.equivFun.symm x : U) = ∑ i, x i • (basis i : U) := by
  change X.subtype (basis.equivFun.symm x) = _
  rw [Basis.equivFun_symm_apply, map_sum]
  simp only [map_smul, Submodule.subtype_apply]

set_option maxHeartbeats 850000 in
-- The Sobolev basis reconstruction is evaluated in the physical convection pairing.
/-- For a weakly solenoidal wind the assembled skew matrix represents
ordinary physical convection on reconstructed homogeneous velocities. -/
theorem fittedTaylorHoodOseenTransport_pair (E : NavierStokesL4Embedding Ω)
    (z : StokesVelocity Ω) (hz : stokesDivergence Ω z = 0) (x y : ι → ℝ) :
    x ⬝ᵥ (fittedTaylorHoodOseenTransport M E z *ᵥ y) =
      navierStokesConvection Ω E z ((φ).equivFun.symm y) ((φ).equivFun.symm x) := by
  let u : stokesRectangleQ2VelocitySpace M := (φ).equivFun.symm y
  let v : stokesRectangleQ2VelocitySpace M := (φ).equivFun.symm x
  let c : SesqForm ℝ (StokesVelocity Ω) := navierStokesSkewConvection Ω E z
  have hskew : x ⬝ᵥ (fittedTaylorHoodOseenTransport M E z *ᵥ y) = c u v := by
    calc
      _ = c (∑ j, y j • (φ j : StokesVelocity Ω)) (∑ i, x i • (φ i : StokesVelocity Ω)) :=
        c.dotProduct_gramMatrix_mulVec_real (fun i => (φ i : StokesVelocity Ω)) y x
      _ = c u v := congrArg₂ (fun u' v' : StokesVelocity Ω => c u' v')
        (velocityBasis_sum φ y).symm (velocityBasis_sum φ x).symm
  let v₀ : stokesZeroBoundaryVelocity Ω := ⟨v, fun i => (v.property i).2⟩
  have hgreen := navierStokesConvection_skew_of_zeroTraceTest E z (u : StokesVelocity Ω) v₀ hz
  exact hskew.trans (navierStokesSkewConvection_eq_convection Ω E z u v hgreen)

end Assembly

private theorem energy_product_bound {α s t : ℝ} (hα : 0 < α)
    (hs : 0 ≤ s) (ht : α * s ^ 2 ≤ t) :
    s ≤ (Real.sqrt α)⁻¹ * Real.sqrt t := by
  have hα' := Real.sqrt_pos.mpr hα
  rw [inv_mul_eq_div, le_div_iff₀ hα']
  apply (Real.le_sqrt (mul_nonneg hs hα'.le) ((mul_nonneg hα.le (sq_nonneg _)).trans ht)).mpr
  rwa [mul_pow, Real.sq_sqrt hα.le, mul_comm]

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

set_option maxHeartbeats 1000000 in
-- Coercivity and Sobolev convection are specialized to the same reconstructed fields.
private theorem fittedOseen_energy_bound {Ω : Opens V} {I : Type*} [Fintype I]
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (M : PoissonRectangleQ1Mesh Ω I) (anchor : M.Vertex)
    (E : NavierStokesL4Embedding Ω) (z : StokesVelocity Ω) (hz : stokesDivergence Ω z = 0)
    {α W : ℝ} (hα : 0 < α) (hW : 0 ≤ W) (hzW : ‖z‖ ≤ W)
    (hcoer : ∀ u : stokesZeroBoundaryVelocity Ω, α * ‖u‖ ^ 2 ≤ stokesVelocityForm Ω u u) :
    let A := (Chapter04.stokesFittedTaylorHoodMatrices M anchor).velocity
    let N := fittedTaylorHoodOseenTransport M E z
    ∀ x y, |x ⬝ᵥ (N *ᵥ y)| ≤ ‖navierStokesConvection Ω E‖ * W / α *
      Real.sqrt (x ⬝ᵥ (A *ᵥ x)) * Real.sqrt (y ⬝ᵥ (A *ᵥ y)) := by
  intro A N x y
  let φ := Chapter04.stokesFittedTaylorHoodVelocityBasis M
  let ψ := Chapter04.stokesFittedTaylorHoodPressureBasis M anchor
  let u := φ.equivFun.symm y
  let v := φ.equivFun.symm x
  have hnorm (w : stokesRectangleQ2VelocitySpace M) (η : Fin (finrank ℝ _) → ℝ)
      (he : φ.equivFun.symm η = w) :
      ‖(w : StokesVelocity Ω)‖ ≤ (Real.sqrt α)⁻¹ * Real.sqrt (η ⬝ᵥ (A *ᵥ η)) := by
    have h := hcoer ⟨w, fun i => (w.property i).2⟩
    change α * ‖(w : StokesVelocity Ω)‖ ^ 2 ≤ stokesVelocityForm Ω w w at h
    change ‖(w : StokesVelocity Ω)‖ ≤ (Real.sqrt α)⁻¹ *
      Real.sqrt (η ⬝ᵥ ((stokesMatrixForms Ω φ ψ 0).velocity *ᵥ η))
    rw [(stokesMatrixForms_quadratic Ω φ ψ 0 η 0).1, he]
    exact energy_product_bound hα (norm_nonneg _) h
  have hC : 0 ≤ ‖navierStokesConvection Ω E‖ * W := mul_nonneg (norm_nonneg _) hW
  have hsqrt : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hα.le]
  rw [show N = fittedTaylorHoodOseenTransport M E z from rfl,
    fittedTaylorHoodOseenTransport_pair M E z hz]
  change ‖navierStokesConvection Ω E z u v‖ ≤ _
  calc
    _ ≤ ‖navierStokesConvection Ω E z‖ * ‖(u : StokesVelocity Ω)‖ *
        ‖(v : StokesVelocity Ω)‖ := (navierStokesConvection Ω E z).le_opNorm₂ _ _
    _ ≤ (‖navierStokesConvection Ω E‖ * W) * ‖(u : StokesVelocity Ω)‖ *
        ‖(v : StokesVelocity Ω)‖ := by
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hzW (norm_nonneg _))
    _ ≤ (‖navierStokesConvection Ω E‖ * W) *
        ((Real.sqrt α)⁻¹ * Real.sqrt (y ⬝ᵥ (A *ᵥ y))) *
        ((Real.sqrt α)⁻¹ * Real.sqrt (x ⬝ᵥ (A *ᵥ x))) := by
      gcongr
      · exact hnorm u y rfl
      · exact hnorm v x rfl
    _ = _ := by
      rw [show ‖navierStokesConvection Ω E‖ * W *
          ((Real.sqrt α)⁻¹ * Real.sqrt (y ⬝ᵥ (A *ᵥ y))) *
          ((Real.sqrt α)⁻¹ * Real.sqrt (x ⬝ᵥ (A *ᵥ x))) =
        (‖navierStokesConvection Ω E‖ * W) *
          ((Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹) *
          Real.sqrt (x ⬝ᵥ (A *ᵥ x)) * Real.sqrt (y ⬝ᵥ (A *ᵥ y)) by ring, hsqrt]
      rfl

set_option maxHeartbeats 1600000 in
-- Both gauged pressure metrics share the same assembled stiffness and divergence.
/-- **Chapter 9, discussion following (9.80)** of [elman2014finite]. For any
prescribed H¹ wind bound, the inverse-viscosity augmentation has a common
positive inner radius for the full and restricted nodal diagonal pressure
masses. The outer radii are one and nine quarters, respectively. All
radii are uniform over the indicated meshes, anchors, solenoidal winds
and positive viscosities.

The text describes Reynolds-independent bounds. Here the wind norm
bound $W$ is fixed as the viscosity varies, and the inner radius uses
the convection operator norm times $W$, divided by Dirichlet coercivity. -/
theorem fittedTaylorHoodAugmentedOseen_spectrum
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hLipschitz : IsLipschitzDomain (Ω : Set V))
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconnected : IsConnected (Ω : Set V)) {ρ W : ℝ} (hρ : 1 ≤ ρ) (hW : 0 ≤ W) :
    ∃ E : NavierStokesL4Embedding Ω, ∃ a > 0, ∃ α > 0,
      ∀ {I : Type*} [Fintype I] [Nontrivial I]
        (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
        (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (anchor : M.Vertex)
        (z : StokesVelocity Ω) (_hz : stokesDivergence Ω z = 0) (_hzW : ‖z‖ ≤ W)
        {ν : ℝ}, 0 < ν →
        let F := fittedTaylorHoodOseenVelocity M E z ν
        let B := (Chapter04.stokesFittedTaylorHoodMatrices M anchor).divergence
        let Q := (Chapter04.stokesFittedTaylorHoodMatrices M anchor).pressureMass
        let D := fittedTaylorHoodGaugeRestrictedJacobiMass M anchor
        let K := ‖navierStokesConvection Ω E‖ * W / α
        let r := (1 + (1 + K + K ^ 2) / a)⁻¹
        (∀ μ ∈ spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel Q ν ν⁻¹ *
          augmentedNavierStokesSchurComplement F B Q ν⁻¹)), r ≤ ‖μ‖ ∧ ‖μ‖ ≤ 1) ∧
        (∀ μ ∈ spectrum ℂ (complexify (augmentedNavierStokesInverseMassModel D ν ν⁻¹ *
          augmentedNavierStokesSchurComplement F B D ν⁻¹)), r ≤ ‖μ‖ ∧ ‖μ‖ ≤ 9 / 4) := by
  obtain ⟨E, _⟩ := NavierStokesL4Embedding.exists_compact_ofExtensionTwo
    (IsLipschitzDomain.isSobolevExtensionDomain_two (d := 1) hLipschitz hbounded) hbounded
  obtain ⟨α, hα, hcoer⟩ := stokesVelocityForm_coercive_of_zeroTraceComponents hbounded
    (stokesZeroBoundaryVelocity Ω) (fun u => u.property)
  obtain ⟨β, hβ, hstable⟩ :=
    Chapter04.stokesFittedTaylorHoodSchur Ω hLipschitz hbounded hreg hconnected hρ
  let a := β ^ 2 / 4
  have ha : 0 < a := div_pos (pow_pos hβ _) (by norm_num)
  refine ⟨E, a, ha, α, hα, ?_⟩
  intro I _ _ M R hshape anchor z hz hzW ν hν F B Q D K r
  let A := (Chapter04.stokesFittedTaylorHoodMatrices M anchor).velocity
  let S₀ := Chapter04.stokesPressureSchur A B 0
  obtain ⟨hA, hQ, hstableQ⟩ := hstable M R hshape
    (Chapter04.stokesFittedTaylorHoodVelocityBasis M)
    (Chapter04.stokesFittedTaylorHoodPressureBasis M anchor)
  change A.PosDef at hA
  change Q.PosDef at hQ
  have hS (q : {v : M.Vertex // v ≠ anchor} → ℝ) :
      β ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (S₀ *ᵥ q) ∧
      q ⬝ᵥ (S₀ *ᵥ q) ≤ q ⬝ᵥ (Q *ᵥ q) := hstableQ q
  have hTQ (q : {v : M.Vertex // v ≠ anchor} → ℝ) :
      a * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (S₀ *ᵥ q) ∧
      q ⬝ᵥ (S₀ *ᵥ q) ≤ 1 * (q ⬝ᵥ (Q *ᵥ q)) := by
    have hnonneg : 0 ≤ q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg q
    rw [one_mul]
    exact ⟨(mul_le_mul_of_nonneg_right
      (div_le_self (sq_nonneg _) (by norm_num : (1 : ℝ) ≤ 4)) hnonneg).trans (hS q).1, (hS q).2⟩
  obtain ⟨hD, hdiag⟩ := fittedTaylorHoodGaugeRestrictedJacobiMass_bounds M anchor
  change D.PosDef at hD
  have hTD (q : {v : M.Vertex // v ≠ anchor} → ℝ) :
      a * (q ⬝ᵥ (D *ᵥ q)) ≤ q ⬝ᵥ (S₀ *ᵥ q) ∧
      q ⬝ᵥ (S₀ *ᵥ q) ≤ (9 / 4) * (q ⬝ᵥ (D *ᵥ q)) := by
    obtain ⟨hl, hu⟩ := hdiag q
    refine ⟨?_, (hS q).2.trans hu⟩
    calc
      _ = β ^ 2 * ((1 / 4) * (q ⬝ᵥ (D *ᵥ q))) := by dsimp only [a]; ring
      _ ≤ β ^ 2 * (q ⬝ᵥ (Q *ᵥ q)) := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
      _ ≤ _ := (hS q).1
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (norm_nonneg _) hW) hα.le
  have hN := fittedTaylorHoodOseenTransport_transpose M E z
  have hbound := fittedOseen_energy_bound M anchor E z hz hα hW hzW hcoer
  exact ⟨augmentedOseen_tunedPressureSpectrum_annulus hA hQ ha le_rfl hν hK hN hbound hTQ,
    augmentedOseen_tunedPressureSpectrum_annulus hA hD ha (by norm_num) hν hK hN hbound hTD⟩

end

end ElmanSilvesterWathen.Chapter09
