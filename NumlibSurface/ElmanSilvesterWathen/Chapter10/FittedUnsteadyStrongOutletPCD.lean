/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FittedNaturalUnsteadyOseen
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FittedUnsteadyPCDPressure
import NumlibSurface.ElmanSilvesterWathen.Chapter10.PoiseuilleStrongOutletPCD

/-! # Full pressure reaction and Schur comparison on fitted planar outlets -/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter09 Filter Matrix MeasureTheory Module Set
  TopologicalSpace
open scoped ENNReal Matrix Topology

noncomputable section

local notation "V" => FlowSpace 2

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

variable {Ω : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh Ω I) (Γp : Set V)
  {hΩ : IsLipschitzDomain (Ω : Set V)} {hb : Bornology.IsBounded (Ω : Set V)}

local notation "J" => fittedUnsteadyPCDFreeVertex M Γp
private abbrev outletVertex := {i : M.Vertex // ¬ (i.val ∉ closure Γp)}
local notation "O" => outletVertex M Γp
local notation "W" => Lp V ⊤ (volume.restrict (Ω : Set V))

local instance outletFreeDecidable : DecidablePred (fun i : M.Vertex => i.val ∉ closure Γp) :=
  Classical.decPred _

local instance fittedUnsteadyPCDIndexDecEq : DecidableEq (J ⊕ O) :=
  fun a b => instDecidableEqSum a b

private def outletIndex : J ⊕ O ≃ M.Vertex :=
  Equiv.sumCompl (fun i : M.Vertex => i.val ∉ closure Γp)

private abbrev fullPressureMass : Matrix M.Vertex M.Vertex ℝ :=
  poissonMassMatrix (poissonQ1MassBasis M)

private def outletSplitMass : Matrix (J ⊕ O) (J ⊕ O) ℝ :=
  let e := outletIndex M Γp
  (fullPressureMass M).reindex e.symm e.symm

private theorem outletSplitMass_posDef : (outletSplitMass M Γp).PosDef :=
  (poissonMassMatrix_posDef (poissonQ1MassBasis M)).submatrix (outletIndex M Γp).injective

/-- The auxiliary conservative pressure form is assembled on the fitted
Galerkin space with zero physical trace on the pressure outlet. -/
def fittedUnsteadyPCDAuxiliaryOseen (hfit : FittedUnsteadyPCDOutlet M Γp hΩ hb)
    (ν : ℝ) (w : W) : Matrix J J ℝ :=
  pcdMixedOseenMatrix (hΩ.traceFamily hb) Γp ν w (fun i =>
    ⟨fittedUnsteadyPCDPressureBasis M Γp hfit i,
      (fittedUnsteadyPCDPressureBasis M Γp hfit i).property.2⟩)

private theorem outletSplitMass_free (hfit : FittedUnsteadyPCDOutlet M Γp hΩ hb) :
    (outletSplitMass M Γp).toBlocks₁₁ =
      poissonMassMatrix (fittedUnsteadyPCDPressureBasis M Γp hfit) := by
  ext i j
  simp only [outletSplitMass, fullPressureMass, poissonMassMatrix, SesqForm.gramMatrix_apply,
    toBlocks₁₁, submatrix_apply, reindex_apply, Equiv.symm_symm,
    fittedUnsteadyPCDPressureBasis_apply]
  rfl

private def outletSpatial (hfit : FittedUnsteadyPCDOutlet M Γp hΩ hb) (ν : ℝ) (w : W) :
    Matrix (J ⊕ O) (J ⊕ O) ℝ :=
  let Q := outletSplitMass M Γp
  let U := strongOutletMassCoordinates Q
  Uᵀ * fromBlocks (fittedUnsteadyPCDAuxiliaryOseen M Γp hfit ν w) 0 0
    (ν • Q.schurComplement) * U

/-- Complete the auxiliary pressure reaction on all physical pressure
coordinates using the volume mass of the orthogonal outlet lifts. -/
def fittedUnsteadyStrongOutletPCDReaction (hfit : FittedUnsteadyPCDOutlet M Γp hΩ hb)
    (ν k : ℝ) (w : W) : Matrix M.Vertex M.Vertex ℝ :=
  let e := outletIndex M Γp
  (2 : ℝ) • fullPressureMass M + k • (outletSpatial M Γp hfit ν w).reindex e e

private theorem outletReaction_blocks
    (hfit : FittedUnsteadyPCDOutlet M Γp hΩ hb) (ν k : ℝ) (w : W) :
    let e := outletIndex M Γp
    let Q := outletSplitMass M Γp
    let U := strongOutletMassCoordinates Q
    (fittedUnsteadyStrongOutletPCDReaction M Γp hfit ν k w).reindex e.symm e.symm =
      Uᵀ * fromBlocks ((2 : ℝ) • poissonMassMatrix (fittedUnsteadyPCDPressureBasis M Γp hfit) +
        k • fittedUnsteadyPCDAuxiliaryOseen M Γp hfit ν w) 0 0
        ((2 + k * ν) • Q.schurComplement) * U := by
  intro e Q U
  have hmass : Uᵀ * fromBlocks Q.toBlocks₁₁ 0 0 Q.schurComplement * U = Q :=
    strongOutletMassCoordinates_factor (outletSplitMass_posDef M Γp)
  have hreindex : ((outletSpatial M Γp hfit ν w).reindex e e).reindex e.symm e.symm =
      outletSpatial M Γp hfit ν w := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  change (2 : ℝ) • Q + k • ((outletSpatial M Γp hfit ν w).reindex e e).reindex e.symm e.symm = _
  let A := fittedUnsteadyPCDAuxiliaryOseen M Γp hfit ν w
  have hB : fromBlocks ((2 : ℝ) • Q.toBlocks₁₁ + k • A) 0 0
      ((2 + k * ν) • Q.schurComplement) =
      (2 : ℝ) • fromBlocks Q.toBlocks₁₁ 0 0 Q.schurComplement +
        k • fromBlocks A 0 0 (ν • Q.schurComplement) := by
    simp only [add_smul, fromBlocks_smul, smul_zero, fromBlocks_add, add_zero, smul_smul]
  rw [hreindex, ← outletSplitMass_free M Γp hfit, hB]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, hmass]
  rfl

/-- The full pressure factor restricts to the actual zero-outlet
Galerkin reaction on the free pressure nodes. -/
theorem fittedUnsteadyStrongOutletPCDReaction_submatrix
    (hfit : FittedUnsteadyPCDOutlet M Γp hΩ hb) (ν k : ℝ) (w : W) :
    (fittedUnsteadyStrongOutletPCDReaction M Γp hfit ν k w).submatrix
      (fun i : J => i.val) (fun i : J => i.val) =
      (2 : ℝ) • poissonMassMatrix (fittedUnsteadyPCDPressureBasis M Γp hfit) +
        k • fittedUnsteadyPCDAuxiliaryOseen M Γp hfit ν w := by
  let e := outletIndex M Γp
  have he :
      ((fittedUnsteadyStrongOutletPCDReaction M Γp hfit ν k w).reindex e.symm e.symm).toBlocks₁₁ =
        (fittedUnsteadyStrongOutletPCDReaction M Γp hfit ν k w).submatrix
          (fun i : J => i.val) (fun j : J => j.val) := rfl
  rw [← he]
  dsimp only [e]
  rw [outletReaction_blocks]
  simp only [strongOutletMassCoordinates, fromBlocks_transpose, transpose_one, transpose_zero,
    fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, toBlocks_fromBlocks₁₁]

/-- The completed pressure reaction tends to twice the full physical mass. -/
theorem fittedUnsteadyStrongOutletPCDReaction_tendsto
    (hfit : FittedUnsteadyPCDOutlet M Γp hΩ hb) (ν : ℝ) (w : W) :
    Tendsto (fun k => fittedUnsteadyStrongOutletPCDReaction M Γp hfit ν k w) (𝓝 0)
      (𝓝 ((2 : ℝ) • fullPressureMass M)) := by
  have hc : Continuous (fun k => fittedUnsteadyStrongOutletPCDReaction M Γp hfit ν k w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [fittedUnsteadyStrongOutletPCDReaction, zero_smul, add_zero] using
    (hc.continuousAt (x := (0 : ℝ))).tendsto

open scoped Classical in
/-- The completed pressure convection–diffusion action in the full
physical pressure coordinates. -/
def fittedUnsteadyStrongOutletPCD (hfit : FittedUnsteadyPCDOutlet M Γp hΩ hb)
    (L : Matrix M.Vertex M.Vertex ℝ) (ν k : ℝ) (w : W) : Matrix M.Vertex M.Vertex ℝ :=
  pressureConvectionDiffusionPreconditioner (fullPressureMass M)
    (fittedUnsteadyStrongOutletPCDReaction M Γp hfit ν k w) L

open scoped Classical in
/-- The fitted strong-outlet pressure action is invertible for all
sufficiently small time steps. Its limit uses the full diagonal-mass
divergence Laplacian built from the fitted velocity and pressure spaces. -/
theorem fittedUnsteadyStrongOutletPCD_smallStep
    (hfit : FittedUnsteadyPCDOutlet M Γp hΩ hb)
    (L : Matrix M.Vertex M.Vertex ℝ) (hL : L.PosDef) (ν : ℝ) (w : W) :
    let P := fun k => fittedUnsteadyStrongOutletPCD M Γp hfit L ν k w
    (∀ᶠ k in 𝓝 (0 : ℝ), IsUnit (P k)) ∧ Tendsto P (𝓝 0) (𝓝 ((2 : ℝ)⁻¹ • L)) := by
  intro P
  have hM : (fullPressureMass M).PosDef := poissonMassMatrix_posDef (poissonQ1MassBasis M)
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp
    (hM.smul (by norm_num : 0 < (2 : ℝ))).isUnit).ne_zero
  have lim := fittedUnsteadyStrongOutletPCDReaction_tendsto M Γp hfit ν w
  have ht := (continuous_id.matrix_det.tendsto _).comp lim
  refine ⟨?_, small_step_pcd_schur _ _ _ hM.isUnit lim⟩
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hdet)] with k hk
  have hF := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk)
  exact (hM.isUnit.mul (isUnit_nonsing_inv_iff.mpr hF)).mul hL.isUnit

set_option maxHeartbeats 11000000 in
-- Apply the physical mixed Taylor–Hood bound before comparing the pressure limits.
open scoped Classical in
/-- **Section 10.3** of [elman2014finite]. Fitted rectangular Taylor–Hood
discretizations of bounded connected planar Lipschitz domains have a
full-pressure small-step PCD limit when the physical pressure outlet has a
whole-side fitted closure. The auxiliary pressure form uses the strong outlet
trace and natural conservative Robin data on the remaining boundary.
The PCD action is invertible for sufficiently small steps, and its Schur limit
comparison is uniform over the fitted mesh family. -/
theorem fittedNaturalOutlet_unsteadyStrongPCD_smallStep_schur
    {Ω : Opens V} (hΩ : IsLipschitzDomain (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hconn : IsConnected (Ω : Set V))
    {Γv Γp O' : Set V} (hΓv : MeasurableSet Γv) (hessential : (hΩ.boundaryData hb).σ Γv ≠ 0)
    (hO : IsOpen O') (hnatural : frontier (Ω : Set V) ∩ O' ⊆ Γvᶜ)
    (hne : (O' ∩ frontier (Ω : Set V)).Nonempty) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ E : NavierStokesL4Embedding Ω,
    ∃ η > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_S : PoissonRectangleSideRefinement M),
      (∀ i, (M.cells i).aspect ≤ ρ) →
      ∀ (hv : stokesRectangleEssentialBoundaryFitted M Γv)
        (hp : FittedUnsteadyPCDOutlet M Γp hΩ hb),
      M.meshSize ≤ η →
      ∀ (w : StokesVelocity Ω) (wp : Lp V ⊤ (volume.restrict (Ω : Set V))) (ν : ℝ),
      let φ := fittedMixedQ2VelocityBasis M hΩ hb hΓv hv
      let ψ := stokesFittedTaylorHoodFullPressureBasis M
      let B := mixedStokesDivergence Ω φ ψ
      let Q := unsteadyVelocityMass Ω φ
      let K := mixedStokesStiffness Ω φ
      let N := vectorConvectionMatrix Ω E φ w
      let L := pressureDivergenceLaplacian (diagonal Q.diag) B
      let P := (2 : ℝ)⁻¹ • L
      let C := (2 : ℝ)⁻¹ • pressureDivergenceLaplacian Q B
      let pcd := fun k => fittedUnsteadyStrongOutletPCD M Γp hp L ν k wp
      P.PosDef ∧ (∀ᶠ k in 𝓝 (0 : ℝ), IsUnit (pcd k)) ∧
        Tendsto pcd (𝓝 0) (𝓝 P) ∧
        Tendsto (unsteadyOseenSchur Q K N B ν) (𝓝 0) (𝓝 C) ∧
        ∀ q : M.Vertex → ℝ, (16 / 25) * (q ⬝ᵥ (P *ᵥ q)) ≤ q ⬝ᵥ (C *ᵥ q) ∧
          q ⬝ᵥ (C *ᵥ q) ≤ 4 * (q ⬝ᵥ (P *ᵥ q)) := by
  obtain ⟨E, η, hη, h⟩ := fittedNaturalOutlet_unsteadyOseen_smallStep_schur
    hΩ hb hconn hΓv hessential hO hnatural hne hρ
  refine ⟨E, η, hη, ?_⟩
  intro I _ _ M S ha hv hp hm w wp ν φ ψ B Q K N L P C pcd
  obtain ⟨_, hL, _, hlim, hcomp⟩ := h M S ha hv hm w ν
  obtain ⟨hunit, hpcd⟩ := fittedUnsteadyStrongOutletPCD_smallStep M Γp hp L hL ν wp
  refine ⟨hL.smul (by norm_num : 0 < (2 : ℝ)⁻¹), hunit, hpcd, hlim, fun q => ?_⟩
  have hq : q ⬝ᵥ (P *ᵥ q) = (q ⬝ᵥ (L *ᵥ q)) / 2 := by
    simp only [P, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
  rw [hq]
  exact hcomp q

end

end ElmanSilvesterWathen.Chapter10
