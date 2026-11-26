/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter10.FittedUnsteadyOseen
import NumlibSurface.ElmanSilvesterWathen.Chapter10.PoiseuilleMixedPCD

/-! # The full-index Poiseuille model for modified unsteady PCD

The modified IFISS 3.5 snapshot branch uses a full pressure mass and the
diagonal velocity-mass divergence Laplacian. This square Poiseuille
model uses exact parabolic advective and Robin terms. The essential
outlet Galerkin realization of the book is its principal restriction
when the additional spatial term is zero.
-/

namespace ElmanSilvesterWathen.Chapter10

open Chapter01 Chapter03 Chapter04 Chapter06 Chapter08 Chapter09 Filter Matrix MeasureTheory Module
open scoped Matrix Topology

noncomputable section

local notation "D" => squareStokesDomain
local notation "T" => squareStokesTraceFamily
local notation "H" => SobolevEuclidean 2 1 2 D
local notation "trace" => squareStokesTraceFamily.traceL 2 ENNReal.ofNat_ne_top

variable {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

open Classical in
private theorem q1_volume_eq_fullPressureBasis (i : M.Vertex) :
    poissonVolumeValue (poissonQ1MassBasis M i : H) =
      (stokesFittedTaylorHoodFullPressureBasis M i : StokesPressure D) := by
  rw [poissonQ1MassBasis, stokesFittedTaylorHoodFullPressureBasis,
    Basis.coe_ofEquivFun, Basis.coe_ofEquivFun, LinearEquiv.symm_symm, LinearEquiv.symm_symm]
  rfl

/-- The full pressure mass uses all bilinear pressure vertices, including
the outlet vertices, as in the modified IFISS snapshot branch. -/
def poiseuilleFullPCDMass : Matrix M.Vertex M.Vertex ℝ :=
  poissonMassMatrix (poissonQ1MassBasis M)

/-- The mass in the PCD factor is the same physical volume Gram as the
unconstrained pressure mass in the Taylor–Hood system. -/
theorem poiseuilleFullPCDMass_eq_stokesPressureMass :
    poiseuilleFullPCDMass M = stokesPressureMass (fun i =>
      (stokesFittedTaylorHoodFullPressureBasis M i : StokesPressure D)) := by
  ext i j
  simp only [poiseuilleFullPCDMass, poissonMassMatrix, SesqForm.gramMatrix_apply,
    innerSL_apply_apply, stokesPressureMass, Matrix.of_apply, q1_volume_eq_fullPressureBasis M]
  exact real_inner_comm _ _

/-- The full-index pressure Oseen block uses the advective volume form and
the inflow Robin correction. The full pressure test space gives natural
diffusive data at the outlet for this block. The divergence Laplacian in
the other factor uses the open velocity boundary. -/
def poiseuilleFullPCDOseen (a ν : ℝ) : Matrix M.Vertex M.Vertex ℝ :=
  fun i j =>
    let u : H := poissonQ1MassBasis M j
    let v : H := poissonQ1MassBasis M i
    convectionDiffusionForm D ν (poiseuillePCDWind a) u v +
      ∫ x in poiseuillePCDInlet, a * (1 - x 1 ^ 2) * trace u x * trace v x
        ∂squareStokesBoundaryData.σ

/-- The principal submatrix on the free pressure vertices recovers the
Galerkin matrix with the essential outlet trace. -/
theorem poiseuilleFullPCDOseen_submatrix (a ν : ℝ) :
    (poiseuilleFullPCDOseen M a ν).submatrix
      (fun i : poiseuillePCDFreeVertex M => i.val) (fun j : poiseuillePCDFreeVertex M => j.val) =
        poiseuillePCDOseen M ν (poiseuillePCDWind a) := by
  ext i j
  let u : H := poiseuillePCDPressureBasis M j
  let v : H := poiseuillePCDPressureBasis M i
  have hv : v ∈ pcdPressureTestSpace T poiseuilleOutlet :=
    (poiseuillePCDPressureBasis M i).property.2
  change convectionDiffusionForm D ν (poiseuillePCDWind a) (poissonQ1MassBasis M j.val : H)
      (poissonQ1MassBasis M i.val : H) +
    (∫ x in poiseuillePCDInlet, a * (1 - x 1 ^ 2) *
      trace (poissonQ1MassBasis M j.val : H) x * trace (poissonQ1MassBasis M i.val : H) x
      ∂squareStokesBoundaryData.σ) = pcdPressureConservativeForm D ν (poiseuillePCDWind a) u v
  rw [← poiseuillePCDPressureBasis_apply M i, ← poiseuillePCDPressureBasis_apply M j]
  exact (poiseuillePCDConservativeForm_eq_advective a ν u v hv).symm

/-- The unsteady full-index pressure block has the full volume reaction
matrix. A fixed spatial stabilization, when used, is scaled by the step. -/
def poiseuilleFullPCDReaction (a ν : ℝ) (S : Matrix M.Vertex M.Vertex ℝ)
    (k : ℝ) : Matrix M.Vertex M.Vertex ℝ :=
  (2 : ℝ) • poiseuilleFullPCDMass M + k • (poiseuilleFullPCDOseen M a ν + S)

/-- With the common diffusion and convection terms, restriction of the
full reaction matrix gives the reduced auxiliary reaction matrix. -/
theorem poiseuilleFullPCDReaction_submatrix (a ν k : ℝ) :
    (poiseuilleFullPCDReaction M a ν 0 k).submatrix
      (fun i : poiseuillePCDFreeVertex M => i.val) (fun j : poiseuillePCDFreeVertex M => j.val) =
        poiseuillePCDReactionMatrix M ν k (poiseuillePCDWind a) := by
  classical
  rw [poiseuilleFullPCDReaction, add_zero]
  let e : poiseuillePCDFreeVertex M → M.Vertex := Subtype.val
  change (2 : ℝ) • (poiseuilleFullPCDMass M).submatrix e e +
    k • (poiseuilleFullPCDOseen M a ν).submatrix e e = _
  rw [poiseuilleFullPCDOseen_submatrix, poiseuilleFullPCDMass_eq_stokesPressureMass,
    ← poiseuillePCDPressureMass_eq_submatrix, poiseuillePCDReactionMatrix_eq]

/-- The full pressure reaction block tends to twice the physical mass. -/
theorem poiseuilleFullPCDReaction_tendsto (a ν : ℝ) (S : Matrix M.Vertex M.Vertex ℝ) :
    Tendsto (poiseuilleFullPCDReaction M a ν S) (𝓝 0)
      (𝓝 ((2 : ℝ) • poiseuilleFullPCDMass M)) := by
  have hc : Continuous (poiseuilleFullPCDReaction M a ν S) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa [poiseuilleFullPCDReaction] using (hc.continuousAt (x := (0 : ℝ))).tendsto

/-- The full-index pressure block is nonsingular for sufficiently small steps. -/
theorem poiseuilleFullPCDReaction_eventually_isUnit (a ν : ℝ)
    (S : Matrix M.Vertex M.Vertex ℝ) :
    ∀ᶠ k in 𝓝 (0 : ℝ), IsUnit (poiseuilleFullPCDReaction M a ν S k) := by
  classical
  have hM : (poiseuilleFullPCDMass M).PosDef := poissonMassMatrix_posDef (poissonQ1MassBasis M)
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp
    (hM.smul (by norm_num : 0 < (2 : ℝ))).isUnit).ne_zero
  have ht := (continuous_id.matrix_det.tendsto _).comp (poiseuilleFullPCDReaction_tendsto M a ν S)
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hdet)] with k hk
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk)

set_option maxHeartbeats 1900000 in
-- The pressure Gram, convection and velocity mass matrices use separate bases.
open Classical in
/-- The small-step comparison after (10.41) of [elman2014finite] for
the full-index modified PCD model on the Poiseuille square. Its pressure
factor tends to half the diagonal velocity-mass divergence Laplacian.
The exact Schur limit is uniformly equivalent in quadratic form. -/
theorem poiseuilleFullPCD_smallStep_schur [Nontrivial I] {ρ : ℝ} (hρ : 1 ≤ ρ)
    (R : PoissonRectangleSideRefinement M) (ha : ∀ i, (M.cells i).aspect ≤ ρ)
    (E : NavierStokesL4Embedding D) (w : StokesVelocity D) (a ν : ℝ)
    (S : Matrix M.Vertex M.Vertex ℝ) :
    let φ := poiseuilleQ2VelocityBasis M
    let ψ := stokesFittedTaylorHoodFullPressureBasis M
    let B := mixedStokesDivergence D φ ψ
    let Q := unsteadyVelocityMass D φ
    let L := pressureDivergenceLaplacian (diagonal Q.diag) B
    let P := (2 : ℝ)⁻¹ • L
    let C := (2 : ℝ)⁻¹ • pressureDivergenceLaplacian Q B
    P.PosDef ∧
      Tendsto (fun k => pressureConvectionDiffusionPreconditioner (poiseuilleFullPCDMass M)
        (poiseuilleFullPCDReaction M a ν S k) L) (𝓝 0) (𝓝 P) ∧
      Tendsto (unsteadyOseenSchur Q (mixedStokesStiffness D φ)
        (vectorConvectionMatrix D E φ w) B ν) (𝓝 0) (𝓝 C) ∧
      ∀ q : M.Vertex → ℝ, (16 / 25) * (q ⬝ᵥ (P *ᵥ q)) ≤ q ⬝ᵥ (C *ᵥ q) ∧
        q ⬝ᵥ (C *ᵥ q) ≤ 4 * (q ⬝ᵥ (P *ᵥ q)) := by
  intro φ ψ B Q L P C
  obtain ⟨hL, _, hlim, hbounds⟩ :=
    poiseuilleOutlet_unsteadyOseen_smallStep_schur hρ M R ha E w ν
  have hM : (poiseuilleFullPCDMass M).PosDef := poissonMassMatrix_posDef (poissonQ1MassBasis M)
  refine ⟨hL.smul (by norm_num : 0 < (2 : ℝ)⁻¹),
    small_step_pcd_schur _ _ _ hM.isUnit (poiseuilleFullPCDReaction_tendsto M a ν S), hlim, ?_⟩
  intro q
  have hP : q ⬝ᵥ (P *ᵥ q) = (q ⬝ᵥ (L *ᵥ q)) / 2 := by
    simp only [P, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
  rw [hP]
  exact hbounds q

/-- Every full pressure action factoring through the essential-outlet
auxiliary space is singular. The free solve must be supplemented by an
action on the outlet coordinates to precondition the full pressure system. -/
theorem poiseuillePCD_factor_through_free_not_isUnit {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh squareStokesDomain I) :
    let J := poiseuillePCDFreeVertex M
    ∀ (L : Matrix M.Vertex J ℝ) (R : Matrix J M.Vertex ℝ), ¬ IsUnit (L * R) := by
  classical
  intro J L R h
  have hr : (L * R).rank ≤ Fintype.card J :=
    (rank_mul_le_left L R).trans (rank_le_card_width L)
  exact (not_le_of_gt (card_poiseuillePCDFreeVertex_lt M))
    ((rank_of_isUnit (L * R) h).symm ▸ hr)

end
end ElmanSilvesterWathen.Chapter10
