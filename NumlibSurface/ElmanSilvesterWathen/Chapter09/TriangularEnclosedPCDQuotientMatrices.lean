/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter09.TriangularEnclosedPCDStability

/-!
# Physical quotient matrices for enclosed triangular Taylor–Hood PCD

The velocity basis is the full homogeneous quadratic basis. A basis of the
physical pressure gauge supplies the trial injection. Its transpose tests
the full assembled pressure load in the same quotient coordinates.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Module Set SobolevMultiIndex
  TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} (T : Triangulation D)

local notation "E" => conformingTriangleP1 T
local notation "Node" => TriangleGlobalNode T (ConformingTriangleElement.node E)
local notation "Gauge" => triangularPCDVolumeGauge T
local notation "Load" => enclosedPressureGauge (1 : Node → ℝ)
local notation "p" => Fin (finrank ℝ Gauge)

/-- Coordinates of the physical zero-volume-mean representatives. -/
def triangularPCDGaugeCoordinates : (p → ℝ) ≃ₗ[ℝ] Gauge :=
  (Module.finBasis ℝ Gauge).equivFun.symm

/-- The columns embed the pressure quotient in the full physical nodal basis. -/
def triangularPCDGaugeEmbedding : Matrix Node p ℝ :=
  ((Gauge).subtype.comp (triangularPCDGaugeCoordinates T).toLinearMap).toMatrix'

local notation "J" => triangularPCDGaugeEmbedding T
local notation "coords" => triangularPCDGaugeCoordinates T

/-- The embedding reconstructs the full pressure coefficients. -/
@[simp]
theorem triangularPCDGaugeEmbedding_mulVec (x : p → ℝ) :
    J *ᵥ x = (coords x).val :=
  LinearMap.toMatrix'_mulVec ((Gauge).subtype.comp (coords).toLinearMap) x

/-- Restrict a full pressure trial/test matrix to the physical quotient. -/
def triangularPCDQuotientMatrix (H : Matrix Node Node ℝ) : Matrix p p ℝ :=
  Jᵀ * H * J

/-- An assembled quotient pressure pairing is the corresponding full
pairing of the physical mean-zero representatives. -/
theorem triangularPCDQuotientMatrix_pairing (H : Matrix Node Node ℝ) (x y : p → ℝ) :
    y ⬝ᵥ (triangularPCDQuotientMatrix T H *ᵥ x) = (coords y).val ⬝ᵥ (H *ᵥ (coords x).val) := by
  rw [triangularPCDQuotientMatrix, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, dotProduct_comm]
  simp only [triangularPCDGaugeEmbedding_mulVec]

/-- The quotient pressure mass is positive definite. -/
theorem triangularPCDQuotientMass_posDef :
    (triangularPCDQuotientMatrix T (triangularPCDMass T)).PosDef := by
  have hJ : Function.Injective (J).mulVec := by
    intro x y h
    apply (coords).injective
    apply Subtype.ext
    simpa only [triangularPCDGaugeEmbedding_mulVec] using h
  simpa only [triangularPCDQuotientMatrix, conjTranspose_eq_transpose_of_trivial] using
    (triangularPCDMass_posDef T).conjTranspose_mul_mul_same hJ

local notation "Q" => triangularPCDQuotientMatrix T (triangularPCDMass T)

/-- Restriction of the compatible full nodal load to the quotient tests. -/
def triangularPCDQuotientLoadCoordinates : Load ≃ₗ[ℝ] (p → ℝ) :=
  (triangularPCDMassEquiv T).symm.trans <| (coords).symm.trans
    (LinearEquiv.ofBijective (Q).mulVecLin
      ⟨(triangularPCDQuotientMass_posDef T).mulVec_injective,
        Matrix.mulVec_surjective_iff_isUnit.mpr (triangularPCDQuotientMass_posDef T).isUnit⟩)

/-- Compatible load coordinates are obtained by testing against the
physical quotient basis, i.e. by the transpose of its injection. -/
@[simp]
theorem triangularPCDQuotientLoadCoordinates_apply (r : Load) :
    triangularPCDQuotientLoadCoordinates T r = Jᵀ *ᵥ r.val := by
  let x := (coords).symm ((triangularPCDMassEquiv T).symm r)
  change Q *ᵥ x = _
  rw [triangularPCDQuotientMatrix, ← mulVec_mulVec, ← mulVec_mulVec,
    triangularPCDGaugeEmbedding_mulVec]
  dsimp only [x]
  rw [LinearEquiv.apply_symm_apply, ← triangularPCDMassEquiv_apply, LinearEquiv.apply_symm_apply]

private theorem quotientMatrix_mulVec (H : Matrix Node Node ℝ) (f : Gauge ≃ₗ[ℝ] Load)
    (hf : ∀ x : Gauge, (f x).val = H *ᵥ x.val) (x : p → ℝ) :
    triangularPCDQuotientMatrix T H *ᵥ x =
      triangularPCDQuotientLoadCoordinates T (f (coords x)) := by
  rw [triangularPCDQuotientMatrix, ← mulVec_mulVec, ← mulVec_mulVec,
    triangularPCDGaugeEmbedding_mulVec, triangularPCDQuotientLoadCoordinates_apply, hf]

private theorem quotientMatrix_isUnit (H : Matrix Node Node ℝ) (f : Gauge ≃ₗ[ℝ] Load)
    (hf : ∀ x : Gauge, (f x).val = H *ᵥ x.val) :
    IsUnit (triangularPCDQuotientMatrix T H) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [quotientMatrix_mulVec T H f hf, quotientMatrix_mulVec T H f hf] at h
  exact (coords).injective (f.injective ((triangularPCDQuotientLoadCoordinates T).injective h))

local notation "Vel[" h "]" => Fin (finrank ℝ (stokesTriangleP2Velocity T h))

/-- The quotient divergence is obtained by testing the original full
Taylor–Hood divergence against physical zero-mean pressures. -/
def triangularPCDQuotientDivergence (hfront : T.FrontierSubsetEdges) : Matrix p Vel[hfront] ℝ :=
  Jᵀ * (stokesTriangleTaylorHoodFullMatrices T hfront).divergence

set_option maxHeartbeats 2000000 in
-- Evaluate the assembled divergence at the pressure partition of unity.
/-- Physical no-slip test velocities produce a compatible full pressure load. -/
theorem triangularPCDFullDivergence_mem_load [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hfront : T.FrontierSubsetEdges) {B : BoundaryData D} (tr : B.TraceFamily)
    (u : Vel[hfront] → ℝ) :
    (stokesTriangleTaylorHoodFullMatrices T hfront).divergence *ᵥ u ∈ Load := by
  let φ := stokesTriangleTaylorHoodFullVelocityBasis T hfront
  let v := φ.equivFun.symm u
  have ht : stokesBoundaryTrace D tr Set.univ (v : StokesVelocity D) = 0 :=
    stokesZeroBoundaryVelocity_le_ker_trace D tr Set.univ
      (stokesTriangleP2Velocity_le_zeroBoundary T hfront v.property)
  rw [mem_enclosedPressureGauge, stokesTriangleTaylorHoodFullMatrices,
    stokesMatrixForms_divergence_pairing, stokesTriangleTaylorHoodFullPressureBasis_one]
  change -(stokesPressureForm D (stokesConstantPressure D) v) = 0
  rw [show stokesPressureForm D (stokesConstantPressure D) v =
    inner ℝ (stokesConstantPressure D) (stokesDivergence D v) from rfl,
    stokesConstantPressure_inner, stokesDivergence_integral_eq_zero_of_fullTrace D tr ht, neg_zero]

/-- The quotient divergence is exactly the full divergence load in the
compatible load coordinates. -/
theorem triangularPCDQuotientDivergence_mulVec [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hfront : T.FrontierSubsetEdges) {B : BoundaryData D} (tr : B.TraceFamily)
    (u : Vel[hfront] → ℝ) :
    triangularPCDQuotientDivergence T hfront *ᵥ u = triangularPCDQuotientLoadCoordinates T
      ⟨_, triangularPCDFullDivergence_mem_load T hfront tr u⟩ := by
  rw [triangularPCDQuotientDivergence, ← mulVec_mulVec,
    triangularPCDQuotientLoadCoordinates_apply]

/-- The quotient momentum pressure coupling applies the full transpose
to the represented mean-zero pressure. -/
theorem triangularPCDQuotientDivergence_transpose_mulVec (hfront : T.FrontierSubsetEdges)
    (q : p → ℝ) :
    (triangularPCDQuotientDivergence T hfront)ᵀ *ᵥ q =
      (stokesTriangleTaylorHoodFullMatrices T hfront).divergenceᵀ *ᵥ (coords q).val := by
  rw [triangularPCDQuotientDivergence, transpose_mul, transpose_transpose, ← mulVec_mulVec,
    triangularPCDGaugeEmbedding_mulVec]

/-- The reduced Schur matrix is the congruence of the full assembled
Schur matrix, for either the Stokes or the Oseen momentum block. -/
theorem triangularPCDQuotientSchur_eq (hfront : T.FrontierSubsetEdges)
    (F : Matrix Vel[hfront] Vel[hfront] ℝ) :
    Chapter03.stokesPressureSchur F (triangularPCDQuotientDivergence T hfront) =
      triangularPCDQuotientMatrix T (Chapter03.stokesPressureSchur F
        (stokesTriangleTaylorHoodFullMatrices T hfront).divergence) := by
  simp only [Chapter03.stokesPressureSchur, triangularPCDQuotientDivergence,
    triangularPCDQuotientMatrix, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- The physical pressure preconditioner in quotient trial and load coordinates. -/
def triangularPCDQuotientPreconditioner {B : BoundaryData D} (ν : ℝ)
    (W : EnclosedPCDWind B) : Matrix p p ℝ :=
  pressureConvectionDiffusionPreconditioner Q
    (triangularPCDQuotientMatrix T (triangularPCDOseen T ν W))
    (triangularPCDQuotientMatrix T (triangularPCDLaplacian T))

section Wind

variable [Nonempty (TriangleGlobalNode T (conformingTriangleP1 T).node)]
variable (hc : IsPreconnected (D : Set V)) {B : BoundaryData D} (tr : B.TraceFamily)
  (hd : SobolevEuclidean.HasSmoothDensity 2 2 D) (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν)

local notation "Ap" => triangularPCDQuotientMatrix T (triangularPCDLaplacian T)
local notation "Fp" => triangularPCDQuotientMatrix T (triangularPCDOseen T ν W)

include hc tr hd hν in
/-- The quotient matrices of Neumann diffusion and pressure Oseen are nonsingular. -/
theorem triangularPCDQuotientFactors_isUnit : IsUnit Ap ∧ IsUnit Fp :=
  ⟨quotientMatrix_isUnit T _ (triangularPCDLaplacianEquiv T hc)
      (triangularPCDLaplacianEquiv_apply T hc),
    quotientMatrix_isUnit T _ (triangularPCDOseenEquiv T hc tr hd W hν)
      (triangularPCDOseenEquiv_apply T hc tr hd W hν)⟩

/-- The coordinate transport solve implements the original full-nodal quotient solve. -/
theorem triangularPCDQuotientTransport_apply (x : p → ℝ) :
    coords ((Ap⁻¹ * Fp) *ᵥ x) =
      triangularPCDTransportEquiv T hc tr hd W hν (coords x) := by
  obtain ⟨hAp, _⟩ := triangularPCDQuotientFactors_isUnit T hc tr hd W hν
  let y := triangularPCDTransportEquiv T hc tr hd W hν (coords x)
  have hy : Ap *ᵥ ((coords).symm y) = Fp *ᵥ x := by
    rw [quotientMatrix_mulVec T _ (triangularPCDLaplacianEquiv T hc)
      (triangularPCDLaplacianEquiv_apply T hc),
      quotientMatrix_mulVec T _ (triangularPCDOseenEquiv T hc tr hd W hν)
        (triangularPCDOseenEquiv_apply T hc tr hd W hν), LinearEquiv.apply_symm_apply]
    congr 1
    apply Subtype.ext
    rw [triangularPCDLaplacianEquiv_apply, triangularPCDOseenEquiv_apply]
    exact triangularPCDTransportEquiv_apply_eq T hc tr hd W hν (coords x)
  rw [← mulVec_mulVec, ← hy, nonsing_inv_mulVec_mulVec hAp, LinearEquiv.apply_symm_apply]

/-- The quotient PCD matrix is the original physical pressure Oseen solve
followed by the consistent mass and testing in the quotient coordinates. -/
theorem triangularPCDQuotientPreconditioner_apply (x : p → ℝ) :
    triangularPCDQuotientPreconditioner T ν W *ᵥ x =
      triangularPCDQuotientLoadCoordinates T
        (triangularPCDPreconditionerEquiv T hc tr hd W hν (coords x)) := by
  obtain ⟨_, hFp⟩ := triangularPCDQuotientFactors_isUnit T hc tr hd W hν
  let y := (triangularPCDTransportEquiv T hc tr hd W hν).symm (coords x)
  obtain ⟨hy, hmass⟩ := triangularPCDPreconditionerEquiv_apply_eq T hc tr hd W hν (coords x)
  have hsolve : Fp *ᵥ ((coords).symm y) = Ap *ᵥ x := by
    rw [triangularPCDQuotientMatrix, triangularPCDQuotientMatrix, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, triangularPCDGaugeEmbedding_mulVec,
      triangularPCDGaugeEmbedding_mulVec, LinearEquiv.apply_symm_apply, hy]
  rw [triangularPCDQuotientPreconditioner, pressureConvectionDiffusionPreconditioner,
    ← mulVec_mulVec, ← mulVec_mulVec,
    ← hsolve, nonsing_inv_mulVec_mulVec hFp, triangularPCDQuotientMatrix, ← mulVec_mulVec,
    ← mulVec_mulVec, triangularPCDGaugeEmbedding_mulVec, LinearEquiv.apply_symm_apply,
    triangularPCDQuotientLoadCoordinates_apply, hmass]

end Wind
end
end ElmanSilvesterWathen.Chapter09
