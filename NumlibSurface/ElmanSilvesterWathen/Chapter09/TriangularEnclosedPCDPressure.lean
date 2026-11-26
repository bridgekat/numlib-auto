/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TriangularPressureMass
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TriangularTaylorHoodUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter09.EnclosedPCDPressureBound
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section03

/-!
# Enclosed PCD pressure on fitted planar triangles

The same continuous barycentric nodal functions define the $H^1$ auxiliary
operators and the physical Taylor–Hood pressure mass. The mass-weighted
pressure gauge represents classes by their zero volume mean. The homogeneous
Neumann operators and mass pair those representatives with compatible loads.
-/

namespace ElmanSilvesterWathen.Chapter09

open Chapter01 Chapter03 Chapter04 EuclideanSpace Matrix MeasureTheory Module Set
  SobolevMultiIndex TopologicalSpace
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "μ[" D "]" => volume.restrict (D : Set V)

variable {D : Opens V} (T : Triangulation D)

local notation "E" => conformingTriangleP1 T
local notation "Node" => TriangleGlobalNode T (ConformingTriangleElement.node E)
local notation "φ" => globalNodalBasis E
local notation "χ" => stokesTriangleTaylorHoodFullPressureBasis T
local notation "shapes" => fun i => (φ i : H[D])
local notation "Load" => enclosedPressureGauge (1 : Node → ℝ)

/-- A nonempty physical domain supplies a vertex of the conforming pressure mesh. -/
theorem triangularPCD_nodes_nonempty (hD : (D : Set V).Nonempty) : Nonempty Node := by
  obtain ⟨x, hx⟩ := hD
  have hx' := subset_closure hx
  rw [T.closure_eq_iUnion_closedK, mem_iUnion] at hx'
  obtain ⟨e, _⟩ := hx'
  exact ⟨triangleGlobalNode T (E).node e 0⟩

/-- Each physical auxiliary barycentric hat and the full Taylor–Hood pressure
hat at the same vertex have the same volume value. -/
theorem triangularPCD_pressure_basis_volume (i : Node) :
    poissonVolumeValue (φ i : H[D]) = (χ i : StokesPressure D) := by
  rfl

/-- The physical continuous P₁ auxiliary hats sum to one. -/
theorem triangularPCD_pressure_partitionOfUnity : IsPoissonPartitionOfUnity φ :=
  globalNodalBasis_isPoissonPartitionOfUnity E

/-- The all-Neumann pressure mass is the physical volume Gram matrix. -/
def triangularPCDMass : Matrix Node Node ℝ := pcdPressureMass D φ

/-- The all-Neumann pressure Laplacian is the physical gradient Gram matrix. -/
def triangularPCDLaplacian : Matrix Node Node ℝ := pressureLaplacianMatrix D shapes

/-- The pressure Oseen matrix assembles the viscous Neumann and conservative
tangential wind operators with the same physical pressure hats. -/
def triangularPCDOseen {B : BoundaryData D} (ν : ℝ) (W : EnclosedPCDWind B) :
    Matrix Node Node ℝ :=
  pressureConvectionDiffusionMatrix D ν W.toLp shapes

/-- The fitted pressure mass is strictly positive definite on the full nodal space. -/
theorem triangularPCDMass_posDef : (triangularPCDMass T).PosDef :=
  pcdPressureMass_posDef φ

/-- The triangular auxiliary mass agrees with the mass of the assembled
physical Taylor–Hood saddle system. -/
theorem triangularPCDMass_eq_stokes (hfront : T.FrontierSubsetEdges) :
    triangularPCDMass T = (stokesTriangleTaylorHoodFullMatrices T hfront).pressureMass := by
  rw [triangularPCDMass, pcdPressureMass_eq_poissonMassMatrix]
  change triangularP1PressureMass T =
    stokesPressureMass (fun i => (χ i : StokesPressure D))
  rw [triangularP1PressureMass_eq_stokesPressureMass]
  simp only [triangularPCD_pressure_basis_volume T]

/-- The full pressure mass uses the physical barycentric element Gram matrices. -/
theorem triangularPCDMass_assembly :
    triangularPCDMass T =
      ∑ e : T.elems, connectivity (triangleGlobalNode T (E).node e) *
        triangleP1Mass (e.val 0) (e.val 1) (e.val 2) (T.li e) *
        (connectivity (triangleGlobalNode T (E).node e))ᵀ := by
  rw [triangularPCDMass, pcdPressureMass_eq_poissonMassMatrix]
  exact poissonP1Mass_assembly T

private def pressureCellPartition : PoissonElementPartition D 0 T.elems :=
  PoissonElementPartition.ofTriangulation T (fun _ => ∅) (fun _ => Set.empty_subset _)
    (fun _ => MeasurableSet.empty) (by simp) (by simp [Pairwise, AEDisjoint])

/-- The three local gradient rows are obtained by restricting the incident
pressure hats to the open physical element. -/
def triangularPCDCellLaplacian (e : T.elems) : Matrix (Fin 3) (Fin 3) ℝ :=
  (poissonElementData (pressureCellPartition T) shapes
    (triangleGlobalNode T (E).node) 0 0 0 e).1

/-- The actual all-Neumann pressure diffusion is the scatter sum of the
three-by-three physical triangle stiffness blocks. -/
theorem triangularPCDLaplacian_assembly :
    triangularPCDLaplacian T =
      ∑ e : T.elems, connectivity (triangleGlobalNode T (E).node e) *
        triangularPCDCellLaplacian T e * (connectivity (triangleGlobalNode T (E).node e))ᵀ := by
  exact (assemblePoissonGalerkin (pressureCellPartition T) shapes
    (triangleGlobalNode T (E).node) (triangleGlobalNode_injective E) 0 0 0
    (fun e i hi => globalNodalBasis_ae_eq_zero_on_cell E i e hi)
    (by
      intro e i hi
      rw [Measure.restrict_zero, ae_zero]
      exact Filter.eventually_bot)).1

/-- The triangle gradient Gram has precisely the physical constant mode on
a connected enclosure. -/
theorem triangularPCDLaplacian_kernel (hD : IsPreconnected (D : Set V)) :
    (triangularPCDLaplacian T).mulVecLin.ker = ℝ ∙ (1 : Node → ℝ) :=
  enclosedPCD_laplacian_kernel φ hD (triangularPCD_pressure_partitionOfUnity T)

private theorem triangularPCDLaplacian_one (hD : IsPreconnected (D : Set V)) :
    triangularPCDLaplacian T *ᵥ (1 : Node → ℝ) = 0 := by
  change (1 : Node → ℝ) ∈ (triangularPCDLaplacian T).mulVecLin.ker
  rw [triangularPCDLaplacian_kernel T hD]
  exact Submodule.mem_span_singleton_self _

/-- The physical volume integral in the full nodal coordinates. -/
def triangularPCDIntegral : (Node → ℝ) →ₗ[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ 1).comp (triangularPCDMass T).mulVecLin

/-- The physical pressure gauge is the kernel of the consistent mass mean. -/
def triangularPCDVolumeGauge : Submodule ℝ (Node → ℝ) :=
  (triangularPCDIntegral T).ker

local notation "Gauge" => triangularPCDVolumeGauge T

/-- The coefficient mean-zero constraint uses the consistent volume mass. -/
theorem mem_triangularPCDVolumeGauge (p : Node → ℝ) :
    p ∈ Gauge ↔ (1 : Node → ℝ) ⬝ᵥ (triangularPCDMass T *ᵥ p) = 0 := Iff.rfl

private theorem nodalPressure_sum (p : Node → ℝ) :
    ((φ).equivFun.symm p : H[D]) = ∑ i, p i • (φ i : H[D]) := by
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using
    congrArg Subtype.val ((φ).equivFun_symm_apply p)

/-- The coefficient mass norm is the volume $L^2$ norm of the physical
pressure reconstructed by the triangular nodal basis. -/
theorem triangularPCDMass_norm (p : Node → ℝ) :
    √(p ⬝ᵥ (triangularPCDMass T *ᵥ p)) = ‖poissonVolumeValue ((φ).equivFun.symm p : H[D])‖ := by
  rw [triangularPCDMass, pcdPressureMass_eq_poissonMassMatrix, poissonMassMatrix_quadratic,
    ← nodalPressure_sum T p, Real.sqrt_sq (norm_nonneg _)]

/-- The coefficient mean is the actual integral of the assembled Sobolev pressure. -/
theorem triangularPCDIntegral_eq (p : Node → ℝ) :
    triangularPCDIntegral T p =
      ∫ x, fn ((φ).equivFun.symm p : H[D]) x ∂μ[D] := by
  change (1 : Node → ℝ) ⬝ᵥ (pcdPressureMass D φ *ᵥ p) = _
  rw [pcdPressureMass_mean φ (triangularPCD_pressure_partitionOfUnity T), nodalPressure_sum T p]

section PhysicalGauge

variable [IsFiniteMeasure μ[D]]

/-- The consistent mass gauge is precisely the zero-volume-mean gauge
of the represented full Taylor–Hood pressure. -/
theorem triangularPCDVolumeGauge_iff_stokes (p : Node → ℝ) :
    p ∈ Gauge ↔ ((χ).equivFun.symm p : StokesPressure D) ∈ stokesMeanZeroPressure D := by
  change triangularPCDIntegral T p = 0 ↔ _
  rw [triangularPCDIntegral_eq, mem_stokesMeanZeroPressure]
  have hv : ((χ).equivFun.symm p : StokesPressure D) =
      poissonVolumeValue ((φ).equivFun.symm p : H[D]) := by
    rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
      triangularPCD_pressure_basis_volume T]
  rw [hv]
  rfl

/-- Identifying the pressure coefficients with their volume functions
takes the coefficient gauge onto the physical triangular zero-mean space. -/
def triangularPCDVolumeGaugeEquiv : Gauge ≃ₗ[ℝ] stokesTriangleP1MeanZero T := by
  let V₀ := stokesTriangleP1MeanZero T
  let L : Gauge →ₗ[ℝ] V₀ :=
    ((stokesTriangleP1Pressure T).subtype.comp
      ((χ).equivFun.symm.toLinearMap.comp (Gauge).subtype)).codRestrict V₀
        (fun p => ⟨((χ).equivFun.symm p.val).property,
          (triangularPCDVolumeGauge_iff_stokes T p.val).mp p.property⟩)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro p q he
    have hh := congrArg (fun u : V₀ => (u : StokesPressure D)) he
    change ((χ).equivFun.symm p.val : StokesPressure D) = (χ).equivFun.symm q.val at hh
    exact Subtype.ext ((χ).equivFun.symm.injective (Subtype.ext hh))
  · intro q
    let r : stokesTriangleP1Pressure T := ⟨q.val, q.property.1⟩
    let p := (χ).equivFun r
    have hp : p ∈ Gauge := (triangularPCDVolumeGauge_iff_stokes T p).mpr (by
      dsimp only [p]
      rw [LinearEquiv.symm_apply_apply]
      exact q.property.2)
    refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
    exact congrArg (fun u : stokesTriangleP1Pressure T => (u : StokesPressure D))
      ((χ).equivFun.symm_apply_apply r)

/-- The coefficient equivalence reconstructs the physical nodal pressure. -/
@[simp]
theorem triangularPCDVolumeGaugeEquiv_apply (p : Gauge) :
    (triangularPCDVolumeGaugeEquiv T p : StokesPressure D) =
      ((χ).equivFun.symm p.val : StokesPressure D) := rfl

end PhysicalGauge

/-- Multiplication by the consistent mass maps the physical pressure
representatives bijectively to compatible loads. -/
def triangularPCDMassEquiv : Gauge ≃ₗ[ℝ] Load := by
  let Q := triangularPCDMass T
  let L : Gauge →ₗ[ℝ] Load := (Q.mulVecLin.comp (Gauge).subtype).codRestrict Load
    (fun p => (mem_triangularPCDVolumeGauge T p.val).mp p.property)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro p q h
    exact Subtype.ext ((triangularPCDMass_posDef T).mulVec_injective (congrArg Subtype.val h))
  · intro q
    let p := Q⁻¹ *ᵥ q.val
    have hp : Q *ᵥ p = q.val :=
      mulVec_nonsing_inv_mulVec (triangularPCDMass_posDef T).isUnit _
    have hg : p ∈ Gauge := (mem_triangularPCDVolumeGauge T p).mpr (by
      rw [hp]
      exact q.property)
    exact ⟨⟨p, hg⟩, Subtype.ext hp⟩

/-- The mass isomorphism uses the assembled volume Gram action. -/
@[simp]
theorem triangularPCDMassEquiv_apply (p : Gauge) :
    (triangularPCDMassEquiv T p : Node → ℝ) = triangularPCDMass T *ᵥ p.val := rfl

section Quotient

variable [hNode : Nonempty (TriangleGlobalNode T (conformingTriangleP1 T).node)]

private theorem constant_ne : (1 : Node → ℝ) ≠ 0 := by
  obtain ⟨i⟩ := hNode
  intro h
  exact one_ne_zero (congrFun h i)

private theorem integral_one_pos : 0 < triangularPCDIntegral T (1 : Node → ℝ) := by
  change 0 < (1 : Node → ℝ) ⬝ᵥ (triangularPCDMass T *ᵥ (1 : Node → ℝ))
  simpa only [star_trivial] using
    (triangularPCDMass_posDef T).dotProduct_mulVec_pos (constant_ne T)

/-- The volume representative is obtained by subtracting the actual
volume average from every vertex coefficient. -/
def triangularPCDVolumeProjection : (Node → ℝ) →ₗ[ℝ] Gauge := by
  let c : Node → ℝ := 1
  let f := triangularPCDIntegral T
  let L : (Node → ℝ) →ₗ[ℝ] (Node → ℝ) := LinearMap.id - ((f c)⁻¹ • f).smulRight c
  refine L.codRestrict Gauge (fun p => ?_)
  change f (p - ((f c)⁻¹ * f p) • c) = 0
  rw [map_sub, map_smul, smul_eq_mul]
  have h := (integral_one_pos T).ne'
  change f c ≠ 0 at h
  rw [mul_comm (f c)⁻¹, mul_assoc, inv_mul_cancel₀ h, mul_one, sub_self]

/-- The physical representative differs from its input by a constant. -/
@[simp]
theorem triangularPCDVolumeProjection_apply (p : Node → ℝ) :
    (triangularPCDVolumeProjection T p : Node → ℝ) =
      p - (triangularPCDIntegral T p / triangularPCDIntegral T 1) • (1 : Node → ℝ) := by
  change p - ((triangularPCDIntegral T 1)⁻¹ * triangularPCDIntegral T p) •
    (1 : Node → ℝ) = _
  rw [div_eq_mul_inv, mul_comm]

/-- The projection fixes physical zero-mean representatives. -/
theorem triangularPCDVolumeProjection_fixed (p : Gauge) :
    triangularPCDVolumeProjection T p.val = p := by
  apply Subtype.ext
  rw [triangularPCDVolumeProjection_apply]
  have hp : triangularPCDIntegral T p.val = 0 := p.property
  rw [hp, zero_div, zero_smul, sub_zero]

/-- The kernel of the physical projection is exactly the constant line.
In particular it represents the quotient by constant pressures. -/
theorem triangularPCDVolumeProjection_kernel :
    (triangularPCDVolumeProjection T).ker = ℝ ∙ (1 : Node → ℝ) := by
  ext p
  rw [LinearMap.mem_ker, Subtype.ext_iff, triangularPCDVolumeProjection_apply,
    Submodule.coe_zero, sub_eq_zero, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨_, h.symm⟩
  · rintro ⟨a, rfl⟩
    rw [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ (integral_one_pos T).ne']

/-- The algebraic quotient by constants is linearly equivalent to the
physical zero-volume-mean pressure representatives. -/
def triangularPCDQuotientEquiv : ((Node → ℝ) ⧸ (ℝ ∙ (1 : Node → ℝ))) ≃ₗ[ℝ] Gauge :=
  (Submodule.quotEquivOfEq _ _ (triangularPCDVolumeProjection_kernel T).symm).trans
    ((triangularPCDVolumeProjection T).quotKerEquivOfSurjective
      (fun p => ⟨p.val, triangularPCDVolumeProjection_fixed T p⟩))

/-- The pressure class maps to its physical volume-mean projection. -/
@[simp]
theorem triangularPCDQuotientEquiv_mk (p : Node → ℝ) :
    triangularPCDQuotientEquiv T (Submodule.Quotient.mk p) =
      triangularPCDVolumeProjection T p := by
  simp only [triangularPCDQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

/-- The two coefficient gauges describe the same pressure classes. The
Euclidean projection changes the constant part of a physical representative. -/
def triangularPCDVolumeToLoadGauge : Gauge ≃ₗ[ℝ] Load := by
  let proj := enclosedPressureGaugeProjection (1 : Node → ℝ) (constant_ne T)
  let L := proj.comp (Gauge).subtype
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hE : proj (x.val - y.val) = 0 := by
      change proj x.val = proj y.val at h
      rw [map_sub, h, sub_self]
    obtain ⟨t, ht⟩ :=
      (enclosedPressureGaugeProjection_eq_zero_iff (1 : Node → ℝ) (constant_ne T) _).mp hE
    have hx : triangularPCDIntegral T x.val = 0 := x.property
    have hy : triangularPCDIntegral T y.val = 0 := y.property
    have hh := congrArg (triangularPCDIntegral T) ht
    rw [map_sub, map_smul, smul_eq_mul, hx, hy, sub_self] at hh
    have hz := (mul_eq_zero.mp hh.symm).resolve_right (integral_one_pos T).ne'
    simpa only [hz, zero_smul] using ht
  · intro q
    refine ⟨triangularPCDVolumeProjection T q.val, ?_⟩
    change proj (triangularPCDVolumeProjection T q.val).val = q
    have h1 : proj (1 : Node → ℝ) = 0 :=
      (enclosedPressureGaugeProjection_eq_zero_iff (1 : Node → ℝ) (constant_ne T) _).mpr
        ⟨1, (one_smul ℝ _).symm⟩
    rw [triangularPCDVolumeProjection_apply, map_sub, map_smul, h1, smul_zero, sub_zero]
    exact enclosedPressureGaugeProjection_fixed (1 : Node → ℝ) (constant_ne T) q

private theorem mulVec_volumeToLoadGauge (A : Matrix Node Node ℝ)
    (hA : A *ᵥ (1 : Node → ℝ) = 0) (p : Gauge) :
    A *ᵥ (triangularPCDVolumeToLoadGauge T p).val = A *ᵥ p.val := by
  change A *ᵥ (constantPressureOrthogonalProjection 1 *ᵥ p.val) = _
  rw [constantPressureOrthogonalProjection_apply, mulVec_sub, mulVec_smul, hA, smul_zero, sub_zero]

/-- The actual Neumann diffusion maps physical pressure classes bijectively
to their compatible residual coefficients. -/
def triangularPCDLaplacianEquiv (hD : IsPreconnected (D : Set V)) : Gauge ≃ₗ[ℝ] Load :=
  (triangularPCDVolumeToLoadGauge T).trans
    (enclosedPCDLaplacianEquiv φ hD (triangularPCD_pressure_partitionOfUnity T))

/-- The restricted Laplacian applies the original full nodal diffusion. -/
@[simp]
theorem triangularPCDLaplacianEquiv_apply (hD : IsPreconnected (D : Set V)) (p : Gauge) :
    (triangularPCDLaplacianEquiv T hD p : Node → ℝ) = triangularPCDLaplacian T *ᵥ p.val :=
  mulVec_volumeToLoadGauge T _ (triangularPCDLaplacian_one T hD) p

/-- The actual conservative tangential Oseen factor maps physical pressure
classes bijectively to compatible loads at positive viscosity. -/
def triangularPCDOseenEquiv (hD : IsPreconnected (D : Set V)) {B : BoundaryData D}
    (tr : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) : Gauge ≃ₗ[ℝ] Load :=
  (triangularPCDVolumeToLoadGauge T).trans
    (enclosedPCDOseenEquiv φ hD (triangularPCD_pressure_partitionOfUnity T) tr hd W hν)

/-- The restricted pressure Oseen factor applies the original transport-diffusion matrix. -/
@[simp]
theorem triangularPCDOseenEquiv_apply (hD : IsPreconnected (D : Set V)) {B : BoundaryData D}
    (tr : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) (p : Gauge) :
    (triangularPCDOseenEquiv T hD tr hd W hν p : Node → ℝ) =
      triangularPCDOseen T ν W *ᵥ p.val :=
  mulVec_volumeToLoadGauge T _
    (enclosedPCD_oseen_constant W ν φ (triangularPCD_pressure_partitionOfUnity T)) p

/-- The exact quotient transport $A_p^{-1}F_p$ in physical zero-mean
pressure coordinates. -/
def triangularPCDTransportEquiv (hD : IsPreconnected (D : Set V)) {B : BoundaryData D}
    (tr : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) : Gauge ≃ₗ[ℝ] Gauge :=
  (triangularPCDOseenEquiv T hD tr hd W hν).trans (triangularPCDLaplacianEquiv T hD).symm

/-- The full nodal diffusion of the quotient transport equals the full
Oseen action on the input pressure. -/
theorem triangularPCDTransportEquiv_apply_eq (hD : IsPreconnected (D : Set V)) {B : BoundaryData D}
    (tr : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) (p : Gauge) :
    triangularPCDLaplacian T *ᵥ (triangularPCDTransportEquiv T hD tr hd W hν p).val =
      triangularPCDOseen T ν W *ᵥ p.val := by
  rw [← triangularPCDLaplacianEquiv_apply T hD, ← triangularPCDOseenEquiv_apply T hD tr hd W hν]
  exact congrArg Subtype.val ((triangularPCDLaplacianEquiv T hD).apply_symm_apply
    (triangularPCDOseenEquiv T hD tr hd W hν p))

/-- The quotient PCD preconditioner $Q F_p^{-1} A_p$ maps the pressure
representatives to compatible loads. -/
def triangularPCDPreconditionerEquiv (hD : IsPreconnected (D : Set V)) {B : BoundaryData D}
    (tr : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) : Gauge ≃ₗ[ℝ] Load :=
  (triangularPCDTransportEquiv T hD tr hd W hν).symm.trans (triangularPCDMassEquiv T)

/-- Applying PCD solves the physical pressure Oseen equation with the
diffusion load, then applies the original consistent volume mass. -/
theorem triangularPCDPreconditionerEquiv_apply_eq (hD : IsPreconnected (D : Set V))
    {B : BoundaryData D} (tr : B.TraceFamily) (hd : SobolevEuclidean.HasSmoothDensity 2 2 D)
    (W : EnclosedPCDWind B) {ν : ℝ} (hν : 0 < ν) (p : Gauge) :
    let u := (triangularPCDTransportEquiv T hD tr hd W hν).symm p
    triangularPCDOseen T ν W *ᵥ u.val = triangularPCDLaplacian T *ᵥ p.val ∧
      (triangularPCDPreconditionerEquiv T hD tr hd W hν p : Node → ℝ) =
        triangularPCDMass T *ᵥ u.val := by
  intro u
  have h := triangularPCDTransportEquiv_apply_eq T hD tr hd W hν u
  change triangularPCDLaplacian T *ᵥ
      (triangularPCDTransportEquiv T hD tr hd W hν
        ((triangularPCDTransportEquiv T hD tr hd W hν).symm p)).val = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact ⟨h.symm, triangularPCDMassEquiv_apply T u⟩

end Quotient

end
end ElmanSilvesterWathen.Chapter09
