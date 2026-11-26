/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodFacetPatchInfSup
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PhysicalStokesSchurControls
import NumlibSurface.ElmanSilvesterWathen.Chapter04.TetrahedralTaylorHoodCoordinates

/-!
# Physical Schur comparison for tetrahedral Taylor–Hood

The enclosed pressure mass gauge is given by the physical volume mean in
the nodal pressure coefficients. On the facet-patch mesh class the
full assembled Schur form has only the hydrostatic zero mode. Its
positive pressure-mass spectrum lies in a mesh-independent interval.
-/

namespace ElmanSilvesterWathen.Chapter04.TetrahedralTaylorHood

open Chapter01 Chapter03 Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I) [Finite I]
local notation "N" => PressureNode M
local notation "X" => stokesTetrahedronP2Velocity M
local notation "Q" => pressureSpace M
local notation "μ" => volume.restrict (Ω : Set V)

/-- The positive pressure Schur form of the unstabilized physical matrices. -/
def schur : Matrix N N ℝ := by
  classical
  exact Chapter04.stokesPressureSchur (matrices M).velocity (matrices M).divergence 0

/-- Pressure coefficients whose physical mass pairing with the all-ones
hydrostatic mode vanishes. -/
def gauge : Submodule ℝ (N → ℝ) := stokesPressureGauge (matrices M).pressureMass 1

/-- The coefficient gauge is the pressure mass row with the actual
all-ones nodal coefficients. -/
theorem mem_gauge_iff (q : N → ℝ) :
    q ∈ gauge M ↔ (1 : N → ℝ) ⬝ᵥ ((matrices M).pressureMass *ᵥ q) = 0 :=
  mem_stokesPressureGauge _ _ _

/-- The coefficient mass pairing with the all-ones vector is the volume
integral of the reconstructed pressure. -/
theorem pressureMass_one_pairing (q : N → ℝ) :
    (1 : N → ℝ) ⬝ᵥ ((matrices M).pressureMass *ᵥ q) =
      ∫ x in (Ω : Set V), pressureExpansion M q x := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 M.bounded.measure_lt_top.ne
  calc
    _ = ⟪((pressureBasis M).equivFun.symm (1 : N → ℝ) : StokesPressure Ω),
          ((pressureBasis M).equivFun.symm q : StokesPressure Ω)⟫_ℝ :=
      stokesMatrixForms_pressureMass_pairing (velocityBasis M) (pressureBasis M) 0 1 q
    _ = _ := by
      rw [pressureBasis_one, pressureBasis_equivFun_symm, stokesConstantPressure_inner]

/-- The coefficient gauge is exactly mean zero for the reconstructed physical pressure. -/
theorem mem_gauge_iff_integral (q : N → ℝ) :
    q ∈ gauge M ↔ (∫ x in (Ω : Set V), pressureExpansion M q x) = 0 := by
  rw [mem_gauge_iff, pressureMass_one_pairing]

/-- Via the nodal basis the coefficient gauge and the volume mean-zero
pressure subspace agree. -/
theorem mem_gauge_iff_meanZero [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (q : N → ℝ) :
    q ∈ gauge M ↔
      ((pressureBasis M).equivFun.symm q : StokesPressure Ω) ∈ stokesMeanZeroPressure Ω := by
  rw [mem_gauge_iff_integral, pressureBasis_equivFun_symm, mem_stokesMeanZeroPressure]

/-- The full Schur gauge agrees with the physical nodal mass gauge if the
only Schur null mode is the hydrostatic coefficient line. -/
theorem schurGauge_eq (hker : (schur M).mulVecLin.ker = ℝ ∙ (1 : N → ℝ)) :
    stokesSchurGauge (schur M) (matrices M).pressureMass = gauge M := by
  ext q
  rw [mem_stokesSchurGauge, mem_gauge_iff]
  constructor
  · intro hq
    apply hq 1
    change (1 : N → ℝ) ∈ (schur M).mulVecLin.ker
    rw [hker]
    exact Submodule.mem_span_singleton_self _
  · intro hq v hv
    change v ∈ (schur M).mulVecLin.ker at hv
    rw [hker] at hv
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hv
    rw [← ht, smul_dotProduct, hq, smul_zero]

private theorem schur_kernel_of_weakInfSup [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    {β : ℝ} (hβ : 0 < β)
    (hstable : ∀ q : (Q ⊓ stokesMeanZeroPressure Ω : Submodule ℝ (StokesPressure Ω)),
      β * ‖q‖ ≤ ‖(stokesPressureForm Ω q.val).comp (X).subtypeL‖) :
    (matrices M).velocity.PosDef ∧ (schur M).mulVecLin.ker = ℝ ∙ (1 : N → ℝ) := by
  classical
  exact enclosedStokes_schur_kernel_dimension (d := 2) (velocityBasis M) (pressureBasis M)
    hb (hΩ.traceFamily hb) (stokesTetrahedronP2Velocity_le_zeroBoundary M) 1
    (pressureBasis_one M) hβ hstable

section Stability

variable [Fintype I]

set_option maxHeartbeats 1200000 in
-- This instantiation uses the full nodal pressure basis and physical mean-zero testing.
/-- The enclosed tetrahedral velocity stiffness is positive definite and the
ungauged pressure Schur kernel is the all-ones coefficient line. -/
theorem schur_kernel (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    {σ : ℝ} (hσ : 0 < σ)
    (hshape : ∀ i, stokesTetrahedronChartScale M i * ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ)
    (hpatch : StokesTetrahedronFacetPatchEdgeConnected M) :
    (matrices M).velocity.PosDef ∧ (schur M).mulVecLin.ker = ℝ ∙ (1 : N → ℝ) := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨β, hβ, hstab⟩ := stokesTetrahedronTaylorHood_uniformInfSup_of_facetPatch hΩ hb hc hσ
  apply schur_kernel_of_weakInfSup M hΩ hb hβ
  intro q
  exact hstab M hshape hpatch q.val (isTaylorHoodPressure_of_meanZero M
    ⟨q.val, q.property.1⟩ q.property.2)

set_option maxHeartbeats 1600000 in
-- The same signed coefficient matrices enter the lifted system and the kernel test.
/-- The actual lifted unstabilized coefficient equation is consistent
precisely when the physical velocity lift has zero total outward flux. -/
theorem load_iff_zeroFlux (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V))
    (hb : Bornology.IsBounded (Ω : Set V)) (hc : IsConnected (Ω : Set V))
    {σ : ℝ} (hσ : 0 < σ)
    (hshape : ∀ i, stokesTetrahedronChartScale M i * ‖(M.linear i).symm.toContinuousLinearMap‖ ≤ σ)
    (hpatch : StokesTetrahedronFacetPatchEdgeConnected M)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) :
    WithLp.toLp 2 (mixedStokesLoad Ω (velocityBasis M) (pressureBasis M) ℓ lift) ∈
      (discreteStokesMatrix (matrices M).velocity (matrices M).divergence 0).toEuclideanLin.range ↔
      stokesBoundaryFlux Ω (hΩ.boundaryData hb) (hΩ.traceFamily hb) lift = 0 := by
  classical
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨hA, hker⟩ := schur_kernel M hΩ hb hc hσ hshape hpatch
  exact enclosedStokes_load_iff_zeroFlux_dimension (d := 2) (velocityBasis M) (pressureBasis M)
    (hΩ.traceFamily hb) PosSemidef.zero hA hker (pressureBasis_one M) ℓ lift

end Stability

set_option maxHeartbeats 1800000 in
-- The bounds transfer the physical inf–sup norm through the actual pressure basis.
open scoped Classical in
/-- **Equations (4.9) and (4.11)** of [elman2014finite] for fitted
tetrahedral Taylor–Hood. The positive lower coefficient is uniform on
the facet-patch mesh class. The Dirichlet upper coefficient is one. -/
theorem schur_uniform
    (hΩ : IsLipschitzDomain (d := 2) (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
    (hc : IsConnected (Ω : Set V)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ β > 0, ∀ {J : Type*} [Fintype J] (U : PoissonTetrahedralMesh Ω J),
      (∀ i, stokesTetrahedronChartScale U i * ‖(U.linear i).symm.toContinuousLinearMap‖ ≤ σ) →
      StokesTetrahedronFacetPatchEdgeConnected U →
      let K := matrices U
      let S := schur U
      K.velocity.PosDef ∧ K.pressureMass.PosDef ∧
        (∀ q ∈ gauge U, β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q)) ∧
        (∀ q, q ⬝ᵥ (S *ᵥ q) ≤ q ⬝ᵥ (K.pressureMass *ᵥ q)) ∧
        pencilSpectrum S K.pressureMass ⊆ {0} ∪ Icc (β ^ 2) 1 := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨β, hβ, hstab⟩ := stokesTetrahedronTaylorHood_uniformInfSup_of_facetPatch hΩ hb hc hσ
  refine ⟨β, hβ, ?_⟩
  intro J _ U hs hpatch
  let φ := velocityBasis U
  let ψ := pressureBasis U
  let K := matrices U
  let S := schur U
  have hp (p : pressureSpace U) (h : p.val ∈ stokesMeanZeroPressure Ω) :
      β * ‖p‖ ≤ ‖(stokesPressureForm Ω p.val).comp (stokesTetrahedronP2Velocity U).subtypeL‖ :=
    hstab U hs hpatch p.val (isTaylorHoodPressure_of_meanZero U p h)
  obtain ⟨hA, hker⟩ := schur_kernel_of_weakInfSup U hΩ hb hβ
    (fun q => hp ⟨q.val, q.property.1⟩ q.property.2)
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef Ω φ ψ 0
  have hlo (q : PressureNode U → ℝ) (hq : q ∈ gauge U) :
      β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) := by
    have hmean := (mem_gauge_iff_meanZero U q).1 hq
    simpa only [S, K, matrices, schur, Chapter04.stokesPressureSchur,
      Chapter03.stokesPressureSchur, add_zero] using
      stokesMatrixForms_schur_lower_of_weakInfSup φ ψ 0 hA hβ.le q (hp _ hmean)
  have hhi (q : PressureNode U → ℝ) : q ⬝ᵥ (S *ᵥ q) ≤ q ⬝ᵥ (K.pressureMass *ᵥ q) := by
    simpa only [S, K, matrices, schur, Chapter04.stokesPressureSchur,
      Chapter03.stokesPressureSchur, add_zero] using
      stokesMatrixForms_schur_upper_dirichlet_dimension Ω φ ψ 0
        (fun u => stokesTetrahedronP2Velocity_le_zeroBoundary U u.property) hA q
  have hS : S.PosSemidef := Chapter04.stokesPressureSchur_posSemidef hA K.divergence
  exact ⟨hA, hQ, hlo, hhi, stokesSchurGauge_pencilSpectrum_subset_zero_union hS.isSymm hQ
    (fun q hq => hlo q (schurGauge_eq U hker ▸ hq)) (fun q _ => by
      simpa only [one_mul] using hhi q)⟩

end

end ElmanSilvesterWathen.Chapter04.TetrahedralTaylorHood
