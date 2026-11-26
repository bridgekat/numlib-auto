/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularMixedTaylorHood
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodSchur
import NumlibSurface.ElmanSilvesterWathen.Chapter04.StokesMinresInertia

/-! # The physical hydrostatic mode of fitted Taylor–Hood -/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 EuclideanSpace Matrix MeasureTheory Module Set SobolevMultiIndex
open TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V} {I : Type*} [Fintype I]
variable [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable (M : PoissonRectangleQ1Mesh Ω I)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

local notation "Q" => stokesRectangleQ1PressureSpace M
local notation "X" => stokesRectangleQ2VelocitySpace M
local notation "n" => Fin (finrank ℝ (stokesRectangleQ2VelocitySpace M))

/-- The ungauged pressure field with specified physical $Q_1$ vertex values. -/
def stokesFittedTaylorHoodFullPressureEquiv : (M.Vertex → ℝ) ≃ₗ[ℝ] Q :=
  M.q1NodalInterpolation.trans
    (Submodule.equivMapOfInjective _ (fun _ _ h => fnL_injective h) M.q1Space)

/-- The continuous bilinear pressure basis of the ungauged system. -/
def stokesFittedTaylorHoodFullPressureBasis : Basis M.Vertex ℝ Q :=
  Basis.ofEquivFun (stokesFittedTaylorHoodFullPressureEquiv M).symm

/-- The ungauged fitted Taylor–Hood stiffness, divergence and pressure mass. -/
def stokesFittedTaylorHoodFullMatrices : StokesMatrixForms n M.Vertex :=
  stokesMatrixForms Ω (stokesFittedTaylorHoodVelocityBasis M)
    (stokesFittedTaylorHoodFullPressureBasis M) 0

/-- The all-ones coefficient vector gives the physical constant pressure. -/
theorem stokesFittedTaylorHoodFullPressureBasis_one :
    ((stokesFittedTaylorHoodFullPressureBasis M).equivFun.symm (fun _ => 1) :
      StokesPressure Ω) = stokesConstantPressure Ω := by
  rw [stokesFittedTaylorHoodFullPressureBasis, Basis.equivFun_ofEquivFun,
    LinearEquiv.symm_symm]
  exact stokesFittedTaylorHood_nodal_one M

set_option maxHeartbeats 1800000 in
-- Projection preserves all discrete divergence pairings because each test has zero flux.
omit [Fintype I] in
private theorem fittedTaylorHood_pressureAnnihilator [Finite I]
    {B : BoundaryData Ω} (T : B.TraceFamily) {β : ℝ} (hβ : 0 < β)
    (hstab : ∀ q : stokesRectangleQ1MeanZero M,
      β * ‖q‖ ≤ ‖(stokesPressureForm Ω (q : StokesPressure Ω)).comp (X).subtypeL‖) (p : Q) :
    (∀ v : X, stokesPressureForm Ω p v = 0) ↔
      ∃ t : ℝ, (p : StokesPressure Ω) = t • stokesConstantPressure Ω := by
  let : Fintype I := Fintype.ofFinite I
  have hflux (v : X) : (∫ x in (Ω : Set V), stokesDivergence Ω v x) = 0 :=
    stokesDivergence_integral_eq_zero_of_fullTrace Ω T
      (stokesZeroBoundaryVelocity_le_ker_trace Ω T univ (fun a => (v.property a).2))
  constructor
  · intro hp
    let p₀ := stokesPressureMeanZeroProjection Ω p
    have hmem : p₀ ∈ Q := by
      change stokesPressureMeanZeroProjection Ω (p : StokesPressure Ω) ∈ Q
      rw [stokesPressureMeanZeroProjection_eq_sub_average]
      exact (Q).sub_mem p.property ((Q).smul_mem _ (stokesConstantPressure_mem_rectangleQ1 M))
    let q : stokesRectangleQ1MeanZero M := ⟨p₀, hmem, stokesPressureMeanZeroProjection_mem Ω _⟩
    have hq : (stokesPressureForm Ω (q : StokesPressure Ω)).comp (X).subtypeL = 0 := by
      ext v
      exact (stokesPressureForm_meanZeroProjection_eq Ω p (hflux v)).trans (hp v)
    have hb := hstab q
    rw [hq, norm_zero] at hb
    have hzero : p₀ = 0 := by
      have he : ‖q‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hb hβ) (norm_nonneg _)
      exact congrArg Subtype.val (norm_eq_zero.mp he)
    have hz : stokesPressureMeanZeroProjection Ω (p : StokesPressure Ω) =
        stokesPressureMeanZeroProjection Ω 0 := by
      change stokesPressureMeanZeroProjection Ω (p : StokesPressure Ω) = 0 at hzero
      simpa [stokesPressureMeanZeroProjection] using hzero
    obtain ⟨t, ht⟩ := (stokesPressureMeanZeroProjection_eq_iff Ω _ _).mp hz
    exact ⟨t, by simpa using ht⟩
  · rintro ⟨t, ht⟩ v
    rw [ht, map_smul, smul_apply]
    have hz : stokesPressureForm Ω (stokesConstantPressure Ω) v = 0 :=
      (stokesConstantPressure_inner Ω (stokesDivergence Ω v)).trans (hflux v)
    rw [hz, smul_zero]


section Stability

variable [Nontrivial I] (R : PoissonRectangleSideRefinement M)
  (hLipschitz : IsLipschitzDomain (Ω : Set V)) (hb : Bornology.IsBounded (Ω : Set V))
  (hreg : interior (closure (Ω : Set V)) = (Ω : Set V)) (hc : IsConnected (Ω : Set V))
  {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)

set_option maxHeartbeats 4500000 in
-- Use the geometric inf–sup estimate in the mean-zero subspace of the ungauged system.
include R hLipschitz hb hreg hc hρ ha in
/-- The fitted enclosed Taylor–Hood velocity stiffness is positive definite.
The ungauged pressure Schur kernel is exactly the constant coefficient line. -/
theorem stokesFittedTaylorHoodFullSchur_kernel :
    let K := stokesFittedTaylorHoodFullMatrices M
    K.velocity.PosDef ∧
      (stokesPressureSchur K.velocity K.divergence 0).mulVecLin.ker =
        ℝ ∙ (1 : M.Vertex → ℝ) := by
  classical
  let φ := stokesFittedTaylorHoodVelocityBasis M
  let ψ := stokesFittedTaylorHoodFullPressureBasis M
  let K := stokesFittedTaylorHoodFullMatrices M
  have hA : K.velocity.PosDef := stokesMatrixForms_velocity_posDef_of_zeroTrace Ω hb φ ψ 0
    (fun u a => (u.property a).2)
  obtain ⟨L, hL, G, hG, hRight⟩ :=
    exists_stokesDivergenceRightInverse_lipschitzDomain hLipschitz hb hc
  have hLift (q : stokesMeanZeroPressure Ω) : ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v := by
    refine ⟨G q, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure Ω), stokesDivergence Ω (G q)⟫_ℝ
    have he : stokesDivergence Ω (G q) = (q : StokesPressure Ω) :=
      congrArg Subtype.val (hRight q)
    rw [he, real_inner_self_eq_norm_sq]
    rfl
  obtain ⟨β, hβ, hStable⟩ :=
    stokesRectQ2Q1UniformInfSup_connected Ω hb hreg hc.isPreconnected hρ hL.le hLift
  refine ⟨hA, ?_⟩
  ext p
  change (stokesPressureSchur K.velocity K.divergence 0 *ᵥ p = 0) ↔ _
  rw [stokesStabilizedPressureSchur_mulVec_eq_zero_iff hA K.divergence PosSemidef.zero]
  simp only [zero_mulVec, and_true]
  change (mixedStokesDivergence Ω φ ψ)ᵀ *ᵥ p = 0 ↔ _
  rw [← discretePressureKernel_iff_transpose_mulVec Ω φ ψ p, mem_discretePressureKernel_iff,
    fittedTaylorHood_pressureAnnihilator M (hLipschitz.traceFamily hb) hβ (hStable M R ha),
    Submodule.mem_span_singleton]
  have hOne : (ψ.equivFun.symm (1 : M.Vertex → ℝ) : StokesPressure Ω) =
      stokesConstantPressure Ω := stokesFittedTaylorHoodFullPressureBasis_one M
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ψ.equivFun.symm.injective (Subtype.ext ?_)⟩
    rw [map_smul, Submodule.coe_smul, hOne]
    exact ht.symm
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← ht, map_smul, Submodule.coe_smul, hOne]

set_option maxHeartbeats 6500000 in
-- The coefficient load sums to the trace pairing of the physical constant pressure.
include R hreg hc hρ ha in
/-- The assembled ungauged Stokes system is consistent exactly when the
essential velocity lift has zero total outward flux. -/
theorem stokesFittedTaylorHoodFull_load_iff_zeroFlux
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) :
    let K := stokesFittedTaylorHoodFullMatrices M
    let φ := stokesFittedTaylorHoodVelocityBasis M
    let ψ := stokesFittedTaylorHoodFullPressureBasis M
    let B := hLipschitz.boundaryData hb
    WithLp.toLp 2 (mixedStokesLoad Ω φ ψ ℓ lift) ∈
      (discreteStokesMatrix K.velocity K.divergence 0).toEuclideanLin.range ↔
        stokesBoundaryFlux Ω B (hLipschitz.traceFamily hb) lift = 0 := by
  classical
  let K := stokesFittedTaylorHoodFullMatrices M
  let φ := stokesFittedTaylorHoodVelocityBasis M
  let ψ := stokesFittedTaylorHoodFullPressureBasis M
  obtain ⟨hA, hKer⟩ := stokesFittedTaylorHoodFullSchur_kernel M R hLipschitz hb hreg hc hρ ha
  let f (i : n) := ℓ (φ i) - stokesVelocityForm Ω lift (φ i)
  let g (j : M.Vertex) := stokesPressureForm Ω (ψ j) lift
  have hcompat := stokesMatrix_consistent_enclosed_iff_sum hA K.divergence
    PosSemidef.zero hKer f g
  change WithLp.toLp 2 (Sum.elim f g) ∈
    (discreteStokesMatrix K.velocity K.divergence 0).toEuclideanLin.range ↔ _
  refine hcompat.trans ?_
  have hOne : (∑ j, (ψ j : StokesPressure Ω)) = stokesConstantPressure Ω := by
    have h := stokesFittedTaylorHoodFullPressureBasis_one M
    change (Q).subtype (ψ.equivFun.symm (fun _ => 1)) = _ at h
    rw [Basis.equivFun_symm_apply, map_sum] at h
    simpa only [one_smul, Submodule.subtype_apply] using h
  have hsum : ∑ j, g j = stokesBoundaryFlux Ω (hLipschitz.boundaryData hb)
      (hLipschitz.traceFamily hb) lift := calc
    _ = stokesPressureForm Ω (∑ j, (ψ j : StokesPressure Ω)) lift :=
      (map_sum ((stokesPressureForm Ω).flip lift) _ _).symm
    _ = stokesPressureForm Ω (stokesConstantPressure Ω) lift := by rw [hOne]
    _ = _ := stokesPressureForm_one_eq_boundaryFlux Ω (hLipschitz.boundaryData hb)
      (hLipschitz.traceFamily hb) _ (memLp_const (1 : ℝ)).coeFn_toLp lift
  rw [hsum]

set_option maxHeartbeats 1800000 in
-- A physical vertex witnesses the nonzero hydrostatic coefficient vector.
include R hLipschitz hb hreg hc hρ ha in
/-- The enclosed fitted Taylor–Hood saddle matrix has one zero eigenvalue.
The positive count is the velocity dimension and the negative count is the
pressure dimension minus one. -/
theorem stokesFittedTaylorHoodFull_inertia :
    let K := stokesFittedTaylorHoodFullMatrices M
    ∃ hHerm : (discreteStokesMatrix K.velocity K.divergence 0).IsHermitian,
      hHerm.inertia = (Fintype.card M.Vertex - 1, 1, Fintype.card n) := by
  classical
  let K := stokesFittedTaylorHoodFullMatrices M
  obtain ⟨hA, hKer⟩ := stokesFittedTaylorHoodFullSchur_kernel M R hLipschitz hb hreg hc hρ ha
  have hOne : (1 : M.Vertex → ℝ) ≠ 0 := by
    let i : I := Classical.choice inferInstance
    let v : M.Vertex := ⟨(M.cells i).vertex 0, ⟨(i, 0), rfl⟩⟩
    intro hv
    exact one_ne_zero (congrFun hv v)
  exact ⟨_, stokesMatrix_inertia_enclosed hA K.divergence PosSemidef.zero hOne hKer⟩

end Stability

end
end ElmanSilvesterWathen.Chapter04
