/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.EnclosedContinuousStokes
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesDirichletSchurBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.StokesMinresInertia

/-!
# Elman, Silvester and Wathen, Chapter 4: Ungauged matrices for enclosed Stokes discretizations

The mean-zero inf–sup bound and homogeneous velocity trace identify the ungauged pressure kernel.
The coefficient vector representing the constant pressure determines the compatibility of the lifted
load. This material accompanies Chapter 4 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter03 EuclideanSpace Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Matrix

noncomputable section

section Dimension

variable {d : ℕ} {Ω : Opens (FlowSpace (d + 1))}
variable [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace (d + 1))))]
variable {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}

set_option maxHeartbeats 1000000 in
-- The physical divergence and full trace spaces depend on the ambient dimension.
/-- With homogeneous velocity trace, an inf–sup estimate on the mean-zero
subspace makes the constant pressure the only possible divergence null mode. -/
theorem enclosedStokes_pressureAnnihilator_dimension
    {B : BoundaryData Ω} (T : B.TraceFamily) (hX : X ≤ stokesZeroBoundaryVelocity Ω)
    (hOne : stokesConstantPressure Ω ∈ Q) {β : ℝ} (hβ : 0 < β)
    (hstab : ∀ q : (Q ⊓ stokesMeanZeroPressure Ω : Submodule ℝ (StokesPressure Ω)), β * ‖q‖ ≤
      ‖(stokesPressureForm Ω (q : StokesPressure Ω)).comp X.subtypeL‖) (p : Q) :
    (∀ v : X, stokesPressureForm Ω p v = 0) ↔
      ∃ t : ℝ, (p : StokesPressure Ω) = t • stokesConstantPressure Ω := by
  have hflux (v : X) :
      (∫ x in (Ω : Set (FlowSpace (d + 1))), stokesDivergence Ω v.val x) = 0 := by
    have htrace : stokesBoundaryTrace Ω T Set.univ v.val = 0 :=
      stokesZeroBoundaryVelocity_le_ker_trace Ω T Set.univ (hX v.property)
    exact stokesDivergence_integral_eq_zero_of_fullTrace Ω T htrace
  constructor
  · intro hp
    let p₀ := stokesPressureMeanZeroProjection Ω p
    have hmem : p₀ ∈ Q := by
      change stokesPressureMeanZeroProjection Ω (p : StokesPressure Ω) ∈ Q
      rw [stokesPressureMeanZeroProjection_eq_sub_average]
      exact Q.sub_mem p.property (Q.smul_mem _ hOne)
    let q : (Q ⊓ stokesMeanZeroPressure Ω : Submodule ℝ (StokesPressure Ω)) :=
      ⟨p₀, hmem, stokesPressureMeanZeroProjection_mem Ω _⟩
    have hq : (stokesPressureForm Ω (q : StokesPressure Ω)).comp X.subtypeL = 0 := by
      ext v
      exact (stokesPressureForm_meanZeroProjection_eq Ω p (hflux v)).trans (hp v)
    have hnorm : ‖(stokesPressureForm Ω q.val).comp X.subtypeL‖ = 0 :=
      (congrArg norm hq).trans (norm_zero : ‖(0 : X →L[ℝ] ℝ)‖ = 0)
    have hb : β * ‖q‖ ≤ 0 := (hstab q).trans_eq hnorm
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

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)

set_option maxHeartbeats 900000 in
-- The coefficient kernel is linked to the dimension-dependent no-slip pressure test.
/-- An unstabilized enclosed discretization with a positive mean-zero inf–sup
constant has positive definite velocity stiffness and Schur kernel spanned
by the pressure coefficient vector of the physical constant. -/
theorem enclosedStokes_schur_kernel_dimension
    (hb : Bornology.IsBounded (Ω : Set (FlowSpace (d + 1))))
    {B : BoundaryData Ω} (T : B.TraceFamily)
    (hX : X ≤ stokesZeroBoundaryVelocity Ω)
    (c : κ → ℝ) (hc : (ψ.equivFun.symm c : StokesPressure Ω) = stokesConstantPressure Ω)
    {β : ℝ} (hβ : 0 < β)
    (hstab : ∀ q : (Q ⊓ stokesMeanZeroPressure Ω : Submodule ℝ (StokesPressure Ω)), β * ‖q‖ ≤
      ‖(stokesPressureForm Ω (q : StokesPressure Ω)).comp X.subtypeL‖) :
    let K := stokesMatrixForms Ω φ ψ 0
    K.velocity.PosDef ∧ (stokesPressureSchur K.velocity K.divergence 0).mulVecLin.ker = ℝ ∙ c := by
  classical
  let K := stokesMatrixForms Ω φ ψ 0
  have hA : K.velocity.PosDef :=
    stokesMatrixForms_velocity_posDef_of_zeroTrace_dimension (d := d) Ω hb φ ψ 0
      (fun u i => hX u.property i)
  have hOne : stokesConstantPressure Ω ∈ Q := hc ▸ (ψ.equivFun.symm c).property
  refine ⟨hA, ?_⟩
  ext p
  change (stokesPressureSchur K.velocity K.divergence 0 *ᵥ p = 0) ↔ _
  rw [stokesStabilizedPressureSchur_mulVec_eq_zero_iff hA K.divergence PosSemidef.zero]
  simp only [zero_mulVec, and_true]
  change (mixedStokesDivergence Ω φ ψ)ᵀ *ᵥ p = 0 ↔ _
  rw [← discretePressureKernel_iff_transpose_mulVec Ω φ ψ p, mem_discretePressureKernel_iff,
    enclosedStokes_pressureAnnihilator_dimension T hX hOne hβ hstab, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ψ.equivFun.symm.injective (Subtype.ext ?_)⟩
    rw [map_smul, Submodule.coe_smul, hc]
    exact ht.symm
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← ht, map_smul, Submodule.coe_smul, hc]

variable [DecidableEq κ]

set_option maxHeartbeats 900000 in
-- Transport the coefficient load through the full physical pressure basis.
/-- For any enclosed discrete Stokes matrix whose Schur kernel is the
all-ones pressure line, the lifted load is consistent precisely when the
prescribed velocity lift has zero total outward flux. -/
theorem enclosedStokes_load_iff_zeroFlux_dimension {B : BoundaryData Ω} (T : B.TraceFamily)
    {C : Matrix κ κ ℝ} (hC : C.PosSemidef)
    (hA : (stokesMatrixForms Ω φ ψ C).velocity.PosDef)
    (hKer : let K := stokesMatrixForms Ω φ ψ C
      (stokesPressureSchur K.velocity K.divergence C).mulVecLin.ker = ℝ ∙ (1 : κ → ℝ))
    (hc : (ψ.equivFun.symm (1 : κ → ℝ) : StokesPressure Ω) = stokesConstantPressure Ω)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) :
    let K := stokesMatrixForms Ω φ ψ C
    WithLp.toLp 2 (mixedStokesLoad Ω φ ψ ℓ lift) ∈
      (discreteStokesMatrix K.velocity K.divergence C).toEuclideanLin.range ↔
        stokesBoundaryFlux Ω B T lift = 0 := by
  classical
  let K := stokesMatrixForms Ω φ ψ C
  let f (i : ι) := ℓ (φ i) - stokesVelocityForm Ω lift (φ i)
  let g (j : κ) := stokesPressureForm Ω (ψ j) lift
  change WithLp.toLp 2 (Sum.elim f g) ∈
    (discreteStokesMatrix K.velocity K.divergence C).toEuclideanLin.range ↔ _
  refine (stokesMatrix_consistent_enclosed_iff_sum hA K.divergence hC hKer f g).trans ?_
  have hOne : (∑ j, (ψ j : StokesPressure Ω)) = stokesConstantPressure Ω := by
    change Q.subtype (ψ.equivFun.symm (fun _ => 1)) = _ at hc
    rw [Basis.equivFun_symm_apply, map_sum] at hc
    simpa only [one_smul, Submodule.subtype_apply] using hc
  have hsum : ∑ j, g j = stokesBoundaryFlux Ω B T lift := calc
    _ = stokesPressureForm Ω (∑ j, (ψ j : StokesPressure Ω)) lift :=
      (map_sum ((stokesPressureForm Ω).flip lift) _ _).symm
    _ = stokesPressureForm Ω (stokesConstantPressure Ω) lift :=
      congrArg (fun p : StokesPressure Ω => stokesPressureForm Ω p lift) hOne
    _ = _ := stokesPressureForm_one_eq_boundaryFlux Ω B T _ (memLp_const (1 : ℝ)).coeFn_toLp lift
  rw [hsum]

end Dimension

section Planar

local notation "V" => FlowSpace 2

variable {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
variable {X : Submodule ℝ (StokesVelocity Ω)} {Q : Submodule ℝ (StokesPressure Ω)}

/-- With homogeneous velocity trace, an inf–sup estimate on the mean-zero
subspace makes the constant pressure the only possible divergence null mode. -/
theorem enclosedStokes_pressureAnnihilator
    {B : BoundaryData Ω} (T : B.TraceFamily) (hX : X ≤ stokesZeroBoundaryVelocity Ω)
    (hOne : stokesConstantPressure Ω ∈ Q) {β : ℝ} (hβ : 0 < β)
    (hstab : ∀ q : (Q ⊓ stokesMeanZeroPressure Ω : Submodule ℝ (StokesPressure Ω)), β * ‖q‖ ≤
      ‖(stokesPressureForm Ω (q : StokesPressure Ω)).comp X.subtypeL‖) (p : Q) :
    (∀ v : X, stokesPressureForm Ω p v = 0) ↔
      ∃ t : ℝ, (p : StokesPressure Ω) = t • stokesConstantPressure Ω :=
  enclosedStokes_pressureAnnihilator_dimension (d := 1) T hX hOne hβ hstab p

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  (φ : Basis ι ℝ X) (ψ : Basis κ ℝ Q)

/-- An unstabilized enclosed discretization with a positive mean-zero inf–sup
constant has positive definite velocity stiffness and Schur kernel spanned
by the pressure coefficient vector of the physical constant. -/
theorem enclosedStokes_schur_kernel
    (hb : Bornology.IsBounded (Ω : Set V)) {B : BoundaryData Ω} (T : B.TraceFamily)
    (hX : X ≤ stokesZeroBoundaryVelocity Ω)
    (c : κ → ℝ) (hc : (ψ.equivFun.symm c : StokesPressure Ω) = stokesConstantPressure Ω)
    {β : ℝ} (hβ : 0 < β)
    (hstab : ∀ q : (Q ⊓ stokesMeanZeroPressure Ω : Submodule ℝ (StokesPressure Ω)), β * ‖q‖ ≤
      ‖(stokesPressureForm Ω (q : StokesPressure Ω)).comp X.subtypeL‖) :
    let K := stokesMatrixForms Ω φ ψ 0
    K.velocity.PosDef ∧ (stokesPressureSchur K.velocity K.divergence 0).mulVecLin.ker = ℝ ∙ c :=
  enclosedStokes_schur_kernel_dimension (d := 1) φ ψ hb T hX c hc hβ hstab

variable [DecidableEq κ]

/-- For any enclosed discrete Stokes matrix whose Schur kernel is the
all-ones pressure line, the lifted load is consistent precisely when the
prescribed velocity lift has zero total outward flux. -/
theorem enclosedStokes_load_iff_zeroFlux {B : BoundaryData Ω} (T : B.TraceFamily)
    {C : Matrix κ κ ℝ} (hC : C.PosSemidef)
    (hA : (stokesMatrixForms Ω φ ψ C).velocity.PosDef)
    (hKer : let K := stokesMatrixForms Ω φ ψ C
      (stokesPressureSchur K.velocity K.divergence C).mulVecLin.ker = ℝ ∙ (1 : κ → ℝ))
    (hc : (ψ.equivFun.symm (1 : κ → ℝ) : StokesPressure Ω) = stokesConstantPressure Ω)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ) (lift : StokesVelocity Ω) :
    let K := stokesMatrixForms Ω φ ψ C
    WithLp.toLp 2 (mixedStokesLoad Ω φ ψ ℓ lift) ∈
      (discreteStokesMatrix K.velocity K.divergence C).toEuclideanLin.range ↔
        stokesBoundaryFlux Ω B T lift = 0 :=
  enclosedStokes_load_iff_zeroFlux_dimension (d := 1) φ ψ T hC hA hKer hc ℓ lift

end Planar

end

end ElmanSilvesterWathen.Chapter04
