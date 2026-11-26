/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesDirichletSchurBounds
import NumlibSurface.ElmanSilvesterWathen.Chapter04.EnclosedStokesUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter08.StokesHomogeneousFirstOrder

/-! # Physical Galerkin pressure controls for the Stokes Schur form

The volume pressure norm and the weak divergence dual norm transfer to
the mass and Schur forms in the actual Galerkin bases. The comparison
applies on any pressure gauge and includes a positive stabilization.
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Matrix

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)}
  {X : Submodule ℝ (StokesVelocity Ω)} {Y : Submodule ℝ (StokesPressure Ω)}
  {v p : Type*} [Fintype v] [Fintype p]

private theorem pressureBasis_expansion (ψ : Basis p ℝ Y) (q : p → ℝ) :
    (ψ.equivFun.symm q : StokesPressure Ω) = ∑ i, q i • (ψ i : StokesPressure Ω) := by
  rw [Basis.equivFun_symm_apply]
  exact (map_sum Y.subtype _ _).trans (Finset.sum_congr rfl fun i _ => map_smul Y.subtype _ _)

omit [Fintype v] in
/-- The coefficient pressure-mass pairing is the physical volume pairing
of the represented pressure fields. -/
theorem stokesMatrixForms_pressureMass_pairing (φ : Basis v ℝ X) (ψ : Basis p ℝ Y)
    (C : Matrix p p ℝ) (z q : p → ℝ) :
    z ⬝ᵥ ((stokesMatrixForms Ω φ ψ C).pressureMass *ᵥ q) =
      ⟪(ψ.equivFun.symm z : StokesPressure Ω), (ψ.equivFun.symm q : StokesPressure Ω)⟫_ℝ := by
  rw [pressureBasis_expansion ψ z, pressureBasis_expansion ψ q]
  simp only [stokesMatrixForms, stokesPressureMass, Matrix.of_apply, dotProduct, Matrix.mulVec,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype v] in
/-- If the algebraic Schur kernel is the represented hydrostatic line,
its mass-orthogonal pressure gauge agrees with the physical mean-zero gauge. -/
theorem stokesMatrixForms_gauge_mem_meanZero
    [IsFiniteMeasure (volume.restrict (Ω : Set (FlowSpace d)))]
    (φ : Basis v ℝ X) (ψ : Basis p ℝ Y) (C S : Matrix p p ℝ) (c : p → ℝ)
    (hker : S.mulVecLin.ker = ℝ ∙ c)
    (hc : (ψ.equivFun.symm c : StokesPressure Ω) = stokesConstantPressure Ω)
    (q : p → ℝ) (hq : q ∈ stokesSchurGauge S (stokesMatrixForms Ω φ ψ C).pressureMass) :
    (ψ.equivFun.symm q : StokesPressure Ω) ∈ stokesMeanZeroPressure Ω := by
  have hSc : S *ᵥ c = 0 := by
    change c ∈ S.mulVecLin.ker
    rw [hker]
    exact Submodule.mem_span_singleton_self _
  have h := (mem_stokesSchurGauge S (stokesMatrixForms Ω φ ψ C).pressureMass q).mp hq c hSc
  rw [stokesMatrixForms_pressureMass_pairing, hc] at h
  exact (mem_stokesMeanZeroPressure_iff_inner Ω _).mpr h

variable [DecidableEq v]

set_option maxHeartbeats 950000 in
-- The physical dual norm is related to the variational coefficient Schur form.
private theorem divergence_dual_le_schur {D : Opens (FlowSpace d)}
    {U : Submodule ℝ (StokesVelocity D)} {P : Submodule ℝ (StokesPressure D)}
    (φ : Basis v ℝ U) (ψ : Basis p ℝ P) (C : Matrix p p ℝ)
    (hA : (stokesMatrixForms D φ ψ C).velocity.PosDef) (q : p → ℝ) :
    let M := stokesMatrixForms D φ ψ C
    let S := Chapter03.stokesPressureSchur M.velocity M.divergence
    ‖(stokesPressureForm D (ψ.equivFun.symm q : StokesPressure D)).comp U.subtypeL‖ ≤
      Real.sqrt (q ⬝ᵥ (S *ᵥ q)) := by
  let K := stokesMatrixForms D φ ψ C
  let S := Chapter03.stokesPressureSchur K.velocity K.divergence
  let L := (stokesPressureForm D (ψ.equivFun.symm q : StokesPressure D)).comp U.subtypeL
  change ‖L‖ ≤ Real.sqrt (q ⬝ᵥ (S *ᵥ q))
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  by_cases hu : u = 0
  · simp [hu]
  let x := φ.equivFun u
  have hx : x ≠ 0 := fun hx => hu (φ.equivFun.injective (hx.trans φ.equivFun.map_zero.symm))
  have henergy : 0 < x ⬝ᵥ (K.velocity *ᵥ x) := by
    simpa using hA.dotProduct_mulVec_pos hx
  have hquot := (Chapter03.stokesPressureSchur_isGreatest hA K.divergence q).2
    (Set.mem_range_self x)
  have hmul := (div_le_iff₀ (Real.sqrt_pos.2 henergy)).mp hquot
  have hfield : φ.equivFun.symm x = u := φ.equivFun.symm_apply_apply u
  have hnorm : Real.sqrt (x ⬝ᵥ (K.velocity *ᵥ x)) ≤ ‖u‖ := by
    rw [(stokesMatrixForms_quadratic D φ ψ C x q).1, hfield, stokesVelocityForm_apply]
    simp only [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    exact Chapter08.stokesVelocityGradientNorm_le _
  calc
    ‖L u‖ = |q ⬝ᵥ (K.divergence *ᵥ x)| := by
      rw [stokesMatrixForms_divergence_pairing, hfield, abs_neg]
      rfl
    _ ≤ Real.sqrt (q ⬝ᵥ (S *ᵥ q)) * Real.sqrt (x ⬝ᵥ (K.velocity *ᵥ x)) := hmul
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)

/-- A physical sum-of-roots pressure control gives a lower bound on the
assembled stabilized Schur form at the same pressure, with the factor
one half from the squared inf–sup comparison. -/
theorem stokesMatrixForms_schur_lower_of_pressureControl {D : Opens (FlowSpace d)}
    {U : Submodule ℝ (StokesVelocity D)} {P : Submodule ℝ (StokesPressure D)}
    (φ : Basis v ℝ U) (ψ : Basis p ℝ P) (C : Matrix p p ℝ)
    (hA : (stokesMatrixForms D φ ψ C).velocity.PosDef) (hC : C.PosSemidef)
    {δ : ℝ} (hδ : 0 ≤ δ) (q : p → ℝ)
    (hstable : δ * ‖(ψ.equivFun.symm q : StokesPressure D)‖ ≤
      ‖(stokesPressureForm D (ψ.equivFun.symm q : StokesPressure D)).comp U.subtypeL‖ +
        Real.sqrt (q ⬝ᵥ (C *ᵥ q))) :
    let M := stokesMatrixForms D φ ψ C
    δ ^ 2 / 2 * (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤
      q ⬝ᵥ (stokesStabilizedSchur M.velocity M.divergence C *ᵥ q) := by
  let M := stokesMatrixForms D φ ψ C
  have hmass : Real.sqrt (q ⬝ᵥ (M.pressureMass *ᵥ q)) =
      ‖(ψ.equivFun.symm q : StokesPressure D)‖ := by
    rw [(stokesMatrixForms_quadratic D φ ψ C 0 q).2, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  have hQ := stokesMatrixForms_pressureMass_posDef D φ ψ C
  refine stokesStabilizedSchur_lower_of_infSup hA M.divergence hC hQ.posSemidef hδ q ?_
  rw [hmass, stokesStabilizedInfSup]
  exact hstable.trans (add_le_add (divergence_dual_le_schur φ ψ C hA q) le_rfl)

/-- The norm of the physical weak velocity test functional gives the
ordinary Schur lower bound without stabilization. -/
theorem stokesMatrixForms_schur_lower_of_weakInfSup {D : Opens (FlowSpace d)}
    {U : Submodule ℝ (StokesVelocity D)} {P : Submodule ℝ (StokesPressure D)}
    (φ : Basis v ℝ U) (ψ : Basis p ℝ P) (C : Matrix p p ℝ)
    (hA : (stokesMatrixForms D φ ψ C).velocity.PosDef) {β : ℝ} (hβ : 0 ≤ β)
    (q : p → ℝ)
    (hstable : β * ‖(ψ.equivFun.symm q : StokesPressure D)‖ ≤
      ‖(stokesPressureForm D (ψ.equivFun.symm q : StokesPressure D)).comp U.subtypeL‖) :
    let M := stokesMatrixForms D φ ψ C
    β ^ 2 * (q ⬝ᵥ (M.pressureMass *ᵥ q)) ≤
      q ⬝ᵥ (Chapter03.stokesPressureSchur M.velocity M.divergence *ᵥ q) := by
  let M := stokesMatrixForms D φ ψ C
  let S := Chapter03.stokesPressureSchur M.velocity M.divergence
  have hs : 0 ≤ q ⬝ᵥ (S *ᵥ q) := by
    simpa using
      (Chapter03.stokesPressureSchur_posSemidef hA M.divergence).dotProduct_mulVec_nonneg q
  have hl := hstable.trans (divergence_dual_le_schur φ ψ C hA q)
  have hsq := (sq_le_sq₀ (mul_nonneg hβ (norm_nonneg _)) (Real.sqrt_nonneg _)).mpr hl
  rw [mul_pow, Real.sq_sqrt hs] at hsq
  change β ^ 2 * (q ⬝ᵥ ((stokesMatrixForms D φ ψ C).pressureMass *ᵥ q)) ≤ _
  rw [(stokesMatrixForms_quadratic D φ ψ C 0 q).2]
  exact hsq

omit [Fintype v] [DecidableEq v] in
/-- Schur form bounds on the full mass-orthogonal gauge enclose all
nonzero pressure pencil eigenvalues. The upper bound is required only
on the gauge as well. -/
theorem stokesSchurGauge_pencilSpectrum_subset_zero_union [DecidableEq p]
    {S Q : Matrix p p ℝ} (hS : S.IsSymm) (hQ : Q.PosDef) {a b : ℝ}
    (hlo : ∀ q ∈ stokesSchurGauge S Q, a * (q ⬝ᵥ (Q *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q))
    (hhi : ∀ q ∈ stokesSchurGauge S Q, q ⬝ᵥ (S *ᵥ q) ≤ b * (q ⬝ᵥ (Q *ᵥ q))) :
    pencilSpectrum S Q ⊆ {0} ∪ Set.Icc a b := by
  intro μ hμ
  by_cases hz : μ = 0
  · exact Or.inl hz
  right
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists S Q μ).mp hμ
  have hg := stokesEigenvector_mem_schurGauge hS hz ⟨hq, he⟩
  have hw : 0 < q ⬝ᵥ (Q *ᵥ q) := by simpa using hQ.dotProduct_mulVec_pos hq
  have hl := hlo q hg
  have hu := hhi q hg
  rw [he, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hw, le_of_mul_le_mul_right hu hw⟩

set_option maxHeartbeats 2500000 in
-- The coefficient compatibility pairing is transported by the physical pressure basis.
/-- With an arbitrary hydrostatic coefficient vector, compatibility of the
assembled lifted load is equivalent to zero total outward flux. -/
theorem stokesMatrixForms_enclosed_load_iff_flux
    {D : Opens (FlowSpace 2)} [IsFiniteMeasure (volume.restrict (D : Set (FlowSpace 2)))]
    {U : Submodule ℝ (StokesVelocity D)} {P : Submodule ℝ (StokesPressure D)}
    [DecidableEq p] (φ : Basis v ℝ U) (ψ : Basis p ℝ P)
    {B : BoundaryData D} (T : B.TraceFamily) (C : Matrix p p ℝ) (hC : C.PosSemidef)
    (hA : (stokesMatrixForms D φ ψ C).velocity.PosDef) (c : p → ℝ)
    (hKer : let K := stokesMatrixForms D φ ψ C
      (Chapter04.stokesPressureSchur K.velocity K.divergence C).mulVecLin.ker = ℝ ∙ c)
    (hc : (ψ.equivFun.symm c : StokesPressure D) = stokesConstantPressure D)
    (ℓ : StokesVelocity D →L[ℝ] ℝ) (lift : StokesVelocity D) :
    let K := stokesMatrixForms D φ ψ C
    WithLp.toLp 2 (mixedStokesLoad D φ ψ ℓ lift) ∈
      (discreteStokesMatrix K.velocity K.divergence C).toEuclideanLin.range ↔
        stokesBoundaryFlux D B T lift = 0 := by
  let K := stokesMatrixForms D φ ψ C
  let f (i : v) := ℓ (φ i) - stokesVelocityForm D lift (φ i)
  let g (i : p) := stokesPressureForm D (ψ i) lift
  change WithLp.toLp 2 (Sum.elim f g) ∈
    (discreteStokesMatrix K.velocity K.divergence C).toEuclideanLin.range ↔ _
  rw [stokesMatrix_consistent_enclosed_iff hA K.divergence hC hKer,
    EuclideanSpace.real_inner_eq_sum, Fintype.sum_sum_type]
  change (∑ i, f i * (0 : ℝ)) + (∑ j, g j * c j) = 0 ↔ _
  simp only [mul_zero, Finset.sum_const_zero, zero_add]
  have hsum : (∑ j, g j * c j) = stokesBoundaryFlux D B T lift := by
    calc
      _ = stokesPressureForm D (∑ j, c j • (ψ j : StokesPressure D)) lift := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = stokesPressureForm D (ψ.equivFun.symm c) lift := by
        rw [pressureBasis_expansion]
      _ = _ := by
        rw [hc]
        exact stokesPressureForm_one_eq_boundaryFlux D B T _ (memLp_const (1 : ℝ)).coeFn_toLp lift
  rw [hsum]

end

end ElmanSilvesterWathen.Chapter04
