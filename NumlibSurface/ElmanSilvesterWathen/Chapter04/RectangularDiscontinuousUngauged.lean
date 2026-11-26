/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousGeneralGrid
import NumlibSurface.ElmanSilvesterWathen.Chapter04.FittedTaylorHoodUngauged
import NumlibSurface.ElmanSilvesterWathen.Chapter04.PhysicalStokesSchurControls

/-! # The physical full pressure coordinates of rectangular Q₂–P₋₁

The cell mean and the two assembled center velocity rows recover the three
affine coefficients. The hydrostatic coordinate is one in every constant
slot and zero in both slope slots.
-/

namespace ElmanSilvesterWathen.Chapter04

open Chapter01 Chapter03 Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace Matrix

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {I : Type*} [Fintype I] (M : PoissonRectangleQ1Mesh D I)

private theorem affinePressure_expansion_injective :
    Function.Injective (stokesRectPhysicalPressureExpansion M) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have hmean (i : I) : c i 0 = 0 := by
    rw [← stokesRectPhysicalPressureExpansion_mean M c i, hc, map_zero]
  have hmom (i : I) (a : Fin 2) :
      (∑ b, c i b * stokesRectPMinusOneDivergenceTranspose
        (M.cells i).width (M.cells i).height a b) = 0 := by
    obtain ⟨u, _, _, _, hu⟩ := stokesRectDiscontinuousAssembledCellRows M i a
    calc
      _ = ∑ j, ∑ b, c j b * (if j = i then stokesRectPMinusOneDivergenceTranspose
          (M.cells i).width (M.cells i).height a b else 0) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      _ = -stokesPressureForm D (stokesRectPhysicalPressureExpansion M c) u := by
        rw [stokesRectPhysicalPressureExpansion_pairing, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [← Finset.sum_neg_distrib, ← mul_neg, hu]
      _ = 0 := by simp [hc]
  have hx (i : I) : c i 1 = 0 := by
    have h := hmom i 0
    rw [stokesRectPMinusOneDivergenceTranspose_eq (M.cells i).width_pos (M.cells i).height_pos] at h
    simp only [Fin.sum_univ_three] at h
    change c i 0 * 0 + c i 1 * ((8 / 9) * (M.cells i).height) + c i 2 * 0 = 0 at h
    simp only [mul_zero, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (by norm_num) (M.cells i).height_pos.ne')
  have hy (i : I) : c i 2 = 0 := by
    have h := hmom i 1
    rw [stokesRectPMinusOneDivergenceTranspose_eq (M.cells i).width_pos (M.cells i).height_pos] at h
    simp only [Fin.sum_univ_three] at h
    change c i 0 * 0 + c i 1 * 0 + c i 2 * ((8 / 9) * (M.cells i).width) = 0 at h
    simp only [mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (by norm_num) (M.cells i).width_pos.ne')
  funext i a
  fin_cases a
  · exact hmean i
  · exact hx i
  · exact hy i

private def affinePressureCoordinates :
    ((I × Fin 3) → ℝ) →ₗ[ℝ] stokesRectPhysicalPMinusOne M where
  toFun c := ⟨stokesRectPhysicalPressureExpansion M (fun i a => c (i, a)), by
    rw [← stokesRectPhysicalPressureExpansion_range M]
    exact ⟨_, rfl⟩⟩
  map_add' c d := by
    ext1
    change stokesRectPhysicalPressureExpansion M ((fun i a => c (i, a)) + fun i a => d (i, a)) = _
    rw [map_add]
    rfl
  map_smul' r c := by
    ext1
    change stokesRectPhysicalPressureExpansion M (r • fun i a => c (i, a)) = _
    rw [map_smul]
    rfl

private theorem affinePressureCoordinates_bijective :
    Function.Bijective (affinePressureCoordinates M) := by
  constructor
  · intro c d h
    have he := affinePressure_expansion_injective M (congrArg Subtype.val h)
    funext ij
    exact congrFun (congrFun he ij.1) ij.2
  · intro p
    have hp : p.val ∈ LinearMap.range (stokesRectPhysicalPressureExpansion M) := by
      rw [stokesRectPhysicalPressureExpansion_range M]
      exact p.property
    obtain ⟨c, hc⟩ := hp
    exact ⟨fun ij => c ij.1 ij.2, Subtype.ext hc⟩

/-- The physical cell-indexed constant and centered affine pressure basis. -/
def stokesRectAffineFullPressureBasis : Basis (I × Fin 3) ℝ (stokesRectPhysicalPMinusOne M) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective (affinePressureCoordinates M)
    (affinePressureCoordinates_bijective M)).symm

/-- The hydrostatic coefficient is one on each constant slot and zero on
the two centered affine slots. -/
def stokesRectAffineHydrostatic : I × Fin 3 → ℝ :=
  fun ia => if ia.2 = 0 then 1 else 0

variable [IsFiniteMeasure (volume.restrict (D : Set V))]

/-- The hydrostatic coefficients represent the global physical unit pressure. -/
theorem stokesRectAffineFullPressureBasis_constant :
    ((stokesRectAffineFullPressureBasis M).equivFun.symm (stokesRectAffineHydrostatic (I := I)) :
      StokesPressure D) = stokesConstantPressure D := by
  classical
  rw [stokesRectAffineFullPressureBasis, Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  change (∑ i : I, ∑ a : Fin 3,
    (if a = 0 then (1 : ℝ) else 0) • stokesRectPhysicalPressureBasis M i a) = _
  have he (i : I) : (∑ a : Fin 3,
      (if a = 0 then (1 : ℝ) else 0) • stokesRectPhysicalPressureBasis M i a) =
      stokesRectanglePressureBasis M i := by
    rw [Finset.sum_eq_single (0 : Fin 3)]
    · simp [stokesRectPhysicalPressureBasis_zero]
    · intro a _ ha
      simp [ha]
    · simp
  simp only [he]
  have hE : (∑ i, stokesRectanglePressureBasis M i) =
      stokesRectanglePZeroExpansion M (fun _ => 1) := by
    rw [stokesRectanglePZeroExpansion_apply]
    simp
  rw [hE]
  apply Lp.ext
  have h₀ : (stokesConstantPressure D : V → ℝ) =ᵐ[volume.restrict (D : Set V)] fun _ => (1 : ℝ) :=
    Lp.coeFn_const 2 (volume.restrict (D : Set V)) 1
  refine .trans ?_ h₀.symm
  have h : (stokesRectanglePZeroExpansion M (fun _ => 1) : V → ℝ) =ᵐ[
      volume.restrict (⋃ i, ((M.cells i).cell : Set V))] fun _ => 1 :=
    (ae_eq_restrict_iUnion_iff _ _ _).mpr fun i =>
      stokesRectanglePZeroExpansion_ae_cell (M := M) (fun _ => 1) i
  exact h.filter_mono (ae_mono (Measure.restrict_congr_set M.ae_union).ge)

local notation "VelocityIndex" M => Fin (finrank ℝ (stokesRectangleQ2VelocitySpace M))

/-- Enclosed rectangular quadratic velocity and cell-affine pressure blocks
in the full physical pressure basis. -/
def stokesRectAffineFullMatrices :
    StokesMatrixForms (VelocityIndex M) (I × Fin 3) :=
  stokesMatrixForms D (stokesFittedTaylorHoodVelocityBasis M)
    (stokesRectAffineFullPressureBasis M) 0

set_option maxHeartbeats 4200000 in
-- The mean-zero pressure result applies in the mass-orthogonal full coefficient gauge.
open scoped Classical in
/-- **Equations (4.9)–(4.11)** of [elman2014finite] for the rectangular
quadratic–affine pair. There is a common positive lower bound on the
nonzero pressure spectrum across all fitted meshes with a fixed aspect
bound. The upper constant is one. The full pressure kernel is hydrostatic. -/
theorem stokesRectAffineFullSchur_uniform
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ),
      let K := stokesRectAffineFullMatrices M
      let S := Chapter04.stokesPressureSchur K.velocity K.divergence 0
      K.velocity.PosDef ∧ K.pressureMass.PosDef ∧
        S.mulVecLin.ker = ℝ ∙ (stokesRectAffineHydrostatic (I := I)) ∧
        pencilSpectrum S K.pressureMass ⊆ {0} ∪ Icc (β ^ 2) 1 := by
  obtain ⟨L, hL, G, hGnorm, hG⟩ := exists_stokesDivergenceRightInverse_lipschitzDomain hD hb hc
  have hdiv (q : stokesMeanZeroPressure D) : ∃ u : stokesZeroBoundaryVelocity D,
      ‖u‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm D (q : StokesPressure D) u := by
    refine ⟨G q, (G.le_opNorm q).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg _)), ?_⟩
    change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure D), stokesDivergence D (G q)⟫_ℝ
    have he : stokesDivergence D (G q) = (q : StokesPressure D) := congrArg Subtype.val (hG q)
    rw [he, real_inner_self_eq_norm_sq]
    rfl
  obtain ⟨β, hβ, hstab⟩ :=
    stokesRectDiscontinuousGeneralGridStability D hb hD.interior_closure_eq hρ hL.le hdiv
  refine ⟨β, hβ, ?_⟩
  intro J _ _ N R ha
  let φ := stokesFittedTaylorHoodVelocityBasis N
  let ψ := stokesRectAffineFullPressureBasis N
  let K := stokesRectAffineFullMatrices N
  let S := Chapter04.stokesPressureSchur K.velocity K.divergence 0
  have hX : stokesRectangleQ2VelocitySpace N ≤ stokesZeroBoundaryVelocity D :=
    fun _ hu i => (hu i).2
  obtain ⟨hA, hKer⟩ := enclosedStokes_schur_kernel φ ψ hb (hD.traceFamily hb) hX
    (stokesRectAffineHydrostatic (I := J)) (stokesRectAffineFullPressureBasis_constant N)
    hβ (hstab N R ha)
  have hQ : K.pressureMass.PosDef := stokesMatrixForms_pressureMass_posDef D φ ψ 0
  have hlo (q : _ → ℝ) (hq : q ∈ stokesSchurGauge S K.pressureMass) :
      β ^ 2 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) := by
    have hmean := stokesMatrixForms_gauge_mem_meanZero φ ψ 0 S _ hKer
      (stokesRectAffineFullPressureBasis_constant N) q hq
    let p : stokesRectanglePMinusOneMeanZero N :=
      ⟨(ψ.equivFun.symm q).val, (ψ.equivFun.symm q).property, hmean⟩
    simpa only [S, K, stokesRectAffineFullMatrices, φ, ψ, Chapter04.stokesPressureSchur,
      Chapter03.stokesPressureSchur, add_zero] using
      (stokesMatrixForms_schur_lower_of_weakInfSup φ ψ 0 hA hβ.le q (hstab N R ha p))
  have hhi (q : _ → ℝ) : q ⬝ᵥ (S *ᵥ q) ≤ 1 * (q ⬝ᵥ (K.pressureMass *ᵥ q)) := by
    simpa only [S, K, stokesRectAffineFullMatrices, φ, ψ, Chapter04.stokesPressureSchur,
      Chapter03.stokesPressureSchur, add_zero, one_mul] using
      (stokesMatrixForms_schur_upper_dirichlet_dimension D φ ψ 0 (fun u => hX u.property) hA q)
  have hS : S.PosSemidef := Chapter04.stokesPressureSchur_posSemidef hA K.divergence
  exact ⟨hA, hQ, hKer,
    stokesSchurGauge_pencilSpectrum_subset_zero_union hS.isSymm hQ hlo fun q _ => hhi q⟩

section LiftedLoad

variable (R : PoissonRectangleSideRefinement M)
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ i, (M.cells i).aspect ≤ ρ)

set_option maxHeartbeats 1800000 in
-- The pressure constant and kernel have the full cell-affine index type.
open scoped Classical in
include R hD hb hc hρ ha in
/-- The unconstrained pressure contributes exactly one hydrostatic zero
eigenvalue to the physical rectangular quadratic–affine saddle matrix. -/
theorem stokesRectAffineFull_inertia [Nonempty I] :
    let K := stokesRectAffineFullMatrices M
    ∃ hHerm : (discreteStokesMatrix K.velocity K.divergence 0).IsHermitian,
      hHerm.inertia =
        (Fintype.card (I × Fin 3) - 1, 1, Fintype.card (VelocityIndex M)) := by
  obtain ⟨_, _, hstab⟩ := stokesRectAffineFullSchur_uniform hD hb hc hρ
  obtain ⟨hA, _, hKer, _⟩ := hstab M R ha
  have hconst : (stokesRectAffineHydrostatic (I := I)) ≠ 0 := by
    intro he
    have h := congrFun he (Classical.choice (inferInstance : Nonempty I), (0 : Fin 3))
    change (if (0 : Fin 3) = 0 then (1 : ℝ) else 0) = 0 at h
    norm_num at h
  exact ⟨_, stokesMatrix_inertia_enclosed hA _ PosSemidef.zero hconst hKer⟩

end LiftedLoad

end

end ElmanSilvesterWathen.Chapter04
