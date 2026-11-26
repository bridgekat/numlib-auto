/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.CompactMacroelement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Physical matrix data for the compact macroelement criterion -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter08 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

private abbrev Coeff (ι : Type*) := EuclideanSpace ℝ ι

private def coefficientLinearEquiv {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (e : Module.Basis ι ℝ E) : Coeff ι ≃ₗ[ℝ] E :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).trans e.equivFun.symm

private theorem coefficientLinearEquiv_apply {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℝ E] (e : Module.Basis ι ℝ E) (x : Coeff ι) :
    coefficientLinearEquiv e x = ∑ i, x i • e i :=
  e.equivFun_symm_apply _

private def matrixForm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) : Coeff ι →L[ℝ] Coeff κ →L[ℝ] ℝ :=
  ∑ i, ∑ k, B i k • ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) k))

private theorem matrixForm_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) (p : Coeff ι) (v : Coeff κ) :
    matrixForm B p v = ∑ i, ∑ k, p i * v k * B i k := by
  simp only [matrixForm, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  change B i k * (p i * v k) = p i * v k * B i k
  ring

private theorem matrixForm_basis {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Module.Basis ι ℝ E) (f : Module.Basis κ ℝ F) (A : E →L[ℝ] F →L[ℝ] ℝ)
    (p : Coeff ι) (v : Coeff κ) :
    matrixForm (Matrix.of fun i k => A (e i) (f k)) p v =
      A (coefficientLinearEquiv e p) (coefficientLinearEquiv f v) := by
  rw [matrixForm_apply, coefficientLinearEquiv_apply, coefficientLinearEquiv_apply]
  have h : A (∑ i, p i • e i) = ∑ i, p i • A (e i) := by
    simp only [map_sum, map_smul]
  rw [h, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_apply, smul_eq_mul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.of_apply]
  ring

private theorem continuousOn_matrixForm {J ι κ : Type*} [TopologicalSpace J] [Fintype ι]
    [Fintype κ] {S : Set J} {B : J → Matrix ι κ ℝ}
    (hB : ∀ i k, ContinuousOn (fun j => B j i k) S) :
    ContinuousOn (fun j => matrixForm (B j)) S := by
  exact continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun k _ => (hB i k).smul continuousOn_const

private def meanRow {ι : Type*} [Fintype ι] (m : ι → ℝ) : Coeff ι →L[ℝ] ℝ :=
  ∑ i, m i • EuclideanSpace.proj (𝕜 := ℝ) i

private theorem meanRow_basis {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Module.Basis ι ℝ E)
    (L : E →L[ℝ] ℝ) (p : Coeff ι) :
    meanRow (fun i => L (e i)) p = L (coefficientLinearEquiv e p) := by
  rw [coefficientLinearEquiv_apply, map_sum]
  simp only [meanRow, sum_apply, map_smul,
    smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem compact_matrixForm_bound {J ι : Type*} [TopologicalSpace J] [Fintype ι]
    {S : Set J} (hS : IsCompact S) {A : J → Matrix ι ι ℝ}
    (hA : ∀ i k, ContinuousOn (fun j => A j i k) S) :
    ∃ C > 0, ∀ j ∈ S, ∀ p : Coeff ι, matrixForm (A j) p p ≤ C * ‖p‖ ^ 2 := by
  obtain ⟨C, hC⟩ := (hS.image_of_continuousOn (continuousOn_matrixForm hA).norm).bddAbove
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun j hj p => ?_⟩
  have hCj : ‖matrixForm (A j)‖ ≤ max C 1 :=
    (hC ⟨j, hj, rfl⟩).trans (le_max_left _ _)
  calc
    matrixForm (A j) p p ≤ ‖matrixForm (A j) p p‖ := Real.le_norm_self _
    _ ≤ ‖matrixForm (A j)‖ * ‖p‖ * ‖p‖ := (matrixForm (A j)).le_opNorm₂ p p
    _ = ‖matrixForm (A j)‖ * ‖p‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCj (sq_nonneg _)

variable {J ι κ : Type*} [TopologicalSpace J] [T2Space J] [Finite ι] [Finite κ]
  {d : ℕ} (D : J → Opens (FlowSpace d))
  [∀ j, IsFiniteMeasure (volume.restrict (D j : Set (FlowSpace d)))]
  (X : ∀ j, Submodule ℝ (StokesVelocity (D j)))
  (Q : ∀ j, Submodule ℝ (StokesPressure (D j)))
  (velocity : ∀ j, Module.Basis κ ℝ (X j))
  (pressure : ∀ j, Module.Basis ι ℝ (Q j))

local notation "φ" => fun j k => (velocity j k : StokesVelocity (D j))
local notation "ψ" => fun j i => (pressure j i : StokesPressure (D j))

/-- **Lemma 3.7** of [elman2014finite] for a compact family in normalized
physical basis coordinates. Continuity is stated entrywise for the actual
pressure means, divergence pairings, pressure masses, and velocity energies.
The mass and energy entries give the coefficient bounds by compactness. -/
theorem macroelementStability_uniform_localDivergenceTest_of_compact_matrices
    (S : Set J) (hS : IsCompact S)
    (hstable : ∀ j ∈ S, macroelementStability (D j) (X j) (Q j))
    (hmean : ∀ i, ContinuousOn
      (fun j => ⟪stokesConstantPressure (D j), (ψ) j i⟫_ℝ) S)
    (hdiv : ∀ i k, ContinuousOn
      (fun j => stokesPressureForm (D j) ((ψ) j i) ((φ) j k)) S)
    (hmass : ∀ i l, ContinuousOn (fun j => ⟪(ψ) j i, (ψ) j l⟫_ℝ) S)
    (henergy : ∀ k l, ContinuousOn
      (fun j => stokesVelocityForm (D j) ((φ) j k) ((φ) j l)) S) :
    ∃ β > 0, ∀ j ∈ S, ∀ q : ↥(Q j ⊓ stokesMeanZeroPressure (D j)), ∃ v : X j,
      stokesVelocityGradientNorm (v : StokesVelocity (D j)) ≤ ‖q‖ ∧
      β * ‖q‖ ^ 2 ≤ stokesPressureForm (D j) (q : StokesPressure (D j)) v := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  let P j := coefficientLinearEquiv (pressure j)
  let V j := coefficientLinearEquiv (velocity j)
  let g j := meanRow (fun i => ⟪stokesConstantPressure (D j), (ψ) j i⟫_ℝ)
  let B j := matrixForm (Matrix.of fun i k => stokesPressureForm (D j) ((ψ) j i) ((φ) j k))
  have hg : ContinuousOn g S :=
    continuousOn_finsetSum _ fun i _ => (hmean i).smul continuousOn_const
  have hB : ContinuousOn B S := continuousOn_matrixForm hdiv
  have hgauge (j : J) (p : Coeff ι) : g j p = 0 ↔
      (P j p : StokesPressure (D j)) ∈ stokesMeanZeroPressure (D j) := by
    rw [mem_stokesMeanZeroPressure_iff_inner]
    rw [show g j p = _ from meanRow_basis (pressure j)
      ((innerSL ℝ (stokesConstantPressure (D j))).comp (Q j).subtypeL) p]
    rfl
  have hpair (j : J) (p : Coeff ι) (v : Coeff κ) :
      B j p v = stokesPressureForm (D j) (P j p : StokesPressure (D j)) (V j v) :=
    matrixForm_basis (pressure j) (velocity j)
      ((stokesPressureForm (D j)).bilinearComp (Q j).subtypeL (X j).subtypeL) p v
  obtain ⟨Cₚ, hCₚ, hP⟩ := compact_matrixForm_bound hS hmass
  obtain ⟨Cᵥ, hCᵥ, hV⟩ := compact_matrixForm_bound hS henergy
  refine macroelementStability_uniform_localDivergenceTest_of_compact S hS D X Q V P g B hg hB
    hstable (fun j _ => hgauge j) (fun j _ => hpair j) (Real.sqrt_pos.2 hCₚ)
    (Real.sqrt_pos.2 hCᵥ) ?_ ?_
  · intro j hj p
    have hp : ‖P j p‖ ^ 2 ≤ Cₚ * ‖p‖ ^ 2 := by
      let F := (innerSL ℝ (E := StokesPressure (D j))).bilinearComp
        (Q j).subtypeL (Q j).subtypeL
      have he : matrixForm (fun i l => ⟪(ψ) j i, (ψ) j l⟫_ℝ) p p = ‖P j p‖ ^ 2 :=
        (matrixForm_basis (pressure j) (pressure j) F p p).trans
          (real_inner_self_eq_norm_sq (P j p : StokesPressure (D j)))
      exact he ▸ hP j hj p
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt hCₚ.le]
  · intro j hj v
    have hv : stokesVelocityForm (D j) (V j v) (V j v) ≤ Cᵥ * ‖v‖ ^ 2 := by
      let F := (stokesVelocityForm (D j)).bilinearComp (X j).subtypeL (X j).subtypeL
      have he : matrixForm (fun k l => stokesVelocityForm (D j) ((φ) j k) ((φ) j l)) v v =
          stokesVelocityForm (D j) (V j v) (V j v) :=
        matrixForm_basis (velocity j) (velocity j) F v v
      exact he ▸ hV j hj v
    rw [stokesVelocityForm_self_eq_gradientNorm_sq] at hv
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt hCᵥ.le]

section Dimension

variable {d : ℕ} (D : Opens (FlowSpace d))
  [IsFiniteMeasure (volume.restrict (D : Set (FlowSpace d)))]

set_option maxHeartbeats 700000 in
-- The codomain is the actual mean row and the algebraic dual of the velocity space.
/-- If the pressure has more degrees of freedom than the velocity and gauge
rows combined, the physical pairing has a nonzero mean-free pressure kernel. -/
theorem exists_gauged_pressureKernel_of_finrank_lt
    (X : Submodule ℝ (StokesVelocity D)) (Q : Submodule ℝ (StokesPressure D))
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Q]
    (h : Module.finrank ℝ X + 1 < Module.finrank ℝ Q) :
    ∃ p : Q, p ≠ 0 ∧ (p : StokesPressure D) ∈ stokesMeanZeroPressure D ∧
      ∀ v : X, stokesPressureForm D (p : StokesPressure D) v = 0 := by
  let g : Q →ₗ[ℝ] ℝ := ((innerSL ℝ (stokesConstantPressure D)).comp Q.subtypeL).toLinearMap
  let B := (stokesPressureForm D).bilinearComp Q.subtypeL X.subtypeL
  let b : Q →ₗ[ℝ] Module.Dual ℝ X :=
    { toFun := fun q => (B q).toLinearMap
      map_add' a b := by ext v; simp only [map_add]; rfl
      map_smul' c a := by ext v; simp only [map_smul]; rfl }
  let F := g.prod b
  have hni : ¬ Function.Injective F := by
    intro hF
    have hle := F.finrank_le_finrank_of_injective hF
    rw [Module.finrank_prod, Module.finrank_self, Subspace.dual_finrank_eq, add_comm] at hle
    exact h.not_ge hle
  obtain ⟨p, q, hpq, he⟩ := Function.not_injective_iff.mp hni
  have hz : F (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  refine ⟨p - q, sub_ne_zero.mpr he, ?_, fun v => ?_⟩
  · rw [mem_stokesMeanZeroPressure_iff_inner]
    exact congrArg Prod.fst hz
  · exact congrArg (fun y : ℝ × Module.Dual ℝ X => y.2 v) hz

end Dimension

end
end ElmanSilvesterWathen.Chapter03
