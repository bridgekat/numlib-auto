/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.Holder
import Numlib.Analysis.Normed.Operator.Compact
import Numlib.Analysis.Variational.Galerkin.Compact.CompactGalerkinConsistency
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter07.WeakMultiplicationProduct

/-!
# Elman, Silvester and Wathen, Chapter 7: Physical weak multiplication forms and discrete solution operators

This module accompanies Chapter 7 of [elman2014finite]. The bounded weighted volume form from
(7.27)–(7.28), constructed through bounded multiplication on physical (L^2).
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01

noncomputable section

local notation "X[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H[" n "," Ω "]" => SobolevEuclidean n 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set _)

private def weightedMultiplicationL2 {n : ℕ} {Ω : Opens X[n]} {r : X[n] → ℝ}
    (hr : MemLp r ⊤ μ[Ω]) : poissonL2 Ω →L[ℝ] poissonL2 Ω :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ[Ω] ⊤ 2 2 (hr.toLp r)

/-- The bounded weighted volume form from (7.27)–(7.28), constructed through
bounded multiplication on physical (L^2). -/
def weakMultiplicationForm {n : ℕ} {Ω : Opens X[n]} {r : X[n] → ℝ}
    (hr : MemLp r ⊤ μ[Ω]) : SesqForm ℝ H[n,Ω] :=
  ((((innerSL ℝ : SesqForm ℝ (poissonL2 Ω)).comp (weightedMultiplicationL2 hr)).comp
    poissonVolumeValue).flip.comp poissonVolumeValue).flip

/-- The bounded form evaluates to the physical volume integral. -/
theorem weakMultiplicationForm_apply {n : ℕ} {Ω : Opens X[n]} {r : X[n] → ℝ}
    (hr : MemLp r ⊤ μ[Ω]) (u v : H[n,Ω]) :
    weakMultiplicationForm hr u v = weakMultiplicationPairing Ω r u v := by
  change inner ℝ (weightedMultiplicationL2 hr (poissonVolumeValue u)) (poissonVolumeValue v) =
    weakMultiplicationPairing Ω r u v
  rw [poissonL2_inner, weakMultiplicationPairing]
  apply integral_congr_ae
  have hmul := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hr.toLp r)
    (poissonVolumeValue u)
  filter_upwards [hmul, hr.coeFn_toLp] with x hx hrx
  change (weightedMultiplicationL2 hr (poissonVolumeValue u)) x *
      SobolevMultiIndex.fn v x = r x * SobolevMultiIndex.fn u x * SobolevMultiIndex.fn v x
  change (weightedMultiplicationL2 hr (poissonVolumeValue u)) x =
    (hr.toLp r) x * SobolevMultiIndex.fn u x at hx
  rw [hx, hrx]

/-- Compactness of the volume embedding makes the weighted form compact as an
operator into the Sobolev dual. -/
theorem isCompactOperator_weakMultiplicationForm {n : ℕ} {Ω : Opens X[n]} {r : X[n] → ℝ}
    (hr : MemLp r ⊤ μ[Ω])
    (hJ : IsCompactOperator (poissonVolumeValue : H[n,Ω] →L[ℝ] poissonL2 Ω)) :
    IsCompactOperator (weakMultiplicationForm hr) := by
  let M := weightedMultiplicationL2 hr
  let J : H[n,Ω] →L[ℝ] poissonL2 Ω := poissonVolumeValue
  let C := (ContinuousLinearMap.compL ℝ H[n,Ω] (poissonL2 Ω) ℝ).flip J
  change IsCompactOperator (C ∘L (innerSL ℝ : SesqForm ℝ (poissonL2 Ω)) ∘L M ∘L J)
  exact ((hJ.clm_comp M).clm_comp (innerSL ℝ)).clm_comp C

open Filter Matrix
open scoped Matrix Topology

private theorem exists_discreteMultiplicationDefects {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {ind : ℕ → Type*} [∀ j, Fintype (ind j)]
    (h : ℕ → ℝ) (R : ∀ j, Matrix (ind j) (ind j) ℝ)
    (U : ∀ j, (ind j → ℝ) →ₗ[ℝ] X) (hU : ∀ j, Function.Injective (U j))
    (B : X →L[ℝ] X →L[ℝ] ℝ) (ζ : ℕ → ℝ) (hζ : ∀ j, 0 ≤ ζ j)
    (hdefect : ∀ j (x y : ind j → ℝ),
      |h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y) - B (U j x) (U j y)| ≤ ζ j * ‖U j x‖ * ‖U j y‖) :
    let K (j : ℕ) := LinearMap.range (U j)
    let L (j : ℕ) := LinearEquiv.ofInjective (U j) (hU j)
    ∃ E : ∀ j, SesqForm ℝ (K j), (∀ j, ‖E j‖ ≤ ζ j) ∧
      ∀ j (x y : ind j → ℝ),
        E j (L j x) (L j y) = h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y) - B (U j x) (U j y) := by
  intro K L
  let D (j : ℕ) : K j →ₗ[ℝ] K j →ₗ[ℝ] ℝ :=
    let c := (L j).symm.toLinearMap
    h j ^ 2 • (((dotProductBilin ℝ ℝ).comp ((R j).mulVecLin.comp c)).compl₂ c)
  let BL (j : ℕ) : K j →ₗ[ℝ] K j →ₗ[ℝ] ℝ :=
    (SesqForm.restrict B (K j)).toLinearMap₁₂
  let F (j : ℕ) : K j →ₗ[ℝ] K j →ₗ[ℝ] ℝ := D j - BL j
  have hrecon (j : ℕ) (u : K j) : U j ((L j).symm u) = u.val :=
    congrArg Subtype.val ((L j).apply_symm_apply u)
  have hF (j : ℕ) (u v : K j) : ‖F j u v‖ ≤ ζ j * ‖u‖ * ‖v‖ := by
    let x := (L j).symm u
    let y := (L j).symm v
    have hb := hdefect j x y
    rw [hrecon j u, hrecon j v] at hb
    exact hb
  let E (j : ℕ) : SesqForm ℝ (K j) := LinearMap.mkContinuous₂ (F j) (ζ j) (hF j)
  refine ⟨E, fun j => LinearMap.mkContinuous₂_norm_le _ (hζ j) _, ?_⟩
  intro j x y
  change h j ^ 2 * ((R j *ᵥ ((L j).symm (L j x))) ⬝ᵥ ((L j).symm (L j y))) -
    B (U j x) (U j y) = _
  rw [(L j).symm_apply_apply, (L j).symm_apply_apply]

private theorem exists_compactGalerkinSolutionOperators {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {ind : ℕ → Type*}
    [∀ j, Fintype (ind j)] (h : ℕ → ℝ) (R : ∀ j, Matrix (ind j) (ind j) ℝ)
    (U : ∀ j, (ind j → ℝ) →ₗ[ℝ] X) (hU : ∀ j, Function.Injective (U j))
    (a : SesqForm ℝ X) {c : ℝ} (hc : 0 < c) (ha : a.IsCoerciveWith c)
    (B : SesqForm ℝ X) (hB : IsCompactOperator B)
    (hDense : ∀ (u : X) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ x, ‖u - U j x‖ < δ)
    (ζ : ℕ → ℝ) (hζ : ∀ j, 0 ≤ ζ j) (hζt : Tendsto ζ atTop (𝓝 0))
    (hb : ∀ j (x y : ind j → ℝ),
      |h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y) - B (U j x) (U j y)| ≤ ζ j * ‖U j x‖ * ‖U j y‖) :
    ∃ (T : X →L[ℝ] X) (Tj : ℕ → (X →L[ℝ] X)),
      IsCompactOperator T ∧ (∀ j, IsCompactOperator (Tj j)) ∧
      (∀ u v : X, a (T u) v = B u v) ∧
      (∀ j u, Tj j u ∈ LinearMap.range (U j)) ∧
      (∀ j (x y : ind j → ℝ), a (Tj j (U j x)) (U j y) = h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y)) ∧
      Tendsto Tj atTop (𝓝 T) := by
  classical
  let K (j : ℕ) : Submodule ℝ X := LinearMap.range (U j)
  let (j : ℕ) : FiniteDimensional ℝ (K j) := LinearMap.finiteDimensional_range (U j)
  let L (j : ℕ) : (ind j → ℝ) ≃ₗ[ℝ] K j := LinearEquiv.ofInjective (U j) (hU j)
  obtain ⟨S, hS, _⟩ := a.exists_solutionEquiv hc ha
  let T := S.toContinuousLinearMap ∘L B
  have hT : IsCompactOperator T := hB.clm_comp S.toContinuousLinearMap
  have hTeq (u v : X) : a (T u) v = B u v := hS (B u) v
  obtain ⟨E, hEn, hEval⟩ := exists_discreteMultiplicationDefects h R U hU B ζ hζ hb
  have hEt : Tendsto (fun j => ‖E j‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hEn hζt
  have hK (u : X) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ j in atTop, ∃ v ∈ K j, ‖u - v‖ < δ := by
    filter_upwards [hDense u δ hδ] with j hj
    obtain ⟨x, hx⟩ := hj
    exact ⟨U j x, ⟨x, rfl⟩, hx⟩
  obtain ⟨Tj, hTjmem, hTjeq, hTjt⟩ :=
    a.exists_galerkinOperators_tendsto_of_isCompactOperator hc ha T hT K hK E hEt
  have hTjc (j : ℕ) : IsCompactOperator (Tj j) := by
    have hle : LinearMap.range ((Tj j : X →L[ℝ] X) : X →ₗ[ℝ] X) ≤ K j := by
      rintro _ ⟨x, rfl⟩
      exact hTjmem j x
    let : FiniteDimensional ℝ (LinearMap.range ((Tj j : X →L[ℝ] X) : X →ₗ[ℝ] X)) :=
      Submodule.finiteDimensional_of_le hle
    exact IsCompactOperator.of_finiteDimensional_range (Tj j)
  refine ⟨T, Tj, hT, hTjc, hTeq, hTjmem, ?_, hTjt⟩
  intro j x y
  have hj := hTjeq j (L j x) (L j y)
  change a (Tj j (U j x)) (U j y) = _ at hj
  rw [hTeq] at hj
  have hev := hEval j x y
  rw [hj, hev]
  change B (U j x) (U j y) +
    (h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y) - B (U j x) (U j y)) = _
  ring

set_option maxHeartbeats 2000000 in
-- Build the bounded defects on the conforming subspaces and apply compact Galerkin convergence.
/-- The discrete pencils in Theorem 7.8 admit extensions of their solution
operators that converge in operator norm to the physical compact solution
operator. The reconstruction has independent nodal coefficients. -/
theorem IsWeakMultiplication.exists_convergent_solutionOperators {n : ℕ}
    {ind : ℕ → Type*} [∀ j, Fintype (ind j)] {Ω : Opens X[n]}
    {V : Submodule ℝ H[n,Ω]} [CompleteSpace V]
    {h : ℕ → ℝ} {R : ∀ j, Matrix (ind j) (ind j) ℝ} {r : X[n] → ℝ}
    (U : ∀ j, (ind j → ℝ) →ₗ[ℝ] V) (hU : ∀ j, Function.Injective (U j))
    (hw : IsWeakMultiplication Ω h R (fun j => V.subtype.comp (U j)) r)
    (a : SesqForm ℝ V) {c : ℝ} (hc : 0 < c) (ha : a.IsCoerciveWith c)
    (hJ : IsCompactOperator (poissonVolumeValue : H[n,Ω] →L[ℝ] poissonL2 Ω))
    (hDense : ∀ (u : V) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ x, ‖u - U j x‖ < δ) :
    ∃ (T : V →L[ℝ] V) (Tj : ℕ → (V →L[ℝ] V)),
      IsCompactOperator T ∧ (∀ j, IsCompactOperator (Tj j)) ∧
      (∀ u v : V, a (T u) v = weakMultiplicationPairing Ω r u.val v.val) ∧
      (∀ j u, Tj j u ∈ LinearMap.range (U j)) ∧
      (∀ j (x y : ind j → ℝ), a (Tj j (U j x)) (U j y) = h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y)) ∧
      Tendsto Tj atTop (𝓝 T) := by
  let B := (weakMultiplicationForm hw.1).restrict V
  have hB (u v : V) : B u v = weakMultiplicationPairing Ω r u.val v.val :=
    weakMultiplicationForm_apply hw.1 u.val v.val
  have hBcompact : IsCompactOperator B := by
    let C := (ContinuousLinearMap.compL ℝ V H[n,Ω] ℝ).flip V.subtypeL
    change IsCompactOperator (C ∘L weakMultiplicationForm hw.1 ∘L V.subtypeL)
    exact ((isCompactOperator_weakMultiplicationForm hw.1 hJ).comp_clm V.subtypeL).clm_comp C
  obtain ⟨ζ, hζ, hζt, hdefect⟩ := hw.exists_product_bound
  have hb (j : ℕ) (x y : ind j → ℝ) :
      |h j ^ 2 * ((R j *ᵥ x) ⬝ᵥ y) - B (U j x) (U j y)| ≤ ζ j * ‖U j x‖ * ‖U j y‖ := by
    rw [hB]
    exact hdefect j x y
  obtain ⟨T, Tj, hT, hTjc, hTeq, hTjmem, hTjeq, ht⟩ :=
    exists_compactGalerkinSolutionOperators h R U hU a hc ha B hBcompact hDense ζ hζ hζt hb
  exact ⟨T, Tj, hT, hTjc, fun u v => (hTeq u v).trans (hB u v), hTjmem, hTjeq, ht⟩

end
end ElmanSilvesterWathen.Chapter07
