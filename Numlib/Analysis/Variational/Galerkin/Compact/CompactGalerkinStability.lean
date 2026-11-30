/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Normed.Operator.Riesz
import Numlib.Analysis.Variational.Galerkin.Compact.CompactGalerkinConsistency

/-!
# Uniform Galerkin inf-sup bounds for a compact perturbation
-/

open ContinuousLinearMap Filter
open scoped Topology

namespace SesqForm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

set_option maxHeartbeats 1200000 in
-- Use the reference solution equivalence on the continuous space and on its Galerkin subspaces.
/-- If a compact perturbation of a coercive form has trivial kernel, conforming
Galerkin spaces that approximate every vector are eventually uniformly inf-sup
stable. The bound requires no regularity in a stronger norm. -/
theorem exists_eventually_galerkin_infSup_of_isCompactOperator
    (a b : SesqForm ℝ X) {c : ℝ} (hc : 0 < c) (ha : a.IsCoerciveWith c)
    (hb : IsCompactOperator b)
    (hker : ∀ u : X, (∀ v : X, (a + b) u v = 0) → u = 0)
    (K : ℕ → Submodule ℝ X) [∀ j, CompleteSpace (K j)]
    (hK : ∀ (u : X) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ v ∈ K j, ‖u - v‖ < δ) :
    ∃ β > 0, ∀ᶠ j in atTop, ∀ u : K j, β * ‖u‖ ≤ ‖((a + b).restrict (K j)) u‖ := by
  obtain ⟨S, hS, _⟩ := a.exists_solutionEquiv hc ha
  let T : X →L[ℝ] X := S.toContinuousLinearMap ∘L b
  have hT : IsCompactOperator T := hb.clm_comp S.toContinuousLinearMap
  have hform (u v : X) : a (T u) v = b u v := hS (b u) v
  let A : X →L[ℝ] X := 1 + T
  have hA (u : X) : A u = u + T u := by simp [A]
  have hi : Function.Injective A := (injective_iff_map_eq_zero A).mpr fun u hu =>
    hker u fun v => by
      have h := congrArg (fun x => a x v) hu
      rw [hA, map_add, add_apply, hform, map_zero, zero_apply] at h
      simpa only [add_apply] using h
  have hfactor : A = (1 : ℝ) • (1 : X →L[ℝ] X) - (-T) := by simp [A]
  have hs : Function.Surjective A := by
    rw [hfactor] at hi ⊢
    exact (hT.neg.injective_iff_surjective_smul_one_sub one_ne_zero).mp hi
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  let C := ‖(e.symm : X →L[ℝ] X)‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ := (2 * C)⁻¹
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hCδ : C * δ = 1 / 2 := by
    dsimp only [δ]
    field_simp [hC.ne']
  have hA_lb (u : X) : ‖u‖ ≤ C * ‖A u‖ := by
    have h : ‖u‖ ≤ ‖(e.symm : X →L[ℝ] X)‖ * ‖A u‖ := by
      have h := (e.symm : X →L[ℝ] X).le_opNorm (A u)
      change ‖e.symm (e u)‖ ≤ _ at h
      rwa [e.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  obtain ⟨Tj, hmem, heq, ht⟩ :=
    a.exists_galerkinOperators_tendsto_of_isCompactOperator hc ha T hT K hK (fun _ => 0)
      (by simp)
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds] at ht
  refine ⟨c * δ, mul_pos hc hδ, ?_⟩
  filter_upwards [ht δ hδ] with j hj u
  have hj' : ‖Tj j - T‖ ≤ δ := le_of_lt (by simpa only [Real.dist_eq, sub_zero, abs_norm] using hj)
  let x : X := u
  let y : K j := ⟨x + Tj j x, (K j).add_mem u.property (hmem j x)⟩
  have hdiff : ‖A x - (y : X)‖ ≤ δ * ‖x‖ := by
    rw [hA]
    have h : x + T x - (y : X) = -((Tj j - T) x) := by
      change x + T x - (x + Tj j x) = _
      rw [sub_apply]
      abel
    rw [h, norm_neg]
    exact ((Tj j - T).le_opNorm x).trans (mul_le_mul_of_nonneg_right hj' (norm_nonneg _))
  have hx : ‖x‖ ≤ C * (‖y‖ + δ * ‖x‖) := by
    refine (hA_lb x).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    calc
      ‖A x‖ ≤ ‖A x - (y : X)‖ + ‖(y : X)‖ := norm_le_norm_sub_add _ _
      _ = ‖y‖ + ‖A x - (y : X)‖ := add_comm _ _
      _ ≤ _ := add_le_add_right hdiff ‖y‖
  have hxy : δ * ‖x‖ ≤ ‖y‖ := by
    have hhalf : (1 / 2 : ℝ) * ‖x‖ ≤ C * ‖y‖ := by
      rw [mul_add, ← mul_assoc C δ, hCδ] at hx
      linarith only [hx]
    apply le_of_mul_le_mul_left ?_ hC
    rw [← mul_assoc, hCδ]
    exact hhalf
  have hpair (v : K j) : a y v = ((a + b).restrict (K j)) u v := by
    have hjv := heq j u v
    simp only [hform, zero_apply, add_zero] at hjv
    change a (x + Tj j x) v = a u v + b u v
    rw [map_add, add_apply, hjv]
  have hy : c * ‖y‖ ≤ ‖((a + b).restrict (K j)) u‖ := by
    by_cases hy : ‖y‖ = 0
    · rw [hy, mul_zero]
      exact norm_nonneg _
    have hypos := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    apply le_of_mul_le_mul_right ?_ hypos
    calc
      c * ‖y‖ * ‖y‖ = c * ‖(y : X)‖ ^ 2 := by rw [pow_two, mul_assoc, Submodule.norm_coe]
      _ ≤ a y y := ha y
      _ = ((a + b).restrict (K j)) u y := hpair y
      _ ≤ ‖((a + b).restrict (K j)) u y‖ := Real.le_norm_self _
      _ ≤ ‖((a + b).restrict (K j)) u‖ * ‖y‖ := (((a + b).restrict (K j)) u).le_opNorm y
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hxy hc.le).trans hy


set_option maxHeartbeats 700000 in
-- Transfer injectivity to the Riesz operator on each finite-dimensional space.
/-- The sufficiently fine finite-dimensional Galerkin systems have unique
solutions for every load with a common bound on the inverse solution map. -/
theorem exists_eventually_galerkin_solve_of_isCompactOperator
    (a b : SesqForm ℝ X) {c : ℝ} (hc : 0 < c) (ha : a.IsCoerciveWith c)
    (hb : IsCompactOperator b)
    (hker : ∀ u : X, (∀ v : X, (a + b) u v = 0) → u = 0)
    (K : ℕ → Submodule ℝ X) [∀ j, FiniteDimensional ℝ (K j)]
    (hK : ∀ (u : X) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ v ∈ K j, ‖u - v‖ < δ) :
    ∃ β > 0, ∀ᶠ j in atTop, ∀ ℓ : K j →L[ℝ] ℝ,
      ∃! u : K j, (∀ v : K j, (a + b) u v = ℓ v) ∧ β * ‖u‖ ≤ ‖ℓ‖ := by
  let (j : ℕ) : CompleteSpace (K j) := FiniteDimensional.complete ℝ (K j)
  obtain ⟨β, hβ, hJ⟩ :=
    exists_eventually_galerkin_infSup_of_isCompactOperator a b hc ha hb hker K hK
  refine ⟨β, hβ, ?_⟩
  filter_upwards [hJ] with j hj ℓ
  let f := (a + b).restrict (K j)
  let g := f.toOperator
  have hn (u : K j) : ‖g u‖ = ‖f u‖ := norm_rieszRep (f u)
  have hgi : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun u hu => by
    have h := hj u
    change β * ‖u‖ ≤ ‖f u‖ at h
    rw [← hn u, hu, norm_zero] at h
    have hm : β * ‖u‖ ≤ β * 0 := by simpa only [mul_zero] using h
    exact norm_eq_zero.mp (le_antisymm (le_of_mul_le_mul_left hm hβ) (norm_nonneg _))
  have hgs : Function.Surjective g := LinearMap.injective_iff_surjective.mp hgi
  obtain ⟨u, hu⟩ := hgs (rieszRep ℓ)
  have huf : f u = ℓ := by
    ext v
    rw [← inner_toOperator, show f.toOperator u = _ from hu, inner_rieszRep]
  refine ⟨u, ⟨fun v => congrArg (fun l : K j →L[ℝ] ℝ => l v) huf, ?_⟩, ?_⟩
  · have h := hj u
    change β * ‖u‖ ≤ ‖f u‖ at h
    rwa [huf] at h
  · intro z hz
    have hzf : f z = ℓ := ContinuousLinearMap.ext hz.1
    apply hgi
    change rieszRep (f z) = rieszRep (f u)
    rw [hzf, huf]

end SesqForm
