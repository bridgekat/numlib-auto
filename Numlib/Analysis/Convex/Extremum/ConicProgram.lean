/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.Program

/-!
# Strong duality for equality-constrained linear conic programs

A feasible point in the relative interior of the cone gives a dual multiplier
attaining the same finite value as the primal infimum.
-/

open Set ConvexAnalysis
namespace PointedCone

/-- For a linear objective on a finite-dimensional cone, relative-interior
feasibility of the equality constraints yields a dual multiplier with the same
finite value. The residual functional is nonnegative on the cone. -/
theorem exists_dual_of_eq_of_mem_intrinsicInterior
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    (K : PointedCone ℝ E) (A : E →ₗ[ℝ] (ι → ℝ)) (c : E →ₗ[ℝ] ℝ) (b : ι → ℝ) (p : ℝ)
    (hstrict : ∃ x ∈ intrinsicInterior ℝ (K : Set E), A x = b)
    (hp : (⨅ x ∈ {x | x ∈ K ∧ A x = b}, (c x : EReal)) = (p : EReal)) :
    ∃ y : ι → ℝ, (∀ x ∈ K, 0 ≤ c x - ∑ i, y i * A x i) ∧ ∑ i, y i * b i = p := by
  classical
  let f₀ : E → EReal := (fun x ↦ (c x : EReal)) + indicatorFn (K : Set E)
  let f : Empty → E → EReal := Empty.elim
  let a (i : ι) : E →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj i).comp A).toAffineMap - AffineMap.const ℝ E (b i)
  have ha (i : ι) (x : E) : a i x = A x i - b i := rfl
  have haEq (x : E) : (∀ i, a i x = 0) ↔ A x = b := by
    simp only [ha, sub_eq_zero]
    exact ⟨funext, fun h i ↦ congrFun h i⟩
  have hmem (x : E) (hx : x ∈ K) : f₀ x = (c x : EReal) := by
    simp [f₀, indicatorFn_of_mem hx]
  have hnotmem (x : E) (hx : x ∉ K) : f₀ x = ⊤ := by
    simp [f₀, indicatorFn_of_notMem hx]
  have hdom : convexDom f₀ = (K : Set E) := by
    ext x
    by_cases hx : x ∈ K
    · simp [mem_convexDom, hmem x hx, hx]
    · simp [mem_convexDom, hnotmem x hx, hx]
  have hproper : ProperConvex f₀ := by
    refine ⟨⟨0, by rw [hdom]; exact K.zero_mem⟩, fun x ↦ ?_⟩
    by_cases hx : x ∈ K <;> simp [hmem, hnotmem, hx]
  have hconv : ConvexFn f₀ :=
    (convexFn_coe_linearMap c).add_indicatorFn (fun _ ↦ EReal.coe_ne_bot _)
      (K : ConvexCone ℝ E).convex
  have hvalue : (⨅ x ∈ {x | A x = b}, f₀ x) = (p : EReal) := by
    rw [← hp]
    apply le_antisymm
    · refine le_iInf₂ fun x hx ↦ ?_
      exact (iInf₂_le x hx.2).trans_eq (hmem x hx.1)
    · refine le_iInf₂ fun x hx ↦ ?_
      by_cases hxK : x ∈ K
      · rw [hmem x hxK]
        exact iInf₂_le x (show x ∈ {x | x ∈ K ∧ A x = b} from ⟨hxK, hx⟩)
      · rw [hnotmem x hxK]
        exact le_top
  have hset : feasibleSet f (Sum.elim a fun i ↦ -(a i)) = {x | A x = b} := by
    ext x
    rw [mem_feasibleSet]
    simp only [IsEmpty.forall_iff, true_and, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      AffineMap.coe_neg, Pi.neg_apply, neg_nonpos, mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact (haEq x).mp fun i ↦ le_antisymm (h₁ i) (h₂ i)
    · intro hx
      have he := (haEq x).mpr hx
      exact ⟨fun i ↦ (he i).le, fun i ↦ (he i).ge⟩
  have hbot : optimalValue f₀ f (Sum.elim a fun i ↦ -(a i)) ≠ ⊥ := by
    rw [optimalValue, hset, hvalue]
    exact EReal.coe_ne_bot p
  obtain ⟨x₀, hx₀, hAx₀⟩ := hstrict
  obtain ⟨l, ρ, _, hlam⟩ := exists_multipliers_of_slater_eq (a := a) (f := f)
    hconv hproper (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) hbot
    ⟨x₀, by rw [hdom]; exact hx₀, fun i ↦ i.elim, (haEq x₀).mpr hAx₀⟩
  have htarget : (⨅ x, f₀ x + ((∑ i, ρ i * a i x : ℝ) : EReal)) = (p : EReal) := by
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, IsEmpty.forall_iff,
      true_and, haEq, hvalue] using hlam
  let B := ∑ i, ρ i * b i
  let L : E →ₗ[ℝ] ℝ := c + ∑ i, ρ i • ((LinearMap.proj i).comp A)
  have hL (x : E) : L x = c x + ∑ i, ρ i * A x i := by
    simp only [L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
  have hLagrangian (x : E) (hx : x ∈ K) :
      f₀ x + ((∑ i, ρ i * a i x : ℝ) : EReal) = ((L x - B : ℝ) : EReal) := by
    rw [hmem x hx, ← EReal.coe_add, hL]
    simp only [ha, mul_sub, Finset.sum_sub_distrib, B, add_sub_assoc]
  have hlower (x : E) (hx : x ∈ K) : p ≤ L x - B := by
    have hle := iInf_le (fun x ↦ f₀ x + ((∑ i, ρ i * a i x : ℝ) : EReal)) x
    rw [htarget, hLagrangian x hx, EReal.coe_le_coe_iff] at hle
    exact hle
  have hpB : p ≤ -B := by simpa only [L.map_zero, zero_sub] using hlower 0 K.zero_mem
  have hLnonneg (x : E) (hx : x ∈ K) : 0 ≤ L x := by
    by_contra! h
    let t := (p + B - 1) / L x
    have ht : 0 ≤ t := div_nonneg_of_nonpos (by linarith only [hpB]) h.le
    have hh := hlower (t • x) (K.smul_mem ht hx)
    rw [map_smul, smul_eq_mul, show t * L x = p + B - 1 from div_mul_cancel₀ _ h.ne] at hh
    linarith only [hh]
  have hpB' : -B ≤ p := by
    apply EReal.coe_le_coe_iff.mp
    rw [← htarget]
    apply le_iInf
    intro x
    by_cases hx : x ∈ K
    · rw [hLagrangian x hx, EReal.coe_le_coe_iff]
      linarith only [hLnonneg x hx]
    · rw [hnotmem x hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  refine ⟨-ρ, fun x hx ↦ ?_, ?_⟩
  · simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, ← hL x]
      using hLnonneg x hx
  · simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, B]
      using le_antisymm hpB' hpB

end PointedCone
