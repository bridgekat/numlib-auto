/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Numlib.Optimization.Optimality.ClarkeMax

/-!
# Section 7.1. Clarke calculus for scalar arithmetic
-/

open Filter Optimization Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f g : E → ℝ} {a : E}

/-- **Proposition 7.1.9(a)** of [facchinei2003finite], the weighted-sum
inclusion and equality with nonnegative coefficients and regular summands. -/
theorem proposition_7_1_9_a {ι : Type*} [Fintype ι] {u : ι → E → ℝ}
    (hu : ∀ i, ∃ K : NNReal, ∃ W ∈ 𝓝 a, LipschitzOnWith K (u i) W) (c : ι → ℝ) :
    clarkeSubgradient (fun x => ∑ i, c i * u i x) a ⊆ clarkeWeightedSubgradients c u a ∧
      ((∀ i, 0 ≤ c i) → (∀ i, IsClarkeRegularAt (u i) a) →
        clarkeSubgradient (fun x => ∑ i, c i * u i x) a = clarkeWeightedSubgradients c u a) :=
  clarkeSubgradient_weightedSum hu c

/-- The constant multiple clause of **Proposition 7.1.9(a)**, including
negative and zero coefficients. -/
theorem proposition_7_1_9_a_smul (c : ℝ) {K : NNReal} {U : Set E}
    (hU : U ∈ 𝓝 a) (hf : LipschitzOnWith K f U) :
    clarkeSubgradient (fun y => c * f y) a =
      (fun ξ : E => c • ξ) '' clarkeSubgradient f a := by
  let P := c • ContinuousLinearMap.id ℝ ℝ
  let R := InnerProductSpace.toDual ℝ E
  have hfun : (P : ℝ → ℝ) ∘ f = fun y => c * f y :=
    funext fun y => smul_eq_mul c (f y)
  rw [← hfun]
  have hJ := clarkeJacobianWithin_linear_comp_eq P isOpen_univ (mem_univ _) hU hf
  rw [clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient isOpen_univ (mem_univ _)
    hU (P.lipschitzWith.comp_lipschitzOnWith hf),
    clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient isOpen_univ (mem_univ _) hU hf] at hJ
  have hrep (ξ : E) : P.comp (R ξ) = R (c • ξ) := by
    rw [map_smul]
    apply ContinuousLinearMap.ext
    intro d
    rfl
  ext ξ
  constructor
  · intro hξ
    have hm : R ξ ∈ R '' clarkeSubgradient (P ∘ f) a := mem_image_of_mem R hξ
    rw [hJ] at hm
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hm
    exact ⟨v, hv, R.injective ((hrep v).symm.trans he)⟩
  · rintro ⟨v, hv, rfl⟩
    have hm : R (c • v) ∈ (fun B => P.comp B) '' (R '' clarkeSubgradient f a) :=
      ⟨R v, mem_image_of_mem _ hv, hrep v⟩
    rw [← hJ] at hm
    obtain ⟨w, hw, he⟩ := hm
    change c • v ∈ clarkeSubgradient (P ∘ f) a
    rw [← R.injective he]
    exact hw

/-- A pair of scalar functions regarded as a finite family. -/
def clarkeScalarPair (f g : E → ℝ) : Fin 2 → E → ℝ :=
  Fin.cases f (fun _ => g)

private def pairCoefficients (c d : ℝ) (i : Fin 2) : ℝ := if i = 0 then c else d

omit [FiniteDimensional ℝ E] in
private theorem clarkeWeightedSubgradients_pair_eq (c d : ℝ) :
    clarkeWeightedSubgradients (pairCoefficients c d) (clarkeScalarPair f g) a =
      (fun p : E × E => c • p.1 + d • p.2) '' (clarkeSubgradient f a ×ˢ clarkeSubgradient g a) := by
  ext ξ
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨(v 0, v 1), ⟨hv 0, hv 1⟩, ?_⟩
    change (∑ i : Fin 2, pairCoefficients c d i • v i) = ξ at he
    simpa [Fin.sum_univ_two, pairCoefficients] using he
  · rintro ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    let z : Fin 2 → E := Fin.cases v (fun _ => w)
    refine ⟨z, fun i => ?_, ?_⟩
    · exact Fin.cases hv (fun _ => hw) i
    · change (∑ i : Fin 2, pairCoefficients c d i • z i) = c • v + d • w
      have hz₀ : z 0 = v := rfl
      have hz₁ : z 1 = w := rfl
      simp [Fin.sum_univ_two, pairCoefficients, hz₀, hz₁]

/-- **Proposition 7.1.9(b)** of [facchinei2003finite]. The product gradient
is contained in the sum of the two scaled gradients, with equality
for regular factors whose base values are nonnegative. -/
theorem proposition_7_1_9_b
    (hf : ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K f U)
    (hg : ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K g U) :
    let S := (fun p : E × E => g a • p.1 + f a • p.2) ''
      (clarkeSubgradient f a ×ˢ clarkeSubgradient g a)
    clarkeSubgradient (fun y => f y * g y) a ⊆ S ∧
      (IsClarkeRegularAt f a → IsClarkeRegularAt g a → 0 ≤ f a → 0 ≤ g a →
        clarkeSubgradient (fun y => f y * g y) a = S) := by
  let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  let u := clarkeScalarPair f g
  let p := WithLp.toLp 2 (fun i => u i a)
  let c := pairCoefficients (g a) (f a)
  let q (z : EuclideanSpace ℝ (Fin 2)) := P₀ z * P₁ z
  have hq : ContDiffAt ℝ 1 q p :=
    P₀.contDiff.contDiffAt.mul P₁.contDiff.contDiffAt
  have hq' : HasFDerivAt q (∑ i, c i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i) p := by
    rw [Fin.sum_univ_two]
    have h := (P₀.hasFDerivAt (x := p)).mul P₁.hasFDerivAt
    change HasFDerivAt q (c 0 • P₀ + c 1 • P₁) p
    have he : c 0 • P₀ + c 1 • P₁ = P₀ p • P₁ + P₁ p • P₀ := by
      have hp₀ : P₀ p = f a := rfl
      have hp₁ : P₁ p = g a := rfl
      rw [hp₀, hp₁]
      simpa only [c, pairCoefficients, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
        using add_comm (g a • P₀) (f a • P₁)
    rw [he]
    exact h
  have hU : ∀ i, ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (u i) U :=
    Fin.cases hf (fun _ => hg)
  have h := clarkeSubgradient_comp_finite_outer hU hq hq'
  dsimp only at h
  change (clarkeSubgradient (fun y => f y * g y) a ⊆ clarkeWeightedSubgradients c u a) ∧
    ((∀ i, 0 ≤ c i) → (∀ i, IsClarkeRegularAt (u i) a) →
      clarkeSubgradient (fun y => f y * g y) a = clarkeWeightedSubgradients c u a) at h
  rw [show clarkeWeightedSubgradients c u a = _ from
    clarkeWeightedSubgradients_pair_eq (g a) (f a)] at h
  refine ⟨h.1, fun hF hG hfp hgp => h.2 (fun i => ?_) (Fin.cases hF (fun _ => hG))⟩
  by_cases hi : i = 0
  · simpa only [c, pairCoefficients, hi, ite_true] using hgp
  · simpa only [c, pairCoefficients, hi, ite_false] using hfp

/-- **Proposition 7.1.9(c)** of [facchinei2003finite]. The quotient
rule and its equality case for regular numerator and negative denominator. -/
theorem proposition_7_1_9_c
    (hf : ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K f U)
    (hg : ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K g U) (ha : g a ≠ 0) :
    let S := (fun p : E × E => ((g a) ^ 2)⁻¹ • (g a • p.1 - f a • p.2)) ''
      (clarkeSubgradient f a ×ˢ clarkeSubgradient g a)
    clarkeSubgradient (fun y => f y / g y) a ⊆ S ∧
      (IsClarkeRegularAt f a → IsClarkeRegularAt (fun y => -g y) a → 0 ≤ f a → 0 < g a →
        clarkeSubgradient (fun y => f y / g y) a = S) := by
  let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  let u := clarkeScalarPair f (fun x => -g x)
  let p := WithLp.toLp 2 (fun i => u i a)
  let c := pairCoefficients (g a / (g a) ^ 2) (f a / (g a) ^ 2)
  let q (z : EuclideanSpace ℝ (Fin 2)) := -(P₀ z / P₁ z)
  have hp₀ : P₀ p = f a := rfl
  have hp₁ : P₁ p = -g a := rfl
  have hpn : P₁ p ≠ 0 := by rw [hp₁]; exact neg_ne_zero.mpr ha
  have hq : ContDiffAt ℝ 1 q p :=
    (P₀.contDiff.contDiffAt.div P₁.contDiff.contDiffAt hpn).neg
  have hq' : HasFDerivAt q (∑ i, c i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i) p := by
    have hInv : HasFDerivAt (fun z => (P₁ z)⁻¹) (-(P₁ p ^ 2)⁻¹ • P₁) p := by
      have h := (hasFDerivAt_inv hpn).comp p (P₁.hasFDerivAt (x := p))
      have he : (ContinuousLinearMap.toSpanSingleton ℝ (-(P₁ p ^ 2)⁻¹)).comp P₁ =
          -(P₁ p ^ 2)⁻¹ • P₁ := by
        apply ContinuousLinearMap.ext
        intro z
        change P₁ z * -(P₁ p ^ 2)⁻¹ = -(P₁ p ^ 2)⁻¹ * P₁ z
        exact mul_comm _ _
      rw [he] at h
      exact h
    have h := ((P₀.hasFDerivAt (x := p)).mul hInv).neg
    rw [Fin.sum_univ_two]
    change HasFDerivAt q (c 0 • P₀ + c 1 • P₁) p
    convert h using 1
    · funext z
      exact congrArg Neg.neg (div_eq_mul_inv (P₀ z) (P₁ z))
    · apply ContinuousLinearMap.ext
      intro z
      change c 0 * P₀ z + c 1 * P₁ z =
        -(P₀ p * (-(P₁ p ^ 2)⁻¹ * P₁ z) + (P₁ p)⁻¹ * P₀ z)
      rw [hp₀, hp₁]
      simp only [c, pairCoefficients, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      field_simp
      ring
  obtain ⟨K, U, hU, hLg⟩ := hg
  have hU' : ∀ i, ∃ L : NNReal, ∃ V ∈ 𝓝 a, LipschitzOnWith L (u i) V :=
    Fin.cases hf (fun _ => ⟨K, U, hU, hLg.neg⟩)
  have h := clarkeSubgradient_comp_finite_outer hU' hq hq'
  dsimp only at h
  have hFun : (fun y => q (WithLp.toLp 2 (fun i => u i y))) = fun y => f y / g y := by
    funext y
    change -(f y / -g y) = f y / g y
    rw [div_neg, neg_neg]
  change (clarkeSubgradient (fun y => q (WithLp.toLp 2 (fun i => u i y))) a ⊆
    clarkeWeightedSubgradients c u a) ∧
    ((∀ i, 0 ≤ c i) → (∀ i, IsClarkeRegularAt (u i) a) →
      clarkeSubgradient (fun y => q (WithLp.toLp 2 (fun i => u i y))) a =
        clarkeWeightedSubgradients c u a) at h
  rw [hFun] at h
  have hNeg : clarkeSubgradient (fun y => -g y) a = (fun v : E => -v) '' clarkeSubgradient g a := by
    simpa only [neg_one_mul, neg_one_smul] using proposition_7_1_9_a_smul (-1) hU hLg
  have hS : clarkeWeightedSubgradients c u a =
      (fun p : E × E => ((g a) ^ 2)⁻¹ • (g a • p.1 - f a • p.2)) ''
        (clarkeSubgradient f a ×ˢ clarkeSubgradient g a) := by
    rw [show clarkeWeightedSubgradients c u a = _ from
      clarkeWeightedSubgradients_pair_eq (g a / (g a) ^ 2) (f a / (g a) ^ 2), hNeg]
    have hAlg (v w : E) :
        (g a / (g a) ^ 2) • v + (f a / (g a) ^ 2) • (-w) =
          ((g a) ^ 2)⁻¹ • (g a • v - f a • w) := by
      simp only [smul_sub, smul_smul, smul_neg, ← sub_eq_add_neg]
      rw [div_eq_inv_mul, div_eq_inv_mul]
    ext ξ
    constructor
    · rintro ⟨⟨v, z⟩, ⟨hv, ⟨w, hw, rfl⟩⟩, he⟩
      exact ⟨(v, w), ⟨hv, hw⟩, (hAlg v w).symm.trans he⟩
    · rintro ⟨⟨v, w⟩, ⟨hv, hw⟩, he⟩
      exact ⟨(v, -w), ⟨hv, ⟨w, hw, rfl⟩⟩, (hAlg v w).trans he⟩
  rw [hS] at h
  refine ⟨h.1, fun hF hG hfp hgp => h.2 (fun i => ?_) (Fin.cases hF (fun _ => hG))⟩
  by_cases hi : i = 0
  · simpa only [c, pairCoefficients, hi, ite_true] using
      div_nonneg hgp.le (sq_nonneg (g a))
  · simpa only [c, pairCoefficients, hi, ite_false] using
      div_nonneg hfp (sq_nonneg (g a))

/-- **Proposition 7.1.9(d)** of [facchinei2003finite]. The Clarke
subgradient of a finite maximum lies in the convex hull of the active
subgradients, with equality under regularity of the active functions. -/
theorem proposition_7_1_9_d {ι : Type*} [Fintype ι] [Nonempty ι] {u : ι → E → ℝ}
    (hu : ∀ i, ∃ K : NNReal, ∃ W ∈ 𝓝 a, LipschitzOnWith K (u i) W) :
    let C := convexHull ℝ (⋃ i : {i // u i a = finitePointwiseMax u a}, clarkeSubgradient (u i) a)
    clarkeSubgradient (finitePointwiseMax u) a ⊆ C ∧
      ((∀ i, u i a = finitePointwiseMax u a → IsClarkeRegularAt (u i) a) →
        clarkeSubgradient (finitePointwiseMax u) a = C) :=
  clarkeSubgradient_finitePointwiseMax hu

private theorem clarkeSubgradient_eq_singleton_of_contDiffAt
    (hf : ContDiffAt ℝ 1 f a) {v : E}
    (hD : HasFDerivAt f (InnerProductSpace.toDual ℝ E v) a) :
    clarkeSubgradient f a = {v} := by
  obtain ⟨L, V, hV, hLip⟩ := hf.exists_lipschitzOnWith
  have hJ := clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient isOpen_univ (mem_univ _)
    hV hLip
  rw [hf.clarkeJacobianWithin_eq_singleton (mem_univ _), hD.fderiv] at hJ
  apply (image_injective.mpr (InnerProductSpace.toDual ℝ E).injective)
  rw [← hJ, image_singleton]

private theorem clarkeSubgradient_add_subset
    (hf : ∃ L : NNReal, ∃ V ∈ 𝓝 a, LipschitzOnWith L f V)
    (hg : ∃ L : NNReal, ∃ V ∈ 𝓝 a, LipschitzOnWith L g V) :
    clarkeSubgradient (fun y => f y + g y) a ⊆
      (fun p : E × E => p.1 + p.2) '' (clarkeSubgradient f a ×ˢ clarkeSubgradient g a) := by
  let u := clarkeScalarPair f g
  let c := pairCoefficients 1 1
  have hU : ∀ i, ∃ K : NNReal, ∃ U ∈ 𝓝 a, LipschitzOnWith K (u i) U :=
    Fin.cases hf (fun _ => hg)
  have h := (clarkeSubgradient_weightedSum hU c).1
  have heq : (fun x => ∑ i, c i * u i x) = fun x => f x + g x := by
    funext x
    rw [Fin.sum_univ_two]
    change c 0 * f x + c 1 * g x = f x + g x
    simp [c, pairCoefficients]
  rw [heq, show clarkeWeightedSubgradients c u a = _ from
    clarkeWeightedSubgradients_pair_eq 1 1] at h
  simpa only [one_smul] using h

private theorem clarkeSubgradient_add_smooth
    (hf : ∃ L : NNReal, ∃ V ∈ 𝓝 a, LipschitzOnWith L f V)
    (hg : ContDiffAt ℝ 1 g a) {v : E}
    (hD : HasFDerivAt g (InnerProductSpace.toDual ℝ E v) a) :
    clarkeSubgradient (fun y => f y + g y) a = (fun ξ : E => ξ + v) '' clarkeSubgradient f a := by
  obtain ⟨K, U, hU, hKL⟩ := hf
  obtain ⟨L, V, hV, hLL⟩ := hg.exists_lipschitzOnWith
  have hgS := clarkeSubgradient_eq_singleton_of_contDiffAt hg hD
  have hfg := clarkeSubgradient_add_subset (a := a) ⟨K, U, hU, hKL⟩ ⟨L, V, hV, hLL⟩
  rw [hgS] at hfg
  apply Subset.antisymm
  · intro ξ hξ
    obtain ⟨⟨u, w⟩, ⟨hu, hw⟩, he⟩ := hfg hξ
    have hw' : w = v := mem_singleton_iff.mp hw
    exact ⟨u, hu, by simpa only [hw'] using he⟩
  · rintro ξ ⟨u, hu, rfl⟩
    have hAdd := (hKL.mono inter_subset_left).add (hLL.mono inter_subset_right)
    have hrev := clarkeSubgradient_add_subset (f := fun x => f x + g x) (g := fun x => -g x)
      (a := a) ⟨K + L, U ∩ V, inter_mem hU hV, hAdd⟩ ⟨L, V, hV, hLL.neg⟩
    have he : (fun x => f x + g x + -g x) = f := funext fun x => add_neg_cancel_right _ _
    have hneg : HasFDerivAt (fun x => -g x) (InnerProductSpace.toDual ℝ E (-v)) a := by
      rw [map_neg]
      exact hD.neg
    rw [he, clarkeSubgradient_eq_singleton_of_contDiffAt hg.neg hneg] at hrev
    obtain ⟨⟨w, z⟩, ⟨hw, hz⟩, he⟩ := hrev hu
    have hz' : z = -v := mem_singleton_iff.mp hz
    change w + z = u at he
    have he' : w + -v = u := hz' ▸ he
    have hw' : w = u + v := by rw [← he']; simp
    change u + v ∈ clarkeSubgradient (fun y => f y + g y) a
    rwa [← hw']

/-- The smooth-summand equality in **Proposition 7.1.9(a)**. The index
of the possible nonsmooth summand may be chosen arbitrarily when all
summands are smooth. -/
theorem proposition_7_1_9_a_smooth {ι : Type*} [Fintype ι] {u : ι → E → ℝ} (i₀ : ι)
    (hu₀ : ∃ K : NNReal, ∃ W ∈ 𝓝 a, LipschitzOnWith K (u i₀) W)
    (hu : ∀ i, i ≠ i₀ → ContDiffAt ℝ 1 (u i) a) (c : ι → ℝ) :
    clarkeSubgradient (fun x => ∑ i, c i * u i x) a = clarkeWeightedSubgradients c u a := by
  classical
  let T := Finset.univ.erase i₀
  let G (x : E) := ∑ i ∈ T, c i * u i x
  let R := InnerProductSpace.toDual ℝ E
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hChoice (i : ι) (hi : i ∈ T) : ∃ v : E, R v = fderiv ℝ (u i) a :=
    R.surjective _
  choose v hR using hChoice
  let w (i : ι) := if hi : i ∈ T then v i hi else 0
  have hR' (i : ι) (hi : i ∈ T) : R (w i) = fderiv ℝ (u i) a := by
    simpa only [w, dite_eq_left hi] using hR i hi
  have hD (i : ι) (hi : i ∈ T) : HasFDerivAt (u i) (R (w i)) a := by
    rw [hR' i hi]
    exact ((hu i (Finset.ne_of_mem_erase hi)).differentiableAt one_ne_zero).hasFDerivAt
  have hSmooth : ContDiffAt ℝ 1 G a :=
    ContDiffAt.sum fun i hi => (hu i (Finset.ne_of_mem_erase hi)).const_smul (c i)
  have hG : HasFDerivAt G (R (∑ i ∈ T, c i • w i)) a := by
    rw [map_sum]
    simpa only [map_smul] using HasFDerivAt.fun_sum (fun i hi => (hD i hi).const_mul (c i))
  obtain ⟨K, U, hU, hL⟩ := hu₀
  let P := c i₀ • ContinuousLinearMap.id ℝ ℝ
  have hScaled : LipschitzOnWith (‖P‖₊ * K) (fun x => c i₀ * u i₀ x) U :=
    P.lipschitzWith.comp_lipschitzOnWith hL
  have hfn : (fun x => ∑ i, c i * u i x) = fun x => c i₀ * u i₀ x + G x := by
    funext x
    rw [add_comm]
    exact (Finset.sum_erase_add Finset.univ (fun i => c i * u i x) (Finset.mem_univ i₀)).symm
  rw [hfn, clarkeSubgradient_add_smooth ⟨‖P‖₊ * K, U, hU, hScaled⟩ hSmooth hG,
    proposition_7_1_9_a_smul (c i₀) hU hL]
  have hsingle (i : ι) (hi : i ∈ T) : clarkeSubgradient (u i) a = {w i} :=
    clarkeSubgradient_eq_singleton_of_contDiffAt (hu i (Finset.ne_of_mem_erase hi)) (hD i hi)
  ext ξ
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    let q (i : ι) := if i = i₀ then z else w i
    have hq (i : ι) (hi : i ∈ T) : q i = w i := ite_eq_right (Finset.ne_of_mem_erase hi)
    refine ⟨q, fun i => ?_, ?_⟩
    · by_cases hi : i = i₀
      · subst i
        simpa [q] using hz
      · have hTi : i ∈ T := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        rw [hsingle i hTi, hq i hTi]
        exact mem_singleton _
    · have he := Finset.sum_erase_add Finset.univ (fun i => c i • q i) (Finset.mem_univ i₀)
      rw [← he]
      change (∑ i ∈ T, c i • q i) + c i₀ • q i₀ = c i₀ • z + ∑ i ∈ T, c i • w i
      rw [show q i₀ = z by simp [q], add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i hi => congrArg (c i • ·) (hq i hi)
  · rintro ⟨q, hq, rfl⟩
    refine ⟨c i₀ • q i₀, ⟨q i₀, hq i₀, rfl⟩, ?_⟩
    have he := Finset.sum_erase_add Finset.univ (fun i => c i • q i) (Finset.mem_univ i₀)
    rw [← he]
    change c i₀ • q i₀ + (∑ i ∈ T, c i • w i) = (∑ i ∈ T, c i • q i) + c i₀ • q i₀
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (c i • ·) (mem_singleton_iff.mp (hsingle i hi ▸ hq i)).symm

end FacchineiPang.Chapter07
