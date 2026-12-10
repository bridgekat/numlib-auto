/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ScalarCompositionRules

/-!
# Section 7.1. Chain rules for Clarke generalized gradients
-/

open Filter Optimization Set
open scoped NNReal Topology

namespace FacchineiPang.Chapter07

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {G : E → F} {g : F → ℝ} {a : E} {U : Set E} {V : Set F} {K L : NNReal}

/-- The Riesz representatives of the convex hull of the pullbacks in the
scalar Clarke chain rule. A pullback is the action of the transposed
inner Jacobian on an outer generalized gradient. -/
noncomputable def clarkeGradientPullbacks (g : F → ℝ) (G : E → F) (a : E) : Set E :=
  (InnerProductSpace.toDual ℝ E).symm '' clarkeCompositionPullbacks g G a

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem clarkeComposition_lipschitz
    (hU : U ∈ 𝓝 a) (hG : LipschitzOnWith K G U)
    (hV : V ∈ 𝓝 (G a)) (hg : LipschitzOnWith L g V) :
    ∃ P : NNReal, ∃ W ∈ 𝓝 a, LipschitzOnWith P (g ∘ G) W := by
  refine ⟨L * K, U ∩ G ⁻¹' V, inter_mem hU ?_, hg.comp (hG.mono inter_subset_left)
    fun _ hy => hy.2⟩
  exact (hG.continuousOn.continuousAt hU).eventually hV

/-- **Proposition 7.1.11** of [facchinei2003finite]. The composition
is locally Lipschitz and its Clarke gradient lies in the convex hull of
the pullbacks through the inner Jacobian. -/
theorem proposition_7_1_11
    (hU : U ∈ 𝓝 a) (hG : LipschitzOnWith K G U)
    (hV : V ∈ 𝓝 (G a)) (hg : LipschitzOnWith L g V) :
    (∃ P : NNReal, ∃ W ∈ 𝓝 a, LipschitzOnWith P (g ∘ G) W) ∧
      clarkeSubgradient (g ∘ G) a ⊆ clarkeGradientPullbacks g G a := by
  have hLip := clarkeComposition_lipschitz hU hG hV hg
  refine ⟨hLip, fun ξ hξ => ?_⟩
  obtain ⟨P, W, hW, hPW⟩ := hLip
  let B := InnerProductSpace.toDual ℝ E ξ
  have hB : B ∈ clarkeJacobianWithin (g ∘ G) univ a := by
    rw [clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient
      isOpen_univ (mem_univ _) hW hPW]
    exact mem_image_of_mem _ hξ
  exact ⟨B, clarkeJacobianWithin_comp_subset hU hG hV hg hB,
    (InnerProductSpace.toDual ℝ E).symm_apply_apply ξ⟩

/-- **Proposition 7.1.11(a)** of [facchinei2003finite]. A continuously
differentiable outer function gives the exact Clarke chain rule with one
outer derivative. -/
theorem proposition_7_1_11_a
    (hU : U ∈ 𝓝 a) (hG : LipschitzOnWith K G U) (hg : ContDiffAt ℝ 1 g (G a)) :
    clarkeSubgradient (g ∘ G) a =
      (fun A => (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ g (G a)).comp A)) ''
        clarkeJacobianWithin G univ a := by
  obtain ⟨L', V', hV', hg'⟩ := hg.exists_lipschitzOnWith
  obtain ⟨P, W, hW, hPW⟩ := clarkeComposition_lipschitz hU hG hV' hg'
  have hJ := clarkeJacobianWithin_comp_eq_of_contDiffAt_outer hU hG hg
  rw [clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient
    isOpen_univ (mem_univ _) hW hPW] at hJ
  have he := congrArg (fun S : Set (E →L[ℝ] ℝ) => (InnerProductSpace.toDual ℝ E).symm '' S) hJ
  simpa only [image_image, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, image_id']
    using he

/-- **Proposition 7.1.11(b)** of [facchinei2003finite]. With a continuously
differentiable inner map and a regular outer function, the composition is
regular and the Clarke chain rule is exact. -/
theorem proposition_7_1_11_b
    (hG : ContDiffAt ℝ 1 G a) (hV : V ∈ 𝓝 (G a)) (hg : LipschitzOnWith L g V)
    (hreg : IsClarkeRegularAt g (G a)) :
    clarkeSubgradient (g ∘ G) a = (fun ζ =>
      (InnerProductSpace.toDual ℝ E).symm
        ((InnerProductSpace.toDual ℝ F ζ).comp (fderiv ℝ G a))) '' clarkeSubgradient g (G a) ∧
      IsClarkeRegularAt (g ∘ G) a := by
  obtain ⟨K', U', hU', hLip⟩ := hG.exists_lipschitzOnWith
  obtain ⟨P, W, hW, hPW⟩ := clarkeComposition_lipschitz hU' hLip hV hg
  obtain ⟨hJ, hReg⟩ := clarkeJacobianWithin_comp_eq_of_contDiffAt_inner_regular_outer hG hV hg hreg
  refine ⟨?_, hReg⟩
  rw [clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient
    isOpen_univ (mem_univ _) hW hPW,
    clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient
      isOpen_univ (mem_univ _) hV hg] at hJ
  have he := congrArg (fun S : Set (E →L[ℝ] ℝ) => (InnerProductSpace.toDual ℝ E).symm '' S) hJ
  simpa only [image_image, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, image_id']
    using he

end FacchineiPang.Chapter07
