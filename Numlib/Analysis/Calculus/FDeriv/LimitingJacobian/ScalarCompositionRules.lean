/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ScalarComposition
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.Smooth
import Numlib.Optimization.Optimality.ClarkeRegular

/-!
# Equality in the scalar Clarke chain rule
-/

open Filter Metric Optimization Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {G : E → F} {g : F → ℝ} {a : E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A singleton outer Jacobian makes the pullback set a linear image. -/
theorem clarkeCompositionPullbacks_eq_of_outer_singleton {B : F →L[ℝ] ℝ}
    (h : clarkeJacobianWithin g univ (G a) = {B}) :
    clarkeCompositionPullbacks g G a = (fun A => B.comp A) '' clarkeJacobianWithin G univ a := by
  let P := ContinuousLinearMap.compL ℝ E F ℝ B
  let C := clarkeJacobianWithin G univ a
  rw [clarkeCompositionPullbacks, h]
  change convexHull ℝ ((fun p : (F →L[ℝ] ℝ) × (E →L[ℝ] F) => p.1.comp p.2) '' ({B} ×ˢ C)) =
    P '' C
  have hImg : (fun p : (F →L[ℝ] ℝ) × (E →L[ℝ] F) => p.1.comp p.2) '' ({B} ×ˢ C) = P '' C := by
    ext T
    constructor
    · rintro ⟨⟨B', A⟩, ⟨hB', hA⟩, rfl⟩
      have he : B' = B := mem_singleton_iff.mp hB'
      subst B'
      exact mem_image_of_mem P hA
    · rintro ⟨A, hA, rfl⟩
      exact ⟨(B, A), ⟨mem_singleton _, hA⟩, rfl⟩
  have hCv : Convex ℝ (P '' C) := convex_clarkeJacobianWithin.linear_image P.toLinearMap
  rw [hImg]
  exact hCv.convexHull_eq

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A singleton inner Jacobian makes the pullback set a linear image. -/
theorem clarkeCompositionPullbacks_eq_of_inner_singleton {A : E →L[ℝ] F}
    (h : clarkeJacobianWithin G univ a = {A}) :
    clarkeCompositionPullbacks g G a =
      (fun B => B.comp A) '' clarkeJacobianWithin g univ (G a) := by
  let P := (ContinuousLinearMap.compL ℝ E F ℝ).flip A
  let C := clarkeJacobianWithin g univ (G a)
  rw [clarkeCompositionPullbacks, h]
  change convexHull ℝ ((fun p : (F →L[ℝ] ℝ) × (E →L[ℝ] F) => p.1.comp p.2) '' (C ×ˢ {A})) =
    P '' C
  have hImg : (fun p : (F →L[ℝ] ℝ) × (E →L[ℝ] F) => p.1.comp p.2) '' (C ×ˢ {A}) = P '' C := by
    ext T
    constructor
    · rintro ⟨⟨B, A'⟩, ⟨hB, hA'⟩, rfl⟩
      have he : A' = A := mem_singleton_iff.mp hA'
      subst A'
      exact mem_image_of_mem P hB
    · rintro ⟨B, hB, rfl⟩
      exact ⟨(B, A), ⟨hB, mem_singleton _⟩, rfl⟩
  have hCv : Convex ℝ (P '' C) := convex_clarkeJacobianWithin.linear_image P.toLinearMap
  rw [hImg]
  exact hCv.convexHull_eq

/-- For a continuously differentiable outer scalar map, the Clarke
chain rule is the linear image under the outer derivative. -/
theorem clarkeJacobianWithin_comp_eq_of_contDiffAt_outer
    {K : NNReal} {U : Set E} (hU : U ∈ 𝓝 a) (hG : LipschitzOnWith K G U)
    (hg : ContDiffAt ℝ 1 g (G a)) :
    clarkeJacobianWithin (g ∘ G) univ a =
      (fun A => (fderiv ℝ g (G a)).comp A) '' clarkeJacobianWithin G univ a := by
  obtain ⟨L, V, hV, hLip⟩ := hg.exists_lipschitzOnWith
  apply le_antisymm
  · refine (clarkeJacobianWithin_comp_subset hU hG hV hLip).trans ?_
    rw [clarkeCompositionPullbacks_eq_of_outer_singleton
      (hg.clarkeJacobianWithin_eq_singleton (mem_univ _))]
  let P := (ContinuousLinearMap.compL ℝ E F ℝ (fderiv ℝ g (G a))).toLinearMap
  change P '' convexHull ℝ (limitingJacobianWithin G univ a) ⊆
    clarkeJacobianWithin (g ∘ G) univ a
  rw [LinearMap.image_convexHull, clarkeJacobianWithin]
  apply convexHull_mono
  rintro _ ⟨A, ⟨x, hx, hxl, hAl⟩, rfl⟩
  have hf : Tendsto (fun k => G (x k)) atTop (𝓝 (G a)) :=
    (hG.continuousOn.continuousAt hU).tendsto.comp hxl
  have hnear : ∀ᶠ k in atTop, DifferentiableAt ℝ g (G (x k)) :=
    hf.eventually ((hg.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  let y (k : ℕ) := x (k + N)
  have hyl : Tendsto y atTop (𝓝 a) := (tendsto_add_atTop_iff_nat N).mpr hxl
  have hAyl : Tendsto (fun k => fderiv ℝ G (y k)) atTop (𝓝 A) :=
    (tendsto_add_atTop_iff_nat N).mpr hAl
  have hgd : Tendsto (fun k => fderiv ℝ g (G (y k))) atTop (𝓝 (fderiv ℝ g (G a))) :=
    (hg.continuousAt_fderiv one_ne_zero).tendsto.comp ((tendsto_add_atTop_iff_nat N).mpr hf)
  have hD (k : ℕ) : HasFDerivAt (g ∘ G)
      ((fderiv ℝ g (G (y k))).comp (fderiv ℝ G (y k))) (y k) :=
    (hN (k + N) (Nat.le_add_left _ _)).hasFDerivAt.comp (y k) (hx (k + N)).2.hasFDerivAt
  have hc : Continuous (fun p : (F →L[ℝ] ℝ) × (E →L[ℝ] F) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  have hcl := (hc.tendsto (fderiv ℝ g (G a), A)).comp (hgd.prodMk_nhds hAyl)
  exact ⟨y, fun k => ⟨mem_univ _, (hD k).differentiableAt⟩, hyl,
    hcl.congr fun k => (hD k).fderiv.symm⟩

/-- A continuously differentiable inner map preserves Clarke regularity
of a locally Lipschitz scalar outer map, and the chain rule is exact. -/
theorem clarkeJacobianWithin_comp_eq_of_contDiffAt_inner_regular_outer
    {L : NNReal} {V : Set F} (hG : ContDiffAt ℝ 1 G a)
    (hV : V ∈ 𝓝 (G a)) (hg : LipschitzOnWith L g V) (hreg : IsClarkeRegularAt g (G a)) :
    clarkeJacobianWithin (g ∘ G) univ a =
      (fun B => B.comp (fderiv ℝ G a)) '' clarkeJacobianWithin g univ (G a) ∧
      IsClarkeRegularAt (g ∘ G) a := by
  let A := fderiv ℝ G a
  obtain ⟨K, U, hU, hLip⟩ := hG.exists_lipschitzOnWith
  let W := U ∩ G ⁻¹' V
  have hW : W ∈ 𝓝 a := inter_mem hU (hG.continuousAt.eventually hV)
  have hLip' : LipschitzOnWith (L * K) (g ∘ G) W :=
    hg.comp (hLip.mono inter_subset_left) (fun _ hy => hy.2)
  have hpart : clarkeJacobianWithin (g ∘ G) univ a ⊆
      (fun B => B.comp A) '' clarkeJacobianWithin g univ (G a) := by
    refine (clarkeJacobianWithin_comp_subset hU hLip hV hg).trans ?_
    rw [clarkeCompositionPullbacks_eq_of_inner_singleton
      (hG.clarkeJacobianWithin_eq_singleton (mem_univ _))]
  have hgB : HasBouligandDerivativeAt g (fun d => clarkeDerivative g (G a) d) (G a) :=
    ⟨⟨L, V, hV, hg⟩, hreg⟩
  have hBD : HasBouligandDerivativeAt (g ∘ G)
      (fun d => clarkeDerivative g (G a) (A d)) a :=
    hgB.comp (hG.hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1
  have hEq (d : E) : clarkeDerivative (g ∘ G) a d = clarkeDerivative g (G a) (A d) := by
    apply le_antisymm
    · obtain ⟨ξ, hξ, hξe⟩ := exists_clarkeSubgradient_support hW hLip' d
      let B := InnerProductSpace.toDual ℝ E ξ
      have hm : B ∈ clarkeJacobianWithin (g ∘ G) univ a := by
        rw [clarkeJacobianWithin_eq_toDual_image_clarkeSubgradient isOpen_univ (mem_univ _)
          hW hLip']
        exact mem_image_of_mem _ hξ
      obtain ⟨D, hD, he⟩ := hpart hm
      have hD' := (mem_clarkeJacobianWithin_iff_forall_le_clarkeDerivative
        isOpen_univ (mem_univ _) hV hg).mp hD (A d)
      have hrep := congrArg (fun T : E →L[ℝ] ℝ => T d) he
      change D (A d) = B d at hrep
      change B d = clarkeDerivative (g ∘ G) a d at hξe
      exact (hrep.trans hξe).symm.trans_le hD'
    · by_contra! hn
      obtain ⟨b, hb, hb'⟩ := exists_between hn
      have h := hasRightLineDerivAt_iff_tendsto.mp (hBD.2 d)
      have hq : ∀ᶠ t in 𝓝[>] (0 : ℝ), b ≤ ((g ∘ G) (a + t • d) - (g ∘ G) a) / t := by
        simpa only [rightLineSlope, smul_eq_mul, ← div_eq_inv_mul] using
          (h.eventually (lt_mem_nhds hb')).mono fun _ ht => ht.le
      exact hb.not_ge (le_clarkeDerivative_of_eventually_base_quotient_ge hW hLip' hq)
  refine ⟨le_antisymm hpart ?_, fun d => ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    apply (mem_clarkeJacobianWithin_iff_forall_le_clarkeDerivative
      isOpen_univ (mem_univ _) hW hLip').mpr
    intro d
    rw [hEq]
    exact (mem_clarkeJacobianWithin_iff_forall_le_clarkeDerivative
      isOpen_univ (mem_univ _) hV hg).mp hD (A d)
  · rw [hEq]
    exact hBD.2 d
