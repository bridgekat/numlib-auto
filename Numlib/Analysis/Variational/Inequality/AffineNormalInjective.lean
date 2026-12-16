/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.CriticalConeGeometry
import Numlib.Analysis.Variational.Inequality.AffineConeReduction
import Numlib.Analysis.Variational.Inequality.AffineCriticalMap
import Numlib.Analysis.Variational.Inequality.AffinePlanarInjective
import Numlib.Topology.LocalHomeomorphism.PuncturedAffine

/-!
# Injectivity of open affine VI normal maps

Critical cones give the exact local models. For the normal map of a cone
at a nonzero point the dimension can be reduced by taking its span or
eliminating lineality. A covering on the punctured space is consequently
injective in dimensions above two.
-/

open Set ConvexAnalysis Filter
open scoped Topology

namespace AffineVI

private theorem injective_homogeneous_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E}
    (hhom : ∀ (t : ℝ), 0 ≤ t → ∀ x, f (t • x) = t • f x)
    (hs : Function.Surjective f) (hdim : Module.finrank ℝ E = 1) :
    Function.Injective f := by
  let e := LinearEquiv.ofFinrankEq E ℝ (hdim.trans (Module.finrank_self ℝ).symm)
  let g : ℝ → ℝ := fun x => e (f (e.symm x))
  have hgs : Function.Surjective g := e.surjective.comp (hs.comp e.symm.surjective)
  have hgh (x t : ℝ) (ht : 0 ≤ t) : g (t * x) = t * g x := by
    dsimp [g]
    simp only [← smul_eq_mul, map_smul, hhom _ ht]
  have hplus (x : ℝ) (hx : 0 ≤ x) : g x = x * g 1 := by
    simpa using hgh 1 x hx
  have hminus (x : ℝ) (hx : x ≤ 0) : g x = -(x * g (-1)) := by
    simpa using hgh (-1) (-x) (neg_nonneg.mpr hx)
  have hsgn : (0 < g 1 ∧ g (-1) < 0) ∨ (g 1 < 0 ∧ 0 < g (-1)) := by
    obtain ⟨p, hp⟩ := hgs 1
    obtain ⟨q, hq⟩ := hgs (-1)
    have hpos : 0 < g 1 ∨ 0 < g (-1) := by
      rcases le_total 0 p with h | h
      · left
        by_contra! hn
        rw [hplus p h] at hp
        linarith [mul_nonpos_of_nonneg_of_nonpos h hn]
      · right
        by_contra! hn
        rw [hminus p h] at hp
        linarith [mul_nonneg_of_nonpos_of_nonpos h hn]
    have hneg : g 1 < 0 ∨ g (-1) < 0 := by
      rcases le_total 0 q with h | h
      · left
        by_contra! hn
        rw [hplus q h] at hq
        linarith [mul_nonneg h hn]
      · right
        by_contra! hn
        rw [hminus q h] at hq
        linarith [mul_nonpos_of_nonpos_of_nonneg h hn]
    rcases hpos with hpos | hpos <;> rcases hneg with hneg | hneg
    · exact (hneg.not_gt hpos).elim
    · exact Or.inl ⟨hpos, hneg⟩
    · exact Or.inr ⟨hneg, hpos⟩
    · exact (hneg.not_gt hpos).elim
  have hgi : Function.Injective g := by
    intro x y h
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [hplus x hx, hplus y hy] at h
      exact mul_right_cancel₀ (hsgn.elim (fun k => k.1.ne') (fun k => k.1.ne)) h
    · rw [hplus x hx, hminus y hy] at h
      rcases hsgn with k | k
      · have hnonneg := mul_nonneg hx k.1.le
        have hnonpos := mul_nonneg_of_nonpos_of_nonpos hy k.2.le
        have hzero : x * g 1 = 0 := by linarith
        have hx₀ := (mul_eq_zero.mp hzero).resolve_right k.1.ne'
        have hy₀ := (mul_eq_zero.mp (show y * g (-1) = 0 by linarith)).resolve_right k.2.ne
        exact hx₀.trans hy₀.symm
      · have hnonpos := mul_nonpos_of_nonneg_of_nonpos hx k.1.le
        have hnonneg := mul_nonpos_of_nonpos_of_nonneg hy k.2.le
        have hzero : x * g 1 = 0 := by linarith
        have hx₀ := (mul_eq_zero.mp hzero).resolve_right k.1.ne
        have hy₀ := (mul_eq_zero.mp (show y * g (-1) = 0 by linarith)).resolve_right k.2.ne'
        exact hx₀.trans hy₀.symm
    · rw [hminus x hx, hplus y hy] at h
      rcases hsgn with k | k
      · have h₁ := mul_nonneg_of_nonpos_of_nonpos hx k.2.le
        have h₂ := mul_nonneg hy k.1.le
        have hx₀ := (mul_eq_zero.mp (show x * g (-1) = 0 by linarith)).resolve_right k.2.ne
        have hy₀ := (mul_eq_zero.mp (show y * g 1 = 0 by linarith)).resolve_right k.1.ne'
        exact hx₀.trans hy₀.symm
      · have h₁ := mul_nonpos_of_nonpos_of_nonneg hx k.2.le
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hy k.1.le
        have hx₀ := (mul_eq_zero.mp (show x * g (-1) = 0 by linarith)).resolve_right k.2.ne'
        have hy₀ := (mul_eq_zero.mp (show y * g 1 = 0 by linarith)).resolve_right k.1.ne
        exact hx₀.trans hy₀.symm
    · rw [hminus x hx, hminus y hy, neg_inj] at h
      exact mul_right_cancel₀ (hsgn.elim (fun k => k.2.ne) (fun k => k.2.ne')) h
  intro x y h
  apply e.injective
  apply hgi
  simpa only [g, e.symm_apply_apply] using congrArg e h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem normalMap_cone_homogeneous (C : PointedCone ℝ E) (hC : IsClosed (C : Set E))
    (A : E →ₗ[ℝ] E) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    variationalInequalityNormalMap (C : Set E) A (t • x) =
      t • variationalInequalityNormalMap (C : Set E) A x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  simp only [variationalInequalityNormalMap, bestApprox_pointedCone_nonneg_smul C hC t ht,
    map_smul, smul_add, smul_sub]

private theorem normalMap_cone_eq_zero_iff (C : PointedCone ℝ E) (hC : Polyhedral (C : Set E))
    (A : E →ₗ[ℝ] E) (ho : IsOpenMap (variationalInequalityNormalMap (C : Set E) A)) (x : E) :
    variationalInequalityNormalMap (C : Set E) A x = 0 ↔ x = 0 := by
  let F := variationalInequalityNormalMap (C : Set E) A
  have hh := normalMap_cone_homogeneous C hC.isClosed A
  have h0 : F 0 = 0 := by simpa using hh 0 le_rfl 0
  refine ⟨fun hx => ?_, fun hz => hz.symm ▸ h0⟩
  by_contra hx₀
  have hF := isPiecewiseAffine_normalMap A hC ⟨0, C.zero_mem⟩
  have hcomp := (hF.isProperMap_of_isOpenMap ho).isCompact_preimage
    (isCompact_singleton (x := (0 : E)))
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  let t := (|M| + 1) / ‖x‖
  have ht : 0 ≤ t := div_nonneg (by positivity) (norm_nonneg _)
  have htx : t • x ∈ F ⁻¹' ({0} : Set E) := by
    change variationalInequalityNormalMap (C : Set E) A (t • x) = 0
    rw [hh t ht x, hx, smul_zero]
  have h := hM (t • x) htx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx₀)] at h
  exact (not_le_of_gt (by linarith [le_abs_self M])) h

private theorem isOpenMap_normalMap_criticalCone {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty)
    (A : E →ₗ[ℝ] E) (ho : IsOpenMap (variationalInequalityNormalMap K A)) (x : E) :
    IsOpenMap (variationalInequalityNormalMap (projectionCriticalCone K x) A) := by
  obtain ⟨D, hD, hcl⟩ := hK.exists_closed_projectionCriticalCone hne x
  apply ho.of_eventuallyEq_translated_homogeneous _ x
    (eventuallyEq_normalMap_add_criticalCone hK hne A x)
  rw [hD]
  exact normalMap_cone_homogeneous D hcl A

private theorem isLocalHomeomorphOn_normalMap_of_criticalCone_injective
    {K S : Set E} (hK : Polyhedral K) (hne : K.Nonempty) (hS : IsOpen S)
    (A : E →ₗ[ℝ] E) (ho : IsOpenMap (variationalInequalityNormalMap K A))
    (hi : ∀ x ∈ S,
      Function.Injective (variationalInequalityNormalMap (projectionCriticalCone K x) A)) :
    IsLocalHomeomorphOn (variationalInequalityNormalMap K A) S := by
  let F := variationalInequalityNormalMap K A
  rw [isLocalHomeomorphOn_iff_isLocalHomeomorphAtOn_of_open_image hS (fun U _ hU _ => ho U hU)]
  intro x hx
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp
    (eventuallyEq_normalMap_add_criticalCone hK hne A x)
  have hUF : InjOn F U := by
    intro y hy z hz he
    have heq := add_left_cancel ((hU hy).symm.trans (he.trans (hU hz)))
    exact sub_left_injective (hi x hx heq)
  obtain ⟨V, hVU, hV, hxV, he⟩ := isLocalHomeomorphAtOn_of_continuousOn_injOn
    (hUopen.inter hS)
    (isPiecewiseAffine_normalMap A hK hne).1.continuousOn (hUF.mono inter_subset_left) ⟨hxU, hx⟩
  exact ⟨V, hVU.trans inter_subset_right, hV, hxV, he⟩

universe u

private theorem injective_normalMap_cone_of_isOpenMap_atRank (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n →
      ∀ (C : PointedCone ℝ V), Polyhedral (C : Set V) → ∀ A : V →ₗ[ℝ] V,
        IsOpenMap (variationalInequalityNormalMap (C : Set V) A) →
          Function.Injective (variationalInequalityNormalMap (C : Set V) A) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim C hC A ho
    let F := variationalInequalityNormalMap (C : Set V) A
    have hPA := isPiecewiseAffine_normalMap A hC ⟨0, C.zero_mem⟩
    have hp := hPA.isProperMap_of_isOpenMap ho
    have hsmall (D : PointedCone ℝ V) (hD : Polyhedral (D : Set V))
        (hopen : IsOpenMap (variationalInequalityNormalMap (D : Set V) A))
        (hd : Submodule.span ℝ (D : Set V) ≠ ⊤ ∨ D.lineal ≠ ⊥) :
        Function.Injective (variationalInequalityNormalMap (D : Set V) A) := by
      rcases hd with hd | hd
      · let S := Submodule.span ℝ (D : Set V)
        have hDS : (D : Set V) ⊆ S := Submodule.subset_span
        have hdimS : Module.finrank ℝ S < n := hdim ▸ S.finrank_lt hd
        apply injective_normalMap_of_span_restriction hD.isClosed hDS A
        exact ih _ hdimS S rfl _ (hD.comap S.subtype) _
          (isOpenMap_normalMap_span_restriction hD.isClosed hDS A hopen)
      · let R := D.linealᗮ
        have hL : 1 ≤ Module.finrank ℝ D.lineal := Submodule.one_le_finrank_iff.mpr hd
        have hR := D.lineal.finrank_add_finrank_orthogonal
        have hdimR : Module.finrank ℝ R < n := by
          change Module.finrank ℝ D.linealᗮ < n
          omega
        obtain ⟨B, hB, hi⟩ := exists_openMap_normalMap_lineal_reduction D hD.isClosed A hopen
        exact hi (ih _ hdimR R rfl _ (hD.comap R.subtype) B hB)
    by_cases h0 : n = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp (hdim.trans h0)
      exact fun _ _ _ => Subsingleton.elim _ _
    by_cases h1 : n = 1
    · have hcl : IsClopen (range F) := ⟨hp.isClosedMap.isClosed_range, ho.isOpen_range⟩
      have hs := range_eq_univ.mp (hcl.eq_univ (range_nonempty F))
      exact injective_homogeneous_of_finrank_eq_one
        (normalMap_cone_homogeneous C hC.isClosed A) hs (hdim.trans h1)
    by_cases hspan : Submodule.span ℝ (C : Set V) = ⊤
    swap
    · exact hsmall C hC ho (Or.inl hspan)
    by_cases hsal : C.lineal = ⊥
    swap
    · exact hsmall C hC ho (Or.inr hsal)
    let S := ({0} : Set V)ᶜ
    have hloc : IsLocalHomeomorphOn F S := by
      refine isLocalHomeomorphOn_normalMap_of_criticalCone_injective hC ⟨0, C.zero_mem⟩
        isClosed_singleton.isOpen_compl A ho fun x hx => ?_
      obtain ⟨D, hD, _⟩ := hC.exists_closed_projectionCriticalCone ⟨0, C.zero_mem⟩ x
      have hDP := hC.polyhedral_projectionCriticalCone ⟨0, C.zero_mem⟩ x
      have hDo := isOpenMap_normalMap_criticalCone hC ⟨0, C.zero_mem⟩ A ho x
      rw [hD] at hDP hDo ⊢
      exact hsmall D hDP hDo
        (span_projectionCriticalCone_ne_top_or_nontrivial_lineal C D hC.isClosed hx hD.symm)
    have hz := normalMap_cone_eq_zero_iff C hC A ho
    by_cases h2 : n = 2
    · have hpre : F ⁻¹' S = S := by
        ext x
        simpa [S] using not_congr (hz x)
      have hcover := hp.isCoveringMapOn_of_isLocalHomeomorphOn (hpre.symm ▸ hloc)
      exact injective_normalMap_planar_of_isCoveringMapOn C hC.isClosed hsal hspan
        (hdim.trans h2) A hcover hz
    exact hPA.injective_of_isProperMap_of_isLocalHomeomorphOn_compl_zero
      (by omega) hp hz hloc

/-- The normal map of a linear field on a nonempty polyhedron is injective
whenever it is open. -/
theorem injective_normalMap_of_isOpenMap {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty)
    (A : E →ₗ[ℝ] E) (ho : IsOpenMap (variationalInequalityNormalMap K A)) :
    Function.Injective (variationalInequalityNormalMap K A) := by
  have hPA := isPiecewiseAffine_normalMap A hK hne
  have hp := hPA.isProperMap_of_isOpenMap ho
  have hloc : IsLocalHomeomorph (variationalInequalityNormalMap K A) := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    refine isLocalHomeomorphOn_normalMap_of_criticalCone_injective hK hne isOpen_univ A ho
      fun x _ => ?_
    obtain ⟨D, hD, _⟩ := hK.exists_closed_projectionCriticalCone hne x
    have hDP := hK.polyhedral_projectionCriticalCone hne x
    have hDo := isOpenMap_normalMap_criticalCone hK hne A ho x
    rw [hD] at hDP hDo ⊢
    exact injective_normalMap_cone_of_isOpenMap_atRank (Module.finrank ℝ E) E rfl D hDP A hDo
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  exact ((isHomeomorph_iff_tendsto_norm_atTop_and_isLocalHomeomorph hPA.1).mpr
    ⟨(isProperMap_iff_continuous_tendsto_norm_atTop.mp hp).2, hloc⟩).injective

end AffineVI
