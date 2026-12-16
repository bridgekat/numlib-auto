/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Numlib.Analysis.Analytic.Subanalytic

/-!
# Local closure properties of semianalytic sets
-/

open Bornology Metric Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem IsBasicSemianalyticOn.restrict {U V A : Set E}
    (h : IsBasicSemianalyticOn U A) (hVU : V ⊆ U) :
    IsBasicSemianalyticOn V (A ∩ V) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  refine ⟨p, q, fun f hf ↦ (hp f hf).mono hVU, fun f hf ↦ (hq f hf).mono hVU, ?_⟩
  ext x
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hVU h.1, h.2⟩, h.1⟩⟩

private theorem IsBasicSemianalyticOn.inter {U A B : Set E}
    (hA : IsBasicSemianalyticOn U A) (hB : IsBasicSemianalyticOn U B) :
    IsBasicSemianalyticOn U (A ∩ B) := by
  classical
  obtain ⟨p, q, hp, hq, rfl⟩ := hA
  obtain ⟨r, s, hr, hs, rfl⟩ := hB
  refine ⟨p ∪ r, q ∪ s, fun f hf ↦ (Finset.mem_union.mp hf).elim (hp f) (hr f),
    fun f hf ↦ (Finset.mem_union.mp hf).elim (hq f) (hs f), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]
  tauto

private theorem IsBasicSemianalyticOn.preimage {U A : Set F} {f : E → F}
    (hA : IsBasicSemianalyticOn U A) (hf : AnalyticOnNhd ℝ f (f ⁻¹' U)) :
    IsBasicSemianalyticOn (f ⁻¹' U) (f ⁻¹' A) := by
  classical
  obtain ⟨p, q, hp, hq, rfl⟩ := hA
  refine ⟨p.image (fun g ↦ g ∘ f), q.image (fun g ↦ g ∘ f), ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨g, hg, he⟩ := Finset.mem_image.mp hk
    rw [← he]
    exact (hp g hg).comp hf (fun _ hx ↦ hx)
  · intro k hk
    obtain ⟨g, hg, he⟩ := Finset.mem_image.mp hk
    rw [← he]
    exact (hq g hg).comp hf (fun _ hx ↦ hx)
  · ext x
    simp
    tauto

/-- A union of two semianalytic sets is semianalytic. -/
theorem IsSemianalytic.union {S T : Set E} (hS : IsSemianalytic S) (hT : IsSemianalytic T) :
    IsSemianalytic (S ∪ T) := by
  classical
  intro x
  obtain ⟨U, hU, hxU, p, hp, hS⟩ := hS x
  obtain ⟨V, hV, hxV, q, hq, hT⟩ := hT x
  let W := U ∩ V
  let r := (p.image (fun A ↦ A ∩ W)) ∪ (q.image (fun B ↦ B ∩ W))
  have hrestrict {A B : Set E} {u : Finset (Set E)} (hWB : W ⊆ B)
      (he : A ∩ B = ⋃ C ∈ u, C) : A ∩ W = ⋃ C ∈ u, C ∩ W := by
    ext y
    constructor
    · rintro ⟨hy, hw⟩
      have hmem : y ∈ A ∩ B := ⟨hy, hWB hw⟩
      rw [he] at hmem
      obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp hmem
      exact mem_iUnion₂.mpr ⟨C, hC, ⟨hyC, hw⟩⟩
    · intro hy
      obtain ⟨C, hC, hyC, hw⟩ := mem_iUnion₂.mp hy
      have hmem : y ∈ A ∩ B := he ▸ mem_iUnion₂.mpr ⟨C, hC, hyC⟩
      exact ⟨hmem.1, hw⟩
  have hs := hrestrict inter_subset_left hS
  have ht := hrestrict inter_subset_right hT
  refine ⟨W, hU.inter hV, ⟨hxU, hxV⟩, r, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact (hp B hB).restrict inter_subset_left
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact (hq B hB).restrict inter_subset_right
  · rw [union_inter_distrib_right, hs, ht]
    ext y
    simp only [r, mem_union, mem_iUnion, mem_inter_iff, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨A, hA, hyA, hyW⟩ | ⟨B, hB, hyB, hyW⟩)
      · exact ⟨A ∩ W, Or.inl ⟨A, hA, rfl⟩, hyA, hyW⟩
      · exact ⟨B ∩ W, Or.inr ⟨B, hB, rfl⟩, hyB, hyW⟩
    · rintro ⟨_, (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩), hy, hw⟩
      · exact Or.inl ⟨A, hA, hy, hw⟩
      · exact Or.inr ⟨B, hB, hy, hw⟩

/-- An intersection of two semianalytic sets is semianalytic. -/
theorem IsSemianalytic.inter {S T : Set E} (hS : IsSemianalytic S) (hT : IsSemianalytic T) :
    IsSemianalytic (S ∩ T) := by
  classical
  intro x
  obtain ⟨U, hU, hxU, p, hp, hS⟩ := hS x
  obtain ⟨V, hV, hxV, q, hq, hT⟩ := hT x
  let W := U ∩ V
  let r := (p ×ˢ q).image fun (A, B) ↦ (A ∩ W) ∩ (B ∩ W)
  refine ⟨W, hU.inter hV, ⟨hxU, hxV⟩, r, ?_, ?_⟩
  · intro A hA
    obtain ⟨⟨B, C⟩, hBC, rfl⟩ := Finset.mem_image.mp hA
    exact ((hp B (Finset.mem_product.mp hBC).1).restrict inter_subset_left).inter
      ((hq C (Finset.mem_product.mp hBC).2).restrict inter_subset_right)
  · have he : (S ∩ T) ∩ W = (S ∩ U) ∩ (T ∩ V) := by
      ext y
      simp only [W, mem_inter_iff]
      tauto
    rw [he, hS, hT]
    ext y
    simp only [r, mem_inter_iff, mem_iUnion, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    constructor
    · rintro ⟨⟨A, hAp, hyA⟩, ⟨B, hBq, hyB⟩⟩
      obtain ⟨_, _, _, _, hA⟩ := hp A hAp
      obtain ⟨_, _, _, _, hB⟩ := hq B hBq
      have hyW : y ∈ W := ⟨(hA ▸ hyA).1, (hB ▸ hyB).1⟩
      exact ⟨(A ∩ W) ∩ (B ∩ W), ⟨A, B, ⟨hAp, hBq⟩, rfl⟩, ⟨hyA, hyW⟩, ⟨hyB, hyW⟩⟩
    · rintro ⟨_, ⟨A, B, hAB, rfl⟩, ⟨hyA, _⟩, ⟨hyB, _⟩⟩
      exact ⟨⟨A, hAB.1, hyA⟩, ⟨B, hAB.2, hyB⟩⟩

/-- A set that agrees locally with semianalytic sets is semianalytic. -/
theorem IsSemianalytic.of_locally_eq {S : Set E}
    (h : ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ T : Set E, IsSemianalytic T ∧ S ∩ U = T ∩ U) : IsSemianalytic S := by
  classical
  intro x
  obtain ⟨U, hU, hxU, T, hT, he⟩ := h x
  obtain ⟨V, hV, hxV, p, hp, hcover⟩ := hT x
  let W := V ∩ U
  refine ⟨W, hV.inter hU, ⟨hxV, hxU⟩, p.image (fun A => A ∩ W), ?_, ?_⟩
  · intro D hD
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hD
    exact (hp A hA).restrict inter_subset_left
  · have hlhs : S ∩ W = (T ∩ V) ∩ U := by
      calc
        S ∩ W = (S ∩ U) ∩ V := by ext y; simp only [W, mem_inter_iff]; tauto
        _ = (T ∩ U) ∩ V := by rw [he]
        _ = (T ∩ V) ∩ U := inter_right_comm _ _ _
    rw [hlhs, hcover]
    ext y
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, hyA⟩, hyU⟩
      obtain ⟨_, _, _, _, hEq⟩ := hp A hA
      have hyV : y ∈ V := (hEq ▸ hyA).1
      exact ⟨A ∩ W, ⟨A, hA, rfl⟩, hyA, hyV, hyU⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, hyA, _, hyU⟩
      exact ⟨⟨A, hA, hyA⟩, hyU⟩

/-- The preimage of a semianalytic set under an everywhere analytic map is semianalytic. -/
theorem IsSemianalytic.preimage {S : Set F} (hS : IsSemianalytic S) {f : E → F}
    (hf : AnalyticOnNhd ℝ f univ) : IsSemianalytic (f ⁻¹' S) := by
  classical
  intro x
  obtain ⟨U, hU, hx, p, hp, he⟩ := hS (f x)
  have hc := continuousOn_univ.mp hf.continuousOn
  refine ⟨f ⁻¹' U, hU.preimage hc, hx, p.image (f ⁻¹' ·), ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact (hp B hB).preimage (hf.mono (subset_univ _))
  · rw [← preimage_inter, he]
    ext y
    simp

/-- The Cartesian product of semianalytic sets is semianalytic. -/
theorem IsSemianalytic.prod {S : Set E} {T : Set F} (hS : IsSemianalytic S)
    (hT : IsSemianalytic T) : IsSemianalytic (S ×ˢ T) :=
  (hS.preimage analyticOnNhd_fst).inter (hT.preimage analyticOnNhd_snd)

/-- An equality set of two everywhere analytic real functions is semianalytic. -/
theorem isSemianalytic_setOf_eq {f g : E → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) : IsSemianalytic {x | f x = g x} := by
  classical
  intro x
  refine ⟨univ, isOpen_univ, mem_univ x, {{y | f y = g y}}, ?_, by simp⟩
  intro A hA
  rw [Finset.mem_singleton] at hA
  subst A
  refine ⟨{fun y ↦ f y - g y}, ∅, ?_, by simp, ?_⟩
  · intro h hh
    rw [Finset.mem_singleton] at hh
    subst h
    exact hf.sub hg
  · ext y
    simp [sub_eq_zero]

/-- A strict comparison set of two everywhere analytic real functions is semianalytic. -/
theorem isSemianalytic_setOf_lt {f g : E → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) : IsSemianalytic {x | f x < g x} := by
  classical
  intro x
  refine ⟨univ, isOpen_univ, mem_univ x, {{y | f y < g y}}, ?_, by simp⟩
  intro A hA
  rw [Finset.mem_singleton] at hA
  subst A
  refine ⟨∅, {fun y ↦ g y - f y}, by simp, ?_, ?_⟩
  · intro h hh
    rw [Finset.mem_singleton] at hh
    subst h
    exact hg.sub hf
  · ext y
    simp [sub_pos]

/-- A weak comparison set of two everywhere analytic real functions is semianalytic. -/
theorem isSemianalytic_setOf_le {f g : E → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) : IsSemianalytic {x | f x ≤ g x} := by
  convert (isSemianalytic_setOf_lt hf hg).union (isSemianalytic_setOf_eq hf hg) using 1
  ext x
  exact (show f x ≤ g x ↔ f x < g x ∨ f x = g x from le_iff_lt_or_eq)

/-- Squared norm on a real inner product space is everywhere analytic. -/
theorem analyticOnNhd_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    AnalyticOnNhd ℝ (fun x : H ↦ ‖x‖ ^ 2) univ := by
  intro x _
  have h := ((innerSL ℝ).analyticAt_bilinear (x, x)).comp₂ analyticAt_id analyticAt_id
  convert h using 1
  ext y
  exact (real_inner_self_eq_norm_sq y).symm

/-- Open balls are semianalytic in real inner product spaces. -/
theorem isSemianalytic_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) (r : ℝ) : IsSemianalytic (ball x r) := by
  by_cases hr : 0 < r
  · have h : AnalyticOnNhd ℝ (fun y : H ↦ ‖y - x‖ ^ 2) univ := by
      exact analyticOnNhd_norm_sq.comp (analyticOnNhd_id.sub analyticOnNhd_const) (mapsTo_univ _ _)
    convert isSemianalytic_setOf_lt h (analyticOnNhd_const (v := r ^ 2)) using 1
    ext y
    rw [mem_ball, dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).symm
  · rw [ball_eq_empty.mpr (le_of_not_gt hr)]
    exact isSemianalytic_empty

/-- Every open neighborhood in a finite-dimensional real normed space contains
a bounded open semianalytic neighborhood. -/
theorem exists_bounded_semianalytic_nhds_subset [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsBounded V ∧ IsSemianalytic V := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := (LinearEquiv.ofFinrankEq E H (by
    simp [H])).toContinuousLinearEquiv
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp
    ((e.symm.continuous.isOpen_preimage _ hU).mem_nhds (show e x ∈ e.symm ⁻¹' U by simpa))
  let V := e ⁻¹' ball (e x) r
  refine ⟨V, e.continuous.isOpen_preimage _ isOpen_ball,
    show e x ∈ ball (e x) r from mem_ball_self hr,
    fun y hy ↦ ?_, ?_,
    (isSemianalytic_ball (e x) r).preimage (e.toContinuousLinearMap.analyticOnNhd univ)⟩
  · simpa using hB (show e y ∈ ball (e x) r from hy)
  · have hV : V = e.symm '' ball (e x) r := by
      ext y
      constructor
      · intro hy
        exact ⟨e y, hy, e.symm_apply_apply y⟩
      · rintro ⟨z, hz, rfl⟩
        change e (e.symm z) ∈ ball (e x) r
        simpa only [e.apply_symm_apply] using hz
    rw [hV]
    exact e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image isBounded_ball


private theorem isSemianalytic_closed_inter_of_local_basic {T S : Set E}
    (hT : IsClosed T) (hsT : IsSemianalytic T)
    (hlocal : ∀ x ∈ T, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ IsBasicSemianalyticOn V (S ∩ V)) :
    IsSemianalytic (T ∩ S) := by
  classical
  intro x
  by_cases hx : x ∈ T
  · obtain ⟨U, ho, hxU, pieces, hpieces, he⟩ := hsT x
    obtain ⟨V, hv, hxV, hb⟩ := hlocal x hx
    let W := U ∩ V
    let P := pieces.image fun A => (A ∩ W) ∩ (S ∩ W)
    refine ⟨W, ho.inter hv, ⟨hxU, hxV⟩, P, ?_, ?_⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      have heq : S ∩ V ∩ W = S ∩ W := by
        ext z
        exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.2⟩, hz.2⟩⟩
      rw [← heq]
      exact ((hpieces B hB).restrict inter_subset_left).inter (hb.restrict inter_subset_right)
    · ext y
      constructor
      · rintro ⟨⟨hyT, hyS⟩, hyW⟩
        have h := show y ∈ T ∩ U from ⟨hyT, hyW.1⟩
        rw [he] at h
        obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.mp h
        exact mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ hA, ⟨hyA, hyW⟩, hyS, hyW⟩
      · intro hy
        obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp hy
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
        exact ⟨⟨(show y ∈ T ∩ U from he ▸ mem_iUnion₂.mpr ⟨A, hA, hyB.1.1⟩).1,
          hyB.2.1⟩, hyB.1.2⟩
  · refine ⟨Tᶜ, hT.isOpen_compl, hx, ∅, by simp, ?_⟩
    have he : (T ∩ S) ∩ Tᶜ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun _ hy => hy.2 hy.1.1
    rw [he]
    simp

/-- Pull back a semianalytic set along a function analytic near every point of a closed
semianalytic domain. The restricted preimage is semianalytic in the ambient space. -/
theorem IsSemianalytic.inter_preimage_of_isClosed [CompleteSpace F]
    {T : Set E} {S : Set F} {f : E → F}
    (hS : IsSemianalytic S) (hT : IsSemianalytic T) (hclosed : IsClosed T)
    (hf : AnalyticOnNhd ℝ f T) : IsSemianalytic (T ∩ f ⁻¹' S) := by
  classical
  intro x
  by_cases hx : x ∈ T
  · obtain ⟨U, hU, hxU, pieces, hpieces, he⟩ := hT x
    obtain ⟨V, hV, hxV, parts, hparts, hp⟩ := hS (f x)
    have hn : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ f y ∧ f y ∈ V :=
      (hf x hx).eventually_analyticAt.and
        ((hf x hx).continuousAt.eventually_mem (hV.mem_nhds hxV))
    obtain ⟨U₀, hU₀, hU₀open, hx₀⟩ := _root_.mem_nhds_iff.mp hn
    let W := U ∩ U₀
    let P := (pieces ×ˢ parts).image fun (A, B) ↦ (A ∩ W) ∩ (f ⁻¹' B ∩ W)
    refine ⟨W, hU.inter hU₀open, ⟨hxU, hx₀⟩, P, ?_, ?_⟩
    · intro C hC
      obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      refine ((hpieces A hA).restrict inter_subset_left).inter ?_
      obtain ⟨p, q, hp, hq, rfl⟩ := hparts B hB
      refine ⟨p.image (fun g ↦ g ∘ f), q.image (fun g ↦ g ∘ f), ?_, ?_, ?_⟩
      · intro k hk y hy
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hk
        exact (hp g hg _ (hU₀ hy.2).2).comp (hU₀ hy.2).1
      · intro k hk y hy
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hk
        exact (hq g hg _ (hU₀ hy.2).2).comp (hU₀ hy.2).1
      · ext y
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Finset.forall_mem_image,
          Function.comp_apply]
        constructor
        · rintro ⟨⟨_, heq, hlt⟩, hy⟩
          exact ⟨hy, heq, hlt⟩
        · rintro ⟨hy, heq, hlt⟩
          exact ⟨⟨(hU₀ hy.2).2, heq, hlt⟩, hy⟩
    · ext y
      constructor
      · rintro ⟨⟨hyT, hyS⟩, hyW⟩
        have hyTU : y ∈ T ∩ U := ⟨hyT, hyW.1⟩
        have hySV : f y ∈ S ∩ V := ⟨hyS, (hU₀ hyW.2).2⟩
        obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.mp (he ▸ hyTU)
        obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp (hp ▸ hySV)
        have hAB : (A, B) ∈ pieces ×ˢ parts := Finset.mem_product.mpr ⟨hA, hB⟩
        exact mem_iUnion₂.mpr ⟨(A ∩ W) ∩ (f ⁻¹' B ∩ W),
          Finset.mem_image_of_mem _ hAB, ⟨hyA, hyW⟩, hyB, hyW⟩
      · intro hy
        obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp hy
        obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
        have hyT : y ∈ T ∩ U := he ▸ mem_iUnion₂.mpr ⟨A, hA, hyC.1.1⟩
        have hyS : f y ∈ S ∩ V := hp ▸ mem_iUnion₂.mpr ⟨B, hB, hyC.2.1⟩
        exact ⟨⟨hyT.1, hyS.1⟩, hyC.1.2⟩
  · refine ⟨Tᶜ, hclosed.isOpen_compl, hx, ∅, by simp, ?_⟩
    have he : (T ∩ f ⁻¹' S) ∩ Tᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hy ↦ hy.2 hy.1.1
    rw [he]
    simp

/-- An equality of locally analytic functions on a closed semianalytic
domain is semianalytic. -/
theorem isSemianalytic_closed_inter_setOf_eq {T : Set E} {f g : E → ℝ}
    (hT : IsClosed T) (hs : IsSemianalytic T)
    (hf : AnalyticOnNhd ℝ f T) (hg : AnalyticOnNhd ℝ g T) :
    IsSemianalytic (T ∩ {x | f x = g x}) := by
  classical
  apply isSemianalytic_closed_inter_of_local_basic hT hs
  intro x hx
  obtain ⟨U, hU, ho, hxU⟩ :=
    _root_.mem_nhds_iff.mp (((hf x hx).sub (hg x hx)).eventually_analyticAt)
  refine ⟨U, ho, hxU, {fun y => f y - g y}, ∅, ?_, by simp, ?_⟩
  · intro k hk
    rw [Finset.mem_singleton] at hk
    subst k
    exact fun y hy => hU hy
  · ext y
    simp [sub_eq_zero, and_comm]

private theorem isSemianalytic_closed_inter_setOf_lt {T : Set E} {f g : E → ℝ}
    (hT : IsClosed T) (hs : IsSemianalytic T)
    (hf : AnalyticOnNhd ℝ f T) (hg : AnalyticOnNhd ℝ g T) :
    IsSemianalytic (T ∩ {x | f x < g x}) := by
  classical
  apply isSemianalytic_closed_inter_of_local_basic hT hs
  intro x hx
  obtain ⟨U, hU, ho, hxU⟩ :=
    _root_.mem_nhds_iff.mp (((hg x hx).sub (hf x hx)).eventually_analyticAt)
  refine ⟨U, ho, hxU, ∅, {fun y => g y - f y}, by simp, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_singleton] at hk
    subst k
    exact fun y hy => hU hy
  · ext y
    simp [sub_pos, and_comm]

/-- A weak inequality of locally analytic functions on a closed
semianalytic domain is semianalytic. -/
theorem isSemianalytic_closed_inter_setOf_le {T : Set E} {f g : E → ℝ}
    (hT : IsClosed T) (hs : IsSemianalytic T)
    (hf : AnalyticOnNhd ℝ f T) (hg : AnalyticOnNhd ℝ g T) :
    IsSemianalytic (T ∩ {x | f x ≤ g x}) := by
  convert (isSemianalytic_closed_inter_setOf_lt hT hs hf hg).union
    (isSemianalytic_closed_inter_setOf_eq hT hs hf hg) using 1
  ext x
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq, le_iff_lt_or_eq, and_or_left]

private def HasBasicPieces (U A : Set E) : Prop :=
  ∃ p : Finset (Set E), (∀ B ∈ p, IsBasicSemianalyticOn U B) ∧ A = ⋃ B ∈ p, B

private theorem HasBasicPieces.inter {U S T : Set E}
    (hS : HasBasicPieces U S) (hT : HasBasicPieces U T) : HasBasicPieces U (S ∩ T) := by
  classical
  obtain ⟨p, hp, rfl⟩ := hS
  obtain ⟨q, hq, rfl⟩ := hT
  refine ⟨(p ×ˢ q).image (fun z => z.1 ∩ z.2), ?_, ?_⟩
  · rintro A hA
    obtain ⟨⟨B, C⟩, hBC, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hB, hC⟩ := Finset.mem_product.mp hBC
    exact (hp B hB).inter (hq C hC)
  · ext x
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    constructor
    · rintro ⟨⟨B, hB, hxB⟩, ⟨C, hC, hxC⟩⟩
      exact ⟨B ∩ C, ⟨B, C, ⟨hB, hC⟩, rfl⟩, hxB, hxC⟩
    · rintro ⟨_, ⟨B, C, ⟨hB, hC⟩, rfl⟩, hxB, hxC⟩
      exact ⟨⟨B, hB, hxB⟩, ⟨C, hC, hxC⟩⟩

private theorem HasBasicPieces.univ (U : Set E) : HasBasicPieces U U := by
  classical
  refine ⟨{U}, ?_, by simp⟩
  rintro B hB
  rw [Finset.mem_singleton.mp hB]
  exact ⟨∅, ∅, by simp, by simp, by simp⟩

private theorem hasBasicPieces_compl_of_basic {U A : Set E} (h : IsBasicSemianalyticOn U A) :
    HasBasicPieces U (Aᶜ ∩ U) := by
  classical
  obtain ⟨eqs, ineqs, he, hi, rfl⟩ := h
  let P (f : E → ℝ) := {x ∈ U | 0 < f x}
  let Z (f : E → ℝ) := {x ∈ U | f x = 0}
  let p := eqs.image P ∪ (eqs ∪ ineqs).image (fun f => P (-f)) ∪ ineqs.image Z
  have hP {f : E → ℝ} (h : AnalyticOnNhd ℝ f U) : IsBasicSemianalyticOn U (P f) :=
    ⟨∅, {f}, by simp, by simpa using h, by simp [P]⟩
  have hZ {f : E → ℝ} (h : AnalyticOnNhd ℝ f U) : IsBasicSemianalyticOn U (Z f) :=
    ⟨{f}, ∅, by simpa using h, by simp, by simp [Z]⟩
  refine ⟨p, ?_, ?_⟩
  · intro A hA
    simp only [p, Finset.mem_union, Finset.mem_image] at hA
    rcases hA with (⟨f, hf, rfl⟩ | ⟨f, (hf | hf), rfl⟩) | ⟨f, hf, rfl⟩
    · exact hP (he f hf)
    · exact hP (he f hf).neg
    · exact hP (hi f hf).neg
    · exact hZ (hi f hf)
  · ext x
    simp only [p, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_iUnion,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hn, hx⟩
      by_cases hE : ∀ f ∈ eqs, f x = 0
      · have hI : ¬ ∀ f ∈ ineqs, 0 < f x := fun hI => hn ⟨hx, hE, hI⟩
        push Not at hI
        obtain ⟨f, hf, hv⟩ := hI
        rcases lt_or_eq_of_le hv with hlt | hzero
        · exact ⟨P (-f), Or.inl (Or.inr ⟨f, Or.inr hf, rfl⟩), hx, neg_pos.mpr hlt⟩
        · exact ⟨Z f, Or.inr ⟨f, hf, rfl⟩, hx, hzero⟩
      · push Not at hE
        obtain ⟨f, hf, hv⟩ := hE
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · exact ⟨P (-f), Or.inl (Or.inr ⟨f, Or.inl hf, rfl⟩), hx, neg_pos.mpr hlt⟩
        · exact ⟨P f, Or.inl (Or.inl ⟨f, hf, rfl⟩), hx, hgt⟩
    · rintro ⟨_, (⟨f, hf, rfl⟩ | ⟨f, (hf | hf), rfl⟩) | ⟨f, hf, rfl⟩, hx, hh⟩
      · exact ⟨fun h => hh.ne' (h.2.1 f hf), hx⟩
      · exact ⟨fun h => (neg_pos.mp hh).ne (h.2.1 f hf), hx⟩
      · exact ⟨fun h => (neg_pos.mp hh).not_gt (h.2.2 f hf), hx⟩
      · exact ⟨fun h => (h.2.2 f hf).ne' hh, hx⟩

/-- The complement of a semianalytic set is semianalytic. -/
theorem IsSemianalytic.compl {S : Set E} (hs : IsSemianalytic S) : IsSemianalytic Sᶜ := by
  classical
  intro x
  obtain ⟨U, hU, hx, p, hp, he⟩ := hs x
  have haux (q : Finset (Set E)) (hq : ∀ A ∈ q, IsBasicSemianalyticOn U A) :
      HasBasicPieces U ((⋃ A ∈ q, A)ᶜ ∩ U) := by
    induction q using Finset.induction with
    | empty => simpa using HasBasicPieces.univ U
    | insert A q hA ih =>
      have hcur := hasBasicPieces_compl_of_basic (hq A (Finset.mem_insert_self A q))
      have hrest := ih fun B hB => hq B (Finset.mem_insert_of_mem hB)
      convert hcur.inter hrest using 1
      rw [Finset.set_biUnion_insert]
      ext y
      simp
      tauto
  obtain ⟨q, hq, hS⟩ := haux p hp
  refine ⟨U, hU, hx, q, hq, ?_⟩
  rw [← hS, ← he]
  ext y
  simp
  tauto

/-- A finite union of semianalytic sets is semianalytic. -/
theorem IsSemianalytic.biUnion_finset {α : Type*} {S : α → Set E} {I : Finset α}
    (h : ∀ i ∈ I, IsSemianalytic (S i)) : IsSemianalytic (⋃ i ∈ I, S i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using (isSemianalytic_empty (E := E))
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self i I)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The difference of two semianalytic sets is semianalytic. -/
theorem IsSemianalytic.sdiff {S T : Set E} (hS : IsSemianalytic S) (hT : IsSemianalytic T) :
    IsSemianalytic (S \ T) := hS.inter hT.compl

end RealAnalyticGeometry
