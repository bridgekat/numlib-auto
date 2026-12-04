/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ThinRealImage
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Complements from analytic arc traces and connected cells
-/

open Bornology Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Analytic maps into finite-dimensional real normed spaces have semianalytic graphs on closed
semianalytic domains. -/
theorem isSemianalytic_graphOn_analytic_of_isClosed {K : Set E} {f : E → F}
    (hK : IsClosed K) (hKs : IsSemianalytic K) (hf : AnalyticOnNhd ℝ f K) :
    IsSemianalytic (K.graphOn f) := by
  let U := K ×ˢ (univ : Set F)
  have hU : IsSemianalytic U := hKs.prod (by simpa using
    (isSemianalytic_setOf_eq (f := fun _ : F => (0 : ℝ)) (g := fun _ => 0)
      analyticOnNhd_const analyticOnNhd_const))
  have hmaps : MapsTo (Prod.fst : E × F → E) U K := fun _ hp => hp.1
  have hD : AnalyticOnNhd ℝ (fun p : E × F => f p.1 - p.2) U :=
    (hf.comp (analyticOnNhd_fst.mono (subset_univ _)) hmaps).sub
      (analyticOnNhd_snd.mono (subset_univ _))
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let e : F ≃L[ℝ] H := (LinearEquiv.ofFinrankEq F H (by simp [H])).toContinuousLinearEquiv
  have he : AnalyticOnNhd ℝ (fun p : E × F => e (f p.1 - p.2)) U :=
    (e.toContinuousLinearMap.analyticOnNhd univ).comp hD (mapsTo_univ _ _)
  have hD' : AnalyticOnNhd ℝ (fun p : E × F => ‖e (f p.1 - p.2)‖ ^ 2) U :=
    analyticOnNhd_norm_sq.comp he (mapsTo_univ _ _)
  have hG := isSemianalytic_closed_inter_setOf_eq (hK.prod isClosed_univ) hU hD'
    (analyticOnNhd_const (v := (0 : ℝ)))
  convert hG using 1
  ext p
  have hzero : e (f p.1 - p.2) = 0 ↔ f p.1 = p.2 := by
    rw [← e.map_zero, e.injective.eq_iff, sub_eq_zero]
  simp only [mem_graphOn, U, mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq,
    pow_eq_zero_iff two_ne_zero, norm_eq_zero, hzero]

variable [FiniteDimensional ℝ E]

/-- A subanalytic set contained in a compact semianalytic domain has a subanalytic
image under a map analytic near that domain. -/
theorem IsSubanalytic.image_of_analyticOnNhd_of_subset_compact {A K : Set E} {f : E → F}
    (hA : IsSubanalytic A) (hAK : A ⊆ K) (hK : IsCompact K) (hKs : IsSemianalytic K)
    (hf : AnalyticOnNhd ℝ f K) : IsSubanalytic (f '' A) := by
  have hG := (isSemianalytic_graphOn_analytic_of_isClosed hK.isClosed hKs hf).isSubanalytic
  have hAG := isSubanalytic_graphOn_restrict hA hAK hG
  have hGcompact : IsCompact (K.graphOn f) :=
    hK.image_of_continuousOn (continuousOn_id.prodMk hf.continuousOn)
  have hb := hGcompact.isBounded.subset (Set.image_mono hAK : A.graphOn f ⊆ K.graphOn f)
  have hp := hAG.image_snd_of_isCompact_closure hb.isCompact_closure
  rwa [graphOn, image_image] at hp

/-- Subanalytic sets are closed under finite indexed unions. -/
theorem IsSubanalytic.iUnion_finite {ι : Type*} [Finite ι] {S : ι → Set E}
    (hS : ∀ i, IsSubanalytic (S i)) : IsSubanalytic (⋃ i, S i) := by
  classical
  have h (s : Finset ι) : IsSubanalytic (⋃ i ∈ s, S i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (isSemianalytic_empty (E := E)).isSubanalytic
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      exact (hS i).union ih
  let := Fintype.ofFinite ι
  simpa using h Finset.univ

/-- The part of a compactly parametrized analytic arc outside a subanalytic set is
subanalytic. Complementation takes place in the real parameter space. -/
theorem IsSubanalytic.compl_inter_analytic_arc_image {S : Set F} (hS : IsSubanalytic S)
    {I K : Set ℝ} (hI : IsSubanalytic I) (hIK : I ⊆ K) (hK : IsCompact K)
    (hKs : IsSemianalytic K) {γ : ℝ → F} (hγ : AnalyticOnNhd ℝ γ K) :
    IsSubanalytic (Sᶜ ∩ γ '' I) := by
  have hG := (isSemianalytic_graphOn_analytic_of_isClosed hK.isClosed hKs hγ).isSubanalytic
  have hT := isSubanalytic_inter_preimage_of_compact hK hγ.continuousOn hG hS
  have hC := (hI.inter hT.compl_real).image_of_analyticOnNhd_of_subset_compact
    (fun _ hp => hIK hp.1) hK hKs hγ
  convert hC using 1
  ext y
  constructor
  · rintro ⟨hy, t, ht, rfl⟩
    exact ⟨t, ⟨ht, fun h => hy h.2⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hn⟩, rfl⟩
    exact ⟨fun hy => hn ⟨hIK ht, hy⟩, t, ht, rfl⟩

private theorem preconnected_subset_or_subset_compl_of_avoids_frontier
    {Y : Type*} [TopologicalSpace Y] {S C : Set Y} (hC : IsPreconnected C)
    (hsub : C ⊆ (frontier S)ᶜ) :
    C ⊆ S ∨ C ⊆ Sᶜ := by
  rw [compl_frontier_eq_union_interior] at hsub
  have hd : Disjoint (interior S) (interior Sᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  exact (hC.subset_or_subset isOpen_interior isOpen_interior hd hsub).imp
    (fun h => h.trans interior_subset) (fun h => h.trans interior_subset)

/-- A finite cover by analytic arcs and preconnected subanalytic cells away from the
frontier describes the complement on the covered set. -/
theorem exists_subanalytic_compl_inter_eq_of_finite_arc_cells {I J : Type*} [Finite I] [Finite J]
    {S U : Set F} (hS : IsSubanalytic S)
    {K D : I → Set ℝ} {γ : I → ℝ → F} {C : J → Set F}
    (hKc : ∀ i, IsCompact (K i)) (hKs : ∀ i, IsSemianalytic (K i))
    (hD : ∀ i, IsSubanalytic (D i)) (hDK : ∀ i, D i ⊆ K i)
    (hγ : ∀ i, AnalyticOnNhd ℝ (γ i) (K i))
    (hCs : ∀ j, IsSubanalytic (C j)) (hCc : ∀ j, IsPreconnected (C j))
    (hCf : ∀ j, C j ⊆ (frontier S)ᶜ)
    (hcover : U ⊆ (⋃ i, γ i '' D i) ∪ ⋃ j, C j) :
    ∃ W : Set F, IsSubanalytic W ∧ Sᶜ ∩ U = W ∩ U := by
  let J' := {j : J // C j ⊆ Sᶜ}
  let W := (⋃ i, Sᶜ ∩ γ i '' D i) ∪ ⋃ j : J', C j.1
  have hWs : IsSubanalytic W :=
    (IsSubanalytic.iUnion_finite fun i => hS.compl_inter_analytic_arc_image (hD i) (hDK i)
      (hKc i) (hKs i) (hγ i)).union (IsSubanalytic.iUnion_finite fun j : J' => hCs j.1)
  refine ⟨W, hWs, ?_⟩
  ext y
  constructor
  · rintro ⟨hyS, hyU⟩
    refine ⟨?_, hyU⟩
    rcases hcover hyU with ha | hc
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ha
      exact Or.inl (mem_iUnion.mpr ⟨i, hyS, hi⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hc
      have hsplit := preconnected_subset_or_subset_compl_of_avoids_frontier (hCc j) (hCf j)
      have hsub := hsplit.resolve_left (fun h => hyS (h hj))
      exact Or.inr (mem_iUnion.mpr ⟨⟨j, hsub⟩, hj⟩)
  · rintro ⟨hy, hyU⟩
    refine ⟨?_, hyU⟩
    rcases hy with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hi.1
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact j.2 hj

/-- A local finite cover by compactly parametrized analytic arcs and preconnected
subanalytic cells away from the frontier gives local subanalyticity of the complement. -/
theorem IsSubanalyticAt.compl_of_finite_arc_cells {I J : Type*} [Finite I] [Finite J]
    {S U : Set F} {x : F} (hS : IsSubanalytic S) (hU : IsOpen U) (hx : x ∈ U)
    {K D : I → Set ℝ} {γ : I → ℝ → F} {C : J → Set F}
    (hKc : ∀ i, IsCompact (K i)) (hKs : ∀ i, IsSemianalytic (K i))
    (hD : ∀ i, IsSubanalytic (D i)) (hDK : ∀ i, D i ⊆ K i)
    (hγ : ∀ i, AnalyticOnNhd ℝ (γ i) (K i))
    (hCs : ∀ j, IsSubanalytic (C j)) (hCc : ∀ j, IsPreconnected (C j))
    (hCf : ∀ j, C j ⊆ (frontier S)ᶜ)
    (hcover : U ⊆ (⋃ i, γ i '' D i) ∪ ⋃ j, C j) : IsSubanalyticAt Sᶜ x := by
  obtain ⟨W, hW, he⟩ := exists_subanalytic_compl_inter_eq_of_finite_arc_cells hS
    hKc hKs hD hDK hγ hCs hCc hCf hcover
  exact (hW x).congr_on_open hU hx he

end RealAnalyticGeometry
