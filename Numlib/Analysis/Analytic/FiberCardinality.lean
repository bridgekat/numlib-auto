/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Cardinality of fibers of subanalytic sets
-/

open Bornology Set

namespace RealAnalyticGeometry

/-- The equality locus of two analytic maps to a finite-dimensional space is semianalytic. -/
theorem isSemianalytic_setOf_eq_finiteDimensional
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f g : X → F} (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ) :
    IsSemianalytic {x | f x = g x} := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let e : F ≃L[ℝ] H := (LinearEquiv.ofFinrankEq F H (by simp [H])).toContinuousLinearEquiv
  have hD : AnalyticOnNhd ℝ (fun x => e (f x - g x)) univ :=
    ((e : F →L[ℝ] H).analyticOnNhd univ).comp (hf.sub hg) (mapsTo_univ _ _)
  convert isSemianalytic_setOf_eq (analyticOnNhd_norm_sq.comp hD (mapsTo_univ _ _))
    (analyticOnNhd_const (v := (0 : ℝ))) using 1
  ext x
  change f x = g x ↔ ‖e (f x - g x)‖ ^ 2 = 0
  rw [sq_eq_zero_iff, norm_eq_zero, ← e.map_zero, e.injective.eq_iff, sub_eq_zero]

/-- Finite distinct tuples can be projected onto a bounded subanalytic
base when the vertical coordinates of the witnesses are uniformly bounded. -/
theorem isSubanalytic_exists_distinct_fiber_tuple_over_bounded_base
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set (E × F)} {T : Set E}
    (hT : IsSubanalytic T) (hbT : IsBounded T)
    (hS : IsSubanalytic S) (hbS : IsBounded (Prod.snd '' S)) (n : ℕ) :
    IsSubanalytic {x : E | x ∈ T ∧ ∃ y : Fin n → F, Function.Injective y ∧
      ∀ i, (x, y i) ∈ S} := by
  classical
  let P (i : Fin n) : (E × (Fin n → F)) →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.proj i : (Fin n → F) →L[ℝ] F).comp
        (ContinuousLinearMap.snd ℝ _ _))
  let B : Set (E × (Fin n → F)) :=
    {z | z.1 ∈ T ∧ Function.Injective z.2 ∧ ∀ i, (z.1, z.2 i) ∈ S}
  let C (ij : Fin n × Fin n) : Set (E × (Fin n → F)) :=
    if ij.1 = ij.2 then univ else {z | z.2 ij.1 = z.2 ij.2}ᶜ
  have hC (ij : Fin n × Fin n) : IsSemianalytic (C ij) := by
    let ℓ (i : Fin n) : (E × (Fin n → F)) →L[ℝ] F :=
      (ContinuousLinearMap.proj i : (Fin n → F) →L[ℝ] F).comp
        (ContinuousLinearMap.snd ℝ _ _)
    unfold C
    split_ifs
    · simpa using isSemianalytic_setOf_eq
        (analyticOnNhd_const (v := (0 : ℝ)) (s := univ))
        (analyticOnNhd_const (v := (0 : ℝ)))
    · exact (isSemianalytic_setOf_eq_finiteDimensional ((ℓ ij.1).analyticOnNhd univ)
        ((ℓ ij.2).analyticOnNhd univ)).compl
  have hB : IsSubanalytic B := by
    have he : B = Prod.fst ⁻¹' T ∩ ((⋂ ij, C ij) ∩ ⋂ i, (P i) ⁻¹' S) := by
      ext z
      simp only [B, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_iInter]
      apply and_congr_right
      intro _
      refine and_congr_left fun _ => ?_
      constructor
      · intro h ij
        by_cases hij : ij.1 = ij.2
        · simp [C, hij]
        · simpa only [C, ite_eq_right hij, mem_compl_iff, mem_ofPred_eq] using fun hz => hij (h hz)
      · intro h i j he
        by_contra hn
        have hh := h (i, j)
        simp only [C, ite_eq_right hn] at hh
        change ¬ z.2 i = z.2 j at hh
        exact hh he
    rw [he]
    exact (hT.preimage analyticOnNhd_fst).inter
      ((IsSubanalytic.iInter_finite fun ij => (hC ij).isSubanalytic).inter
        (IsSubanalytic.iInter_finite fun i => hS.preimage ((P i).analyticOnNhd univ)))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbT
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbS
  have hbB : IsBounded B := by
    let K := max R (max M 0)
    refine isBounded_iff_forall_norm_le.mpr ⟨K, fun z hz => ?_⟩
    rw [Prod.norm_def, max_le_iff]
    refine ⟨(hR _ hz.1).trans (le_max_left _ _),
      (pi_norm_le_iff_of_nonneg ((le_max_right M 0).trans (le_max_right R _))).mpr fun i => ?_⟩
    exact (hM _ ⟨(z.1, z.2 i), hz.2.2 i, rfl⟩).trans
      ((le_max_left M 0).trans (le_max_right R _))
  have he : Prod.fst '' B = {x : E | x ∈ T ∧ ∃ y : Fin n → F,
      Function.Injective y ∧ ∀ i, (x, y i) ∈ S} := by
    ext x
    constructor
    · rintro ⟨⟨_, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨hx, y, hy⟩
    · rintro ⟨hx, y, hy⟩
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  exact he ▸ hB.image_fst_of_isCompact_closure hbB.isCompact_closure

/-- The base locus of fibers containing at least a prescribed positive
number of points is subanalytic. -/
theorem isSubanalytic_atLeast_fiber_cardinality
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set (E × F)} (hS : IsSubanalytic S) (hb : IsBounded S) (n : ℕ) :
    IsSubanalytic {x : E | ∃ y : Fin (n + 1) → F, Function.Injective y ∧
      ∀ i, (x, y i) ∈ S} := by
  have hP := hS.image_fst_of_isCompact_closure hb.isCompact_closure
  have h := isSubanalytic_exists_distinct_fiber_tuple_over_bounded_base
    hP hb.image_fst hS hb.image_snd (n + 1)
  convert h using 1
  ext x
  constructor
  · rintro ⟨y, hy, hys⟩
    exact ⟨⟨(x, y 0), hys 0, rfl⟩, y, hy, hys⟩
  · rintro ⟨_, y, hy, hys⟩
    exact ⟨y, hy, hys⟩

end RealAnalyticGeometry
