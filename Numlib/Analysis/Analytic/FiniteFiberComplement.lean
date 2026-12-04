/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ArcFrontierComplement
import Numlib.Analysis.Analytic.FiberCardinality

/-!
# Complementation for uniformly finite fibers
-/

open Bornology Set Topology
open scoped ENat

namespace RealAnalyticGeometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Lower bounds on the cardinalities of the fibers of a bounded
subanalytic set define subanalytic subsets of the base. -/
theorem isSubanalytic_atLeast_fiber_encard {S : Set (E × F)}
    (hS : IsSubanalytic S) (hb : IsBounded S) (k : ℕ) :
    IsSubanalytic {x : E | (k : ℕ∞) ≤ ({y : F | (x, y) ∈ S} : Set F).encard} := by
  cases k with
  | zero =>
    have hU : IsSemianalytic (univ : Set E) := by
      simpa using isSemianalytic_setOf_eq
        (analyticOnNhd_const (v := (0 : ℝ)) (s := univ))
        (analyticOnNhd_const (v := (0 : ℝ)))
    simpa using hU.isSubanalytic
  | succ n =>
    simpa only [le_encard_iff_exists_fin_injective, and_comm, mem_ofPred_eq] using
      isSubanalytic_atLeast_fiber_cardinality hS hb n

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem isBounded_atLeast_succ_fiber_encard {S : Set (E × F)}
    (hb : IsBounded S) (k : ℕ) :
    IsBounded {x : E | ((k + 1 : ℕ) : ℕ∞) ≤
      ({y : F | (x, y) ∈ S} : Set F).encard} := by
  refine hb.image_fst.subset fun x hx => ?_
  obtain ⟨f, hf, _⟩ :=
    (le_encard_iff_exists_fin_injective {y : F | (x, y) ∈ S} (k + 1)).mp hx
  exact ⟨(x, f 0), hf 0, rfl⟩

/-- Complementation for bounded subanalytic sets in the base gives subanalytic
strata of prescribed finite fiber cardinality. -/
theorem isSubanalytic_exact_fiber_encard {S : Set (E × F)}
    (hS : IsSubanalytic S) (hb : IsBounded S)
    (hcompl : ∀ T : Set E, IsBounded T → IsSubanalytic T → IsSubanalytic Tᶜ) (k : ℕ) :
    IsSubanalytic {x : E | ({y : F | (x, y) ∈ S} : Set F).encard = k} := by
  let L (n : ℕ) := {x : E | (n : ℕ∞) ≤ ({y : F | (x, y) ∈ S} : Set F).encard}
  have he : {x : E | ({y : F | (x, y) ∈ S} : Set F).encard = k} = L k ∩ (L (k + 1))ᶜ := by
    ext x
    let c := ({y : F | (x, y) ∈ S} : Set F).encard
    change c = k ↔ (k : ℕ∞) ≤ c ∧ ¬ ((k + 1 : ℕ) : ℕ∞) ≤ c
    constructor
    · intro hc
      simp only [hc, ENat.natCast_le_natCast]
      exact ⟨le_rfl, Nat.not_succ_le_self k⟩
    · rintro ⟨hl, hu⟩
      have hc : c < ⊤ := (lt_of_not_ge hu).trans (ENat.natCast_lt_top _)
      have hle : k ≤ c.lift hc := ENat.le_lift_iff.mpr hl
      have hlt : c.lift hc < k + 1 := ENat.lift_lt_iff.mpr (lt_of_not_ge hu)
      have hEq : c.lift hc = k := by omega
      rw [← ENat.natCast_lift c hc, hEq]
  rw [he]
  exact (isSubanalytic_atLeast_fiber_encard hS hb k).inter
    (hcompl (L (k + 1)) (isBounded_atLeast_succ_fiber_encard hb k)
      (isSubanalytic_atLeast_fiber_encard hS hb (k + 1)))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem not_mem_iff_exists_distinct_avoiding_tuple {G : Set F} {y : F} {k : ℕ}
    (hk : G.encard = (k : ℕ∞)) :
    y ∉ G ↔ ∃ v : Fin k → F, Function.Injective v ∧ ∀ i, v i ∈ G ∧ v i ≠ y := by
  have he : (∃ v : Fin k → F, Function.Injective v ∧ ∀ i, v i ∈ G ∧ v i ≠ y) ↔
      (k : ℕ∞) ≤ (G \ {y}).encard := by
    rw [le_encard_iff_exists_fin_injective]
    simp only [mem_sdiff, mem_singleton_iff, and_comm (a := Function.Injective _)]
  rw [he]
  constructor
  · intro hy
    rw [sdiff_singleton_eq_self hy, hk]
  · intro h hy
    have hc : (k : ℕ∞) + 1 ≤ (k : ℕ∞) := calc
      _ ≤ (G \ {y}).encard + 1 := by gcongr
      _ = _ := (encard_sdiff_singleton_add_one hy).trans hk
    rw [← Nat.cast_one, ← Nat.cast_add, ENat.natCast_le_natCast] at hc
    omega

/-- For a bounded subanalytic set with uniformly finite fibers,
complementation reduces to complementation of bounded subanalytic sets in the base.

This is the finite-fiber step in Bierstone–Milman, Lemma 3.9. -/
theorem IsSubanalytic.compl_of_bounded_finite_fibers {S : Set (E × F)}
    (hS : IsSubanalytic S) (hb : IsBounded S) (N : ℕ)
    (hN : ∀ x : E, ({y : F | (x, y) ∈ S} : Set F).encard ≤ (N : ℕ∞))
    (hcompl : ∀ T : Set E, IsBounded T → IsSubanalytic T → IsSubanalytic Tᶜ) :
    IsSubanalytic Sᶜ := by
  let A : Set ((E × F) × F) := {q | (q.1.1, q.2) ∈ S ∧ q.2 ≠ q.1.2}
  have hA : IsSubanalytic A := by
    have hx : AnalyticOnNhd ℝ (fun q : (E × F) × F => q.1.1) univ :=
      analyticOnNhd_fst.comp analyticOnNhd_fst (mapsTo_univ _ _)
    have hy : AnalyticOnNhd ℝ (fun q : (E × F) × F => q.1.2) univ :=
      analyticOnNhd_snd.comp analyticOnNhd_fst (mapsTo_univ _ _)
    exact (hS.preimage (hx.prod analyticOnNhd_snd)).inter
      (isSemianalytic_setOf_eq_finiteDimensional analyticOnNhd_snd hy).compl.isSubanalytic
  have hbA : IsBounded (Prod.snd '' A) := by
    refine hb.image_snd.subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q.1.1, q.2), hq.1, rfl⟩
  intro p
  obtain ⟨U, hU, hpU, -, hbU, hsU⟩ :=
    exists_bounded_semianalytic_nhds_subset isOpen_univ (mem_univ p)
  let C (k : Fin (N + 1)) :=
    {x : E | ({y : F | (x, y) ∈ S} : Set F).encard = (k.val : ℕ∞)}
  let T (k : Fin (N + 1)) := U ∩ Prod.fst ⁻¹' C k
  let M (k : Fin (N + 1)) : Set (E × F) :=
    {q | q ∈ T k ∧ ∃ v : Fin k.val → F, Function.Injective v ∧ ∀ i, (q, v i) ∈ A}
  have hM (k : Fin (N + 1)) : IsSubanalytic (M k) :=
    isSubanalytic_exists_distinct_fiber_tuple_over_bounded_base
      (hsU.isSubanalytic.inter
        ((isSubanalytic_exact_fiber_encard hS hb hcompl k.val).preimage analyticOnNhd_fst))
      (hbU.subset inter_subset_left) hA hbA k.val
  have he : (⋃ k, M k) = Sᶜ ∩ U := by
    ext q
    rw [mem_iUnion]
    constructor
    · rintro ⟨k, ⟨hqU, hqC⟩, hqM⟩
      exact ⟨(not_mem_iff_exists_distinct_avoiding_tuple hqC).mpr hqM, hqU⟩
    · rintro ⟨hqS, hqU⟩
      obtain ⟨_, k, hk, hkN⟩ := encard_le_coe_iff.mp (hN q.1)
      refine ⟨⟨k, Nat.lt_succ_of_le hkN⟩, ⟨hqU, hk⟩, ?_⟩
      exact (not_mem_iff_exists_distinct_avoiding_tuple hk).mp hqS
  exact ((IsSubanalytic.iUnion_finite hM) p).congr_on_open hU hpU
    (by rw [he, inter_assoc, inter_self])

/-- Locally uniform bounds on fiber cardinality suffice for
complementation from bounded subanalytic complementation in the base. -/
theorem IsSubanalytic.compl_of_locally_bounded_finite_fibers {S : Set (E × F)}
    (hS : IsSubanalytic S)
    (hN : ∀ p : E × F, ∃ U ∈ 𝓝 p, ∃ N : ℕ,
      ∀ x : E, ({y : F | (x, y) ∈ S ∩ U} : Set F).encard ≤ (N : ℕ∞))
    (hcompl : ∀ T : Set E, IsBounded T → IsSubanalytic T → IsSubanalytic Tᶜ) :
    IsSubanalytic Sᶜ := by
  intro p
  obtain ⟨U, hU, N, hcount⟩ := hN p
  obtain ⟨V, hVU, hV, hpV⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨W, hW, hpW, hWV, hbW, hsW⟩ := exists_bounded_semianalytic_nhds_subset hV hpV
  have hb : IsBounded (S ∩ W) := hbW.subset inter_subset_right
  have hcount' (x : E) : ({y : F | (x, y) ∈ S ∩ W} : Set F).encard ≤ (N : ℕ∞) := by
    have hsub : {y : F | (x, y) ∈ S ∩ W} ⊆ {y : F | (x, y) ∈ S ∩ U} :=
      fun _ hy => ⟨hy.1, hVU (hWV hy.2)⟩
    exact (encard_le_encard hsub).trans (hcount x)
  have hT := (hS.inter hsW.isSubanalytic).compl_of_bounded_finite_fibers hb N hcount' hcompl
  refine (hT p).congr_on_open hW hpW ?_
  ext q
  simp only [mem_inter_iff, mem_compl_iff]
  tauto

end RealAnalyticGeometry
