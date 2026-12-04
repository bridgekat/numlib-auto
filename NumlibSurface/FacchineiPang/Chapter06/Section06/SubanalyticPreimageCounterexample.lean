/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Baire.Lemmas
import Numlib.Analysis.Analytic.SubanalyticComponents

/-!
# A counterexample to the inverse-image assertion in §6.6
-/

open Filter RealAnalyticGeometry Set Topology

namespace FacchineiPang.Chapter06

private theorem isSemianalytic_singleton_real (x : ℝ) : IsSemianalytic ({x} : Set ℝ) := by
  convert isSemianalytic_setOf_eq (analyticOnNhd_id (s := (univ : Set ℝ)))
    (analyticOnNhd_const (v := x)) using 1
  ext y
  exact mem_singleton_iff

private theorem isSemianalytic_range_intCast :
    IsSemianalytic (range ((↑) : ℤ → ℝ)) := by
  let T := range ((↑) : ℤ → ℝ)
  have hd : IsDiscrete T :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isDiscrete_range
  apply IsSemianalytic.of_locally_eq
  intro x
  by_cases hx : x ∈ T
  · obtain ⟨U, hU, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd x hx
    have hxU : x ∈ U := (he.symm ▸ mem_singleton x : x ∈ U ∩ T).1
    refine ⟨U, hU, hxU, {x}, isSemianalytic_singleton_real x, ?_⟩
    rw [inter_comm T U, he, singleton_inter_of_mem hxU]
  · refine ⟨Tᶜ, Real.isOpen_compl_range_intCast, hx, ∅, isSemianalytic_empty, ?_⟩
    change T ∩ Tᶜ = ∅ ∩ Tᶜ
    simp

private theorem isSemianalytic_graph_inv :
    IsSemianalytic ((univ : Set ℝ).graphOn fun x => x⁻¹) := by
  have hH : IsSemianalytic {z : ℝ × ℝ | z.1 * z.2 = 1} :=
    isSemianalytic_setOf_eq (analyticOnNhd_fst.mul analyticOnNhd_snd) analyticOnNhd_const
  have hZ : IsSemianalytic (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)) :=
    (isSemianalytic_singleton_real 0).prod (isSemianalytic_singleton_real 0)
  convert hH.union hZ using 1
  ext z
  rcases z with ⟨x, y⟩
  simp only [mem_graphOn, mem_univ, true_and, mem_union, mem_ofPred_eq, mem_prod,
    mem_singleton_iff]
  by_cases hx : x = 0
  · subst x
    simp [eq_comm]
  · rw [or_iff_left (fun h => hx h.1)]
    exact ⟨fun h => h ▸ mul_inv_cancel₀ hx, fun h =>
      (mul_left_cancel₀ hx ((mul_inv_cancel₀ hx).trans h.symm))⟩

private theorem not_isSubanalyticAt_preimage_inv_int :
    ¬ IsSubanalyticAt ((fun x : ℝ => x⁻¹) ⁻¹' range ((↑) : ℤ → ℝ)) 0 := by
  let T := (fun x : ℝ => x⁻¹) ⁻¹' range ((↑) : ℤ → ℝ)
  intro hT
  have hc : T.Countable := (countable_range ((↑) : ℤ → ℝ)).preimage inv_injective
  have hUnion : (⋃ x ∈ T, ({x} : Set ℝ)) = T := by
    ext x
    simp
  have hEmpty : interior T = ∅ := by
    rw [← hUnion]
    exact interior_biUnion_of_isClosed (fun _ _ => isClosed_singleton) hc
      (fun y _ => isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton y))
  obtain ⟨U, hU, h0U, C, hC, he⟩ := hT.hasFinitePreconnectedCoverAt
  have hFinite : (T ∩ U).Finite := by
    rw [he]
    apply C.finite_toSet.biUnion
    intro V hV
    have hsub : V ⊆ T :=
      (he.symm ▸ subset_iUnion₂_of_subset V hV subset_rfl).trans inter_subset_left
    have hpc := (hC V hV).ordConnected
    have hlt {x y : ℝ} (hx : x ∈ V) (hy : y ∈ V) (hlt : x < y) : False := by
      have hi : Ioo x y ⊆ interior T :=
        interior_maximal (Ioo_subset_Icc_self.trans ((hpc.out hx hy).trans hsub)) isOpen_Ioo
      obtain ⟨z, hz⟩ := nonempty_Ioo.mpr hlt
      have hzT := hi hz
      rwa [hEmpty] at hzT
    exact (show V.Subsingleton from fun x hx y hy =>
      le_antisymm (le_of_not_gt (hlt hy hx)) (le_of_not_gt (hlt hx hy))).finite
  let a (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have haT (n : ℕ) : a n ∈ T := by
    change (((n : ℝ) + 1)⁻¹)⁻¹ ∈ range ((↑) : ℤ → ℝ)
    rw [inv_inv]
    exact ⟨(n : ℤ) + 1, by simp⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually (hU.mem_nhds h0U))
  let b (n : ℕ) := a (N + n)
  have hb : Function.Injective b := by
    intro i j hij
    have heq : ((N + i : ℕ) : ℝ) + 1 = ((N + j : ℕ) : ℝ) + 1 := inv_injective hij
    exact Nat.add_left_cancel (Nat.cast_injective (add_right_cancel heq))
  have hbTU : range b ⊆ T ∩ U := by
    rintro _ ⟨n, rfl⟩
    exact ⟨haT (N + n), hN (N + n) (Nat.le_add_right _ _)⟩
  exact (infinite_range_of_injective hb) (hFinite.subset hbTU)

/-- The ambient inverse-image assertion in §6.6(p4) fails for a reciprocal map.
Its graph and the integer target are semianalytic. The preimage accumulates
at zero through infinitely many isolated points. -/
theorem property_6_6_p4_counterexample :
    ∃ (f : ℝ → ℝ) (S : Set ℝ), IsSubanalytic ((univ : Set ℝ).graphOn f) ∧
      IsSubanalytic S ∧ 0 ∈ f ⁻¹' S ∧ ¬ IsSubanalyticAt (f ⁻¹' S) 0 :=
  ⟨fun x => x⁻¹, range ((↑) : ℤ → ℝ), isSemianalytic_graph_inv.isSubanalytic,
    isSemianalytic_range_intCast.isSubanalytic, ⟨0, by simp⟩,
    not_isSubanalyticAt_preimage_inv_int⟩

end FacchineiPang.Chapter06
