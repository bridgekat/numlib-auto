/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticGraphOperations
import Numlib.Analysis.Analytic.ThinRealImage
import Numlib.Topology.Connected.FiniteCoverBound

/-!
# Cardinality and interior of scalar fibers of subanalytic sets
-/

open Bornology Set

namespace RealAnalyticGeometry

/-- For a bounded subanalytic planar set, the locus of scalar fibers
with at least the prescribed positive number of points is subanalytic. -/
theorem isSubanalytic_atLeast_scalar_fiber_cardinality {S : Set (ℝ × ℝ)}
    (hS : IsSubanalytic S) (hb : IsBounded S) (n : ℕ) :
    IsSubanalytic {x : ℝ | ∃ y : Fin (n + 1) → ℝ, Function.Injective y ∧
      ∀ i, (x, y i) ∈ S} := by
  classical
  let P (i : Fin (n + 1)) : (ℝ × (Fin (n + 1) → ℝ)) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ _ _))
  let B : Set (ℝ × (Fin (n + 1) → ℝ)) :=
    {z | Function.Injective z.2 ∧ ∀ i, (z.1, z.2 i) ∈ S}
  let C (ij : Fin (n + 1) × Fin (n + 1)) : Set (ℝ × (Fin (n + 1) → ℝ)) :=
    if ij.1 = ij.2 then univ else {z | z.2 ij.1 = z.2 ij.2}ᶜ
  have hC (ij : Fin (n + 1) × Fin (n + 1)) : IsSemianalytic (C ij) := by
    let ℓ (i : Fin (n + 1)) : (ℝ × (Fin (n + 1) → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ _ _)
    unfold C
    split_ifs
    · simpa using isSemianalytic_setOf_eq
        (analyticOnNhd_const (v := (0 : ℝ)) (s := univ))
        (analyticOnNhd_const (v := (0 : ℝ)))
    · exact (isSemianalytic_setOf_eq ((ℓ ij.1).analyticOnNhd univ)
        ((ℓ ij.2).analyticOnNhd univ)).compl
  have hB : IsSubanalytic B := by
    have he : B = (⋂ ij, C ij) ∩ ⋂ i, (P i) ⁻¹' S := by
      ext z
      simp only [B, mem_ofPred_eq, mem_inter_iff, mem_iInter]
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
    exact (IsSemianalytic.iInter_finite hC).isSubanalytic.inter
      (IsSubanalytic.iInter_finite fun i => hS.preimage ((P i).analyticOnNhd univ))
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbB : IsBounded B := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max M 0, fun z hz => ?_⟩
    have hz₀ : ‖(z.1, z.2 0)‖ ≤ M := hM _ (hz.2 0)
    rw [Prod.norm_def, max_le_iff]
    refine ⟨(norm_fst_le (z.1, z.2 0)).trans (hz₀.trans (le_max_left _ _)),
      (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i => ?_⟩
    exact (norm_snd_le (z.1, z.2 i)).trans ((hM _ (hz.2 i)).trans (le_max_left _ _))
  have he : Prod.fst '' B = {x : ℝ | ∃ y : Fin (n + 1) → ℝ,
      Function.Injective y ∧ ∀ i, (x, y i) ∈ S} := by
    ext x
    constructor
    · rintro ⟨⟨_, y⟩, hy, rfl⟩
      exact ⟨y, hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨(x, y), hy, rfl⟩
  exact he ▸ hB.image_fst_of_isCompact_closure hbB.isCompact_closure

/-- A real set with nonempty interior contains arbitrarily large finite
tuples of distinct points. -/
theorem exists_injective_fin_mem_of_nonempty_interior {S : Set ℝ}
    (hS : (interior S).Nonempty) (n : ℕ) :
    ∃ f : Fin (n + 1) → ℝ, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hxy, hy⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx))
  let f (i : Fin (n + 1)) := x + ((i.val : ℝ) + 1) * ((y - x) / (n + 1 : ℕ))
  have hn₀ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hh : 0 < (y - x) / (n + 1 : ℕ) := div_pos (sub_pos.mpr hxy) hn₀
  refine ⟨f, ?_, fun i => hy ⟨?_, ?_⟩⟩
  · intro i j he
    have he' : (i.val : ℝ) = j.val := by
      have h := mul_right_cancel₀ hh.ne' (add_left_cancel he)
      exact add_right_cancel h
    exact Fin.ext (by exact_mod_cast he')
  · exact lt_add_of_pos_right _ (mul_pos (by positivity) hh)
  · have hi : (i.val : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
    calc
      f i ≤ x + ((n + 1 : ℕ) : ℝ) * ((y - x) / (n + 1 : ℕ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hi hh.le) _
      _ = y := by rw [mul_comm, div_mul_cancel₀ _ hn₀.ne', add_sub_cancel]

/-- With a bound on the number of preconnected pieces, having more
distinct points than that bound forces nonempty interior in a real fiber. -/
theorem _root_.Set.HasPreconnectedCoverOfCardLE.interior_nonempty_of_injective_fin
    {S : Set ℝ} {n : ℕ} (hS : S.HasPreconnectedCoverOfCardLE n)
    {f : Fin (n + 1) → ℝ} (hf : Function.Injective f) (hm : ∀ i, f i ∈ S) :
    (interior S).Nonempty := by
  classical
  obtain ⟨C, hCn, hC, he⟩ := hS
  have hmem (i : Fin (n + 1)) : ∃ c : C, f i ∈ c.val := by
    obtain ⟨c, hc, hfc⟩ := mem_iUnion₂.mp (he ▸ hm i)
    exact ⟨⟨c, hc⟩, hfc⟩
  choose g hg using hmem
  have hN : ¬ Function.Injective g := by
    intro hg'
    have h := Fintype.card_le_of_injective g hg'
    simp only [Fintype.card_fin, Fintype.card_coe] at h
    omega
  obtain ⟨i, j, heij, hij⟩ := Function.not_injective_iff.mp hN
  have hCsub : (g i).val ⊆ S := by
    rw [he]
    exact subset_iUnion₂_of_subset _ (g i).property subset_rfl
  have hpc := hC (g i).val (g i).property
  have h2 : f j ∈ (g i).val := heij.symm ▸ hg j
  rcases lt_or_gt_of_ne (fun h => hij (hf h)) with hlt | hlt
  · have h := hpc.ordConnected.out (hg i) h2
    have hI : Ioo (f i) (f j) ⊆ interior S :=
      interior_maximal (Ioo_subset_Icc_self.trans (h.trans hCsub)) isOpen_Ioo
    exact (nonempty_Ioo.mpr hlt).mono hI
  · have h := hpc.ordConnected.out h2 (hg i)
    have hI : Ioo (f j) (f i) ⊆ interior S :=
      interior_maximal (Ioo_subset_Icc_self.trans (h.trans hCsub)) isOpen_Ioo
    exact (nonempty_Ioo.mpr hlt).mono hI

/-- Under a uniform bound on the number of preconnected pieces in each
scalar fiber, the locus of fibers with nonempty interior is semianalytic. -/
theorem isSemianalytic_scalar_fiber_nonempty_interior_of_uniform_covers
    {S : Set (ℝ × ℝ)} (hS : IsSubanalytic S) (hb : IsBounded S) {n : ℕ}
    (hN : ∀ x : ℝ, ((fun y : ℝ => (x, y)) ⁻¹' S).HasPreconnectedCoverOfCardLE n) :
    IsSemianalytic {x : ℝ | (interior ((fun y : ℝ => (x, y)) ⁻¹' S)).Nonempty} := by
  have he : {x : ℝ | (interior ((fun y : ℝ => (x, y)) ⁻¹' S)).Nonempty} =
      {x : ℝ | ∃ y : Fin (n + 1) → ℝ, Function.Injective y ∧ ∀ i, (x, y i) ∈ S} := by
    ext x
    exact ⟨fun h => exists_injective_fin_mem_of_nonempty_interior h n,
      fun ⟨_, hf, hm⟩ => (hN x).interior_nonempty_of_injective_fin hf hm⟩
  exact he.symm ▸ (isSubanalytic_atLeast_scalar_fiber_cardinality hS hb n).isSemianalytic_real

end RealAnalyticGeometry
