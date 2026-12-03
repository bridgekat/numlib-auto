/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Connected.Basic

/-!
# Carathéodory's bound for preconnected generators
-/

open Module Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_tied_max_barycentric_ratio {ι : Type*} [Finite ι] [Nontrivial ι]
    (b : AffineBasis ι ℝ E) {S : Set E} (hS : IsPreconnected S) (hb : ∀ i, b i ∈ S)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ z ∈ S, ∃ i j, i ≠ j ∧ (∀ k, b.coord k z / w k ≤ b.coord i z / w i) ∧
      b.coord j z / w j = b.coord i z / w i := by
  classical
  let := Fintype.ofFinite ι
  let score (i : ι) (x : E) := b.coord i x / w i
  have hs (i : ι) : Continuous (score i) :=
    (b.coord i).continuous_of_finiteDimensional.div_const _
  let U (i : ι) : Set E := ⋂ j : {j : ι // j ≠ i}, {z | score j z < score i z}
  have hU (i : ι) : IsOpen (U i) := isOpen_iInter_of_finite fun j => isOpen_lt (hs j) (hs i)
  have hmem (i : ι) : b i ∈ U i := by
    apply mem_iInter.mpr
    intro j
    exact (by simpa only [mem_ofPred_eq, score, b.coord_apply_ne j.2, b.coord_apply_eq, zero_div]
      using one_div_pos.mpr (hw i))
  have hdis (i j : ι) (hij : i ≠ j) : Disjoint (U i) (U j) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    have h₁ : score j z < score i z := mem_iInter.mp hz ⟨j, hij.symm⟩
    have h₂ : score i z < score j z := mem_iInter.mp hz' ⟨i, hij⟩
    exact h₁.not_ge h₂.le
  by_contra! hn
  have hcover : S ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => score i z)
      Finset.univ_nonempty
    have hmax (j : ι) : score j z ≤ score i z := hi j (Finset.mem_univ j)
    refine mem_iUnion.mpr ⟨i, mem_iInter.mpr fun j => ?_⟩
    exact (hmax j).lt_of_ne (hn z hz i j j.2.symm hmax)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let V := ⋃ j : {j : ι // j ≠ i}, U j
  have hV : IsOpen V := isOpen_iUnion fun j => hU j
  have hUV : Disjoint (U i) V := disjoint_left.mpr fun z hz hz' => by
    obtain ⟨j, hz'⟩ := mem_iUnion.mp hz'
    exact disjoint_left.mp (hdis i j j.2.symm) hz hz'
  have hcover' : S ⊆ U i ∪ V := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hz)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  have hleft := hS.subset_left_of_subset_union (hU i) hV hUV hcover' ⟨b i, hb i, hmem i⟩
  exact disjoint_left.mp (hdis i j hij) (hleft (hb j)) (hmem j)

/-- In positive dimension a point of the convex hull of a preconnected set
is a convex combination of at most `finrank` points of the set. -/
theorem exists_finset_card_le_finrank_of_mem_convexHull_of_isPreconnected
    {S : Set E} (hS : IsPreconnected S) {x : E} (hx : x ∈ convexHull ℝ S)
    (hpos : 0 < Module.finrank ℝ E) :
    ∃ t : Finset E, (t : Set E) ⊆ S ∧ t.card ≤ Module.finrank ℝ E ∧ x ∈ convexHull ℝ ↑t := by
  classical
  obtain ⟨ι, hι, a, w, ha, hai, hw, hsum, hxsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let t₀ := Finset.univ.image a
  by_cases hcard : Fintype.card ι ≤ Module.finrank ℝ E
  · refine ⟨t₀, ?_, Finset.card_image_le.trans (by simpa using hcard), ?_⟩
    · simpa [t₀] using ha
    · exact mem_convexHull_of_exists_fintype w a (fun i => (hw i).le) hsum
        (fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)) hxsum
  have hι' : 1 < Fintype.card ι := by omega
  let := Fintype.one_lt_card_iff_nontrivial.mp hι'
  have hspan := hai.finrank_vectorSpan_add_one
  have hrank : Module.finrank ℝ (vectorSpan ℝ (range a)) = Module.finrank ℝ E := by
    have hle := Submodule.finrank_le (vectorSpan ℝ (range a))
    omega
  have htop : affineSpan ℝ (range a) = ⊤ := by
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty ?_).mp
    · rw [direction_affineSpan]
      exact Submodule.eq_top_of_finrank_eq hrank
    · exact (range_nonempty a).mono (subset_affineSpan ℝ _)
  let b : AffineBasis ι ℝ E := ⟨a, hai, htop⟩
  obtain ⟨z, hz, i, j, hij, hmax, htie⟩ := exists_tied_max_barycentric_ratio b hS
    (fun j => ha (mem_range_self j)) w hw
  have himax : 0 < b.coord i z / w i := by
    by_contra! hn
    have hnonpos (j : ι) : b.coord j z ≤ 0 := by
      have h := (hmax j).trans hn
      simpa only [zero_mul] using (div_le_iff₀ (hw j)).mp h
    have h : ∑ j, b.coord j z ≤ 0 := Finset.sum_nonpos fun j _ => hnonpos j
    rw [b.sum_coord_apply_eq_one] at h
    norm_num at h
  have hzi : 0 < b.coord i z := (div_pos_iff_of_pos_right (hw i)).mp himax
  let τ := w i / b.coord i z
  have hτ : 0 < τ := div_pos (hw i) hzi
  let r (k : ι) := w k - τ * b.coord k z
  have hri : r i = 0 := by simp [r, τ, div_mul_cancel₀ _ hzi.ne']
  have heq (k : ι) : τ * b.coord k z ≤ w k := by
    have he := (div_le_div_iff₀ (hw k) (hw i)).mp (hmax k)
    dsimp only [τ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hzi, mul_comm (w i)]
    simpa only [mul_comm (w k)] using he
  have hr (k : ι) : 0 ≤ r k := sub_nonneg.mpr (heq k)
  have hrj : r j = 0 := by
    have he := (div_eq_div_iff (hw j).ne' (hw i).ne').mp htie
    dsimp only [r, τ]
    rw [div_mul_eq_mul_div, sub_eq_zero, eq_div_iff hzi.ne', mul_comm (w i)]
    simpa only [mul_comm (w j)] using he.symm
  let J := (Finset.univ.erase i).erase j
  have hJ {k : ι} : k ∉ J → r k = 0 := by
    simp only [J, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not]
    exact fun hk => hk.elim (fun hk => hk ▸ hrj) (fun hk => hk ▸ hri)
  have hweights : ∑ k ∈ J, r k = 1 - τ := by
    rw [Finset.sum_subset (Finset.subset_univ J) (fun _ _ hk => hJ hk), Finset.sum_sub_distrib,
      hsum, ← Finset.mul_sum, b.sum_coord_apply_eq_one, mul_one]
  have hcomb : τ • z + ∑ k ∈ J, r k • a k = x := by
    rw [Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by rw [hJ hk, zero_smul])]
    have hcoords : ∑ k, b.coord k z • a k = z := b.linear_combination_coord_eq_self z
    simp only [r, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hxsum, hcoords]
    abel
  let T := insert z (J.image a)
  have hJcard : J.card = Fintype.card ι - 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    · omega
    · simp [hij.symm]
  have hcardT : T.card ≤ Module.finrank ℝ E := by
    have hc : T.card ≤ J.card + 1 := (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1)
    omega
  refine ⟨T, ?_, hcardT, ?_⟩
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_insert] at hy
    exact hy.elim (fun he => he ▸ hz) (fun hy => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact ha (mem_range_self k))
  · let weights : Option J → ℝ := fun j => j.elim τ (fun k => r k)
    let points : Option J → E := fun j => j.elim z (fun k => a k)
    refine mem_convexHull_of_exists_fintype weights points ?_ ?_ ?_ ?_
    · rintro (_ | k)
      · exact hτ.le
      · exact hr k
    · rw [Fintype.sum_option]
      change τ + ∑ k : J, r k = 1
      rw [Finset.sum_coe_sort J r, hweights]
      ring
    · rintro (_ | k)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ k.2)
    · rw [Fintype.sum_option]
      change τ • z + ∑ k : J, r k • a k = x
      rw [Finset.sum_coe_sort J (fun k => r k • a k)]
      exact hcomb
