/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthOptimalFactors

/-!
# Ye, Section 9.1: Inactive goods at optimal growth

The economic interpretation after Example 9.1 of [ye1997interior] uses
one row shared by all optimal intensities. Averaging the witnesses for
individual rows gives a single intensity whenever positive activity is
possible in every row.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype n]

private theorem growthActivityPositiveOn_of_forall_row [Finite m] [Nonempty m]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {γstar : ℝ} (hlevel : (growthLevelSet A B γstar).Nonempty) (G : Set m)
    (h : ∀ i ∈ G, ∃ y ∈ growthLevelSet A B γstar, 0 < ((B + A) *ᵥ y) i) :
    ∃ y ∈ growthLevelSet A B γstar, ∀ i ∈ G, 0 < ((B + A) *ᵥ y) i := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨u, hu⟩ := hlevel
  have hsel (i : m) : ∃ y ∈ growthLevelSet A B γstar, i ∈ G → 0 < ((B + A) *ᵥ y) i := by
    by_cases hi : i ∈ G
    · obtain ⟨y, hy, hp⟩ := h i hi
      exact ⟨y, hy, fun _ => hp⟩
    · exact ⟨u, hu, fun hm => (hi hm).elim⟩
  choose y hy hpos using hsel
  let M : ℝ := Fintype.card m
  let v : n → ℝ := fun j => (∑ k, y k j) / M
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hs : ∑ j, v j = 1 := by
    simp only [v, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [(hy _).1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hM.ne'
  have hv (j : n) : 0 ≤ v j :=
    div_nonneg (Finset.sum_nonneg fun k _ => (hy k).2.1 j) hM.le
  have hlin (C : Matrix m n ℝ) (i : m) :
      (C *ᵥ v) i = (∑ k, (C *ᵥ y k) i) / M := by
    change (∑ j, C i j * ((∑ k, y k j) / M)) = (∑ k, ∑ j, C i j * y k j) / M
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hslack (i : m) : 0 ≤ ((B - γstar • A) *ᵥ v) i := by
    rw [hlin]
    exact div_nonneg (Finset.sum_nonneg fun k _ => (hy k).2.2 i) hM.le
  refine ⟨v, ⟨hs, hv, hslack⟩, fun i hi => ?_⟩
  rw [hlin]
  apply div_pos _ hM
  refine (hpos i hi).trans_le (Finset.single_le_sum (f := fun k => ((B + A) *ᵥ y k) i)
    (fun k _ => ?_) (Finset.mem_univ i))
  exact Finset.sum_nonneg fun j _ => mul_nonneg (add_nonneg (hB i j) (hA i j)) ((hy k).2.1 j)

/-- If each good is active at some reference intensity, a single normalized
feasible reference intensity attains positive activity in every good. -/
theorem growthPositiveOptimalActivity_iff_forall_row [Finite m] [Nonempty m]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {γstar : ℝ} :
    growthPositiveOptimalActivity A B γstar ↔
      ∀ i, ∃ y ∈ growthLevelSet A B γstar, 0 < ((B + A) *ᵥ y) i := by
  constructor
  · rintro ⟨u, hu, hp⟩ i
    exact ⟨u, hu, hp i⟩
  · intro h
    obtain ⟨u, hu, _⟩ := h (Classical.arbitrary m)
    obtain ⟨v, hv, hpos⟩ :=
      growthActivityPositiveOn_of_forall_row hA hB ⟨u, hu⟩ univ (fun i _ => h i)
    exact ⟨v, hv, fun i => hpos i (mem_univ i)⟩

/-- If a nonnegative lower growth factor has no strictly feasible level,
some good is neither produced nor consumed at every optimal intensity. -/
theorem exists_inactive_growth_good_of_empty_strictLevel [Finite m] [Nonempty m] [Nonempty n]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {γ γstar : ℝ} (hγ : 0 ≤ γ) (hgap : γ < γstar)
    (hn : ¬ (strictGrowthLevelSet A B γ).Nonempty) :
    ∃ i, ∀ y ∈ growthLevelSet A B γstar, (A *ᵥ y) i = 0 ∧ (B *ᵥ y) i = 0 := by
  let _ := Fintype.ofFinite m
  have hnact : ¬ growthPositiveOptimalActivity A B γstar := by
    rintro ⟨y, hy, hπ⟩
    exact hn (lemma_9_1 hA hB hγ hgap hy hπ).1
  have hfail := mt (growthPositiveOptimalActivity_iff_forall_row hA hB).2 hnact
  push Not at hfail
  obtain ⟨i, hi⟩ := hfail
  refine ⟨i, fun y hy => ?_⟩
  have ha : 0 ≤ (A *ᵥ y) i := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hy.2.1 j)
  have hb : 0 ≤ (B *ᵥ y) i := Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hy.2.1 j)
  have hsum := hi y hy
  rw [add_mulVec] at hsum
  change (B *ᵥ y) i + (A *ᵥ y) i ≤ 0 at hsum
  exact ⟨le_antisymm (by linarith only [hsum, hb]) ha,
    le_antisymm (by linarith only [hsum, ha]) hb⟩

/-- A reduced normalized growth level obtained by deleting a set of goods.
The combined input and output for each removed row must vanish. -/
def reducedGrowthLevelSet (A B : Matrix m n ℝ) (I : Set m) (γ : ℝ) : Set (n → ℝ) :=
  {y | (∑ j, y j) = 1 ∧ 0 ≤ y ∧
    (∀ i ∈ I, ((B + A) *ᵥ y) i = 0) ∧ (∀ i ∉ I, 0 ≤ ((B - γ • A) *ᵥ y) i)}

/-- The reduced constraint drops only a redundant net-output inequality
on an inactive row. Hence every reduced feasible intensity is feasible in
the original model with the same growth factor. -/
theorem reducedGrowthLevelSet_eq {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (I : Set m) (γ : ℝ) :
    reducedGrowthLevelSet A B I γ =
      growthLevelSet A B γ ∩ {y | ∀ i ∈ I, ((B + A) *ᵥ y) i = 0} := by
  ext y
  constructor
  · rintro ⟨hs, hy, hI, hrest⟩
    refine ⟨⟨hs, hy, fun i => ?_⟩, hI⟩
    by_cases hi : i ∈ I
    · have ha : 0 ≤ (A *ᵥ y) i := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hy j)
      have hb : 0 ≤ (B *ᵥ y) i := Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hy j)
      have hz := hI i hi
      rw [add_mulVec] at hz
      change (B *ᵥ y) i + (A *ᵥ y) i = 0 at hz
      have hza : (A *ᵥ y) i = 0 := le_antisymm (by linarith only [hz, hb]) ha
      have hzb : (B *ᵥ y) i = 0 := le_antisymm (by linarith only [hz, ha]) hb
      rw [sub_mulVec, smul_mulVec]
      change 0 ≤ (B *ᵥ y) i - γ * (A *ᵥ y) i
      rw [hza, hzb, mul_zero, sub_zero]
    · exact hrest i hi
  · rintro ⟨hy, hI⟩
    exact ⟨hy.1, hy.2.1, hI, fun i _ => hy.2.2 i⟩

/-- Deleting goods inactive at every optimal intensity preserves the
optimal growth factor in the reduced normalized model. -/
theorem reducedGrowthLevelSet_greatest_of_inactive
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {γstar : ℝ} (hstar : IsGreatest (growthFactors A B) γstar) (I : Set m)
    (hI : ∀ i ∈ I, ∀ y ∈ growthLevelSet A B γstar, ((B + A) *ᵥ y) i = 0) :
    IsGreatest {γ | (reducedGrowthLevelSet A B I γ).Nonempty} γstar := by
  constructor
  · obtain ⟨y, hy⟩ := mem_growthFactors_iff_level_nonempty.mp hstar.1
    change (reducedGrowthLevelSet A B I γstar).Nonempty
    rw [reducedGrowthLevelSet_eq hA hB]
    exact ⟨y, hy, fun i hi => hI i hi y hy⟩
  · rintro γ ⟨y, hy⟩
    rw [reducedGrowthLevelSet_eq hA hB] at hy
    exact hstar.2 (mem_growthFactors_iff_level_nonempty.mpr ⟨y, hy.1⟩)


/-- The goods inactive at every normalized optimal intensity. -/
def growthInactiveGoods (A B : Matrix m n ℝ) (γstar : ℝ) : Set m :=
  {i | ∀ y ∈ growthLevelSet A B γstar, ((B + A) *ᵥ y) i = 0}

/-- The processes that use and produce none of the removed goods. -/
def growthRetainedProcesses (A B : Matrix m n ℝ) (I : Set m) : Set n :=
  {j | ∀ i ∈ I, B i j + A i j = 0}

/-- Upon removing all goods inactive at the optimum, and all processes
incident to those goods, each reduced level below the optimal factor has
strictly positive retained intensities and strictly positive retained
output slacks. -/
theorem reducedGrowthLevelSet_strict_below_optimum [Finite m] [Nonempty m]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {γ γstar : ℝ} (hstar : IsGreatest (growthFactors A B) γstar) (hγ : γ < γstar) :
    let I := growthInactiveGoods A B γstar
    let J := growthRetainedProcesses A B I
    ∃ y ∈ reducedGrowthLevelSet A B I γ,
      (∀ j ∈ J, 0 < y j) ∧ (∀ i ∉ I, 0 < ((B - γ • A) *ᵥ y) i) := by
  classical
  let I := growthInactiveGoods A B γstar
  let J := growthRetainedProcesses A B I
  let F := B - γ • A
  have hlevel := mem_growthFactors_iff_level_nonempty.mp hstar.1
  have hrow (i : m) (hi : i ∈ Iᶜ) :
      ∃ y ∈ growthLevelSet A B γstar, 0 < ((B + A) *ᵥ y) i := by
    change ¬ ∀ y ∈ growthLevelSet A B γstar, ((B + A) *ᵥ y) i = 0 at hi
    push Not at hi
    obtain ⟨u, hu, hne⟩ := hi
    refine ⟨u, hu, lt_of_le_of_ne ?_ hne.symm⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (add_nonneg (hB i j) (hA i j)) (hu.2.1 j)
  obtain ⟨v, hv, hvπ⟩ := growthActivityPositiveOn_of_forall_row hA hB hlevel Iᶜ hrow
  have hvJ (j : n) (hj : 0 < v j) : j ∈ J := by
    intro i hi
    have hle : (B i j + A i j) * v j ≤ ((B + A) *ᵥ v) i :=
      Finset.single_le_sum
        (f := fun k => (B i k + A i k) * v k)
        (fun k _ => mul_nonneg (add_nonneg (hB i k) (hA i k)) (hv.2.1 k)) (Finset.mem_univ j)
    have he := le_antisymm (hle.trans_eq (hi v hv))
      (mul_nonneg (add_nonneg (hB i j) (hA i j)) (hv.2.1 j))
    exact (mul_eq_zero.mp he).resolve_right hj.ne'
  let C := Finset.univ.filter (fun j : n => j ∈ J)
  have hC : C.Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < v j := by
      by_contra! hn
      have he (j : n) : v j = 0 := le_antisymm (hn j) (hv.2.1 j)
      have hsum := hv.1
      simp only [he, Finset.sum_const_zero, zero_ne_one] at hsum
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvJ j hj⟩⟩
  let w : n → ℝ := fun j => if j ∈ J then (C.card : ℝ)⁻¹ else 0
  have hcard : 0 < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have hw (j : n) : 0 ≤ w j := by dsimp only [w]; split_ifs <;> positivity
  have hwpos (j : n) (hj : j ∈ J) : 0 < w j := by
    simp only [w, ite_eq_left hj]
    exact inv_pos.mpr hcard
  have hwSum : ∑ j, w j = 1 := by
    rw [show (∑ j, w j) = ∑ _j ∈ C, (C.card : ℝ)⁻¹ from (Finset.sum_filter ..).symm]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  have hwI (i : m) (hi : i ∈ I) : ((B + A) *ᵥ w) i = 0 := by
    change (∑ j, (B i j + A i j) * w j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ J
    · have he : B i j + A i j = 0 := hj i hi
      rw [he, zero_mul]
    · simp only [w, ite_eq_right hj, mul_zero]
  have hvF (i : m) (hi : i ∉ I) : 0 < (F *ᵥ v) i := by
    have hf := hv.2.2 i
    have hp := hvπ i hi
    have hA0 : 0 ≤ (A *ᵥ v) i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hv.2.1 j)
    rw [add_mulVec] at hp
    rw [sub_mulVec, smul_mulVec] at hf
    change 0 ≤ (B *ᵥ v) i - γstar * (A *ᵥ v) i at hf
    change 0 < (B *ᵥ v) i + (A *ᵥ v) i at hp
    dsimp only [F]
    rw [sub_mulVec, smul_mulVec]
    change 0 < (B *ᵥ v) i - γ * (A *ᵥ v) i
    rcases hA0.eq_or_lt with hz | hz
    · simpa only [← hz, mul_zero, sub_zero, add_zero] using hp
    · have h := mul_pos (sub_pos.mpr hγ) hz
      linarith only [h, hf]
  let L (t : ℝ) := (1 - t) • v + t • w
  let S : Set ℝ := {t | ∀ i ∉ I, 0 < (F *ᵥ L t) i}
  have hCts (i : m) : Continuous (fun t : ℝ => (F *ᵥ L t) i) := by
    unfold L mulVec dotProduct
    fun_prop
  have hOpen : IsOpen S := by
    unfold S
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    by_cases hi : i ∈ I
    · simpa only [hi, not_true_eq_false, false_implies, Set.ofPred_true] using
        (isOpen_univ : IsOpen (univ : Set ℝ))
    · simpa only [hi, not_false_eq_true, true_implies] using
        isOpen_lt continuous_const (hCts i)
  have hzero : 0 ∈ S := by
    change ∀ i ∉ I, 0 < (F *ᵥ L 0) i
    simpa only [L, sub_zero, one_smul, zero_smul, add_zero] using hvF
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOpen 0 hzero
  let t := min (r / 2) (1 / 2)
  have ht : 0 < t := lt_min (half_pos hr) (by norm_num)
  have h₁t : 0 ≤ 1 - t := sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num))
  have htball : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hslack (i : m) (hi : i ∉ I) : 0 < (F *ᵥ L t) i := hball htball i hi
  have hs : ∑ j, L t j = 1 := by
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hv.1, hwSum, mul_one, sub_add_cancel]
  have hnonneg (j : n) : 0 ≤ L t j :=
    add_nonneg (mul_nonneg h₁t (hv.2.1 j)) (mul_nonneg ht.le (hw j))
  have hvanish (i : m) (hi : i ∈ I) : ((B + A) *ᵥ L t) i = 0 := by
    dsimp only [L]
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hi v hv, hwI i hi, mul_zero, add_zero]
  refine ⟨L t, ⟨hs, hnonneg, hvanish, fun i hi => (hslack i hi).le⟩, ?_, hslack⟩
  exact fun j hj => add_pos_of_nonneg_of_pos (mul_nonneg h₁t (hv.2.1 j))
    (mul_pos ht (hwpos j hj))

end Ye
