/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthProgress

/-!
# Ye, Section 9.1: Attainment of the primal von Neumann growth factor

Normalizing nonzero intensities gives the section in Equation (9.1) of
[ye1997interior]. Under Assumption 9.1 the column-sum ratios give a finite
upper bound. The normalized feasible pairs at nonnegative factors then
lie in a compact set.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- The homogeneous and normalized growth models give the same factors. -/
theorem mem_growthFactors_iff_level_nonempty {A B : Matrix m n ℝ} {γ : ℝ} :
    γ ∈ growthFactors A B ↔ (growthLevelSet A B γ).Nonempty := by
  constructor
  · rintro ⟨y, hne, hy, hs⟩
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    let t : ℝ := ∑ j, y j
    have ht : 0 < t :=
      (lt_of_le_of_ne (hy j) hj.symm).trans_le
        (Finset.single_le_sum (fun k _ => hy k) (Finset.mem_univ j))
    refine ⟨t⁻¹ • y, ?_, fun j => mul_nonneg (inv_nonneg.mpr ht.le) (hy j), fun i => ?_⟩
    · change ∑ j, t⁻¹ * y j = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ ht.ne'
    · rw [mulVec_smul]
      exact mul_nonneg (inv_nonneg.mpr ht.le) (hs i)
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_, hy.2.1, hy.2.2⟩
    intro he
    simpa only [he, Pi.zero_apply, Finset.sum_const_zero, zero_ne_one] using hy.1

/-- The maximum column-sum ratio bounding the feasible growth factors under
Assumption 9.1 of [ye1997interior]. -/
noncomputable def growthFactorUpperBound [Nonempty n] (A B : Matrix m n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => (∑ i, B i j) / ∑ i, A i j)

omit [Fintype n] in
private theorem growth_inputColumnSum_pos {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A) (j : n) :
    0 < ∑ i, A i j := by
  obtain ⟨i, hi⟩ := hcol j
  exact (lt_of_le_of_ne (hA i j) hi.symm).trans_le
    (Finset.single_le_sum (fun k _ => hA k j) (Finset.mem_univ i))

/-- Assumption 9.1 bounds every feasible factor by the largest ratio of
the total output and total input of a single process. -/
theorem growthFactor_le_upperBound [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A) {γ : ℝ}
    (hγ : γ ∈ growthFactors A B) : γ ≤ growthFactorUpperBound A B := by
  obtain ⟨y, hne, hy, hs⟩ := hγ
  let U := growthFactorUpperBound A B
  let a (j : n) := ∑ i, A i j
  let b (j : n) := ∑ i, B i j
  have ha (j : n) : 0 < a j := growth_inputColumnSum_pos hA hcol j
  have hU (j : n) : b j ≤ U * a j :=
    (div_le_iff₀ (ha j)).1 (Finset.le_sup' (f := fun j => b j / a j) (Finset.mem_univ j))
  have hsum : 0 ≤ ∑ j, (b j - γ * a j) * y j := by
    calc
      0 ≤ ∑ i, ((B - γ • A) *ᵥ y) i := Finset.sum_nonneg fun i _ => hs i
      _ = _ := by
        change (∑ i, ∑ j, (B - γ • A) i j * y j) = _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          b, a, Finset.sum_sub_distrib, Finset.mul_sum]
  by_contra! hgt
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  have hneg (l : n) : b l - γ * a l < 0 :=
    sub_neg.mpr ((hU l).trans_lt (mul_lt_mul_of_pos_right hgt (ha l)))
  have hlt : (∑ l, (b l - γ * a l) * y l) < 0 :=
    Finset.sum_neg' (fun l _ => mul_nonpos_of_nonpos_of_nonneg (hneg l).le (hy l))
      ⟨j, Finset.mem_univ j, mul_neg_of_neg_of_pos (hneg j) (lt_of_le_of_ne (hy j) hj.symm)⟩
  exact hlt.not_ge hsum

/-- Under Assumption 9.1, the growth model has an attained maximum, with
a nonnegative factor and a normalized feasible intensity. -/
theorem growthFactor_greatest_exists [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : growthNoZeroInputColumn A) :
    ∃ γstar, IsGreatest (growthFactors A B) γstar ∧
      0 ≤ γstar ∧ γstar ≤ growthFactorUpperBound A B ∧ (growthLevelSet A B γstar).Nonempty := by
  let U := growthFactorUpperBound A B
  let K : Set (ℝ × (n → ℝ)) := {p | p.1 ∈ Icc 0 U ∧ p.2 ∈ growthLevelSet A B p.1}
  let u := growthUniformIntensity n
  have hu : ∀ j, 0 ≤ u j := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hsum : ∑ j, u j = 1 := by
    simp only [u, growthUniformIntensity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have huz : u ∈ growthLevelSet A B 0 := by
    refine ⟨hsum, hu, fun i => ?_⟩
    simp only [zero_smul, sub_zero, mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hu j)
  have hzero : 0 ∈ growthFactors A B := mem_growthFactors_iff_level_nonempty.mpr ⟨u, huz⟩
  have hU : 0 ≤ U := growthFactor_le_upperBound hA hcol hzero
  have hK₀ : (0, u) ∈ K := ⟨⟨le_rfl, hU⟩, huz⟩
  have hc (i : m) : Continuous (fun p : ℝ × (n → ℝ) => ((B - p.1 • A) *ᵥ p.2) i) := by
    unfold mulVec dotProduct
    fun_prop
  have h₁ : IsClosed {p : ℝ × (n → ℝ) | p.1 ∈ Icc 0 U} :=
    isClosed_Icc.preimage continuous_fst
  have h₂ : IsClosed {p : ℝ × (n → ℝ) | (∑ j, p.2 j) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h₃ : IsClosed {p : ℝ × (n → ℝ) | 0 ≤ p.2} :=
    isClosed_le continuous_const continuous_snd
  have h₄ : IsClosed {p : ℝ × (n → ℝ) | ∀ i, 0 ≤ ((B - p.1 • A) *ᵥ p.2) i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hc i)
  have hclosed : IsClosed K := h₁.inter (h₂.inter (h₃.inter h₄))
  have hK : IsCompact K := by
    have hb : IsCompact (Icc 0 U ×ˢ Icc (0 : n → ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    apply hb.of_isClosed_subset hclosed
    intro p hp
    refine ⟨hp.1, hp.2.2.1, fun j => ?_⟩
    exact (Finset.single_le_sum (fun k _ => hp.2.2.1 k) (Finset.mem_univ j)).trans_eq hp.2.1
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨(0, u), hK₀⟩ continuous_fst.continuousOn
  refine ⟨p.1, ⟨mem_growthFactors_iff_level_nonempty.mpr ⟨p.2, hp.2⟩, ?_⟩, hp.1.1, hp.1.2,
    ⟨p.2, hp.2⟩⟩
  intro γ hγ
  by_cases hn : 0 ≤ γ
  · obtain ⟨y, hy⟩ := mem_growthFactors_iff_level_nonempty.mp hγ
    exact hmax (show (γ, y) ∈ K from ⟨⟨hn, growthFactor_le_upperBound hA hcol hγ⟩, hy⟩)
  · exact (le_of_not_ge hn).trans hp.1.1


omit [Fintype n] in
/-- Under Assumption 9.2 the feasible dual growth factors are positive. -/
theorem growthDualFactor_pos {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hrow : growthNoZeroOutputRow B) {η : ℝ} (hη : η ∈ dualGrowthFactors A B) : 0 < η := by
  obtain ⟨x, hne, hx, hz⟩ := hη
  by_contra! hn
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨j, hj⟩ := hrow i
  have hcoeff (l : m) : (η • A - B)ᵀ j l ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hn (hA l j)).trans (hB l j))
  have hneg : (η • A - B)ᵀ j i < 0 :=
    sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg hn (hA i j)).trans_lt
      (lt_of_le_of_ne (hB i j) hj.symm))
  have hs : ((η • A - B)ᵀ *ᵥ x) j < 0 :=
    Finset.sum_neg' (fun l _ => mul_nonpos_of_nonpos_of_nonneg (hcoeff l) (hx l))
      ⟨i, Finset.mem_univ i, mul_neg_of_neg_of_pos hneg (lt_of_le_of_ne (hx i) hi.symm)⟩
  exact hs.not_ge (hz j)

omit [Fintype n] in
/-- For a positive factor, the dual model is the reciprocal growth model
with transposed input and output roles. -/
theorem mem_dualGrowthFactors_iff_inv_mem_growthFactors {A B : Matrix m n ℝ}
    {η : ℝ} (hη : 0 < η) :
    η ∈ dualGrowthFactors A B ↔ η⁻¹ ∈ growthFactors Bᵀ Aᵀ := by
  have he : (η • A - B)ᵀ = η • (Aᵀ - η⁻¹ • Bᵀ) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hη.ne', one_smul, transpose_sub, transpose_smul]
  constructor
  · rintro ⟨x, hne, hx, hz⟩
    refine ⟨x, hne, hx, fun j => ?_⟩
    rw [he, smul_mulVec] at hz
    exact nonneg_of_mul_nonneg_right (hz j) hη
  · rintro ⟨x, hne, hx, hz⟩
    refine ⟨x, hne, hx, fun j => ?_⟩
    rw [he, smul_mulVec]
    exact mul_nonneg hη.le (hz j)

omit [Fintype n] in
/-- Under Assumptions 9.1 and 9.2, the dual growth minimum exists and is
the reciprocal of the maximal factor of the transposed model. -/
theorem growthDualFactor_least_exists [Finite n] [Nonempty m] [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : growthNoZeroInputColumn A) (hrow : growthNoZeroOutputRow B) :
    ∃ ηstar, 0 < ηstar ∧ IsLeast (dualGrowthFactors A B) ηstar := by
  let _ := Fintype.ofFinite n
  have hA' : ∀ j i, 0 ≤ Aᵀ j i := fun j i => hA i j
  have hB' : ∀ j i, 0 ≤ Bᵀ j i := fun j i => hB i j
  have hcol' : growthNoZeroInputColumn Bᵀ := hrow
  have hrow' : growthNoZeroOutputRow Aᵀ := hcol
  obtain ⟨g, hg, _, _, _⟩ := growthFactor_greatest_exists hB' hA' hcol'
  obtain ⟨u, hu⟩ := strictGrowthLevelSet_nonempty_of_nonpos hB' hA' hrow' le_rfl
  have hgpos : 0 < g := lt_growthFactor_of_strictLevel hg hu
  have hpos : 0 < g⁻¹ := inv_pos.mpr hgpos
  refine ⟨g⁻¹, hpos, ⟨(mem_dualGrowthFactors_iff_inv_mem_growthFactors hpos).mpr ?_, ?_⟩⟩
  · simpa only [inv_inv] using hg.1
  · intro η hη
    have hηpos := growthDualFactor_pos hA hB hrow hη
    have hb := hg.2 ((mem_dualGrowthFactors_iff_inv_mem_growthFactors hηpos).1 hη)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hηpos) hb

end Ye
