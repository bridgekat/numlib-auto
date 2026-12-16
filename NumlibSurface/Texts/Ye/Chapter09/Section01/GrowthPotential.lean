/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import NumlibSurface.Texts.Ye.Chapter09.Section01

/-!
# Ye, Section 9.1: Max-potential of von Neumann growth levels

The analytic center exists on each strictly feasible normalized level.
For Lemma 9.1 of [ye1997interior], mixing a reference feasible intensity
with the uniform intensity gives positive coordinatewise certificates
for both sets of logarithms in the max-potential.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The uniform normalized activity, used in Lemma 9.1. -/
noncomputable def growthUniformIntensity (n : Type*) [Fintype n] : n → ℝ :=
  fun _ => (Fintype.card n : ℝ)⁻¹

omit [Fintype m] in
private theorem growthUniformIntensity_sum [Nonempty n] :
    ∑ j : n, growthUniformIntensity n j = 1 := by
  simp only [growthUniformIntensity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [Fintype m] in
private theorem growthUniformIntensity_pos [Nonempty n] (j : n) :
    0 < growthUniformIntensity n j := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

omit [Fintype m] in
/-- Normalized growth levels are compact subsets of the nonnegative unit simplex. -/
theorem growthLevelSet_isCompact (A B : Matrix m n ℝ) (γ : ℝ) :
    IsCompact (growthLevelSet A B γ) := by
  have hcont (i : m) : Continuous (fun y : n → ℝ => ((B - γ • A) *ᵥ y) i) := by
    unfold mulVec dotProduct
    fun_prop
  have hclosed₁ : IsClosed {y : n → ℝ | (∑ j, y j) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hclosed₂ : IsClosed {y : n → ℝ | 0 ≤ y} := isClosed_le continuous_const continuous_id
  have hclosed₃ : IsClosed {y : n → ℝ | ∀ i, 0 ≤ ((B - γ • A) *ᵥ y) i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hcont i)
  have hclosed : IsClosed (growthLevelSet A B γ) :=
    hclosed₁.inter (hclosed₂.inter hclosed₃)
  apply (isCompact_Icc (a := (0 : n → ℝ)) (b := 1)).of_isClosed_subset hclosed
  intro y hy
  refine ⟨hy.2.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hy.2.1 i) (Finset.mem_univ j)).trans_eq hy.1

/-- The growth max-potential is attained whenever the strict normalized level
is nonempty. The product of the positive coordinates extends continuously
to the closed compact level. -/
theorem growthMaxPotential_attained {A B : Matrix m n ℝ} {γ : ℝ}
    (hstrict : (strictGrowthLevelSet A B γ).Nonempty) :
    ∃ y ∈ strictGrowthLevelSet A B γ,
      IsGreatest (growthBarrier A B γ '' strictGrowthLevelSet A B γ) (growthBarrier A B γ y) := by
  let s (y : n → ℝ) := (B - γ • A) *ᵥ y
  let P (y : n → ℝ) := (∏ i, s y i) * ∏ j, y j
  have hsub : strictGrowthLevelSet A B γ ⊆ growthLevelSet A B γ :=
    fun _ hy => ⟨hy.1, fun j => (hy.2.1 j).le, fun i => (hy.2.2 i).le⟩
  have hc : Continuous P := by
    unfold P s mulVec dotProduct
    fun_prop
  obtain ⟨u, hu⟩ := hstrict
  obtain ⟨y, hy, hmax⟩ :=
    (growthLevelSet_isCompact A B γ).exists_isMaxOn ⟨u, hsub hu⟩ hc.continuousOn
  have hP : 0 < P y :=
    (mul_pos (Finset.prod_pos fun i _ => hu.2.2 i)
      (Finset.prod_pos fun j _ => hu.2.1 j)).trans_le (hmax (hsub hu))
  have hys : y ∈ strictGrowthLevelSet A B γ := by
    refine ⟨hy.1, fun j => lt_of_le_of_ne (hy.2.1 j) ?_,
      fun i => lt_of_le_of_ne (hy.2.2 i) ?_⟩
    · intro h
      exact hP.ne' (by unfold P; rw [Finset.prod_eq_zero (Finset.mem_univ j) h.symm, mul_zero])
    · intro h
      exact hP.ne' (by unfold P; rw [Finset.prod_eq_zero (Finset.mem_univ i) h.symm, zero_mul])
  have hExp {z : n → ℝ} (hz : z ∈ strictGrowthLevelSet A B γ) :
      Real.exp (growthBarrier A B γ z) = P z := by
    unfold growthBarrier P
    rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => Real.exp_log (hz.2.2 i)
    · exact Finset.prod_congr rfl fun j _ => Real.exp_log (hz.2.1 j)
  refine ⟨y, hys, ⟨⟨y, hys, rfl⟩, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  apply Real.exp_le_exp.mp
  rw [hExp hz, hExp hys]
  exact hmax (hsub hz)

/-- A strictly feasible growth intensity has potential at most the
max-potential of its level. -/
theorem growthBarrier_le_growthMaxPotential {A B : Matrix m n ℝ} {γ : ℝ}
    {y : n → ℝ} (hy : y ∈ strictGrowthLevelSet A B γ) :
    growthBarrier A B γ y ≤ growthMaxPotential A B γ := by
  obtain ⟨z, _, hz⟩ := growthMaxPotential_attained ⟨y, hy⟩
  rw [growthMaxPotential, hz.csSup_eq]
  exact hz.2 ⟨y, hy, rfl⟩

/-- The mixing limit in Lemma 9.1. The row ratios give the
upper bounds on the permitted uniform-intensity weight. -/
noncomputable def growthMixingLimit [Nonempty m]
    (A : Matrix m n ℝ) (γstar : ℝ) (π : m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i => (π i / (2 * (γstar + 1))) /
      (π i / (γstar + 1) + (A *ᵥ growthUniformIntensity n) i))

omit [Fintype m] in
private theorem growth_nonneg_mulVec (A : Matrix m n ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {y : n → ℝ} (hy : ∀ j, 0 ≤ y j) (i : m) :
    0 ≤ (A *ᵥ y) i := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hy j)

omit [Fintype m] in
private theorem growthSlack_apply (A B : Matrix m n ℝ) (γ : ℝ) (y : n → ℝ) (i : m) :
    ((B - γ • A) *ᵥ y) i = (B *ᵥ y) i - γ * (A *ᵥ y) i := by
  rw [sub_mulVec, smul_mulVec]
  rfl

/-- The mixing limit is positive, is at most one half, and is the maximum
coefficient satisfying the row inequalities printed in Lemma 9.1. -/
theorem growthMixingLimit_spec [Nonempty m] [Nonempty n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) {γstar : ℝ} (hg : -1 < γstar)
    {π : m → ℝ} (hπ : ∀ i, 0 < π i) :
    let ξ := growthMixingLimit A γstar π
    0 < ξ ∧ ξ ≤ (1 : ℝ) / 2 ∧
      IsGreatest {z : ℝ | ∀ i,
        (π i / (γstar + 1) + (A *ᵥ growthUniformIntensity n) i) * z ≤
          π i / (2 * (γstar + 1))} ξ := by
  let a := growthUniformIntensity n
  let u (i : m) := π i / (γstar + 1)
  let v (i : m) := (A *ᵥ a) i
  let r (i : m) := (π i / (2 * (γstar + 1))) / (u i + v i)
  let ξ := growthMixingLimit A γstar π
  have hden : 0 < γstar + 1 := by linarith
  have hu (i : m) : 0 < u i := div_pos (hπ i) hden
  have hv (i : m) : 0 ≤ v i :=
    growth_nonneg_mulVec A hA (fun j => (growthUniformIntensity_pos j).le) i
  have huv (i : m) : 0 < u i + v i := add_pos_of_pos_of_nonneg (hu i) (hv i)
  have ha (i : m) : π i / (2 * (γstar + 1)) = u i / 2 := by
    dsimp only [u]
    field_simp [hden.ne']
  have hξ : 0 < ξ := by
    change 0 < Finset.univ.inf' Finset.univ_nonempty r
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ =>
      div_pos (div_pos (hπ i) (mul_pos zero_lt_two hden)) (huv i)
  have hmin (i : m) : ξ ≤ r i :=
    Finset.inf'_le r (Finset.mem_univ i)
  have hhalf (i : m) : r i ≤ 1 / 2 := by
    dsimp only [r]
    rw [ha]
    apply (div_le_iff₀ (huv i)).mpr
    linarith only [hv i]
  refine ⟨hξ, (hmin (Classical.arbitrary m)).trans (hhalf _), ⟨?_, ?_⟩⟩
  · intro i
    rw [mul_comm]
    exact (le_div_iff₀ (huv i)).mp (hmin i)
  · intro z hz
    change z ≤ Finset.univ.inf' Finset.univ_nonempty r
    apply (Finset.le_inf'_iff Finset.univ_nonempty r).mpr
    intro i _
    exact (le_div_iff₀ (huv i)).mpr (by simpa only [mul_comm] using hz i)

/-- **Lemma 9.1** of [ye1997interior]. For a normalized feasible intensity at
the reference factor \(\gamma^*\) satisfying Assumption 9.4, the stated
mixing limit gives a strictly feasible point and the printed lower bound at
every smaller nonnegative factor. Boundedness comes from normalization. -/
theorem lemma_9_1 [Nonempty m] [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {γ γstar : ℝ} (hγ : 0 ≤ γ) (hγstar : γ < γstar) {ystar : n → ℝ}
    (hy : ystar ∈ growthLevelSet A B γstar)
    (hπ : ∀ i, 0 < ((B + A) *ᵥ ystar) i) :
    let π := (B + A) *ᵥ ystar
    let ξ := growthMixingLimit A γstar π
    let d := (γstar - γ) / (γstar + 1)
    (strictGrowthLevelSet A B γ).Nonempty ∧ Bornology.IsBounded (strictGrowthLevelSet A B γ) ∧
      (Fintype.card m + Fintype.card n) * Real.log d +
        (∑ i, Real.log (π i / 2)) + Fintype.card n * Real.log (ξ / Fintype.card n) ≤
          growthMaxPotential A B γ := by
  let π := (B + A) *ᵥ ystar
  let ξ := growthMixingLimit A γstar π
  let d := (γstar - γ) / (γstar + 1)
  let w := ξ * d
  let a := growthUniformIntensity n
  let y : n → ℝ := (1 - w) • ystar + w • a
  have hden : 0 < γstar + 1 := by linarith only [hγ, hγstar]
  have hd : 0 < d := div_pos (sub_pos.mpr hγstar) hden
  have hd₁ : d ≤ 1 := (div_le_one hden).mpr (by linarith only [hγ])
  obtain ⟨hξ, hhalf, hlim⟩ :=
    growthMixingLimit_spec hA (by linarith only [hden] : -1 < γstar) hπ
  have hw : 0 < w := mul_pos hξ hd
  have hwξ : w ≤ ξ := mul_le_of_le_one_right hξ.le hd₁
  have hw₁ : 0 ≤ 1 - w := by linarith only [hwξ, hhalf]
  have han (j : n) : 0 < a j := growthUniformIntensity_pos j
  have hApos (i : m) : 0 ≤ (A *ᵥ a) i :=
    growth_nonneg_mulVec A hA (fun j => (han j).le) i
  have hbase (i : m) : d * π i ≤ ((B - γ • A) *ᵥ ystar) i := by
    have hid : ((B - γ • A) *ᵥ ystar) i - d * π i =
        ((γ + 1) / (γstar + 1)) * ((B - γstar • A) *ᵥ ystar) i := by
      dsimp only [π, d]
      rw [growthSlack_apply, growthSlack_apply, add_mulVec]
      simp only [Pi.add_apply]
      field_simp [hden.ne']
      ring
    rw [← sub_nonneg, hid]
    exact mul_nonneg (div_nonneg (by linarith only [hγ]) hden.le) (hy.2.2 i)
  have hmix (i : m) : ξ * (π i + (γstar + 1) * (A *ᵥ a) i) ≤ π i / 2 := by
    have hh := hlim.1 i
    calc
      ξ * (π i + (γstar + 1) * (A *ᵥ a) i) =
          (π i / (γstar + 1) + (A *ᵥ a) i) * ξ * (γstar + 1) := by
        field_simp [hden.ne']
      _ ≤ (π i / (2 * (γstar + 1))) * (γstar + 1) :=
        mul_le_mul_of_nonneg_right hh hden.le
      _ = π i / 2 := by field_simp [hden.ne']
  have hlowY (j : n) : d * (ξ / (Fintype.card n : ℝ)) ≤ y j := by
    change d * (ξ / (Fintype.card n : ℝ)) ≤ (1 - w) * ystar j + w * a j
    have he : d * (ξ / (Fintype.card n : ℝ)) = w * a j := by
      dsimp only [w, a, growthUniformIntensity]
      rw [div_eq_mul_inv]
      ring
    rw [he]
    exact le_add_of_nonneg_left (mul_nonneg hw₁ (hy.2.1 j))
  have hlowS (i : m) : d * (π i / 2) ≤ ((B - γ • A) *ᵥ y) i := by
    have hBpos : 0 ≤ (B *ᵥ a) i := growth_nonneg_mulVec B hB (fun j => (han j).le) i
    have hcoef : 0 ≤ d * π i := mul_nonneg hd.le (hπ i).le
    have hbound : γ * (A *ᵥ a) i ≤ (γstar + 1) * (A *ᵥ a) i :=
      mul_le_mul_of_nonneg_right (by linarith only [hγstar]) (hApos i)
    calc
      d * (π i / 2) ≤ d * π i - d * (ξ * (π i + (γstar + 1) * (A *ᵥ a) i)) := by
        have hh := mul_le_mul_of_nonneg_left (hmix i) hd.le
        linarith only [hh]
      _ = (1 - ξ) * (d * π i) - w * ((γstar + 1) * (A *ᵥ a) i) := by
        dsimp only [w]
        ring
      _ ≤ (1 - w) * (d * π i) - w * (γ * (A *ᵥ a) i) :=
        sub_le_sub (mul_le_mul_of_nonneg_right (sub_le_sub_left hwξ _) hcoef)
          (mul_le_mul_of_nonneg_left hbound hw.le)
      _ ≤ (1 - w) * ((B - γ • A) *ᵥ ystar) i + w * ((B - γ • A) *ᵥ a) i := by
        rw [growthSlack_apply A B γ a]
        have h₁ := mul_le_mul_of_nonneg_left (hbase i) hw₁
        have h₂ := mul_nonneg hw.le hBpos
        linarith only [h₁, h₂]
      _ = ((B - γ • A) *ᵥ y) i := by
        simp only [y, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hysum : ∑ j, y j = 1 := by
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hy.1,
      show (∑ j, a j) = 1 from growthUniformIntensity_sum, mul_one, sub_add_cancel]
  have hnc : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hystrict : y ∈ strictGrowthLevelSet A B γ :=
    ⟨hysum, fun j => (mul_pos hd (div_pos hξ hnc)).trans_le (hlowY j),
      fun i => (mul_pos hd (half_pos (hπ i))).trans_le (hlowS i)⟩
  have hb : Bornology.IsBounded (strictGrowthLevelSet A B γ) :=
    (growthLevelSet_isCompact A B γ).isBounded.subset
      (fun _ hy' => ⟨hy'.1, fun j => (hy'.2.1 j).le, fun i => (hy'.2.2 i).le⟩)
  refine ⟨⟨y, hystrict⟩, hb, ?_⟩
  have hlog : (∑ i, Real.log (d * (π i / 2))) +
      (∑ _j : n, Real.log (d * (ξ / Fintype.card n))) ≤ growthBarrier A B γ y :=
    add_le_add
      (Finset.sum_le_sum fun i _ => Real.log_le_log (mul_pos hd (half_pos (hπ i))) (hlowS i))
      (Finset.sum_le_sum fun j _ => Real.log_le_log (mul_pos hd (div_pos hξ hnc)) (hlowY j))
  have hsplit (i : m) :
      Real.log (d * (π i / 2)) = Real.log d + Real.log (π i / 2) :=
    Real.log_mul hd.ne' (half_pos (hπ i)).ne'
  have hsplitN : Real.log (d * (ξ / Fintype.card n)) =
      Real.log d + Real.log (ξ / Fintype.card n) := Real.log_mul hd.ne' (div_pos hξ hnc).ne'
  simp only [hsplit, hsplitN, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlog
  apply le_trans _ (growthBarrier_le_growthMaxPotential hystrict)
  calc
    (Fintype.card m + Fintype.card n) * Real.log d +
        (∑ i, Real.log (π i / 2)) + Fintype.card n * Real.log (ξ / Fintype.card n) =
      ((Fintype.card m : ℝ) * Real.log d + ∑ i, Real.log (π i / 2)) +
        ((Fintype.card n : ℝ) * (Real.log d + Real.log (ξ / Fintype.card n))) := by
        ring
    _ ≤ _ := by rwa [mul_add]

omit [Fintype m] in
private theorem growth_positive_mulVec_row (A : Matrix m n ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {y : n → ℝ} (hy : ∀ j, 0 < y j)
    {i : m} {j : n} (hij : A i j ≠ 0) : 0 < (A *ᵥ y) i :=
  (mul_pos (lt_of_le_of_ne (hA i j) hij.symm) (hy j)).trans_le
    (Finset.single_le_sum (fun k _ => mul_nonneg (hA i k) (hy k).le) (Finset.mem_univ j))

/-- **Lemma 9.2** of [ye1997interior]. The max-potential strictly decreases
when the factor increases and the larger factor is strictly feasible.
The no-zero input-column hypothesis gives a strict increase in at least
one slack when the same intensity is evaluated at the smaller factor. -/
theorem lemma_9_2 [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hcol : growthNoZeroInputColumn A)
    {γ₀ γ₁ : ℝ} (hγ : γ₀ < γ₁) (hstrict : (strictGrowthLevelSet A B γ₁).Nonempty) :
    growthMaxPotential A B γ₁ < growthMaxPotential A B γ₀ := by
  obtain ⟨y, hy, hmax⟩ := growthMaxPotential_attained hstrict
  let s₀ := (B - γ₀ • A) *ᵥ y
  let s₁ := (B - γ₁ • A) *ᵥ y
  have hslack (i : m) : s₀ i = s₁ i + (γ₁ - γ₀) * (A *ᵥ y) i := by
    dsimp only [s₀, s₁]
    rw [growthSlack_apply, growthSlack_apply]
    ring
  have hpos (i : m) : 0 < s₁ i := hy.2.2 i
  have hmono (i : m) : s₁ i ≤ s₀ i := by
    rw [hslack]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hγ.le)
      (growth_nonneg_mulVec A hA (fun j => (hy.2.1 j).le) i))
  let j : n := Classical.arbitrary n
  obtain ⟨i, hi⟩ := hcol j
  have hslt : s₁ i < s₀ i := by
    rw [hslack]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hγ)
      (growth_positive_mulVec_row A hA hy.2.1 hi))
  have hlog : (∑ i, Real.log (s₁ i)) < ∑ i, Real.log (s₀ i) :=
    Finset.sum_lt_sum (fun i _ => Real.log_le_log (hpos i) (hmono i))
      ⟨i, Finset.mem_univ i, Real.log_lt_log (hpos i) hslt⟩
  have hy₀ : y ∈ strictGrowthLevelSet A B γ₀ :=
    ⟨hy.1, hy.2.1, fun i => (hpos i).trans_le (hmono i)⟩
  rw [growthMaxPotential, hmax.csSup_eq]
  have hbar : growthBarrier A B γ₁ y < growthBarrier A B γ₀ y :=
    add_lt_add_of_lt_of_le hlog le_rfl
  exact hbar.trans_le (growthBarrier_le_growthMaxPotential hy₀)

omit [Fintype m] in
/-- Assumption 9.2 makes the uniform intensity strictly feasible at every
nonpositive factor. -/
theorem strictGrowthLevelSet_nonempty_of_nonpos [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hrow : growthNoZeroOutputRow B)
    {γ : ℝ} (hγ : γ ≤ 0) : (strictGrowthLevelSet A B γ).Nonempty := by
  let y := growthUniformIntensity n
  have hy (j : n) : 0 < y j := growthUniformIntensity_pos j
  refine ⟨y, growthUniformIntensity_sum, hy, fun i => ?_⟩
  obtain ⟨j, hij⟩ := hrow i
  have hb := growth_positive_mulVec_row B hB hy hij
  have ha := mul_nonpos_of_nonpos_of_nonneg hγ
    (growth_nonneg_mulVec A hA (fun j => (hy j).le) i)
  rw [growthSlack_apply]
  linarith only [hb, ha]

/-- Lemma 9.2 under the standing hypotheses on the reference intensity.
Both positive and nonpositive factors below the reference are covered. -/
theorem lemma_9_2_below_reference [Nonempty m] [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : growthNoZeroInputColumn A) (hrow : growthNoZeroOutputRow B)
    {γ₀ γ₁ γstar : ℝ} (hγ : γ₀ < γ₁) (hγstar : γ₁ < γstar) {ystar : n → ℝ}
    (hy : ystar ∈ growthLevelSet A B γstar)
    (hπ : ∀ i, 0 < ((B + A) *ᵥ ystar) i) :
    growthMaxPotential A B γ₁ < growthMaxPotential A B γ₀ := by
  apply lemma_9_2 hA hcol hγ
  rcases le_total 0 γ₁ with h | h
  · exact (lemma_9_1 hA hB h hγstar hy hπ).1
  · exact strictGrowthLevelSet_nonempty_of_nonpos hA hB hrow h

/-- **Lemma 9.3** of [ye1997interior]. Lower bounds on the reference activity,
the mixing limit, and the relative gap yield the printed uniform lower bound
on the max-potential. -/
theorem lemma_9_3 [Nonempty m] [Nonempty n] {A B : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {γ γstar : ℝ} (hγ : 0 ≤ γ) (hγstar : γ < γstar) {ystar : n → ℝ}
    (hy : ystar ∈ growthLevelSet A B γstar)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hπR : ∀ i, 1 / R ≤ ((B + A) *ᵥ ystar) i)
    (hξR : 1 / R ≤ growthMixingLimit A γstar ((B + A) *ᵥ ystar))
    (hgap : ε ≤ (γstar - γ) / (γstar + 1)) :
    (Fintype.card m + Fintype.card n) * Real.log (ε / R) -
        Fintype.card m * Real.log 2 - Fintype.card n * Real.log (Fintype.card n) ≤
      growthMaxPotential A B γ := by
  let π := (B + A) *ᵥ ystar
  let ξ := growthMixingLimit A γstar π
  let N : ℝ := Fintype.card n
  let M : ℝ := Fintype.card m
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hInv : 0 < 1 / R := one_div_pos.mpr hR
  have hπ (i : m) : 0 < π i := hInv.trans_le (hπR i)
  obtain ⟨_, _, hbound⟩ := lemma_9_1 hA hB hγ hγstar hy hπ
  have hγlog := Real.log_le_log hε hgap
  have hπlog : M * Real.log ((1 / R) / 2) ≤ ∑ i, Real.log (π i / 2) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => Real.log_le_log (half_pos hInv)
      (div_le_div_of_nonneg_right (hπR i) zero_lt_two.le)
  have hξlog : Real.log ((1 / R) / N) ≤ Real.log (ξ / N) :=
    Real.log_le_log (div_pos hInv hN) (div_le_div_of_nonneg_right hξR hN.le)
  change (M + N) * Real.log (ε / R) - M * Real.log 2 - N * Real.log N ≤ _
  change (M + N) * Real.log ((γstar - γ) / (γstar + 1)) +
    (∑ i, Real.log (π i / 2)) + N * Real.log (ξ / N) ≤ _ at hbound
  calc
    (M + N) * Real.log (ε / R) - M * Real.log 2 - N * Real.log N =
        (M + N) * Real.log ε + M * Real.log ((1 / R) / 2) + N * Real.log ((1 / R) / N) := by
      rw [Real.log_div hε.ne' hR.ne', Real.log_div hInv.ne' two_ne_zero,
        Real.log_div hInv.ne' hN.ne', Real.log_div one_ne_zero hR.ne', Real.log_one]
      ring
    _ ≤ (M + N) * Real.log ((γstar - γ) / (γstar + 1)) +
        (∑ i, Real.log (π i / 2)) + N * Real.log (ξ / N) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hγlog (by
        dsimp only [M, N]
        positivity)) hπlog) (mul_le_mul_of_nonneg_left hξlog hN.le)
    _ ≤ _ := hbound

end Ye
