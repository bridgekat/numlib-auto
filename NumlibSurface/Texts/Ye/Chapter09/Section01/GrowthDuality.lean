/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthDualLimit
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthOptimalFactors

/-!
# Ye, Section 9.1: Duality and strict growth levels

A Farkas certificate for an infeasible normalized growth level gives
strict output inequalities in the opposite model. This proves the overlap
and the strict feasibility statements of §9.1.3 of [ye1997interior].
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem growthFarkas_certificate (F : Matrix m n ℝ)
    (h : ¬ ∃ y : n → ℝ, y ≠ 0 ∧ 0 ≤ y ∧ 0 ≤ F *ᵥ y) :
    ∃ x : m → ℝ, 0 ≤ x ∧ ∀ j, 0 < -(Fᵀ *ᵥ x) j := by
  classical
  let J : Matrix Unit n ℝ := Matrix.of fun _ _ => 1
  let K : Matrix (m ⊕ Unit) (n ⊕ m) ℝ := fromBlocks F (-1) J 0
  let b : m ⊕ Unit → ℝ := Sum.elim 0 (fun _ => 1)
  have hK : ¬ ∃ v : n ⊕ m → ℝ, K *ᵥ v = b ∧ 0 ≤ v := by
    rintro ⟨v, hv, hvpos⟩
    let y := v ∘ Sum.inl
    let s := v ∘ Sum.inr
    have hv₁ (i : m) : (F *ᵥ y) i - s i = 0 := by
      have hh := congrFun hv (Sum.inl i)
      rw [show K = fromBlocks F (-1) J 0 from rfl, fromBlocks_mulVec, neg_mulVec, one_mulVec]
        at hh
      exact hh
    have hv₂ : ∑ j, y j = 1 := by
      have hh := congrFun hv (Sum.inr ())
      rw [show K = fromBlocks F (-1) J 0 from rfl, fromBlocks_mulVec, zero_mulVec, add_zero]
        at hh
      simpa only [b, J, y, Sum.elim_inr, mulVec, dotProduct, Matrix.of_apply, one_mul] using hh
    apply h
    refine ⟨y, ?_, fun j => hvpos (Sum.inl j), fun i => ?_⟩
    · intro he
      simp only [he, Pi.zero_apply, Finset.sum_const_zero, zero_ne_one] at hv₂
    · have he : (F *ᵥ y) i = s i := sub_eq_zero.mp (hv₁ i)
      rw [he]
      exact hvpos (Sum.inr i)
  have hf := mt (farkas_nonnegative_theorem_1_9 K b).mpr hK
  push Not at hf
  obtain ⟨w, hw, hb⟩ := hf
  let x := w ∘ Sum.inl
  let t := w (Sum.inr ())
  have ht : 0 < t := by
    have he : (Finset.univ : Finset Unit) = {()} := by
      ext i
      cases i
      simp
    simpa only [b, t, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, Sum.elim_inr, one_mul, he, Finset.sum_singleton,
      zero_add] using hb
  have htranspose : Kᵀ *ᵥ w =
      Sum.elim (Fᵀ *ᵥ x + fun _ => t) (-x) := by
    rw [show K = fromBlocks F (-1) J 0 from rfl, fromBlocks_transpose, fromBlocks_mulVec,
      transpose_neg, transpose_one, neg_mulVec, one_mulVec, transpose_zero, zero_mulVec, add_zero]
    have he : Jᵀ *ᵥ (w ∘ Sum.inr) = fun _ : n => t := by
      ext j
      simp [J, t, mulVec, dotProduct]
    rw [he]
  rw [htranspose] at hw
  refine ⟨x, fun i => ?_, fun j => ?_⟩
  · exact neg_nonpos.mp (hw (Sum.inr i))
  · have hi : (Fᵀ *ᵥ x) j + t ≤ 0 := hw (Sum.inl j)
    linarith only [ht, hi]

omit [Fintype m] in
private theorem growth_strictWitness_normalized [Finite m] [Nonempty n]
    (F : Matrix m n ℝ) {y : n → ℝ} (hy : 0 ≤ y) (hs : ∀ i, 0 < (F *ᵥ y) i) :
    ∃ u : n → ℝ, (∑ j, u j) = 1 ∧ (∀ j, 0 < u j) ∧ ∀ i, 0 < (F *ᵥ u) i := by
  let g (t : ℝ) := y + t • (fun _ : n => (1 : ℝ))
  let S : Set ℝ := {t | ∀ i, 0 < (F *ᵥ g t) i}
  have hS : IsOpen S := by
    unfold S
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
    unfold g mulVec dotProduct
    fun_prop
  have hzero : 0 ∈ S := by
    change ∀ i, 0 < (F *ᵥ g 0) i
    simp only [g, zero_smul, add_zero]
    exact hs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS 0 hzero
  have hhalf : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    linarith only [hr]
  let z := g (r / 2)
  have hz (j : n) : 0 < z j := by
    change 0 < y j + (r / 2) * 1
    rw [mul_one]
    exact add_pos_of_nonneg_of_pos (hy j) (half_pos hr)
  have hFz (i : m) : 0 < (F *ᵥ z) i := hball hhalf i
  let c : ℝ := ∑ j, z j
  have hc : 0 < c := Finset.sum_pos (fun j _ => hz j) Finset.univ_nonempty
  refine ⟨c⁻¹ • z, ?_, fun j => mul_pos (inv_pos.mpr hc) (hz j), fun i => ?_⟩
  · change ∑ j, c⁻¹ * z j = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hc.ne'
  · rw [mulVec_smul]
    exact mul_pos (inv_pos.mpr hc) (hFz i)

/-- Below the least dual factor the normalized primal level is strictly
feasible, even for reducible systems. -/
theorem strictGrowthLevelSet_nonempty_below_dual [Nonempty n]
    {A B : Matrix m n ℝ} {γ ηstar : ℝ} (hη : IsLeast (dualGrowthFactors A B) ηstar)
    (hγ : γ < ηstar) : (strictGrowthLevelSet A B γ).Nonempty := by
  let F := (γ • A - B)ᵀ
  have h : ¬ ∃ x : m → ℝ, x ≠ 0 ∧ 0 ≤ x ∧ 0 ≤ F *ᵥ x :=
    fun hx => hγ.not_ge (hη.2 hx)
  obtain ⟨y, hy, hs⟩ := growthFarkas_certificate F h
  have hF : B - γ • A = -Fᵀ := by simp only [F, transpose_transpose, neg_sub]
  have hslack (i : m) : 0 < ((B - γ • A) *ᵥ y) i := by
    rw [hF, neg_mulVec]
    exact hs i
  exact growth_strictWitness_normalized (B - γ • A) hy hslack

/-- Above the largest primal factor the normalized dual level is strictly
feasible. -/
theorem normalized_dual_strict_above_growthFactor [Nonempty m]
    {A B : Matrix m n ℝ} {γstar η : ℝ} (hγ : IsGreatest (growthFactors A B) γstar)
    (hη : γstar < η) : ∃ x : m → ℝ, (∑ i, x i) = 1 ∧ (∀ i, 0 < x i) ∧
      ∀ j, 0 < ((η • A - B)ᵀ *ᵥ x) j := by
  let F := B - η • A
  have h : ¬ ∃ y : n → ℝ, y ≠ 0 ∧ 0 ≤ y ∧ 0 ≤ F *ᵥ y :=
    fun hy => hη.not_ge (hγ.2 hy)
  obtain ⟨x, hx, hs⟩ := growthFarkas_certificate F h
  have hF : (η • A - B)ᵀ = -Fᵀ := by rw [← transpose_neg, neg_sub]
  have hslack (j : n) : 0 < ((η • A - B)ᵀ *ᵥ x) j := by
    rw [hF, neg_mulVec]
    exact hs j
  exact growth_strictWitness_normalized (η • A - B)ᵀ hx hslack

/-- The extremal dual growth factor is at most the extremal primal factor,
so a reducible model can have a duality overlap. -/
theorem growthDualFactor_le_growthFactor [Nonempty n] {A B : Matrix m n ℝ}
    {γstar ηstar : ℝ} (hγ : IsGreatest (growthFactors A B) γstar)
    (hη : IsLeast (dualGrowthFactors A B) ηstar) : ηstar ≤ γstar := by
  by_contra! hlt
  let t := (γstar + ηstar) / 2
  have h₁ : γstar < t := by dsimp only [t]; linarith only [hlt]
  have h₂ : t < ηstar := by dsimp only [t]; linarith only [hlt]
  obtain ⟨y, hy⟩ := strictGrowthLevelSet_nonempty_below_dual hη h₂
  have htf : t ∈ growthFactors A B := mem_growthFactors_iff_level_nonempty.mpr
    ⟨y, hy.1, fun j => (hy.2.1 j).le, fun i => (hy.2.2 i).le⟩
  exact h₁.not_ge (hγ.2 htf)

/-- Positive optimal activity removes the duality overlap. -/
theorem growthDualFactor_eq_growthFactor_of_positiveActivity [Nonempty m] [Nonempty n]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hrow : growthNoZeroOutputRow B) {γstar ηstar : ℝ}
    (hγ : IsGreatest (growthFactors A B) γstar) (hη : IsLeast (dualGrowthFactors A B) ηstar)
    (hact : growthPositiveOptimalActivity A B γstar) : ηstar = γstar := by
  apply le_antisymm (growthDualFactor_le_growthFactor hγ hη)
  by_contra! hlt
  obtain ⟨u, hu⟩ := strictGrowthLevelSet_nonempty_of_nonpos hA hB hrow le_rfl
  have hg : 0 < γstar := lt_growthFactor_of_strictLevel hγ hu
  let t := (max ηstar 0 + γstar) / 2
  have ht : max ηstar 0 < t := by
    have h := max_lt hlt hg
    dsimp only [t]
    linarith only [h]
  have ht' : t < γstar := by
    have h := max_lt hlt hg
    dsimp only [t]
    linarith only [h]
  obtain ⟨y, hy, hπ⟩ := hact
  obtain ⟨v, hv⟩ := (lemma_9_1 hA hB ((le_max_right ηstar 0).trans ht.le) ht' hy hπ).1
  exact ((le_max_left ηstar 0).trans_lt ht).not_ge
    (growthDualFactors_lower_of_strictLevel hA hv hη.1)

end Ye
