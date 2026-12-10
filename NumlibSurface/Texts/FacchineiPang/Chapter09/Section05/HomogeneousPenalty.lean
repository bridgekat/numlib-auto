/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Function
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Complementarity functions from homogeneous convex functions

Source: [facchinei2003finite], Volume II, Exercise 9.5.3.
-/

open Complementarity Set

namespace FacchineiPang.Chapter09

/-- Exercise 9.5.3. The normalized level-set condition gives a
complementarity function. A power of its reflected positive part is
a convex nonpositive penalty. -/
theorem exercise_9_5_3 {σ : ℝ × ℝ → ℝ} (hσ : ConvexOn ℝ univ σ)
    (hhom : ∀ t ≥ 0, ∀ q : ℝ × ℝ, σ (t • q) = t * σ q)
    (hunit : ∀ q : ℝ × ℝ, q.1 + q.2 = 1 → (σ q = 1 ↔ q = (1, 0) ∨ q = (0, 1)))
    {p : ℝ} (hp : 1 ≤ p) :
    IsComplementarityFunction (fun q ↦ σ q - (q.1 + q.2)) ∧
      (ConvexOn ℝ univ (fun q ↦ (max 0 (σ (-q) + (q.1 + q.2))) ^ p) ∧
        IsNonpositivePenalty (fun q ↦ (max 0 (σ (-q) + (q.1 + q.2))) ^ p)) := by
  let φ := fun q : ℝ × ℝ ↦ σ q - (q.1 + q.2)
  have hφ (t : ℝ) (ht : 0 ≤ t) (q : ℝ × ℝ) : φ (t • q) = t * φ q := by
    simp [φ, hhom t ht, mul_add, mul_sub]
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have hcv : ConvexOn ℝ univ φ := hσ.sub (L.concaveOn convex_univ)
  have hleft : σ (1, 0) = 1 := (hunit (1, 0) (by norm_num)).2 (Or.inl rfl)
  have hright : σ (0, 1) = 1 := (hunit (0, 1) (by norm_num)).2 (Or.inr rfl)
  have hl (a : ℝ) (ha : 0 ≤ a) : φ (a, 0) = 0 := by
    have he := hφ a ha (1, 0)
    simpa [φ, hleft] using he
  have hr (b : ℝ) (hb : 0 ≤ b) : φ (0, b) = 0 := by
    have he := hφ b hb (0, 1)
    simpa [φ, hright] using he
  have hstrict (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : φ (a, b) < 0 := by
    let s := a + b
    have hs : 0 < s := add_pos ha hb
    let q : ℝ × ℝ := (a / s, b / s)
    have hq : q.1 + q.2 = 1 := by
      change a / s + b / s = 1
      rw [← add_div, div_self hs.ne']
    have hrew : (a / s) • ((1, 0) : ℝ × ℝ) + (b / s) • ((0, 1) : ℝ × ℝ) = q := by
      ext <;> simp [q]
    have hlq := hσ.2 (mem_univ ((1, 0) : ℝ × ℝ)) (mem_univ ((0, 1) : ℝ × ℝ))
      (div_nonneg ha.le hs.le) (div_nonneg hb.le hs.le) hq
    rw [hrew, hleft, hright, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hq] at hlq
    have hn : σ q ≠ 1 := fun he ↦ by
      rcases (hunit q hq).1 he with h | h
      · exact (div_pos hb hs).ne' (congrArg Prod.snd h)
      · exact (div_pos ha hs).ne' (congrArg Prod.fst h)
    have hqφ : φ q < 0 := by
      change σ q - (q.1 + q.2) < 0
      rw [hq]
      exact sub_neg.mpr (lt_of_le_of_ne hlq hn)
    have he : s • q = (a, b) := by
      ext <;> simp [q, mul_comm s, hs.ne']
    rw [← he, hφ _ hs.le]
    exact mul_neg_of_pos_of_neg hs hqφ
  have hadd (x y : ℝ × ℝ) : φ (x + y) ≤ φ x + φ y := by
    have h := hcv.2 (mem_univ x) (mem_univ y)
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [← smul_add, hφ _ (by norm_num)] at h
    simp only [smul_eq_mul] at h
    linarith
  have hsign (a b : ℝ) : φ (a, b) ≤ 0 ↔ 0 ≤ a ∧ 0 ≤ b := by
    constructor
    · intro h
      constructor
      · by_contra! ha
        let t := max 1 (1 - b)
        have ht : 0 < t := (zero_lt_one : 0 < (1 : ℝ)).trans_le (le_max_left _ _)
        have hbt : 0 ≤ b + t := by linarith [le_max_right 1 (1 - b)]
        have he := hadd (a, b) (-a, t)
        change φ (a + -a, b + t) ≤ φ (a, b) + φ (-a, t) at he
        rw [add_neg_cancel, hr _ hbt] at he
        linarith [hstrict _ _ (neg_pos.mpr ha) ht]
      · by_contra! hb
        let t := max 1 (1 - a)
        have ht : 0 < t := (zero_lt_one : 0 < (1 : ℝ)).trans_le (le_max_left _ _)
        have hat : 0 ≤ a + t := by linarith [le_max_right 1 (1 - a)]
        have he := hadd (a, b) (t, -b)
        change φ (a + t, b + -b) ≤ φ (a, b) + φ (t, -b) at he
        rw [add_neg_cancel, hl _ hat] at he
        linarith [hstrict _ _ ht (neg_pos.mpr hb)]
    · rintro ⟨ha, hb⟩
      rcases ha.eq_or_lt with he | he
      · subst a
        exact (hr b hb).le
      rcases hb.eq_or_lt with hf | hf
      · subst b
        exact (hl a ha).le
      · exact (hstrict a b he hf).le
  refine ⟨?_, ?_⟩
  · intro a b
    change φ (a, b) = 0 ↔ _
    constructor
    · intro he
      obtain ⟨ha, hb⟩ := (hsign a b).mp he.le
      refine ⟨ha, hb, ?_⟩
      by_contra hm
      have hapos := lt_of_le_of_ne ha (left_ne_zero_of_mul hm).symm
      have hbpos := lt_of_le_of_ne hb (right_ne_zero_of_mul hm).symm
      exact (hstrict a b hapos hbpos).ne he
    · rintro ⟨ha, hb, hm⟩
      rcases mul_eq_zero.mp hm with h | h
      · exact h.symm ▸ hr b hb
      · exact h.symm ▸ hl a ha
  · have hrefl : ConvexOn ℝ univ (fun q ↦ φ (-q)) := by
      simpa [Function.comp_def] using hcv.comp_linearMap (-LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    let ψ := fun q : ℝ × ℝ ↦ max 0 (φ (-q))
    have hψ : ConvexOn ℝ univ ψ :=
      (convexOn_const (c := (0 : ℝ)) convex_univ).sup hrefl
    have hn (q : ℝ × ℝ) : 0 ≤ ψ q := le_max_left _ _
    have hpow : ConvexOn ℝ univ (fun q ↦ ψ q ^ p) := by
      refine ⟨convex_univ, ?_⟩
      intro x hx y hy a b ha hb hab
      exact (Real.rpow_le_rpow (hn _) (hψ.2 hx hy ha hb hab) (zero_le_one.trans hp)).trans
        ((convexOn_rpow hp).2 (hn x) (hn y) ha hb hab)
    have he : (fun q : ℝ × ℝ ↦ (max 0 (σ (-q) + (q.1 + q.2))) ^ p) =
        fun q ↦ ψ q ^ p := by
      funext q
      simp [ψ, φ, sub_eq_add_neg, neg_add_rev, add_comm]
    rw [he]
    refine ⟨hpow, ⟨?_, fun q ↦ Real.rpow_nonneg (hn q) _, ?_⟩⟩
    · have hc : Continuous ψ := continuousOn_univ.mp (hψ.continuousOn isOpen_univ)
      exact hc.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)
    · intro q
      rw [Real.rpow_eq_zero (hn q) (zero_lt_one.trans_le hp).ne', le_antisymm_iff]
      change max 0 (φ (-q)) ≤ 0 ∧ 0 ≤ ψ q ↔ q ≤ 0
      simp only [max_le_iff, le_refl, true_and, hn q, and_true]
      rcases q with ⟨a, b⟩
      simpa [Prod.le_def] using hsign (-a) (-b)

end FacchineiPang.Chapter09
