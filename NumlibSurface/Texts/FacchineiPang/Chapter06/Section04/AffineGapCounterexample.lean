/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Numlib.Analysis.Variational.Inequality.Merit

/-!
# Sharpness of the square-root gap term

The two-dimensional monotone LCP example has a unique solution. Test
points with first coordinate ε have a gap of order ε².
-/

open Set Metric

namespace FacchineiPang.Chapter06

local notation "E" => WithLp 2 (ℝ × ℝ)
local notation "pt" => WithLp.toLp 2

private theorem exampleGap_inner (x y : E) :
    inner ℝ x y = x.fst * y.fst + x.snd * y.snd := by
  rw [WithLp.prod_inner_apply, Real.inner_apply, Real.inner_apply]
  rfl

/-- **Example 6.4.2** of [facchinei2003finite]. The printed two-coordinate
monotone LCP has only the zero solution and lacks a linear gap error bound
even on the complementary-feasible set. -/
theorem example_6_4_2 :
    let K : Set E := {x | 0 ≤ x.fst ∧ 0 ≤ x.snd}
    let F : E → E := fun x => pt (x.fst - x.snd, 1 + x.fst + x.snd)
    let S := {x | IsVariationalInequalitySolution F 0 0 K x}
    (∀ x y, 0 ≤ inner ℝ (F x - F y) (x - y)) ∧ S = {0} ∧
      {x ∈ K | 0 ≤ (F x).fst ∧ 0 ≤ (F x).snd} = {x ∈ K | x.snd ≤ x.fst} ∧
      (∀ ε ∈ Icc (0 : ℝ) 1,
        variationalInequalityGap K F (pt (ε, ε ^ 2)) = ((2 * ε ^ 2 + ε ^ 4 : ℝ) : EReal)) ∧
      ¬ ∃ L > (0 : ℝ), ∀ x ∈ K, 0 ≤ (F x).fst → 0 ≤ (F x).snd →
        infDist x S ≤ L * (variationalInequalityGap K F x).toReal := by
  let K : Set E := {x | 0 ≤ x.fst ∧ 0 ≤ x.snd}
  let F : E → E := fun x => pt (x.fst - x.snd, 1 + x.fst + x.snd)
  let S := {x | IsVariationalInequalitySolution F 0 0 K x}
  change (∀ x y, 0 ≤ inner ℝ (F x - F y) (x - y)) ∧ S = {0} ∧
    {x ∈ K | 0 ≤ (F x).fst ∧ 0 ≤ (F x).snd} = {x ∈ K | x.snd ≤ x.fst} ∧ _
  have hzero : (0 : E) ∈ K := by simp [K]
  have hpair (x : E) : inner ℝ (F x) x = x.fst ^ 2 + x.snd ^ 2 + x.snd := by
    rw [exampleGap_inner]
    change (x.fst - x.snd) * x.fst + (1 + x.fst + x.snd) * x.snd = _
    ring
  have hS : S = {0} := by
    ext x
    rw [show x ∈ S ↔ IsVariationalInequalitySolution F 0 0 K x from Iff.rfl,
      mem_singleton_iff, isVariationalInequalitySolution_zero_zero_iff]
    constructor
    · rintro ⟨hx, h⟩
      have hle := h 0 hzero
      rw [zero_sub, inner_neg_right, hpair] at hle
      have hx₁ : x.fst ^ 2 = 0 := by
        linarith only [hle, (show 0 ≤ x.snd from hx.2), sq_nonneg x.fst, sq_nonneg x.snd]
      have hx₂ : x.snd ^ 2 = 0 := by
        linarith only [hle, (show 0 ≤ x.snd from hx.2), sq_nonneg x.fst, sq_nonneg x.snd]
      exact WithLp.ofLp_injective 2 (Prod.ext (sq_eq_zero_iff.mp hx₁) (sq_eq_zero_iff.mp hx₂))
    · rintro rfl
      refine ⟨hzero, fun y hy => ?_⟩
      rw [sub_zero, exampleGap_inner]
      have h₁ : (F 0).fst = 0 := sub_zero (0 : ℝ)
      have h₂ : (F 0).snd = 1 := by simp [F]
      rw [h₁, h₂, zero_mul, one_mul, zero_add]
      exact hy.2
  have hFeas : {x ∈ K | 0 ≤ (F x).fst ∧ 0 ≤ (F x).snd} = {x ∈ K | x.snd ≤ x.fst} := by
    ext x
    refine and_congr_right fun hx => ?_
    change 0 ≤ x.fst - x.snd ∧ 0 ≤ 1 + x.fst + x.snd ↔ x.snd ≤ x.fst
    refine ⟨fun h => sub_nonneg.mp h.1, fun h => ⟨sub_nonneg.mpr h, ?_⟩⟩
    linarith only [show 0 ≤ x.fst from hx.1, show 0 ≤ x.snd from hx.2]
  have hεFeas {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
      pt (ε, ε ^ 2) ∈ K ∧ 0 ≤ (F (pt (ε, ε ^ 2))).fst ∧ 0 ≤ (F (pt (ε, ε ^ 2))).snd := by
    change pt (ε, ε ^ 2) ∈ {x ∈ K | 0 ≤ (F x).fst ∧ 0 ≤ (F x).snd}
    rw [hFeas]
    change (0 ≤ ε ∧ 0 ≤ ε ^ 2) ∧ ε ^ 2 ≤ ε
    exact ⟨⟨hε.1, sq_nonneg ε⟩, by nlinarith only [mul_nonneg hε.1 (sub_nonneg.mpr hε.2)]⟩
  have hgap {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
      variationalInequalityGap K F (pt (ε, ε ^ 2)) = ((2 * ε ^ 2 + ε ^ 4 : ℝ) : EReal) := by
    let x : E := pt (ε, ε ^ 2)
    have hprod : inner ℝ (F x) x = 2 * ε ^ 2 + ε ^ 4 := by
      rw [hpair]
      change ε ^ 2 + (ε ^ 2) ^ 2 + ε ^ 2 = _
      ring
    change variationalInequalityGap K F x = _
    rw [variationalInequalityGap_apply]
    refine le_antisymm (iSup₂_le fun y hy => EReal.coe_le_coe_iff.mpr ?_)
      (le_iSup₂_of_le 0 hzero (by rw [sub_zero, hprod]))
    rw [inner_sub_right, ← hprod]
    apply sub_le_self
    rw [exampleGap_inner]
    have he := hεFeas hε
    exact add_nonneg (mul_nonneg he.2.1 hy.1) (mul_nonneg he.2.2 hy.2)
  refine ⟨?_, hS, hFeas, fun _ => hgap, ?_⟩
  · intro x y
    rw [exampleGap_inner]
    change 0 ≤ (x.fst - x.snd - (y.fst - y.snd)) * (x.fst - y.fst) +
      (1 + x.fst + x.snd - (1 + y.fst + y.snd)) * (x.snd - y.snd)
    nlinarith only [sq_nonneg (x.fst - y.fst), sq_nonneg (x.snd - y.snd)]
  · rintro ⟨L, hL, h⟩
    let ε := min 1 (1 / (4 * L))
    have he₀ : 0 < ε := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
    have he₁ : ε ≤ 1 := min_le_left _ _
    have he : ε ∈ Icc (0 : ℝ) 1 := ⟨he₀.le, he₁⟩
    have hf := hεFeas he
    have hh := h _ hf.1 hf.2.1 hf.2.2
    change infDist (pt (ε, ε ^ 2)) S ≤ _ at hh
    rw [hS, infDist_singleton, dist_zero_right, hgap he, EReal.toReal_coe] at hh
    have hn := WithLp.norm_fst_le ℝ (pt (ε, ε ^ 2))
    change ‖ε‖ ≤ _ at hn
    rw [Real.norm_eq_abs, abs_of_pos he₀] at hn
    have hsq : ε ^ 2 ≤ 1 := by
      nlinarith only [he₁, he₀, mul_nonneg he₀.le (sub_nonneg.mpr he₁)]
    have hquart := mul_le_mul_of_nonneg_left hsq (sq_nonneg ε)
    have hthird : ε ≤ 3 * L * ε ^ 2 := by
      nlinarith only [hn.trans hh, mul_le_mul_of_nonneg_left hquart hL.le]
    have hp := le_of_mul_le_mul_left
      (show ε * 1 ≤ ε * (3 * L * ε) by nlinarith only [hthird]) he₀
    have heL := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp
      (min_le_right (1 : ℝ) (1 / (4 * L)))
    nlinarith only [hp, heL]

end FacchineiPang.Chapter06
