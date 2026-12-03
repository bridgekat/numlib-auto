/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.BlockModels
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ScalarDerivativeSigns
import Numlib.Optimization.FischerBurmeister.Variants
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Signs of Luo–Tseng residual derivatives
-/

open Filter Numlib.Optimization Set Topology
open scoped ENNReal

namespace Complementarity

local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ
local notation "P" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Q" => ContinuousLinearMap.snd ℝ ℝ ℝ

private noncomputable def ltPowers (q : ℝ) (p : Pair) := |p.1| ^ q + |p.2| ^ q
private noncomputable def ltRadius (q : ℝ) (p : Pair) := (ltPowers q p) ^ q⁻¹
private noncomputable abbrev LT (q : ℝ) (p : Pair) := luoTseng q p.1 p.2

private theorem ltPowers_nonneg (q : ℝ) (p : Pair) : 0 ≤ ltPowers q p := by
  dsimp [ltPowers]
  positivity

private theorem ltPowers_pos {q : ℝ} {p : Pair} (hp : p ≠ 0) : 0 < ltPowers q p := by
  have h : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! hz
    exact hp (Prod.ext hz.1 hz.2)
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr h) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr h) _)

private theorem ltRadius_rpow {q : ℝ} (hq : 0 < q) (p : Pair) :
    ltRadius q p ^ q = ltPowers q p := by
  rw [ltRadius, ← Real.rpow_mul (ltPowers_nonneg q p), inv_mul_cancel₀ hq.ne', Real.rpow_one]

private theorem abs_le_ltRadius {q : ℝ} (hq : 0 < q) (p : Pair) :
    |p.1| ≤ ltRadius q p ∧ |p.2| ≤ ltRadius q p := by
  have hR : 0 ≤ ltRadius q p := Real.rpow_nonneg (ltPowers_nonneg q p) _
  refine ⟨(Real.rpow_le_rpow_iff (abs_nonneg _) hR hq).mp ?_,
    (Real.rpow_le_rpow_iff (abs_nonneg _) hR hq).mp ?_⟩
  · rw [ltRadius_rpow hq]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [ltRadius_rpow hq]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)

/-- The Luo–Tseng residual of order above one is locally Lipschitz. -/
theorem locallyLipschitz_luoTseng {q : ℝ} (hq : 1 < q) : LocallyLipschitz (LT q) := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hp : p.toReal = q := ENNReal.toReal_ofReal hq₀.le
  have h1 : 1 ≤ p := by simpa [p] using hq.le
  let : Fact (1 ≤ p) := ⟨h1⟩
  let L := (WithLp.prodContinuousLinearEquiv p ℝ ℝ ℝ).symm.toContinuousLinearMap
  have he : (fun y : Pair ↦ ‖L y‖) = ltRadius q := by
    funext y
    change ‖WithLp.toLp p y‖ = ltRadius q y
    rw [WithLp.prod_norm_eq_add (by rwa [hp]), hp]
    simp [ltRadius, ltPowers, one_div, Real.norm_eq_abs]
  rw [show LT q = fun y ↦ ‖L y‖ - (y.1 + y.2) by
    funext y
    rw [congrFun he y]
    rfl]
  exact (lipschitzWith_one_norm.comp L.lipschitzWith).locallyLipschitz.sub
    (by fun_prop : ContDiff ℝ 1 (fun y : Pair ↦ y.1 + y.2)).locallyLipschitz

/-- The Luo–Tseng residual is strictly negative exactly on the strictly
positive orthant. -/
theorem luoTseng_neg_iff {q a b : ℝ} (hq : 1 < q) :
    luoTseng q a b < 0 ↔ 0 < a ∧ 0 < b := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  change ltRadius q (a, b) - (a + b) < 0 ↔ _
  rw [sub_neg]
  obtain ⟨ha, hb⟩ := abs_le_ltRadius hq₀ (a, b)
  constructor
  · intro h
    exact ⟨by linarith [le_abs_self b], by linarith [le_abs_self a]⟩
  · rintro ⟨ha₀, hb₀⟩
    have hs := add_pos ha₀ hb₀
    have hPa := Real.rpow_lt_self_of_lt_one (div_pos ha₀ hs)
      ((div_lt_one hs).mpr (lt_add_of_pos_right _ hb₀)) hq
    have hPb := Real.rpow_lt_self_of_lt_one (div_pos hb₀ hs)
      ((div_lt_one hs).mpr (lt_add_of_pos_left _ ha₀)) hq
    rw [Real.div_rpow ha₀.le hs.le] at hPa
    rw [Real.div_rpow hb₀.le hs.le] at hPb
    have hsum := add_lt_add hPa hPb
    rw [← add_div, ← add_div, div_self hs.ne'] at hsum
    have hR : 0 ≤ ltRadius q (a, b) := Real.rpow_nonneg (ltPowers_nonneg q _) _
    apply (Real.rpow_lt_rpow_iff hR hs.le hq₀).mp
    rw [ltRadius_rpow hq₀, ltPowers, abs_of_pos ha₀, abs_of_pos hb₀]
    exact (div_lt_one (Real.rpow_pos_of_pos hs _)).mp hsum

/-- The Luo–Tseng residual of order above one is continuously
differentiable away from the origin. -/
theorem contDiffAt_luoTseng {q : ℝ} (hq : 1 < q) {p : Pair} (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (LT q) p := by
  have h : ContDiff ℝ 1 (ltPowers q) := by
    have hA : ContDiff ℝ 1 (fun y : ℝ ↦ |y| ^ q) := by
      simpa only [Real.norm_eq_abs] using (contDiff_norm_rpow (E := ℝ) hq)
    exact (hA.comp contDiff_fst).add (hA.comp contDiff_snd)
  exact (h.contDiffAt.rpow_const_of_ne (ltPowers_pos hp).ne').sub (by fun_prop)

private noncomputable def ltPartial (q a R : ℝ) : ℝ :=
  (if 0 ≤ a then (|a| / R) ^ (q - 1) else -(|a| / R) ^ (q - 1)) - 1

private theorem ltPartial_eq {q a R : ℝ} (hq : 1 < q) (hR : 0 < R) :
    R ^ (1 - q) * (|a| ^ (q - 2) * a) - 1 = ltPartial q a R := by
  have he : R ^ (1 - q) = (R ^ (q - 1))⁻¹ := by
    rw [show 1 - q = -(q - 1) by ring, Real.rpow_neg hR.le]
  unfold ltPartial
  rw [Real.div_rpow (abs_nonneg _) hR.le, he]
  by_cases ha : a = 0
  · simp [ha, Real.zero_rpow (show q - 1 ≠ 0 by linarith)]
  · have hA : 0 < |a| := abs_pos.mpr ha
    have he' : |a| ^ (q - 2) * |a| = |a| ^ (q - 1) := by
      calc
        _ = |a| ^ (q - 2) * |a| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hA]; congr 1; ring
    rcases le_total 0 a with ha₀ | ha₀
    · rw [ite_eq_left ha₀, ← he', abs_of_nonneg ha₀, div_eq_mul_inv, mul_comm]
    · have h : ¬ 0 ≤ a := not_le.mpr (lt_of_le_of_ne ha₀ ha)
      rw [ite_eq_right h, ← he', abs_of_nonpos ha₀, div_eq_mul_inv]
      ring

private theorem hasFDerivAt_luoTseng {q : ℝ} (hq : 1 < q) {p : Pair} (hp : p ≠ 0) :
    HasFDerivAt (LT q)
      (ltPartial q p.1 (ltRadius q p) • P + ltPartial q p.2 (ltRadius q p) • Q) p := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hR : 0 < ltRadius q p := Real.rpow_pos_of_pos (ltPowers_pos hp) _
  have hA := (hasDerivAt_abs_rpow p.1 hq).comp_hasFDerivAt p (P).hasFDerivAt
  have hB := (hasDerivAt_abs_rpow p.2 hq).comp_hasFDerivAt p (Q).hasFDerivAt
  have hAB := (hA.add hB).rpow_const (p := q⁻¹) (Or.inl (ltPowers_pos hp).ne')
  have hD := hAB.sub ((P).hasFDerivAt.add (Q).hasFDerivAt)
  convert hD using 1
  · funext x
    rfl
  · apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have he : ltPowers q p ^ (q⁻¹ - 1) = ltRadius q p ^ (1 - q) := by
      rw [← ltRadius_rpow hq₀ p, ← Real.rpow_mul hR.le]
      congr 1
      field_simp
    rw [← ltPartial_eq hq hR, ← ltPartial_eq hq hR, ← he]
    change (ltPowers q p ^ (q⁻¹ - 1) * (|p.1| ^ (q - 2) * p.1) - 1) * x.1 +
        (ltPowers q p ^ (q⁻¹ - 1) * (|p.2| ^ (q - 2) * p.2) - 1) * x.2 =
      q⁻¹ * ltPowers q p ^ (q⁻¹ - 1) *
        ((q * |p.1| ^ (q - 2) * p.1) * x.1 + (q * |p.2| ^ (q - 2) * p.2) * x.2) -
          (x.1 + x.2)
    field_simp [hq₀.ne']
    ring

private theorem ltPartial_le_of_abs_le {q a R M : ℝ}
    (hq : 1 < q) (hR : 0 < R) (hM : |a| / R ≤ M) :
    ltPartial q a R ≤ M ^ (q - 1) - 1 := by
  apply sub_le_sub_right
  have hpow := Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hR.le) hM (by linarith : 0 ≤ q - 1)
  split
  · exact hpow
  · exact (neg_le_self (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hR.le) _)).trans hpow

private theorem ltPartial_eq_zero_iff {q a b : ℝ} (hq : 1 < q) (hp : (a, b) ≠ (0 : Pair)) :
    ltPartial q a (ltRadius q (a, b)) = 0 ↔ 0 < a ∧ b = 0 := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  let R := ltRadius q (a, b)
  have hR : 0 < R := Real.rpow_pos_of_pos (ltPowers_pos hp) _
  have ha : |a| / R ≤ 1 := (div_le_one hR).mpr (abs_le_ltRadius hq₀ (a, b)).1
  have hA : 0 ≤ |a| / R := div_nonneg (abs_nonneg _) hR.le
  change ltPartial q a R = 0 ↔ _
  unfold ltPartial
  rw [sub_eq_zero]
  constructor
  · intro he
    by_cases ha₀ : 0 ≤ a
    · rw [ite_eq_left ha₀] at he
      have he' : |a| / R = 1 := by
        by_contra! h
        exact (Real.rpow_lt_one hA (lt_of_le_of_ne ha h) (by linarith : 0 < q - 1)).ne he
      have haR : |a| = R := (div_eq_one_iff_eq hR.ne').mp he'
      have haPos : 0 < a := by
        rw [abs_of_nonneg ha₀] at haR
        rwa [haR]
      have hr := ltRadius_rpow hq₀ (a, b)
      change R ^ q = |a| ^ q + |b| ^ q at hr
      rw [← haR] at hr
      have hbR : |b| ^ q = 0 := by linarith only [hr]
      exact ⟨haPos, abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hq₀.ne').mp hbR)⟩
    · rw [ite_eq_right ha₀] at he
      linarith [Real.rpow_nonneg hA (q - 1)]
  · rintro ⟨ha₀, rfl⟩
    have he : ltRadius q (a, 0) = |a| := by
      rw [ltRadius, ltPowers, abs_zero, Real.zero_rpow hq₀.ne', add_zero,
        ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hq₀.ne', Real.rpow_one]
    rw [ite_eq_left ha₀.le, show R = |a| from he, div_self (abs_pos.mpr ha₀.ne').ne', Real.one_rpow]

private theorem lt_coefficients {q : ℝ} (hq : 1 < q) {p : Pair} (hp : p ≠ 0) :
    let D := fderiv ℝ (LT q) p
    D (1, 0) ≤ 0 ∧ D (0, 1) ≤ 0 ∧
    (D (1, 0) = 0 ↔ 0 < p.1 ∧ p.2 = 0) ∧ (D (0, 1) = 0 ↔ p.1 = 0 ∧ 0 < p.2) ∧
    D (1, 0) + D (0, 1) ≤ (((1 / 2 : ℝ) ^ q⁻¹) ^ (q - 1) - 1) := by
  obtain ⟨a, b⟩ := p
  have hq₀ : 0 < q := zero_lt_one.trans hq
  let R := ltRadius q (a, b)
  have hR : 0 < R := Real.rpow_pos_of_pos (ltPowers_pos hp) _
  have hswap : (b, a) ≠ (0 : Pair) := fun h ↦ hp (by simpa using congrArg Prod.swap h)
  have hsR : ltRadius q (b, a) = R := by simp [R, ltRadius, ltPowers, add_comm]
  dsimp only
  rw [(hasFDerivAt_luoTseng hq hp).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  change ltPartial q a R ≤ 0 ∧ ltPartial q b R ≤ 0 ∧
    (ltPartial q a R = 0 ↔ 0 < a ∧ b = 0) ∧ (ltPartial q b R = 0 ↔ a = 0 ∧ 0 < b) ∧ _
  obtain ⟨ha, hb⟩ := abs_le_ltRadius hq₀ (a, b)
  have h₁ : ltPartial q a R ≤ 0 := by
    simpa using ltPartial_le_of_abs_le hq hR ((div_le_one hR).mpr ha)
  have h₂ : ltPartial q b R ≤ 0 := by
    simpa using ltPartial_le_of_abs_le hq hR ((div_le_one hR).mpr hb)
  have hB := ltPartial_eq_zero_iff hq hswap
  rw [hsR, and_comm] at hB
  refine ⟨h₁, h₂, ltPartial_eq_zero_iff hq hp, hB, ?_⟩
  have he : (|a| / R) ^ q + (|b| / R) ^ q = 1 := by
    rw [Real.div_rpow (abs_nonneg _) hR.le, Real.div_rpow (abs_nonneg _) hR.le,
      ← add_div, ltRadius_rpow hq₀]
    exact div_self (ltPowers_pos hp).ne'
  have hhalf : (|a| / R) ^ q ≤ 1 / 2 ∨ (|b| / R) ^ q ≤ 1 / 2 := by
    by_contra! h
    linarith only [he, h.1, h.2]
  rcases hhalf with ha' | hb'
  · have h := ltPartial_le_of_abs_le hq hR
      ((Real.le_rpow_inv_iff_of_pos (div_nonneg (abs_nonneg _) hR.le) (by norm_num) hq₀).mpr ha')
    linarith only [h, h₂]
  · have h := ltPartial_le_of_abs_le hq hR
      ((Real.le_rpow_inv_iff_of_pos (div_nonneg (abs_nonneg _) hR.le) (by norm_num) hq₀).mpr hb')
    linarith only [h, h₁]

private theorem lt_not_differentiableAt_zero {q : ℝ} (hq : 1 < q) :
    ¬ DifferentiableAt ℝ (LT q) 0 := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have he (a : ℝ) : LT q (a, 0) = |a| - a := by
    simp only [LT, luoTseng, abs_zero, Real.zero_rpow hq₀.ne', add_zero]
    rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hq₀.ne', Real.rpow_one]
  apply not_differentiableAt_zero_of_scalar_axis_slopes (c := 2) (by norm_num)
  · intro t ht
    simp [he, abs_of_nonneg ht]
  · intro t ht
    rw [he, abs_neg, abs_of_nonneg ht]
    ring

/-- All Clarke derivatives of Luo–Tseng residuals of order above one
satisfy the signs for principal-block nonsingularity. -/
theorem hasResidualRowSigns_luoTseng {q : ℝ} (hq : 1 < q) {p : Pair} {J : Row}
    (hJ : J ∈ clarkeJacobianWithin (LT q) univ p) : HasResidualRowSigns p J := by
  let c := ((1 / 2 : ℝ) ^ q⁻¹) ^ (q - 1) - 1
  have hc : c < 0 := sub_neg.mpr (Real.rpow_lt_one
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_lt_one (by norm_num) (by norm_num)
      (inv_pos.mpr (zero_lt_one.trans hq))) (by linarith))
  obtain ⟨ha, hb, hab⟩ := clarkeJacobianWithin_nonpos_coefficients_of_fderiv (κ := c)
    (fun x _ hD ↦ by
      obtain ⟨ha, hb, _, _, hab⟩ := lt_coefficients hq
        (fun hx ↦ lt_not_differentiableAt_zero hq (hx ▸ hD))
      exact ⟨ha, hb, hab⟩) hJ
  have hn : J (1, 0) < 0 ∨ J (0, 1) < 0 := by
    by_contra! hn
    linarith only [hc, hab, hn.1, hn.2]
  by_cases hp : p = 0
  · exact ⟨ha, hb, fun h ↦ by simp [hp] at h, fun h ↦ by simp [hp] at h,
      fun _ ↦ Or.inr hp, hn⟩
  · rw [(contDiffAt_luoTseng hq hp).clarkeJacobianWithin_eq_singleton (mem_univ p),
      mem_singleton_iff] at hJ
    subst J
    have h := lt_coefficients hq hp
    exact ⟨ha, hb, h.2.2.2.1.mpr, h.2.2.1.mpr, fun hz ↦ Or.inl (h.2.2.1.mp hz), hn⟩

/-- Both coefficients in a Clarke derivative of a nonzero Luo–Tseng residual
of order above one are strictly negative. -/
theorem strict_rowSigns_luoTseng {q : ℝ} (hq : 1 < q) {p : Pair} {J : Row}
    (hp : LT q p ≠ 0) (hJ : J ∈ clarkeJacobianWithin (LT q) univ p) :
    J (1, 0) < 0 ∧ J (0, 1) < 0 := by
  have hp₀ : p ≠ 0 := fun h ↦ hp (by
    subst p
    exact (luoTseng_eq_zero_iff hq).mpr ⟨le_rfl, le_rfl, zero_mul _⟩)
  rw [(contDiffAt_luoTseng hq hp₀).clarkeJacobianWithin_eq_singleton
    (mem_univ p), mem_singleton_iff] at hJ
  subst J
  obtain ⟨ha, hb, ha₀, hb₀, _⟩ := lt_coefficients hq hp₀
  refine ⟨lt_of_le_of_ne ha (fun h ↦ hp ?_), lt_of_le_of_ne hb (fun h ↦ hp ?_)⟩
  · have hz := ha₀.mp h
    exact (luoTseng_eq_zero_iff hq).mpr ⟨hz.1.le, hz.2.ge, by simp [hz.2]⟩
  · have hz := hb₀.mp h
    exact (luoTseng_eq_zero_iff hq).mpr ⟨hz.1.ge, hz.2.le, by simp [hz.1]⟩

end Complementarity
