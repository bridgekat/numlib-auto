/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.BlockModels
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ScalarDerivativeSigns
import Numlib.Optimization.FischerBurmeister.Variants

/-!
# Signs of Kanzow–Kleinmichel residual derivatives
-/

open Filter Numlib.Optimization Set Topology

namespace Complementarity

local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ
local notation "P" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Q" => ContinuousLinearMap.snd ℝ ℝ ℝ

private def kkQuadratic (q : ℝ) (p : Pair) := (p.1 - p.2) ^ 2 + 2 * q * p.1 * p.2

private theorem kkQuadratic_eq (q : ℝ) (p : Pair) :
    kkQuadratic q p = (1 - q / 2) * (p.1 - p.2) ^ 2 + q / 2 * (p.1 + p.2) ^ 2 := by
  unfold kkQuadratic
  ring

private theorem kkQuadratic_nonneg {q : ℝ} (hq₀ : 0 < q) (hq₂ : q < 2) (p : Pair) :
    0 ≤ kkQuadratic q p := by
  rw [kkQuadratic_eq]
  exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (mul_nonneg (by linarith) (sq_nonneg _))

private theorem kkQuadratic_pos {q : ℝ} {p : Pair} (hq₀ : 0 < q) (hq₂ : q < 2) (hp : p ≠ 0) :
    0 < kkQuadratic q p := by
  rw [kkQuadratic_eq]
  have h₁ : 0 < 1 - q / 2 := by linarith
  have h₂ : 0 < q / 2 := by positivity
  by_cases h : p.1 - p.2 = 0
  · have hs : p.1 + p.2 ≠ 0 := by
      intro h'
      apply hp
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith
    simp only [h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
    exact mul_pos h₂ (sq_pos_of_ne_zero hs)
  · exact add_pos_of_pos_of_nonneg (mul_pos h₁ (sq_pos_of_ne_zero h))
      (mul_nonneg h₂.le (sq_nonneg _))

/-- The Kanzow–Kleinmichel residual is strictly negative precisely on the
strictly positive orthant. -/
theorem kanzowKleinmichel_neg_iff {q a b : ℝ} (hq₀ : 0 < q) (hq₂ : q < 2) :
    kanzowKleinmichel q a b < 0 ↔ 0 < a ∧ 0 < b := by
  let R := √(kkQuadratic q (a, b))
  have hR : R ^ 2 = kkQuadratic q (a, b) := Real.sq_sqrt (kkQuadratic_nonneg hq₀ hq₂ _)
  have hr₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hd : 0 < 2 - q := by linarith
  change (R - (a + b)) / (2 - q) < 0 ↔ _
  rw [div_lt_iff₀ hd, zero_mul, sub_neg]
  have hId : (a + b) ^ 2 - R ^ 2 = (2 * (2 - q)) * (a * b) := by
    rw [hR, kkQuadratic]
    ring
  constructor
  · intro h
    have hpos : 0 < a + b := hr₀.trans_lt h
    have hprod : 0 < a * b := by
      apply pos_of_mul_pos_right _ (by linarith : 0 ≤ 2 * (2 - q))
      rw [← hId]
      exact sub_pos.mpr (pow_lt_pow_left₀ h hr₀ (by decide))
    have hmul := mul_pos_iff.mp hprod
    rcases hmul with h | h
    · exact h
    · linarith [h.1, h.2]
  · rintro ⟨ha, hb⟩
    have hsq : R ^ 2 < (a + b) ^ 2 := sub_pos.mp (hId.symm ▸ mul_pos
      (by linarith : 0 < 2 * (2 - q)) (mul_pos ha hb))
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq

/-- At positive parameters below two, the scalar residual is smooth away
from the origin. -/
theorem contDiffAt_kanzowKleinmichel {q : ℝ} {p : Pair}
    (hq₀ : 0 < q) (hq₂ : q < 2) (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (fun x : Pair ↦ kanzowKleinmichel q x.1 x.2) p := by
  have hP : ContDiff ℝ 1 (kkQuadratic q) := by
    unfold kkQuadratic
    fun_prop
  change ContDiffAt ℝ 1 (fun x : Pair ↦ (√(kkQuadratic q x) - (x.1 + x.2)) / (2 - q)) p
  exact ((hP.contDiffAt.sqrt (kkQuadratic_pos hq₀ hq₂ hp).ne').sub (by fun_prop)).div_const _

private theorem hasFDerivAt_kanzowKleinmichel {q : ℝ} {p : Pair}
    (hq₀ : 0 < q) (hq₂ : q < 2) (hp : p ≠ 0) :
    let R := √(kkQuadratic q p)
    let a := ((p.1 + (q - 1) * p.2) / R - 1) / (2 - q)
    let b := ((p.2 + (q - 1) * p.1) / R - 1) / (2 - q)
    HasFDerivAt (fun x : Pair ↦ kanzowKleinmichel q x.1 x.2) (a • P + b • Q) p := by
  dsimp only
  have hpq := kkQuadratic_pos hq₀ hq₂ hp
  have hR : 0 < √(kkQuadratic q p) := Real.sqrt_pos.mpr hpq
  have hd : 2 - q ≠ 0 := by linarith
  have hP := (P).hasFDerivAt (x := p)
  have hQ := (Q).hasFDerivAt (x := p)
  have hA := ((hP.sub hQ).pow 2).add ((hP.const_mul (2 * q)).mul hQ)
  change HasFDerivAt (kkQuadratic q) _ p at hA
  have hB := ((hA.sqrt hpq.ne').sub (hP.add hQ)).const_mul ((2 - q)⁻¹)
  convert hB using 1
  · funext x
    change (√(kkQuadratic q x) - (x.1 + x.2)) / (2 - q) =
      (2 - q)⁻¹ * (√(kkQuadratic q x) - (x.1 + x.2))
    rw [div_eq_mul_inv, mul_comm]
  · apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Nat.reduceSub, pow_one, Pi.sub_apply]
    field_simp [hR.ne', hd]
    ring

private lemma kk_partial_le {q a b : ℝ} (hq₀ : 0 < q) (hq₂ : q < 2) :
    a + (q - 1) * b ≤ √(kkQuadratic q (a, b)) := by
  have hR := Real.sq_sqrt (kkQuadratic_nonneg hq₀ hq₂ (a, b))
  have hd : (a + (q - 1) * b) ^ 2 ≤ (√(kkQuadratic q (a, b))) ^ 2 := by
    rw [hR]
    have h := mul_nonneg (mul_nonneg hq₀.le (sub_nonneg.mpr hq₂.le)) (sq_nonneg b)
    unfold kkQuadratic
    nlinarith only [h]
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _) hd

private lemma kk_partial_eq_iff {q a b : ℝ} (hq₀ : 0 < q) (hq₂ : q < 2)
    (hp : (a, b) ≠ (0 : Pair)) :
    a + (q - 1) * b = √(kkQuadratic q (a, b)) ↔ 0 < a ∧ b = 0 := by
  constructor
  · intro h
    have hR := Real.sq_sqrt (kkQuadratic_nonneg hq₀ hq₂ (a, b))
    rw [← h, kkQuadratic] at hR
    have hZ : q * (2 - q) * b ^ 2 = 0 := by nlinarith only [hR]
    have hb : b = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hZ).resolve_left
      (mul_pos hq₀ (sub_pos.mpr hq₂)).ne')
    have hh : 0 < a + (q - 1) * b := by
      rw [h]
      exact Real.sqrt_pos.mpr (kkQuadratic_pos hq₀ hq₂ hp)
    have ha : 0 < a := by simpa [hb] using hh
    exact ⟨ha, hb⟩
  · rintro ⟨ha, rfl⟩
    simp [kkQuadratic, Real.sqrt_sq_eq_abs, abs_of_pos ha]

private theorem kk_coefficients {q : ℝ} {p : Pair}
    (hq₀ : 0 < q) (hq₂ : q < 2) (hp : p ≠ 0) :
    let D := fderiv ℝ (fun x : Pair ↦ kanzowKleinmichel q x.1 x.2) p
    D (1, 0) ≤ 0 ∧ D (0, 1) ≤ 0 ∧
    (D (1, 0) = 0 ↔ 0 < p.1 ∧ p.2 = 0) ∧ (D (0, 1) = 0 ↔ p.1 = 0 ∧ 0 < p.2) ∧
    D (1, 0) + D (0, 1) ≤ -(1 / 2 : ℝ) := by
  obtain ⟨a, b⟩ := p
  have hswap : (b, a) ≠ (0 : Pair) := fun h ↦ hp (by simpa using congrArg Prod.swap h)
  have hQ : kkQuadratic q (b, a) = kkQuadratic q (a, b) := by unfold kkQuadratic; ring
  let R := √(kkQuadratic q (a, b))
  have hR : 0 < R := Real.sqrt_pos.mpr (kkQuadratic_pos hq₀ hq₂ hp)
  have hR₂ : R ^ 2 = kkQuadratic q (a, b) := Real.sq_sqrt (kkQuadratic_nonneg hq₀ hq₂ _)
  have hd : 0 < 2 - q := sub_pos.mpr hq₂
  let u := a + (q - 1) * b
  let v := b + (q - 1) * a
  have hu : u ≤ R := kk_partial_le hq₀ hq₂
  have hv : v ≤ R := by simpa [u, v, R, hQ] using (kk_partial_le (a := b) (b := a) hq₀ hq₂)
  have hu₀ : u = R ↔ 0 < a ∧ b = 0 := kk_partial_eq_iff hq₀ hq₂ hp
  have hv₀ : v = R ↔ a = 0 ∧ 0 < b := by
    simpa [u, v, R, hQ, and_comm] using (kk_partial_eq_iff hq₀ hq₂ hswap)
  have hsum : u + v ≤ (1 + q / 2) * R := by
    have hsq₁ : (u + v) ^ 2 ≤ 2 * q * R ^ 2 := by
      rw [hR₂]
      have hc := mul_nonneg (mul_nonneg hq₀.le (sub_nonneg.mpr hq₂.le)) (sq_nonneg (a - b))
      dsimp [u, v, kkQuadratic]
      nlinarith only [hc]
    have hsq₂ : 2 * q * R ^ 2 ≤ ((1 + q / 2) * R) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (1 - q / 2)]) (sq_nonneg R)
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
      (mul_nonneg (by linarith) hR.le) (hsq₁.trans hsq₂)
  dsimp only
  rw [(hasFDerivAt_kanzowKleinmichel hq₀ hq₂ hp).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  change ((u / R - 1) / (2 - q) ≤ 0) ∧ ((v / R - 1) / (2 - q) ≤ 0) ∧
    (((u / R - 1) / (2 - q)) = 0 ↔ 0 < a ∧ b = 0) ∧
    (((v / R - 1) / (2 - q)) = 0 ↔ a = 0 ∧ 0 < b) ∧
    (u / R - 1) / (2 - q) + (v / R - 1) / (2 - q) ≤ -(1 / 2 : ℝ)
  refine ⟨div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one hR).mpr hu)) hd.le,
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one hR).mpr hv)) hd.le, ?_, ?_, ?_⟩
  · simpa only [div_eq_zero_iff, hd.ne', or_false, sub_eq_zero, div_eq_one_iff_eq hR.ne'] using hu₀
  · simpa only [div_eq_zero_iff, hd.ne', or_false, sub_eq_zero, div_eq_one_iff_eq hR.ne'] using hv₀
  · rw [← add_div, div_le_iff₀ hd]
    have hh := (div_le_iff₀ hR).mpr hsum
    rw [add_div] at hh
    linarith only [hh]

private theorem not_differentiableAt_kanzowKleinmichel_zero {q : ℝ}
    (hq₂ : q < 2) :
    ¬ DifferentiableAt ℝ (fun x : Pair ↦ kanzowKleinmichel q x.1 x.2) 0 := by
  apply not_differentiableAt_zero_of_scalar_axis_slopes (c := 2 / (2 - q))
    (div_pos (by norm_num) (sub_pos.mpr hq₂))
  · intro t ht
    simp [kanzowKleinmichel, Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
  · intro t ht
    simp [kanzowKleinmichel, Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
    ring

/-- The two coefficients are nonpositive and their sum is bounded away from zero. -/
theorem kanzowKleinmichel_clarke_bounds {q : ℝ} {p : Pair} (hq₀ : 0 < q) (hq₂ : q < 2)
    {J : Row} (hJ : J ∈ clarkeJacobianWithin (fun x : Pair ↦ kanzowKleinmichel q x.1 x.2) univ p) :
    J (1, 0) ≤ 0 ∧ J (0, 1) ≤ 0 ∧ J (1, 0) + J (0, 1) ≤ -(1 / 2 : ℝ) := by
  refine clarkeJacobianWithin_nonpos_coefficients_of_fderiv (fun x _ hD ↦ ?_) hJ
  have hx : x ≠ 0 := fun he ↦ not_differentiableAt_kanzowKleinmichel_zero hq₂ (he ▸ hD)
  obtain ⟨ha, hb, _, _, hab⟩ := kk_coefficients hq₀ hq₂ hx
  exact ⟨ha, hb, hab⟩

/-- All Clarke derivatives of the positive-parameter Kanzow–Kleinmichel
residual satisfy the signs required for principal-block nonsingularity. -/
theorem hasResidualRowSigns_kanzowKleinmichel {q : ℝ} {p : Pair} (hq₀ : 0 < q) (hq₂ : q < 2)
    {J : Row} (hJ : J ∈ clarkeJacobianWithin (fun x : Pair ↦ kanzowKleinmichel q x.1 x.2) univ p) :
    HasResidualRowSigns p J := by
  obtain ⟨ha, hb, hab⟩ := kanzowKleinmichel_clarke_bounds hq₀ hq₂ hJ
  have hn : J (1, 0) < 0 ∨ J (0, 1) < 0 := by
    by_contra! hn
    linarith only [hab, hn.1, hn.2]
  by_cases hp : p = 0
  · exact ⟨ha, hb, fun h ↦ by simp [hp] at h, fun h ↦ by simp [hp] at h,
      fun _ ↦ Or.inr hp, hn⟩
  · have hSmooth := contDiffAt_kanzowKleinmichel hq₀ hq₂ hp
    rw [hSmooth.clarkeJacobianWithin_eq_singleton (mem_univ p), mem_singleton_iff] at hJ
    rw [hJ] at *
    have hK := kk_coefficients hq₀ hq₂ hp
    exact ⟨ha, hb, hK.2.2.2.1.mpr, hK.2.2.1.mpr, fun h ↦ Or.inl (hK.2.2.1.mp h), hn⟩

/-- Both coefficients in a Clarke derivative of a nonzero
Kanzow–Kleinmichel residual are strictly negative. -/
theorem strict_rowSigns_kanzowKleinmichel {q : ℝ} {p : Pair} (hq₀ : 0 < q) (hq₂ : q < 2)
    (hp : kanzowKleinmichel q p.1 p.2 ≠ 0) {J : Row}
    (hJ : J ∈ clarkeJacobianWithin (fun x : Pair ↦ kanzowKleinmichel q x.1 x.2) univ p) :
    J (1, 0) < 0 ∧ J (0, 1) < 0 := by
  have hp₀ : p ≠ 0 := fun h ↦ hp (by simp [h, kanzowKleinmichel])
  rw [(contDiffAt_kanzowKleinmichel hq₀ hq₂ hp₀).clarkeJacobianWithin_eq_singleton
    (mem_univ p), mem_singleton_iff] at hJ
  subst J
  obtain ⟨ha, hb, ha₀, hb₀, _⟩ := kk_coefficients hq₀ hq₂ hp₀
  refine ⟨lt_of_le_of_ne ha (fun h ↦ hp ?_), lt_of_le_of_ne hb (fun h ↦ hp ?_)⟩
  · have hz := ha₀.mp h
    exact (kanzowKleinmichel_eq_zero_iff hq₀.le hq₂).mpr ⟨hz.1.le, hz.2.ge, by simp [hz.2]⟩
  · have hz := hb₀.mp h
    exact (kanzowKleinmichel_eq_zero_iff hq₀.le hq₂).mpr ⟨hz.1.ge, hz.2.le, by simp [hz.1]⟩

end Complementarity
