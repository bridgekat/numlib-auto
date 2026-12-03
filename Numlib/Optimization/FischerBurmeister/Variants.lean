/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Norm
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Products
import Numlib.Optimization.FischerBurmeister.Differential

/-!
# Luo–Tseng and Kanzow–Kleinmichel residuals
-/

namespace Numlib.Optimization

/-- The Luo–Tseng residual, with the real q-norm of the pair. -/
noncomputable def luoTseng (q a b : ℝ) : ℝ :=
  (|a| ^ q + |b| ^ q) ^ q⁻¹ - (a + b)

/-- The Kanzow–Kleinmichel residual interpolating the minimum and
Fischer–Burmeister formulations. -/
noncomputable def kanzowKleinmichel (q a b : ℝ) : ℝ :=
  (√((a - b) ^ 2 + 2 * q * a * b) - (a + b)) / (2 - q)

private theorem rpow_add_strict {q a b : ℝ} (hq : 1 < q) (ha : 0 < a) (hb : 0 < b) :
    a ^ q + b ^ q < (a + b) ^ q := by
  have hab : 0 < a + b := add_pos ha hb
  have ha' := Real.rpow_lt_self_of_lt_one (div_pos ha hab)
    ((div_lt_one hab).mpr (lt_add_of_pos_right _ hb)) hq
  have hb' := Real.rpow_lt_self_of_lt_one (div_pos hb hab)
    ((div_lt_one hab).mpr (lt_add_of_pos_left _ ha)) hq
  rw [Real.div_rpow ha.le hab.le] at ha'
  rw [Real.div_rpow hb.le hab.le] at hb'
  have ht := add_lt_add ha' hb'
  rw [← add_div, ← add_div, div_self hab.ne'] at ht
  exact (div_lt_one (Real.rpow_pos_of_pos hab q)).mp ht

/-- Every Luo–Tseng residual of order greater than one is a C-function. -/
theorem luoTseng_eq_zero_iff {q a b : ℝ} (hq : 1 < q) :
    luoTseng q a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  have hqpos : 0 < q := by linarith
  let P := |a| ^ q + |b| ^ q
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have haP : |a| ≤ P ^ q⁻¹ := (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hP hqpos).mpr
    (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  have hbP : |b| ≤ P ^ q⁻¹ := (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hP hqpos).mpr
    (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
  have hinv : q⁻¹ * q = 1 := inv_mul_cancel₀ hqpos.ne'
  change P ^ q⁻¹ - (a + b) = 0 ↔ _
  constructor
  · intro hr
    have hr' := sub_eq_zero.mp hr
    have ha : 0 ≤ a := by linarith [haP, hbP, le_abs_self b]
    have hb : 0 ≤ b := by linarith [haP, hbP, le_abs_self a]
    refine ⟨ha, hb, ?_⟩
    by_contra! hab
    have hp := rpow_add_strict hq (lt_of_le_of_ne ha (left_ne_zero_of_mul hab).symm)
      (lt_of_le_of_ne hb (right_ne_zero_of_mul hab).symm)
    have hEq := congrArg (fun r : ℝ ↦ r ^ q) hr'
    rw [← Real.rpow_mul hP, hinv, Real.rpow_one] at hEq
    exact hp.ne (by simpa only [P, abs_of_nonneg ha, abs_of_nonneg hb] using hEq)
  · rintro ⟨ha, hb, hab⟩
    have eqPow {r : ℝ} (hr : 0 ≤ r) : (r ^ q) ^ q⁻¹ = r := by
      rw [← Real.rpow_mul hr, mul_inv_cancel₀ hqpos.ne', Real.rpow_one]
    rcases mul_eq_zero.mp hab with rfl | rfl
    · simp [P, abs_of_nonneg hb, Real.zero_rpow hqpos.ne', eqPow hb]
    · simp [P, abs_of_nonneg ha, Real.zero_rpow hqpos.ne', eqPow ha]

/-- Every Kanzow–Kleinmichel residual with parameter in the printed
interval is a C-function. -/
theorem kanzowKleinmichel_eq_zero_iff {q a b : ℝ} (hq₀ : 0 ≤ q) (hq : q < 2) :
    kanzowKleinmichel q a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  let P := (a - b) ^ 2 + 2 * q * a * b
  have hP : 0 ≤ P := by
    have he : P = (1 - q / 2) * (a - b) ^ 2 + q / 2 * (a + b) ^ 2 := by
      dsimp [P]
      ring
    rw [he]
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))
  have hd : 0 < 2 - q := sub_pos.mpr hq
  change (√P - (a + b)) / (2 - q) = 0 ↔ _
  constructor
  · intro h
    have hr : √P = a + b := sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hd.ne')
    have hs : 0 ≤ a + b := hr ▸ Real.sqrt_nonneg _
    have hab : a * b = 0 := by
      have he := Real.sq_sqrt hP
      rw [hr] at he
      have hmul : (2 * (2 - q)) * (a * b) = 0 := by
        dsimp [P] at he
        nlinarith only [he]
      exact (mul_eq_zero.mp hmul).resolve_left (mul_pos (by norm_num) hd).ne'
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact ⟨le_rfl, by simpa using hs, zero_mul _⟩
    · exact ⟨by simpa using hs, le_rfl, mul_zero _⟩
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.mp hab with rfl | rfl
    · simp [P, Real.sqrt_sq_eq_abs, abs_of_nonneg hb]
    · simp [P, Real.sqrt_sq_eq_abs, abs_of_nonneg ha]

/-- The order-two Luo–Tseng residual is Fischer–Burmeister. -/
theorem luoTseng_two (a b : ℝ) : luoTseng 2 a b = fischerBurmeister a b := by
  unfold luoTseng fischerBurmeister
  rw [Real.rpow_two, Real.rpow_two, sq_abs, sq_abs, ← one_div, ← Real.sqrt_eq_rpow]
  ring

/-- At parameter one the Kanzow–Kleinmichel function is Fischer–Burmeister. -/
theorem kanzowKleinmichel_one (a b : ℝ) :
    kanzowKleinmichel 1 a b = fischerBurmeister a b := by
  unfold kanzowKleinmichel fischerBurmeister
  have h : (a - b) ^ 2 + 2 * 1 * a * b = a ^ 2 + b ^ 2 := by ring
  rw [h]
  norm_num
  ring

/-- At parameter zero the Kanzow–Kleinmichel function is the negative minimum. -/
theorem kanzowKleinmichel_zero (a b : ℝ) :
    kanzowKleinmichel 0 a b = -min a b := by
  unfold kanzowKleinmichel
  simp only [mul_zero, zero_mul, add_zero, sub_zero, Real.sqrt_sq_eq_abs]
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- The Kanzow–Kleinmichel endpoint of order zero fails to be
differentiable on the entire diagonal. -/
theorem not_differentiableAt_kanzowKleinmichel_zero_diag (s : ℝ) :
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ kanzowKleinmichel 0 p.1 p.2) (s, s) := by
  let G (p : ℝ × ℝ) := kanzowKleinmichel 0 p.1 p.2
  let d : ℝ × ℝ := (1, 0)
  have h₁ (t : ℝ) (ht : 0 ≤ t) : G ((s, s) + t • d) = -s := by
    change kanzowKleinmichel 0 (s + t * 1) (s + t * 0) = -s
    rw [kanzowKleinmichel_zero, mul_one, mul_zero, add_zero, min_eq_right (by linarith)]
  have h₂ (t : ℝ) (ht : 0 ≤ t) : G ((s, s) + t • (-d)) = -s + t := by
    change kanzowKleinmichel 0 (s + t * (-1)) (s + t * (-0)) = -s + t
    rw [kanzowKleinmichel_zero, mul_neg_one, neg_zero, mul_zero, add_zero,
      min_eq_left (by linarith)]
    ring
  have hP : HasRightLineDerivAt G 0 (s, s) d :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) (-s)).congr
      (fun t ht ↦ h₁ t ht) (h₁ 0 le_rfl)
  have hN : HasRightLineDerivAt G 1 (s, s) (-d) :=
    (((hasDerivAt_id (0 : ℝ)).const_add (-s)).hasDerivWithinAt (s := Set.Ici 0)).congr
      (fun t ht ↦ h₂ t ht) (h₂ 0 le_rfl)
  intro h
  have hlin₁ := (h.hasFDerivAt.hasRightLineDerivAt d).bouligandDerivative_eq.symm.trans
    hP.bouligandDerivative_eq
  have hlin₂ := (h.hasFDerivAt.hasRightLineDerivAt (-d)).bouligandDerivative_eq.symm.trans
    hN.bouligandDerivative_eq
  rw [map_neg, hlin₁, neg_zero] at hlin₂
  exact zero_ne_one hlin₂

/-- The Chen–Chen–Kanzow penalty can only increase residual magnitude
relative to Fischer–Burmeister. -/
theorem abs_fischerBurmeister_le_abs_chenChenKanzow {q a b : ℝ} (hq : 0 ≤ q) :
    |fischerBurmeister a b| ≤ |chenChenKanzow q a b| := by
  by_cases hab : 0 < a ∧ 0 < b
  · have hn := (fischerBurmeister_neg_iff).mpr hab
    have hpen : 0 ≤ q * max 0 a * max 0 b := by positivity
    have hle : chenChenKanzow q a b ≤ fischerBurmeister a b := by
      unfold chenChenKanzow
      exact sub_le_self _ hpen
    rw [abs_of_neg hn, abs_of_neg (hle.trans_lt hn)]
    exact neg_le_neg hle
  · push Not at hab
    by_cases ha : 0 < a
    · simp [chenChenKanzow, max_eq_left (hab ha)]
    · simp [chenChenKanzow, max_eq_left (le_of_not_gt ha)]

/-- The Kanzow–Kleinmichel family is strongly semismooth, including
the minimum-function endpoint. -/
theorem isStronglySemismoothAt_kanzowKleinmichel {q : ℝ} (hq₀ : 0 ≤ q)
    (hq : q < 2) (p : ℝ × ℝ) :
    IsStronglySemismoothAt (fun x : ℝ × ℝ ↦ kanzowKleinmichel q x.1 x.2) p := by
  let S : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  let D : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  let A := (√(1 - q / 2) • D).prod (√(q / 2) • S)
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp A
  let V : (ℝ × ℝ) →L[ℝ] ℝ := (2 - q)⁻¹ • D
  have hnorm := (isStronglySemismoothAt_norm (L p)).comp (L.isStronglySemismoothAt p)
  have hcomp := IsStronglySemismoothAt.comp (f := fun x : ℝ × ℝ ↦ (‖L x‖, S x))
    (V.isStronglySemismoothAt (‖L p‖, S p)) (hnorm.prodMk (S.isStronglySemismoothAt p))
  have he : (fun x : ℝ × ℝ ↦ kanzowKleinmichel q x.1 x.2) =
      V ∘ (fun x ↦ (‖L x‖, S x)) := by
    funext x
    unfold kanzowKleinmichel
    have hL : ‖L x‖ = √((x.1 - x.2) ^ 2 + 2 * q * x.1 * x.2) := by
      change ‖WithLp.toLp 2 (A x)‖ = _
      rw [WithLp.prod_norm_eq_of_L2]
      change √(‖√(1 - q / 2) * (x.1 - x.2)‖ ^ 2 +
        ‖√(q / 2) * (x.1 + x.2)‖ ^ 2) = _
      simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (show 0 ≤ 1 - q / 2 by linarith),
        Real.sq_sqrt (show 0 ≤ q / 2 by positivity)]
      congr 1
      ring
    change _ = (2 - q)⁻¹ * (‖L x‖ - (x.1 + x.2))
    rw [hL, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hcomp

private theorem isStronglySemismoothAt_positivePart (x : ℝ) :
    IsStronglySemismoothAt (fun t : ℝ ↦ max 0 t) x := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h := IsStronglySemismoothAt.comp
    (f := fun t : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ t, ‖t‖))
    (L.isStronglySemismoothAt (x, ‖x‖))
    (((ContinuousLinearMap.id ℝ ℝ).isStronglySemismoothAt x).prodMk
      (isStronglySemismoothAt_norm x))
  have he : (fun t : ℝ ↦ max 0 t) =
      L ∘ (fun t ↦ (ContinuousLinearMap.id ℝ ℝ t, ‖t‖)) := by
    funext t
    change max 0 t = (1 / 2 : ℝ) * (t + ‖t‖)
    rcases le_total 0 t with ht | ht
    · rw [max_eq_right ht, Real.norm_of_nonneg ht]
      ring
    · rw [max_eq_left ht, Real.norm_of_nonpos ht]
      ring
  rw [he]
  exact h

/-- The Chen–Chen–Kanzow penalty preserves strong semismoothness. -/
theorem isStronglySemismoothAt_chenChenKanzow (q : ℝ) (p : ℝ × ℝ) :
    IsStronglySemismoothAt (fun x : ℝ × ℝ ↦ chenChenKanzow q x.1 x.2) p := by
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hP : IsStronglySemismoothAt (fun x : ℝ × ℝ ↦ max 0 x.1) p :=
    (isStronglySemismoothAt_positivePart p.1).comp (P.isStronglySemismoothAt p)
  have hQ : IsStronglySemismoothAt (fun x : ℝ × ℝ ↦ max 0 x.2) p :=
    (isStronglySemismoothAt_positivePart p.2).comp (Q.isStronglySemismoothAt p)
  let M (x : ℝ × ℝ) := x.1 * x.2
  have hM : ContDiff ℝ 2 M := by unfold M; fun_prop
  have hMD : ContDiffAt ℝ 1 (fderiv ℝ M) (max 0 p.1, max 0 p.2) :=
    hM.contDiffAt.fderiv_right (by norm_num)
  obtain ⟨K, U, hU, hK⟩ := hMD.exists_lipschitzOnWith
  have hM₁ : ContDiff ℝ 1 M := hM.of_le (by norm_num)
  have hM' := hM₁.contDiffAt.isStronglySemismoothAt_of_lipschitzOnWith_fderiv hU hK
  have hm := IsStronglySemismoothAt.comp (f := fun x : ℝ × ℝ ↦ (max 0 x.1, max 0 x.2))
    hM' (hP.prodMk hQ)
  let L : (ℝ × ℝ) →L[ℝ] ℝ := P - q • Q
  have h := IsStronglySemismoothAt.comp
    (f := fun x : ℝ × ℝ ↦ (fischerBurmeister x.1 x.2, M (max 0 x.1, max 0 x.2)))
    (L.isStronglySemismoothAt (fischerBurmeister p.1 p.2, M (max 0 p.1, max 0 p.2)))
    ((isStronglySemismoothAt_fischerBurmeister p).prodMk hm)
  convert h using 1
  funext x
  change fischerBurmeister x.1 x.2 - q * max 0 x.1 * max 0 x.2 =
    fischerBurmeister x.1 x.2 - q * (max 0 x.1 * max 0 x.2)
  ring

end Numlib.Optimization
