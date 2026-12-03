/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.KanzowKleinmichelSigns
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Signs of Chen–Chen–Kanzow residual derivatives
-/

open Filter Numlib.Optimization Set Topology

namespace Complementarity

local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

private noncomputable abbrev FB (p : Pair) := fischerBurmeister p.1 p.2
private noncomputable abbrev CCK (q : ℝ) (p : Pair) := chenChenKanzow q p.1 p.2

/-- The Chen–Chen–Kanzow penalty preserves the strict negative
Fischer–Burmeister sign set. -/
theorem chenChenKanzow_neg_iff {q a b : ℝ} (hq : 0 ≤ q) :
    chenChenKanzow q a b < 0 ↔ fischerBurmeister a b < 0 := by
  by_cases h : 0 < a ∧ 0 < b
  · have hn := fischerBurmeister_neg_iff.mpr h
    have hpen : 0 ≤ q * max 0 a * max 0 b := by positivity
    exact iff_of_true ((sub_le_self _ hpen).trans_lt hn) hn
  · by_cases ha : 0 < a
    · have hb : b ≤ 0 := not_lt.mp fun hb ↦ h ⟨ha, hb⟩
      simp [chenChenKanzow, max_eq_left hb]
    · simp [chenChenKanzow, max_eq_left (not_lt.mp ha)]

/-- A nonzero Chen–Chen–Kanzow residual is continuously differentiable. -/
theorem contDiffAt_chenChenKanzow_of_ne_zero {q : ℝ} (hq : 0 ≤ q) {p : Pair}
    (hp : CCK q p ≠ 0) : ContDiffAt ℝ 1 (CCK q) p := by
  have hd := (contDiff_chenChenKanzow_sq hq).contDiffAt.sqrt (pow_ne_zero 2 hp)
  have hD := (isStronglySemismoothAt_chenChenKanzow q p).1.self_of_nhds
  obtain ⟨_, _, hU, hL⟩ := hD.choose_spec.1
  have hc := (hL.continuousOn p (mem_of_mem_nhds hU)).continuousAt hU
  rcases lt_or_gt_of_ne hp with h | h
  · refine hd.neg.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
    simp [Real.sqrt_sq_eq_abs, abs_of_neg hy]
  · refine hd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hc h] with y hy
    simp [Real.sqrt_sq_eq_abs, abs_of_pos hy]

private theorem cck_not_differentiableAt_zero (q : ℝ) : ¬ DifferentiableAt ℝ (CCK q) 0 := by
  apply not_differentiableAt_zero_of_scalar_axis_slopes (c := 2) (by norm_num)
  · intro t ht
    simp [chenChenKanzow, fischerBurmeister, Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
  · intro t ht
    simp [chenChenKanzow, fischerBurmeister, Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
    ring

private theorem deriv_scaled_positivePart_bounds {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    0 ≤ deriv (fun t : ℝ ↦ c * max 0 t) a ∧ deriv (fun t : ℝ ↦ c * max 0 t) a ≤ c := by
  have hmon : Monotone (fun t : ℝ ↦ c * max 0 t) :=
    fun _ _ hxy ↦ mul_le_mul_of_nonneg_left (max_le_max_left _ hxy) hc
  refine ⟨hmon.deriv_nonneg, ?_⟩
  rw [← Real.norm_of_nonneg hmon.deriv_nonneg]
  apply norm_deriv_le_of_lip' hc
  have hL : LipschitzWith 1 (fun t : ℝ ↦ max 0 t) := LipschitzWith.id.const_max 0
  exact Eventually.of_forall fun t ↦ by
    have h := hL.dist_le_mul t a
    simp only [dist_eq_norm, NNReal.coe_one, one_mul] at h
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h hc

private theorem cck_axis_bounds {q : ℝ} (hq : 0 ≤ q) {p : Pair} (hp : p ≠ 0)
    (hd : DifferentiableAt ℝ (CCK q) p) :
    let A := fderiv ℝ FB p
    let B := fderiv ℝ (CCK q) p
    (A (1, 0) - q * max 0 p.2 ≤ B (1, 0) ∧ B (1, 0) ≤ A (1, 0)) ∧
    (A (0, 1) - q * max 0 p.1 ≤ B (0, 1) ∧ B (0, 1) ≤ A (0, 1)) := by
  dsimp only
  have hFB := ((contDiffAt_fischerBurmeister (n := 1) hp).differentiableAt one_ne_zero).hasFDerivAt
  have hD := hFB.sub hd.hasFDerivAt
  have h₁ := hD.comp_hasDerivAt p.1 (f := fun t : ℝ ↦ (t, p.2))
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h₂ := hD.comp_hasDerivAt p.2 (f := fun t : ℝ ↦ (p.1, t))
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have e₁ : (fun t : ℝ ↦ FB (t, p.2) - CCK q (t, p.2)) =
      fun t ↦ (q * max 0 p.2) * max 0 t := by
    funext t
    change FB (t, p.2) - chenChenKanzow q t p.2 = _
    unfold chenChenKanzow
    dsimp only [FB, Prod.fst, Prod.snd]
    ring
  have e₂ : (fun t : ℝ ↦ FB (p.1, t) - CCK q (p.1, t)) =
      fun t ↦ (q * max 0 p.1) * max 0 t := by
    funext t
    change FB (p.1, t) - chenChenKanzow q p.1 t = _
    unfold chenChenKanzow
    dsimp only [FB, Prod.fst, Prod.snd]
    ring
  change HasDerivAt (fun t : ℝ ↦ FB (t, p.2) - CCK q (t, p.2))
    (fderiv ℝ FB p (1, 0) - fderiv ℝ (CCK q) p (1, 0)) p.1 at h₁
  change HasDerivAt (fun t : ℝ ↦ FB (p.1, t) - CCK q (p.1, t))
    (fderiv ℝ FB p (0, 1) - fderiv ℝ (CCK q) p (0, 1)) p.2 at h₂
  rw [e₁] at h₁
  rw [e₂] at h₂
  have h₁' := deriv_scaled_positivePart_bounds (mul_nonneg hq (le_max_left 0 p.2)) p.1
  have h₂' := deriv_scaled_positivePart_bounds (mul_nonneg hq (le_max_left 0 p.1)) p.2
  rw [h₁.deriv] at h₁'
  rw [h₂.deriv] at h₂'
  exact ⟨⟨by linarith only [h₁'.2], by linarith only [h₁'.1]⟩,
    ⟨by linarith only [h₂'.2], by linarith only [h₂'.1]⟩⟩

private theorem cck_clarke_axis_bounds {q : ℝ} (hq : 0 ≤ q) {p : Pair} (hp : p ≠ 0)
    {J : Row} (hJ : J ∈ clarkeJacobianWithin (CCK q) univ p) :
    let A := fderiv ℝ FB p
    (A (1, 0) - q * max 0 p.2 ≤ J (1, 0) ∧ J (1, 0) ≤ A (1, 0)) ∧
    (A (0, 1) - q * max 0 p.1 ≤ J (0, 1) ∧ J (0, 1) ≤ A (0, 1)) := by
  have hcont := (contDiffAt_fischerBurmeister (n := 1) hp).continuousAt_fderiv one_ne_zero
  have haxis (d : Pair) (f : Pair → ℝ) (hf : Continuous f)
      (hrow : ∀ y, y ≠ 0 → DifferentiableAt ℝ (CCK q) y →
        fderiv ℝ FB y d - q * f y ≤ fderiv ℝ (CCK q) y d ∧
          fderiv ℝ (CCK q) y d ≤ fderiv ℝ FB y d) :
      fderiv ℝ FB p d - q * f p ≤ J d ∧ J d ≤ fderiv ℝ FB p d := by
    let L := ContinuousLinearMap.apply ℝ ℝ d
    let S : Set Row := {A | fderiv ℝ FB p d - q * f p ≤ L A} ∩ {A | L A ≤ fderiv ℝ FB p d}
    have hC : Convex ℝ S := (convex_halfSpace_ge L.toLinearMap.isLinear _).inter
      (convex_halfSpace_le L.toLinearMap.isLinear _)
    have hSub : limitingJacobianWithin (CCK q) univ p ⊆ S := by
      rintro A ⟨x, hx, hxt, hA⟩
      have hFB := L.continuous.continuousAt.tendsto.comp (hcont.tendsto.comp hxt)
      have hC := L.continuous.continuousAt.tendsto.comp hA
      have hPr : Tendsto (fun k ↦ q * f (x k)) atTop (𝓝 (q * f p)) :=
        tendsto_const_nhds.mul (hf.continuousAt.tendsto.comp hxt)
      have hb (n : ℕ) := hrow (x n)
        (fun he ↦ cck_not_differentiableAt_zero q (he ▸ (hx n).2)) (hx n).2
      exact ⟨le_of_tendsto_of_tendsto' (hFB.sub hPr) hC (fun n ↦ (hb n).1),
        le_of_tendsto_of_tendsto' hC hFB (fun n ↦ (hb n).2)⟩
    exact convexHull_min hSub hC hJ
  exact ⟨haxis (1, 0) (fun y ↦ max 0 y.2) (continuous_const.max continuous_snd)
      (fun _ hy hD ↦ (cck_axis_bounds hq hy hD).1),
    haxis (0, 1) (fun y ↦ max 0 y.1) (continuous_const.max continuous_fst)
      (fun _ hy hD ↦ (cck_axis_bounds hq hy hD).2)⟩

private theorem fb_fderiv_mem_kk_clarke {p : Pair} (hp : p ≠ 0) :
    fderiv ℝ FB p ∈ clarkeJacobianWithin (fun x : Pair ↦ kanzowKleinmichel 1 x.1 x.2) univ p := by
  have he : (fun x : Pair ↦ kanzowKleinmichel 1 x.1 x.2) = FB :=
    funext fun x ↦ kanzowKleinmichel_one x.1 x.2
  rw [he, (contDiffAt_fischerBurmeister (n := 1) hp).clarkeJacobianWithin_eq_singleton (mem_univ p)]
  exact mem_singleton _

private theorem cck_clarke_sign_bounds {q : ℝ} (hq : 0 ≤ q) {p : Pair}
    {J : Row} (hJ : J ∈ clarkeJacobianWithin (CCK q) univ p) :
    J (1, 0) ≤ 0 ∧ J (0, 1) ≤ 0 ∧ J (1, 0) + J (0, 1) ≤ -(1 / 2 : ℝ) := by
  refine clarkeJacobianWithin_nonpos_coefficients_of_fderiv (fun x _ hD ↦ ?_) hJ
  have hp : x ≠ 0 := fun he ↦ cck_not_differentiableAt_zero q (he ▸ hD)
  obtain ⟨ha, hb, hab⟩ := kanzowKleinmichel_clarke_bounds
    (by norm_num) (by norm_num) (fb_fderiv_mem_kk_clarke hp)
  obtain ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ := cck_axis_bounds hq hp hD
  exact ⟨h₁.trans ha, h₂.trans hb, (add_le_add h₁ h₂).trans hab⟩

/-- All Clarke derivatives of the Chen–Chen–Kanzow residual with
nonnegative penalty satisfy the signs for principal-block nonsingularity. -/
theorem hasResidualRowSigns_chenChenKanzow {q : ℝ} (hq : 0 ≤ q) {p : Pair} {J : Row}
    (hJ : J ∈ clarkeJacobianWithin (CCK q) univ p) :
    HasResidualRowSigns p J := by
  obtain ⟨ha, hb, hab⟩ := cck_clarke_sign_bounds hq hJ
  have hn : J (1, 0) < 0 ∨ J (0, 1) < 0 := by
    by_contra! hn
    linarith only [hab, hn.1, hn.2]
  by_cases hp : p = 0
  · exact ⟨ha, hb, fun h ↦ by simp [hp] at h, fun h ↦ by simp [hp] at h,
      fun _ ↦ Or.inr hp, hn⟩
  · obtain ⟨⟨haL, haU⟩, ⟨hbL, hbU⟩⟩ := cck_clarke_axis_bounds hq hp hJ
    have hFB := hasResidualRowSigns_kanzowKleinmichel
      (by norm_num) (by norm_num) (fb_fderiv_mem_kk_clarke hp)
    refine ⟨ha, hb, ?_, ?_, ?_, hn⟩
    · intro h
      have hz := hFB.2.2.1 h
      rw [hz, h.1, max_self, mul_zero, sub_zero] at hbL
      exact le_antisymm hb hbL
    · intro h
      have hz := hFB.2.2.2.1 h
      rw [hz, h.2, max_self, mul_zero, sub_zero] at haL
      exact le_antisymm ha haL
    · intro hz
      rw [hz] at haU
      exact hFB.2.2.2.2.1 (le_antisymm hFB.1 haU)

/-- Both coefficients in a Clarke derivative of a nonzero
Chen–Chen–Kanzow residual are strictly negative. -/
theorem strict_rowSigns_chenChenKanzow {q : ℝ} (hq : 0 ≤ q) {p : Pair} {J : Row}
    (hp : CCK q p ≠ 0) (hJ : J ∈ clarkeJacobianWithin (CCK q) univ p) :
    J (1, 0) < 0 ∧ J (0, 1) < 0 := by
  have hp₀ : p ≠ 0 := fun h ↦ hp (by simp [h, chenChenKanzow, fischerBurmeister])
  obtain ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ := cck_clarke_axis_bounds hq hp₀ hJ
  have hFB₀ : kanzowKleinmichel 1 p.1 p.2 ≠ 0 := by
    intro h
    exact hp ((chenChenKanzow_eq_zero_iff hq).mpr
      ((kanzowKleinmichel_eq_zero_iff (by norm_num) (by norm_num)).mp h))
  obtain ⟨h₁, h₂⟩ := strict_rowSigns_kanzowKleinmichel
    (by norm_num) (by norm_num) hFB₀ (fb_fderiv_mem_kk_clarke hp₀)
  exact ⟨ha.trans_lt h₁, hb.trans_lt h₂⟩

end Complementarity
