/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Bregman
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Scalar entropy examples of Bregman functions

The functions in Examples 12.7.4 and 12.7.5 of [facchinei2003finite]
are sums of these scalar examples.
-/

open Filter Set Metric ConvexAnalysis
open scoped Topology

namespace FacchineiPang.Chapter12

/-- Scalar entropy, with the value zero at the origin. -/
noncomputable def scalarEntropy (t : ℝ) : ℝ := t * Real.log t

/-- The sum of scalar entropies of the two endpoint slacks. -/
noncomputable def scalarBoxEntropy (a b t : ℝ) : ℝ :=
  scalarEntropy (t - a) + scalarEntropy (b - t)

private theorem gradient_real_of_hasDerivAt {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) :
    gradient f t = d := by
  have he := inner_gradient_left (𝕜 := ℝ) (f := f) (x := t) (y := (1 : ℝ))
  rw [Real.inner_apply, h.hasFDerivAt.fderiv] at he
  simpa using he

private theorem scalarEntropy_gradient {t : ℝ} (ht : 0 < t) :
    gradient scalarEntropy t = Real.log t + 1 :=
  gradient_real_of_hasDerivAt (Real.hasDerivAt_mul_log ht.ne')

private theorem entropy_contDiffAt {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 1 scalarEntropy t :=
  contDiffAt_id.mul (Real.contDiffAt_log.mpr ht.ne')

private theorem scalarEntropy_divergence (x : ℝ) {y : ℝ} (hy : 0 < y) :
    bregmanDivergence scalarEntropy x y = scalarEntropy x - x * Real.log y + y - x := by
  rw [bregmanDivergence, scalarEntropy_gradient hy, Real.inner_apply]
  unfold scalarEntropy
  ring

private theorem tendsto_entropy_divergence {x : ℝ} (hx : 0 ≤ x) {y : ℕ → ℝ}
    (hy : ∀ k, 0 < y k) (ht : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun k => bregmanDivergence scalarEntropy x (y k)) atTop (𝓝 0) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    refine ht.congr fun k => ?_
    rw [scalarEntropy_divergence 0 (hy k)]
    simp [scalarEntropy]
  · have hl : Tendsto (fun k => Real.log (y k)) atTop (𝓝 (Real.log x)) :=
      (Real.continuousAt_log hx.ne').tendsto.comp ht
    have he := (((tendsto_const_nhds (x := scalarEntropy x)).sub
      (hl.const_mul x)).add ht).sub_const x
    have hzero : scalarEntropy x - x * Real.log x + x - x = 0 := by unfold scalarEntropy; ring
    rw [hzero] at he
    exact he.congr fun k => (scalarEntropy_divergence x (hy k)).symm

private theorem entropy_sublevel_bounded {x : ℝ} (hx : 0 ≤ x) (η : ℝ) :
    Bornology.IsBounded {y ∈ Ioi (0 : ℝ) | bregmanDivergence scalarEntropy x y ≤ η} := by
  let t := 2 * x + 1
  have ht : 0 < t := by dsimp only [t]; linarith
  let B := η - scalarEntropy x + x * Real.log t + x
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2 * B, fun y ⟨hy, hD⟩ => ?_⟩
  have hy₀ : 0 < y := hy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy₀ ht)
  rw [Real.log_div hy₀.ne' ht.ne'] at hlog
  have hlogx := mul_le_mul_of_nonneg_left hlog hx
  have hfrac : x * (y / t) ≤ y / 2 := by
    have he : x / t ≤ 1 / 2 := (div_le_iff₀ ht).mpr (by dsimp only [t]; linarith)
    have he' := mul_le_mul_of_nonneg_right he hy₀.le
    calc
      _ = (x / t) * y := by ring
      _ ≤ _ := by linarith only [he']
  rw [scalarEntropy_divergence x hy₀] at hD
  rw [Real.norm_eq_abs, abs_of_pos hy₀]
  rw [mul_sub, mul_sub, mul_one] at hlogx
  dsimp only [B]
  linarith only [hD, hlogx, hfrac, hx]

/-- The entropy function is full-range on the nonnegative half-line. -/
theorem scalarEntropy_fullRange : IsFullRangeBregmanFunction scalarEntropy (Ici (0 : ℝ)) := by
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  refine ⟨⟨?_, isClosed_Ici, Real.strictConvexOn_mul_log,
    Real.continuous_mul_log.continuousOn, ?_, ?_, ?_⟩, ?_⟩
  · rw [hint]
    exact ⟨(1 : ℝ), (zero_lt_one : (0 : ℝ) < 1)⟩
  · rw [hint]
    exact fun x hx => (entropy_contDiffAt hx).contDiffWithinAt
  · rw [hint]
    exact fun x hx η => entropy_sublevel_bounded hx η
  · rw [hint]
    intro x y hy ht
    have hx := isClosed_Ici.mem_of_tendsto ht
      (Eventually.of_forall fun k => (show (0 : ℝ) < y k from hy k).le)
    exact tendsto_entropy_divergence hx hy ht
  · rw [hint]
    intro z _
    refine ⟨Real.exp (z - 1), Real.exp_pos _, ?_⟩
    rw [scalarEntropy_gradient (Real.exp_pos _), Real.log_exp, sub_add_cancel]

private theorem scalarBoxEntropy_strictConvexOn {a b : ℝ} :
    StrictConvexOn ℝ (Icc a b) (scalarBoxEntropy a b) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hne c d hc hd hcd => ?_⟩
  have hl : c * x + d * y - a = c * (x - a) + d * (y - a) := by
    rw [show d = 1 - c by linarith only [hcd]]
    ring
  have hr : b - (c * x + d * y) = c * (b - x) + d * (b - y) := by
    rw [show d = 1 - c by linarith only [hcd]]
    ring
  have h₁ := Real.strictConvexOn_mul_log.2 (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1)
    (show x - a ≠ y - a from fun he => hne (by linarith only [he])) hc hd hcd
  have h₂ := Real.convexOn_mul_log.2 (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2) hc.le hd.le hcd
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  unfold scalarBoxEntropy
  rw [hl, hr]
  unfold scalarEntropy
  linarith only [h₁, h₂]

private theorem scalarBoxEntropy_gradient {a b y : ℝ} (hy : y ∈ Ioo a b) :
    gradient (scalarBoxEntropy a b) y = Real.log (y - a) - Real.log (b - y) := by
  have h₁ := (Real.hasDerivAt_mul_log (sub_pos.mpr hy.1).ne').comp y
    ((hasDerivAt_id y).sub_const a)
  have h₂ := (Real.hasDerivAt_mul_log (sub_pos.mpr hy.2).ne').comp y
    ((hasDerivAt_id y).const_sub b)
  apply gradient_real_of_hasDerivAt
  convert h₁.add h₂ using 1
  · rfl
  · ring

private theorem box_divergence (a b x : ℝ) {y : ℝ} (hy : y ∈ Ioo a b) :
    bregmanDivergence (scalarBoxEntropy a b) x y =
      bregmanDivergence scalarEntropy (x - a) (y - a) +
        bregmanDivergence scalarEntropy (b - x) (b - y) := by
  rw [bregmanDivergence, scalarBoxEntropy_gradient hy, Real.inner_apply,
    scalarEntropy_divergence _ (sub_pos.mpr hy.1), scalarEntropy_divergence _ (sub_pos.mpr hy.2)]
  unfold scalarBoxEntropy scalarEntropy
  ring

/-- The sum of the two endpoint entropies is full-range on a finite interval. -/
theorem scalarBoxEntropy_fullRange {a b : ℝ} (hab : a < b) :
    IsFullRangeBregmanFunction (scalarBoxEntropy a b) (Icc a b) := by
  have hint : interior (Icc a b) = Ioo a b := interior_Icc
  refine ⟨⟨?_, isClosed_Icc, scalarBoxEntropy_strictConvexOn, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hint]
    exact nonempty_Ioo.2 hab
  · exact ((Real.continuous_mul_log.comp (continuous_id.sub continuous_const)).add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).continuousOn
  · rw [hint]
    intro z hz
    have ha : ContDiffAt ℝ 1 (fun x : ℝ => x - a) z := contDiffAt_id.sub contDiffAt_const
    have hb : ContDiffAt ℝ 1 (fun x : ℝ => b - x) z := contDiffAt_const.sub contDiffAt_id
    have hL := (entropy_contDiffAt (sub_pos.mpr hz.1)).comp z ha
    have hR := (entropy_contDiffAt (sub_pos.mpr hz.2)).comp z hb
    exact (hL.add hR).contDiffWithinAt
  · intro x hx η
    exact isCompact_Icc.isBounded.subset fun y hy => interior_subset hy.1
  · rw [hint]
    intro x y hy ht
    have hx : x ∈ Icc a b := isClosed_Icc.mem_of_tendsto ht
      (Eventually.of_forall fun k => Ioo_subset_Icc_self (hy k))
    have h₁ := tendsto_entropy_divergence (sub_nonneg.mpr hx.1)
      (fun k => sub_pos.mpr (hy k).1) (ht.sub_const a)
    have h₂ := tendsto_entropy_divergence (sub_nonneg.mpr hx.2)
      (fun k => sub_pos.mpr (hy k).2) (ht.const_sub b)
    have hh := h₁.add h₂
    rw [add_zero] at hh
    exact hh.congr fun k => (box_divergence a b x (hy k)).symm
  · rw [hint]
    intro z _
    let p := Real.exp z
    have hp : 0 < p := Real.exp_pos _
    have hden : 0 < 1 + p := by positivity
    let x := (a + b * p) / (1 + p)
    have hx₁ : x - a = (b - a) * p / (1 + p) := by dsimp only [x]; field_simp; ring
    have hx₂ : b - x = (b - a) / (1 + p) := by dsimp only [x]; field_simp; ring
    have hl : 0 < x - a := by rw [hx₁]; positivity
    have hr : 0 < b - x := by rw [hx₂]; exact div_pos (sub_pos.mpr hab) hden
    have hx : x ∈ Ioo a b := ⟨sub_pos.mp hl, sub_pos.mp hr⟩
    refine ⟨x, hx, ?_⟩
    rw [scalarBoxEntropy_gradient hx, ← Real.log_div hl.ne' hr.ne']
    have he : (x - a) / (b - x) = p := by
      rw [hx₁, hx₂]
      field_simp [hden.ne', (sub_pos.mpr hab).ne']
    rw [he, Real.log_exp]

end FacchineiPang.Chapter12
