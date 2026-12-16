/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Numlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# The Fischer–Burmeister complementarity residual

The Fischer–Burmeister function $\varphi(a, b) = \sqrt{a^2 + b^2} - a - b$ turns the scalar
complementarity condition $a \ge 0$, $b \ge 0$, $ab = 0$ into the single equation
$\varphi(a, b) = 0$.

## Main definitions

* `Numlib.Optimization.fischerBurmeister`: the residual $\sqrt{a^2 + b^2} - a - b$.

## Main results

* `Numlib.Optimization.fischerBurmeister_eq_zero_iff`: $\varphi(a, b) = 0$ if and only if $a \ge 0$,
  $b \ge 0$ and $ab = 0$.
* `Numlib.Optimization.contDiff_fischerBurmeister_sq`: the square of the residual is continuously
  differentiable on the plane.
* `Numlib.Optimization.chenChenKanzow_eq_zero_iff` and
  `Numlib.Optimization.contDiff_chenChenKanzow_sq` give these properties for the penalized variant.
-/

namespace Numlib.Optimization

/-- The **Fischer–Burmeister residual** of $a, b \in \mathbb{R}$:
$$\varphi(a, b) = \sqrt{a^2 + b^2} - a - b.$$
-/
noncomputable def fischerBurmeister (a b : ℝ) : ℝ :=
  √(a ^ 2 + b ^ 2) - a - b

/-- For $a, b \in \mathbb{R}$, the Fischer–Burmeister residual vanishes exactly at the solutions of
the scalar complementarity problem:
$$\sqrt{a^2 + b^2} - a - b = 0 \iff a \ge 0,\ b \ge 0 \text{ and } ab = 0.$$
-/
theorem fischerBurmeister_eq_zero_iff {a b : ℝ} :
    fischerBurmeister a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  unfold fischerBurmeister
  constructor
  · intro h
    have hs : √(a ^ 2 + b ^ 2) = a + b := by linarith
    have hsum : 0 ≤ a + b := by
      rw [← hs]
      exact Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
    rw [hs] at hsq
    have hab : a * b = 0 := by nlinarith
    rcases mul_eq_zero.mp hab with ha | hb
    · exact ⟨by simp [ha], by simpa [ha] using hsum, hab⟩
    · exact ⟨by simpa [hb] using hsum, by simp [hb], hab⟩
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.mp hab with h | h
    · simp [h, Real.sqrt_sq hb]
    · simp [h, Real.sqrt_sq ha]

/-- The Fischer–Burmeister function on the real plane is Lipschitz. -/
theorem exists_lipschitzWith_fischerBurmeister :
    ∃ K : NNReal, LipschitzWith K (fun p : ℝ × ℝ ↦ fischerBurmeister p.1 p.2) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap
  have hnorm (p : ℝ × ℝ) : ‖L p‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
    change ‖WithLp.toLp 2 p‖ = _
    rw [WithLp.prod_norm_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  refine ⟨1 * ‖L‖₊ + 1 + 1, ?_⟩
  simpa only [Function.comp_def, hnorm, fischerBurmeister] using
    ((lipschitzWith_one_norm.comp L.lipschitzWith).sub LipschitzWith.prod_fst).sub
      LipschitzWith.prod_snd

/-- The Fischer–Burmeister function is smooth away from the origin in the real plane. -/
theorem contDiffAt_fischerBurmeister {n : WithTop ℕ∞} {p : ℝ × ℝ} (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ fischerBurmeister q.1 q.2) p := by
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    by_contra! h
    apply hp
    have hs := le_antisymm h (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg p.1) (sq_nonneg p.2)).1 hs
    exact Prod.ext (sq_eq_zero_iff.1 ha) (sq_eq_zero_iff.1 hb)
  change ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ √(q.1 ^ 2 + q.2 ^ 2) - q.1 - q.2) p
  have hd : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  exact ((hd.sqrt hpos.ne').sub (by fun_prop)).sub (by fun_prop)

/-- The square of the Fischer–Burmeister function $(a,b)\mapsto \sqrt{a^2+b^2}-a-b$ is continuously
differentiable on the real plane. -/
theorem contDiff_fischerBurmeister_sq :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fischerBurmeister p.1 p.2 ^ 2) := by
  obtain ⟨_, hL⟩ := exists_lipschitzWith_fischerBurmeister
  refine hL.locallyLipschitz.contDiff_one_sq_of_ne_zero fun p hp ↦ contDiffAt_fischerBurmeister ?_
  rintro rfl
  exact hp (by simp [fischerBurmeister])

/-- The **Chen–Chen–Kanzow residual** is the Fischer–Burmeister residual minus $\tau$ times
the product of the positive parts of its arguments. -/
noncomputable def chenChenKanzow (τ a b : ℝ) : ℝ :=
  fischerBurmeister a b - τ * max 0 a * max 0 b

/-- For $\tau \ge 0$, the Chen–Chen–Kanzow residual vanishes precisely when both arguments
are nonnegative and their product vanishes. -/
theorem chenChenKanzow_eq_zero_iff {τ a b : ℝ} (hτ : 0 ≤ τ) :
    chenChenKanzow τ a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · have hneg : fischerBurmeister a b < 0 := by
        unfold fischerBurmeister
        have hs : √(a ^ 2 + b ^ 2) < a + b := by
          rw [Real.sqrt_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)]
          nlinarith [mul_pos ha hb]
        linarith
      constructor
      · intro h
        have hpen : 0 ≤ τ * max 0 a * max 0 b := by positivity
        exact (ne_of_lt (sub_neg_of_lt (hneg.trans_le hpen)) h).elim
      · exact fun h ↦ ((mul_pos ha hb).ne' h.2.2).elim
    · simpa only [chenChenKanzow, max_eq_left (le_of_not_gt hb), mul_zero, sub_zero] using
        (fischerBurmeister_eq_zero_iff (a := a) (b := b))
  · simpa only [chenChenKanzow, max_eq_left (le_of_not_gt ha), mul_zero, zero_mul, sub_zero] using
      (fischerBurmeister_eq_zero_iff (a := a) (b := b))

open Filter in
open scoped Topology in
/-- For a nonnegative penalty parameter $\tau$, the square of the Chen–Chen–Kanzow residual
is continuously differentiable on the real plane. -/
theorem contDiff_chenChenKanzow_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ chenChenKanzow τ p.1 p.2 ^ 2) := by
  obtain ⟨_, hL⟩ := exists_lipschitzWith_fischerBurmeister
  have h₁ : LocallyLipschitz (fun p : ℝ × ℝ ↦ max 0 p.1) :=
    LipschitzWith.prod_fst.locallyLipschitz.const_max 0
  have h₂ : LocallyLipschitz (fun p : ℝ × ℝ ↦ max 0 p.2) :=
    LipschitzWith.prod_snd.locallyLipschitz.const_max 0
  have hpoly : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ τ * p.1 * p.2) := by fun_prop
  have hpen : LocallyLipschitz (fun p : ℝ × ℝ ↦ τ * max 0 p.1 * max 0 p.2) := by
    simpa only [Function.comp_def] using hpoly.locallyLipschitz.comp (h₁.prodMk h₂)
  have hLL : LocallyLipschitz (fun p : ℝ × ℝ ↦ chenChenKanzow τ p.1 p.2) :=
    hL.locallyLipschitz.sub hpen
  refine hLL.contDiff_one_sq_of_ne_zero fun p hp ↦ ?_
  have hpn : p ≠ 0 := by
    rintro rfl
    exact hp (chenChenKanzow_eq_zero_iff hτ |>.2 ⟨le_rfl, le_rfl, mul_zero _⟩)
  have hfb := contDiffAt_fischerBurmeister (n := 1) hpn
  by_cases hneg₁ : p.1 < 0
  · apply hfb.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_lt continuousAt_const hneg₁] with q hq
    simp only [chenChenKanzow, max_eq_left hq.le, mul_zero, zero_mul, sub_zero]
  by_cases hneg₂ : p.2 < 0
  · apply hfb.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually_lt continuousAt_const hneg₂] with q hq
    simp only [chenChenKanzow, max_eq_left hq.le, mul_zero, sub_zero]
  have hab : p.1 * p.2 ≠ 0 := fun h ↦ hp <|
    (chenChenKanzow_eq_zero_iff hτ).2 ⟨le_of_not_gt hneg₁, le_of_not_gt hneg₂, h⟩
  have ha : 0 < p.1 := lt_of_le_of_ne (le_of_not_gt hneg₁) fun h ↦
    hab (by rw [← h, zero_mul])
  have hb : 0 < p.2 := lt_of_le_of_ne (le_of_not_gt hneg₂) fun h ↦
    hab (by rw [← h, mul_zero])
  have hs : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ τ * q.1 * q.2) p := by fun_prop
  apply (hfb.sub hs).congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt continuousAt_fst ha,
    continuousAt_const.eventually_lt continuousAt_snd hb] with q hq₁ hq₂
  simp only [chenChenKanzow, max_eq_right hq₁.le, max_eq_right hq₂.le]

/-- For $\tau>0$, the Chen–Chen–Kanzow residual fails to be differentiable at $(0,1)$. -/
theorem not_differentiableAt_chenChenKanzow_zero_one {τ : ℝ} (hτ : 0 < τ) :
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ chenChenKanzow τ p.1 p.2) (0, 1) := by
  intro hd
  have hline : DifferentiableAt ℝ (fun a : ℝ ↦ (a, (1 : ℝ))) 0 := by fun_prop
  have hc : DifferentiableAt ℝ (fun a : ℝ ↦ chenChenKanzow τ a 1) 0 := by
    simpa only [Function.comp_def] using
      DifferentiableAt.comp (f := fun a : ℝ ↦ (a, (1 : ℝ))) (x := 0) hd hline
  have hfb := (contDiffAt_fischerBurmeister (n := 1) (p := (0, 1)) (by simp)).differentiableAt
    one_ne_zero
  have hf : DifferentiableAt ℝ (fun a : ℝ ↦ fischerBurmeister a 1) 0 := by
    simpa only [Function.comp_def] using
      DifferentiableAt.comp (f := fun a : ℝ ↦ (a, (1 : ℝ))) (x := 0) hfb hline
  have hmax : DifferentiableAt ℝ (fun a : ℝ ↦ τ * max 0 a) 0 := by
    convert hf.sub hc using 1
    funext a
    simp only [Pi.sub_apply, chenChenKanzow, max_eq_right zero_le_one, mul_one, sub_sub_cancel]
  have heq : (fun a : ℝ ↦ |a|) = fun a : ℝ ↦ (2 / τ) * (τ * max 0 a) - a := by
    funext a
    by_cases ha : 0 ≤ a
    · rw [max_eq_right ha, abs_of_nonneg ha]
      field_simp
      ring
    · rw [max_eq_left (le_of_not_ge ha), abs_of_nonpos (le_of_not_ge ha), mul_zero, mul_zero,
        zero_sub]
  apply not_differentiableAt_abs_zero
  change DifferentiableAt ℝ (fun a : ℝ ↦ |a|) 0
  rw [heq]
  exact (hmax.const_mul (2 / τ)).sub differentiableAt_id

end Numlib.Optimization
