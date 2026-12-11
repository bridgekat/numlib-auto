/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Approximation
import Numlib.Optimization.FischerBurmeister.Clarke
import Numlib.Topology.Order.FirstCrossing
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.SequentialRegularity

/-!
# A rotating-field counterexample to the printed sequential FB convergence claim

Source: [facchinei2003finite], Volume II, Theorem 9.1.19, printed pages 817–818.
-/

open Bornology Complementarity ContinuousLinearMap Filter InnerProductSpace LineSearch Metric Set
open Numlib.Optimization
open scoped Topology

namespace FacchineiPang.Chapter09.RotatingFB

private noncomputable def amplitude (s : ℝ) := Real.exp (-s) / 16
private noncomputable def radius (s : ℝ) := 1 + amplitude s
private noncomputable def axisMerit (s : ℝ) := 2 * radius s ^ 2
private noncomputable def step (s : ℝ) := 4 * amplitude s * radius s
private noncomputable def state : ℕ → ℝ
  | 0 => 1
  | k + 1 => state k + step (state k)

private theorem amplitude_pos (s : ℝ) : 0 < amplitude s := div_pos (Real.exp_pos _) (by norm_num)

private theorem radius_pos (s : ℝ) : 0 < radius s := by
  unfold radius
  linarith [amplitude_pos s]

private theorem amplitude_hasDerivAt (s : ℝ) : HasDerivAt amplitude (-amplitude s) s := by
  unfold amplitude
  simpa only [Function.comp_def, neg_mul, mul_one, mul_neg, neg_div] using
    (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).div_const 16)

private theorem radius_hasDerivAt (s : ℝ) : HasDerivAt radius (-amplitude s) s :=
  (amplitude_hasDerivAt s).const_add 1

private theorem axisMerit_hasDerivAt (s : ℝ) : HasDerivAt axisMerit (-step s) s := by
  convert (((radius_hasDerivAt s).pow 2).const_mul 2) using 1
  · funext t
    rfl
  · simp [step]
    ring

private theorem step_pos (s : ℝ) : 0 < step s :=
  mul_pos (mul_pos (by norm_num) (amplitude_pos s)) (radius_pos s)

private theorem amplitude_le {s : ℝ} (hs : 0 ≤ s) : amplitude s ≤ 1 / 16 :=
  div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)) (by norm_num)

private theorem step_le_half {s : ℝ} (hs : 0 ≤ s) : step s ≤ 1 / 2 := by
  unfold step radius
  have h := amplitude_le hs
  have ha := (amplitude_pos s).le
  nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]

private theorem state_mono : StrictMono state :=
  strictMono_nat_of_lt_succ fun _ => lt_add_of_pos_right _ (step_pos _)

private theorem state_pos (k : ℕ) : 0 < state k :=
  zero_lt_one.trans_le (state_mono.monotone (Nat.zero_le k))

private theorem state_tendsto : Tendsto state atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  have hex : ∃ k, b ≤ state k := by
    by_contra! h
    have hstep (k : ℕ) : 4 * amplitude b ≤ step (state k) := by
      have ha : amplitude b ≤ amplitude (state k) := by
        unfold amplitude
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (h k).le)) (by norm_num)
      have hr : 1 ≤ radius (state k) := le_add_of_nonneg_right (amplitude_pos _).le
      calc
        _ ≤ 4 * amplitude (state k) * 1 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (by norm_num : 0 ≤ (4 : ℝ))
        _ ≤ _ := mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num) (amplitude_pos _).le)
    have hh (k : ℕ) : 1 + (k : ℝ) * (4 * amplitude b) ≤ state k := by
      induction k with
      | zero => norm_num [state]
      | succ k hk =>
        rw [Nat.cast_succ]
        change 1 + ((k : ℝ) + 1) * (4 * amplitude b) ≤ state k + step (state k)
        linarith only [hk, hstep k]
    obtain ⟨k, hk⟩ := exists_nat_gt (b / (4 * amplitude b))
    have hlt := (div_lt_iff₀ (mul_pos (by norm_num) (amplitude_pos b))).mp hk
    linarith only [hh k, h k, hlt]
  obtain ⟨k, hk⟩ := hex
  exact eventually_atTop.mpr ⟨k, fun j hj => hk.trans (state_mono.monotone hj)⟩

private theorem state_amplitude_zero : Tendsto (fun k => amplitude (state k)) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.2 state_tendsto)
  simpa only [amplitude, Function.comp_apply, zero_div] using he.div_const (16 : ℝ)

private theorem state_step_zero :
    Tendsto (fun k => state (k + 1) - state k) atTop (𝓝 0) := by
  have he : (fun k => state (k + 1) - state k) = fun k => step (state k) := by
    funext k
    change state k + step (state k) - state k = _
    abel
  rw [he]
  simpa only [step, radius, add_zero, mul_zero, zero_mul] using
    (state_amplitude_zero.const_mul 4).mul (state_amplitude_zero.const_add 1)

private theorem state_merit_tendsto : Tendsto (fun k => axisMerit (state k)) atTop (𝓝 2) := by
  simpa only [axisMerit, radius, add_zero, one_pow, mul_one] using
    ((state_amplitude_zero.const_add 1).pow 2).const_mul (2 : ℝ)

private theorem step_comparison {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc s (s + step s)) :
    step s / 4 ≤ step t := by
  have hts : t - s ≤ 1 / 2 := by linarith [ht.2, step_le_half hs]
  have he : (1 : ℝ) / 2 ≤ Real.exp (-(t - s)) := by
    linarith [Real.add_one_le_exp (-(t - s))]
  have ha : amplitude s / 2 ≤ amplitude t := by
    unfold amplitude
    rw [show -t = -s + (-(t - s)) by ring, Real.exp_add]
    have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (-s)).le
    linarith
  have hr : 1 ≤ radius t := le_add_of_nonneg_right (amplitude_pos t).le
  calc
    step s / 4 ≤ 2 * amplitude s := by
      have h := amplitude_le hs
      unfold step radius
      nlinarith [mul_nonneg (amplitude_pos s).le (sub_nonneg.mpr h)]
    _ ≤ 4 * amplitude t * 1 := by linarith
    _ ≤ step t := mul_le_mul_of_nonneg_left hr (by unfold amplitude; positivity)

private theorem axisMerit_armijo {s : ℝ} (hs : 0 ≤ s) :
    axisMerit (s + step s) ≤ axisMerit s - (1 / 4 : ℝ) * step s ^ 2 := by
  have hab : s < s + step s := lt_add_of_pos_right _ (step_pos _)
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope axisMerit hab
    (fun t _ => (axisMerit_hasDerivAt t).continuousAt.continuousWithinAt)
    (fun t _ => (axisMerit_hasDerivAt t).differentiableAt.differentiableWithinAt)
  rw [(axisMerit_hasDerivAt t).deriv, add_sub_cancel_left] at he
  have he' := (eq_div_iff (step_pos s).ne').mp he
  have hb := mul_le_mul_of_nonneg_right (step_comparison hs ⟨ht.1.le, ht.2.le⟩) (step_pos s).le
  nlinarith only [he', hb]

/-- Each phase is approached along indices tending to infinity. -/
private theorem exists_state_sine_tendsto (phase : ℝ) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun k => Real.sin (state (j k))) atTop (𝓝 (Real.sin phase)) := by
  let b (n : ℕ) := phase + (n : ℝ) * (2 * Real.pi)
  have hb : Tendsto b atTop atTop := by
    exact tendsto_atTop_add_const_left _ phase
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        (mul_pos (by norm_num : 0 < (2 : ℝ)) Real.pi_pos))
  obtain ⟨j, hj, h⟩ :=
    exists_tendsto_sub_zero_of_small_steps state_mono.monotone state_tendsto hb state_step_zero
  refine ⟨j, hj, ?_⟩
  have hphase : Tendsto (fun n => state (j n) - b n + phase) atTop (𝓝 phase) := by
    simpa only [zero_add] using h.add_const phase
  have h' := (Real.continuous_sin.tendsto phase).comp hphase
  convert h' using 1
  funext k
  have he : state (j k) - b k + phase = state (j k) - (k : ℝ) * (2 * Real.pi) := by
    unfold b
    ring
  rw [Function.comp_apply, he, Real.sin_sub_nat_mul_two_pi]

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "r" => fischerBurmeisterResidual
local notation "θ" => fischerBurmeisterMerit

private noncomputable def vec (p q s : ℝ) : E := WithLp.toLp 2 ![p, q, s]

private noncomputable def shape (s : ℝ) := (2 + Real.sin s) / 4
private noncomputable def u (s : ℝ) := (1 - shape s ^ 2) / (1 + shape s ^ 2)
private noncomputable def v (s : ℝ) := (2 * shape s) / (1 + shape s ^ 2)

private theorem shape_bounds (s : ℝ) : 1 / 4 ≤ shape s ∧ shape s ≤ 3 / 4 := by
  unfold shape
  constructor <;> linarith [Real.neg_one_le_sin s, Real.sin_le_one s]

private theorem u_pos (s : ℝ) : 0 < u s := by
  unfold u
  have h := shape_bounds s
  have hsum : 0 ≤ 3 / 4 + shape s := by linarith [h.1]
  have hmul := mul_nonneg (sub_nonneg.mpr h.2) hsum
  exact div_pos (by nlinarith only [hmul]) (by positivity)

private theorem v_pos (s : ℝ) : 0 < v s := by
  unfold v
  exact div_pos (by linarith [(shape_bounds s).1]) (by positivity)

private theorem unit (s : ℝ) : u s ^ 2 + v s ^ 2 = 1 := by
  have hn : 1 + shape s ^ 2 ≠ 0 := by positivity
  unfold u v
  field_simp
  ring

private theorem u_smooth : ContDiff ℝ 1 u := by
  have h : ContDiff ℝ 1 shape := by unfold shape; fun_prop
  exact (contDiff_const.sub (h.pow 2)).div (contDiff_const.add (h.pow 2))
    (fun _ => by positivity)

private theorem v_smooth : ContDiff ℝ 1 v := by
  have h : ContDiff ℝ 1 shape := by unfold shape; fun_prop
  exact ((contDiff_const (c := (2 : ℝ))).mul h).div (contDiff_const.add (h.pow 2))
    (fun _ => by positivity)

private noncomputable def proj (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

private noncomputable def radial (w : ℝ → ℝ) (s : ℝ) := -radius s * w s

private noncomputable def mix (x : E) := u (x 2) * x 0 + v (x 2) * x 1

private noncomputable def row (w : ℝ → ℝ) (x : E) :=
  radial w (x 2) - (w (x 2) / 2) * mix x

private noncomputable def F (x : E) : E := vec (row u x) (row v x) 0

private theorem radial_smooth {w : ℝ → ℝ} (h : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (radial w) := by
  have hr : ContDiff ℝ 1 radius := by unfold radius amplitude; fun_prop
  exact hr.neg.mul h

private theorem field_smooth : ContDiff ℝ 1 F := by
  have hm : ContDiff ℝ 1 mix := by
    exact ((u_smooth.comp (proj 2).contDiff).mul (proj 0).contDiff).add
      ((v_smooth.comp (proj 2).contDiff).mul (proj 1).contDiff)
  have hw {w : ℝ → ℝ} (h : ContDiff ℝ 1 w) : ContDiff ℝ 1 (row w) := by
    exact ((radial_smooth h).comp (proj 2).contDiff).sub
      (((h.comp (proj 2).contDiff).div_const 2).mul hm)
  refine (contDiff_piLp 2).mpr fun i => ?_
  fin_cases i
  · exact hw u_smooth
  · exact hw v_smooth
  · exact contDiff_const

private theorem field_axis (s : ℝ) :
    F (vec 0 0 s) = vec (radial u s) (radial v s) 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [F, vec, row, mix]

private theorem residual_axis (s : ℝ) (hs : 0 < s) :
    r F (vec 0 0 s) = vec (2 * radius s * u s) (2 * radius s * v s) 0 := by
  apply PiLp.ext
  intro i
  rw [fischerBurmeisterResidual_apply, field_axis]
  fin_cases i
  · change fischerBurmeister 0 (-radius s * u s) = 2 * radius s * u s
    simp [fischerBurmeister, Real.sqrt_sq_eq_abs, abs_of_pos (radius_pos s), abs_of_pos (u_pos s)]
    ring
  · change fischerBurmeister 0 (-radius s * v s) = 2 * radius s * v s
    simp [fischerBurmeister, Real.sqrt_sq_eq_abs, abs_of_pos (radius_pos s), abs_of_pos (v_pos s)]
    ring
  · change fischerBurmeister s 0 = 0
    simp [fischerBurmeister, Real.sqrt_sq_eq_abs, abs_of_pos hs]

private theorem merit_axis (s : ℝ) (hs : 0 < s) :
    θ F (vec 0 0 s) = axisMerit s := by
  rw [fischerBurmeisterMerit, residual_axis s hs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change (|2 * radius s * u s| ^ 2 + |2 * radius s * v s| ^ 2 + |(0 : ℝ)| ^ 2) / 2
      = axisMerit s
  norm_num only [sq_abs, abs_zero, zero_pow, add_zero]
  unfold axisMerit
  have h := congrArg (fun t : ℝ => (2 * radius s) ^ 2 * t) (unit s)
  linarith only [h]

private theorem mix_hasFDerivAt_axis (s : ℝ) :
    HasFDerivAt mix (u s • proj 0 + v s • proj 1) (vec 0 0 s) := by
  have ha := (u_smooth.differentiable one_ne_zero s).hasFDerivAt.comp (vec 0 0 s)
    (proj 2).hasFDerivAt
  have hb := (v_smooth.differentiable one_ne_zero s).hasFDerivAt.comp (vec 0 0 s)
    (proj 2).hasFDerivAt
  have hh := (ha.mul (proj 0).hasFDerivAt).add (hb.mul (proj 1).hasFDerivAt)
  convert hh using 1
  · rfl
  · ext d
    change u s * d 0 + v s * d 1 = u s * d 0 + 0 * _ + (v s * d 1 + 0 * _)
    ring

private theorem row_hasFDerivAt_axis (s : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    HasFDerivAt (row w)
      (deriv (radial w) s • proj 2 - (w s / 2) • (u s • proj 0 + v s • proj 1))
      (vec 0 0 s) := by
  have ha := ((radial_smooth hw).differentiable one_ne_zero s).hasDerivAt.hasFDerivAt
  have hb := ((hw.differentiable one_ne_zero s).hasDerivAt.div_const 2).hasFDerivAt
  have hh := (ha.comp (vec 0 0 s) (proj 2).hasFDerivAt).sub
    ((hb.comp (vec 0 0 s) (proj 2).hasFDerivAt).mul (mix_hasFDerivAt_axis s))
  convert hh using 1
  · rfl
  · ext d
    change deriv (radial w) s * d 2 - w s / 2 * (u s * d 0 + v s * d 1) =
      d 2 * deriv (radial w) s - (w s / 2 * (u s * d 0 + v s * d 1) +
        (u s * 0 + v s * 0) * (d 2 * (deriv w s / 2)))
    ring

private theorem axis_jacobian (s : ℝ) (d : E) :
    fderiv ℝ F (vec 0 0 s) d =
      vec (deriv (radial u) s * d 2 - u s / 2 * (u s * d 0 + v s * d 1))
        (deriv (radial v) s * d 2 - v s / 2 * (u s * d 0 + v s * d 1)) 0 := by
  apply PiLp.ext
  intro i
  have hh := (proj i).hasFDerivAt.comp (vec 0 0 s)
    (field_smooth.differentiable one_ne_zero (vec 0 0 s)).hasFDerivAt
  fin_cases i
  · have he := hh.fderiv.symm.trans (row_hasFDerivAt_axis s u_smooth).fderiv
    exact congrArg (fun H : E →L[ℝ] ℝ => H d) he
  · have he := hh.fderiv.symm.trans (row_hasFDerivAt_axis s v_smooth).fderiv
    exact congrArg (fun H : E →L[ℝ] ℝ => H d) he
  · have hz : HasFDerivAt (fun _ : E => (0 : ℝ)) 0 (vec 0 0 s) :=
      hasFDerivAt_const (𝕜 := ℝ) 0 _
    have he := hh.fderiv.symm.trans hz.fderiv
    exact congrArg (fun H : E →L[ℝ] ℝ => H d) he

private theorem radial_derivative_sum (s : ℝ) :
    u s * deriv (radial u) s + v s * deriv (radial v) s = amplitude s := by
  have hfun : (fun t => radial u t ^ 2 + radial v t ^ 2) = fun t => radius t ^ 2 := by
    funext t
    unfold radial
    calc
      _ = radius t ^ 2 * (u t ^ 2 + v t ^ 2) := by ring
      _ = _ := by rw [unit, mul_one]
  have hleft := (((radial_smooth u_smooth).differentiable one_ne_zero s).hasDerivAt.pow 2).add
    (((radial_smooth v_smooth).differentiable one_ne_zero s).hasDerivAt.pow 2)
  have hright := (radius_hasDerivAt s).pow 2
  change HasDerivAt (fun t => radial u t ^ 2 + radial v t ^ 2) _ s at hleft
  rw [hfun] at hleft
  have he := hleft.unique hright
  norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at he
  have he' : (-2 * radius s) *
      (u s * deriv (radial u) s + v s * deriv (radial v) s) =
      (-2 * radius s) * amplitude s := by
    dsimp [radial] at he
    linarith only [he]
  exact mul_left_cancel₀ (by linarith [radius_pos s]) he'

private noncomputable def weights (i : Fin 3) : ℝ × ℝ :=
  ![(-1, -2), (-1, -2), (0, -1)] i

private theorem weights_axis (s : ℝ) (hs : 0 < s) (i : Fin 3) :
    IsFischerBurmeisterWeights (residualCoordinate F i (vec 0 0 s)) (weights i) := by
  have hw (t : ℝ) (ht : 0 < t) :
      IsFischerBurmeisterWeights (0, -t) (-1, -2) := by
    refine ⟨by norm_num, fun _ => ?_⟩
    have hh : fischerBurmeisterRadius (0, -t) = t := by
      simp [fischerBurmeisterRadius, Real.sqrt_sq_eq_abs, abs_of_pos ht]
    simp [fischerBurmeisterWeights, hh, ht.ne']
    norm_num
  unfold residualCoordinate
  rw [field_axis]
  fin_cases i
  · change IsFischerBurmeisterWeights (0, -radius s * u s) (-1, -2)
    rw [neg_mul]
    exact hw _ (mul_pos (radius_pos s) (u_pos s))
  · change IsFischerBurmeisterWeights (0, -radius s * v s) (-1, -2)
    rw [neg_mul]
    exact hw _ (mul_pos (radius_pos s) (v_pos s))
  · change IsFischerBurmeisterWeights (s, 0) (0, -1)
    refine ⟨by norm_num, fun _ => ?_⟩
    have hh : fischerBurmeisterRadius (s, 0) = s := by
      simp [fischerBurmeisterRadius, Real.sqrt_sq_eq_abs, abs_of_pos hs]
    norm_num [fischerBurmeisterWeights, hh, hs.ne']

private noncomputable def H (s : ℝ) : E →L[ℝ] E :=
  assembleResidualRows fun i =>
    (fischerBurmeisterLinear (weights i)).comp (residualCoordinateModel F i (vec 0 0 s))

private theorem H_model (s : ℝ) (hs : 0 < s) :
    IsFischerBurmeisterLinearModel F (vec 0 0 s) (H s) :=
  ⟨weights, weights_axis s hs, fun _ _ => rfl⟩

private theorem H_entries (s : ℝ) (d : E) :
    (H s d) 0 = -d 0 - 2 * (fderiv ℝ F (vec 0 0 s) d) 0 ∧
    (H s d) 1 = -d 1 - 2 * (fderiv ℝ F (vec 0 0 s) d) 1 ∧ (H s d) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change (-1 : ℝ) * d 0 + (-2) * _ = _
    change (-1 : ℝ) * d 0 + (-2) * (fderiv ℝ F (vec 0 0 s) d) 0 = _
    ring
  · change (-1 : ℝ) * d 1 + (-2) * (fderiv ℝ F (vec 0 0 s) d) 1 = _
    ring
  · change (0 : ℝ) * d 2 + (-1) * (fderiv ℝ F (vec 0 0 s) d) 2 = 0
    rw [axis_jacobian]
    change 0 * d 2 + (-1) * 0 = _
    ring

private theorem H_dot (s : ℝ) (d : E) :
    u s * H s d 0 + v s * H s d 1 = -2 * amplitude s * d 2 := by
  obtain ⟨hz, ho, _⟩ := H_entries s d
  rw [hz, ho, axis_jacobian]
  change u s * (-d 0 - 2 * (deriv (radial u) s * d 2 - u s / 2 * (u s*d 0+v s*d 1))) +
    v s * (-d 1 - 2 * (deriv (radial v) s * d 2 - v s / 2 * (u s*d 0+v s*d 1))) = _
  have hsum := radial_derivative_sum s
  have he := congrArg (fun t : ℝ => t * d 2) hsum
  have hu := congrArg (fun t : ℝ => t * (u s * d 0 + v s * d 1)) (unit s)
  linarith only [he, hu]

private theorem axis_merit_fderiv {s : ℝ} (hs : 0 < s) (d : E) :
    fderiv ℝ (θ F) (vec 0 0 s) d = -step s * d 2 := by
  rw [fischerBurmeisterMerit_fderiv_eq_inner_of_model
    (field_smooth.differentiable one_ne_zero _) (H_model s hs), residual_axis s hs,
    PiLp.inner_apply, Fin.sum_univ_three]
  change H s d 0 * (2 * radius s * u s) + H s d 1 * (2 * radius s * v s) + H s d 2 * 0 = _
  have he := congrArg (fun t => 2 * radius s * t) (H_dot s d)
  unfold step
  linarith only [he]

private theorem axis_gradient {s : ℝ} (hs : 0 < s) :
    gradient (θ F) (vec 0 0 s) = vec 0 0 (-step s) := by
  apply (ext_iff_inner_right (𝕜 := ℝ)).mpr
  intro d
  rw [inner_gradient_left, axis_merit_fderiv hs, PiLp.inner_apply, Fin.sum_univ_three]
  change -step s * d 2 = d 0 * 0 + d 1 * 0 + d 2 * (-step s)
  ring

private noncomputable def xn (k : ℕ) : E := vec 0 0 (state k)
private noncomputable def dn (k : ℕ) : E := vec 0 0 (step (state k))
private noncomputable def T : E → Set (E →L[ℝ] E) :=
  residualNewtonModels (clarkeJacobianWithin (fun p : ℝ × ℝ => fischerBurmeister p.1 p.2) univ) F

private theorem T_approximation (x : E) : Newton.IsLinearApproximationAt (r F) T x :=
  isLinearApproximationAt_residualNewtonModels (a := x) field_smooth
    isLinearApproximationAt_fischerBurmeister_clarke

private theorem no_accepted_newton {s : ℝ} (hs : 0 < s) (d : E) :
    ¬ IsFischerBurmeisterNewtonDirection F 1 2 (H s) (vec 0 0 s) d := by
  rintro ⟨he, hd⟩
  have h0 := congrArg (fun w : E => w 0) he
  have h1 := congrArg (fun w : E => w 1) he
  rw [residual_axis s hs] at h0 h1
  change 2 * radius s * u s + H s d 0 = 0 at h0
  change 2 * radius s * v s + H s d 1 = 0 at h1
  have hu := congrArg (fun t : ℝ => (2 * radius s) * t) (unit s)
  have hdot := H_dot s d
  have hd2 : amplitude s * d 2 = radius s := by
    linear_combination (hdot - u s * h0 - v s * h1 + hu) / 2
  have hprod : 0 < amplitude s * d 2 := hd2.symm ▸ radius_pos s
  have hpositive : 0 < d 2 := pos_of_mul_pos_right hprod (amplitude_pos s).le
  have hlower : 16 * radius s ≤ d 2 := by
    have hh := mul_le_mul_of_nonneg_right (amplitude_le hs.le) hpositive.le
    linarith only [hh, hd2]
  have hupper : d 2 ≤ ‖d‖ := (le_abs_self _).trans (PiLp.norm_apply_le d 2)
  change fderiv ℝ (θ F) (vec 0 0 s) d ≤ -1 * ‖d‖ ^ (2 : ℝ) at hd
  rw [axis_merit_fderiv hs, Real.rpow_two] at hd
  have heq : -step s * d 2 = -(2 * radius s) ^ 2 := by
    unfold step
    linear_combination -4 * radius s * hd2
  rw [heq] at hd
  norm_num at hd
  nlinarith only [hlower.trans hupper, hd, radius_pos s, norm_nonneg d,
    sq_nonneg (‖d‖ - 16 * radius s)]

private theorem axis_direction {s : ℝ} (hs : 0 < s) :
    IsFischerBurmeisterSearchDirection F 1 2 (H s) (vec 0 0 s) (vec 0 0 (step s)) := by
  obtain ⟨d, hh⟩ := exists_fischerBurmeisterSearchDirection F 1 2 (H s) (vec 0 0 s)
  rcases hh with hn | ⟨he, hh⟩
  · exact (no_accepted_newton hs d hn).elim
  · right
    refine ⟨?_, hh⟩
    rw [axis_gradient hs]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [vec]

private theorem axis_step (s : ℝ) :
    vec 0 0 s + (1 : ℝ) • vec 0 0 (step s) = vec 0 0 (s + step s) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [vec]

private theorem exact_run :
    FischerBurmeisterLineSearchRun F T 1 2 (1 / 4) xn dn (H ∘ state) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hz
    have he := congrArg (fun w : E => w 2) hz
    rw [show xn k = vec 0 0 (state k) from rfl, axis_gradient (state_pos k)] at he
    change -step (state k) = 0 at he
    exact (step_pos (state k)).ne' (neg_eq_zero.mp he)
  · intro k
    exact ⟨fun i => fischerBurmeisterLinear (weights i),
      fun i => fischerBurmeisterLinear_mem_clarkeJacobianWithin (weights_axis _ (state_pos k) i),
      fun _ _ => rfl⟩
  · exact fun k => axis_direction (state_pos k)
  · intro k
    refine ⟨?_, fun j _ => Nat.zero_le j⟩
    change DiniArmijo (θ F) (1 / 4) (-fderiv ℝ (θ F) (xn k) (dn k))
      (xn k) (dn k) (dyadicStep 0)
    simp only [DiniArmijo, xn, dn, dyadicStep, pow_zero, axis_step]
    rw [merit_axis _ (add_pos (state_pos k) (step_pos (state k))), merit_axis _ (state_pos k),
      axis_merit_fderiv (state_pos k)]
    change axisMerit (state k + step (state k)) ≤
      axisMerit (state k) - (1 / 4 : ℝ) * 1 * -(-step (state k) * step (state k))
    convert axisMerit_armijo (state_pos k).le using 1
    ring
  · intro k
    change vec 0 0 (state k + step (state k)) = _
    simpa only [xn, dn, dyadicStep, pow_zero] using (axis_step (state k)).symm

private theorem axis_adjoint (s : ℝ) (z : E) :
    ((fderiv ℝ F (vec 0 0 s)).adjoint z) 0 = -(u s / 2) * (u s * z 0 + v s * z 1) ∧
    ((fderiv ℝ F (vec 0 0 s)).adjoint z) 1 = -(v s / 2) * (u s * z 0 + v s * z 1) := by
  have h (d : E) := (fderiv ℝ F (vec 0 0 s)).adjoint_inner_left d z
  have h0 := h (vec 1 0 0)
  have h1 := h (vec 0 1 0)
  rw [axis_jacobian] at h0 h1
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply] at h0 h1
  constructor
  · change _ * 1 + _ * 0 + _ * 0 =
      z 0 * (deriv (radial u) s * 0 - u s / 2 * (u s * 1 + v s * 0)) +
      z 1 * (deriv (radial v) s * 0 - v s / 2 * (u s * 1 + v s * 0)) + z 2 * 0 at h0
    linarith only [h0]
  · change _ * 0 + _ * 1 + _ * 0 =
      z 0 * (deriv (radial u) s * 0 - u s / 2 * (u s * 0 + v s * 1)) +
      z 1 * (deriv (radial v) s * 0 - v s / 2 * (u s * 0 + v s * 1)) + z 2 * 0 at h1
    linarith only [h1]

private theorem exists_phase_limits (phase : ℝ) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun k => u (state (j k))) atTop (𝓝 (u phase)) ∧
      Tendsto (fun k => v (state (j k))) atTop (𝓝 (v phase)) := by
  obtain ⟨j, hj, hh⟩ := exists_state_sine_tendsto phase
  have hshape : Tendsto (fun k => shape (state (j k))) atTop (𝓝 (shape phase)) :=
    (hh.const_add 2).div_const 4
  exact ⟨j, hj, ((hshape.pow 2).const_sub 1).div ((hshape.pow 2).const_add 1) (by positivity),
    (hshape.const_mul 2).div ((hshape.pow 2).const_add 1) (by positivity)⟩

private theorem regular_axis : IsFischerBurmeisterSequentiallyRegular F xn := by
  intro z w Z W hz hw hp _ hbound hcancel
  have hz2 (k : ℕ) : z k 2 = 0 := (hp k).1.1 2 (by rw [xn, residual_axis _ (state_pos k)]; rfl)
  have hw2 (k : ℕ) : w k 2 = 0 := (hp k).2.1 2 (by rw [xn, residual_axis _ (state_pos k)]; rfl)
  have coord {g : ℕ → E} {a : E} (h : Tendsto g atTop (𝓝 a)) (i : Fin 3) :
      Tendsto (fun k => g k i) atTop (𝓝 (a i)) := ((proj i).continuous.tendsto a).comp h
  have hz2' : Z 2 = 0 := tendsto_nhds_unique (coord hz 2)
    (by simpa only [hz2] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have hw2' : W 2 = 0 := tendsto_nhds_unique (coord hw 2)
    (by simpa only [hw2] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have hphase (phase : ℝ) :
      W 0 - u phase / 2 * (u phase * Z 0 + v phase * Z 1) = 0 ∧
      W 1 - v phase / 2 * (u phase * Z 0 + v phase * Z 1) = 0 := by
    obtain ⟨j, hj, hu, hv⟩ := exists_phase_limits phase
    have hz0 := (coord hz 0).comp hj
    have hz1 := (coord hz 1).comp hj
    have hdot := (hu.mul hz0).add (hv.mul hz1)
    have h0 := ((coord hw 0).comp hj).sub ((hu.div_const 2).mul hdot)
    have h1 := ((coord hw 1).comp hj).sub ((hv.div_const 2).mul hdot)
    constructor
    · apply tendsto_nhds_unique h0
      have htest := (coord hcancel 0).comp hj
      refine htest.congr fun k => ?_
      change w (j k) 0 + ((fderiv ℝ F (vec 0 0 (state (j k)))).adjoint (z (j k))) 0 =
        w (j k) 0 - u (state (j k)) / 2 *
          (u (state (j k)) * z (j k) 0 + v (state (j k)) * z (j k) 1)
      rw [(axis_adjoint _ _).1]
      ring
    · apply tendsto_nhds_unique h1
      have htest := (coord hcancel 1).comp hj
      refine htest.congr fun k => ?_
      change w (j k) 1 + ((fderiv ℝ F (vec 0 0 (state (j k)))).adjoint (z (j k))) 1 =
        w (j k) 1 - v (state (j k)) / 2 *
          (u (state (j k)) * z (j k) 0 + v (state (j k)) * z (j k) 1)
      rw [(axis_adjoint _ _).2]
      ring
  obtain ⟨h0, h1⟩ := hphase 0
  obtain ⟨h2, h3⟩ := hphase (Real.pi / 2)
  norm_num [u, v, shape, Real.sin_pi_div_two] at h0 h1 h2 h3
  have hz0 : Z 0 = 0 := by linarith only [h0, h1, h2, h3]
  have hz1 : Z 1 = 0 := by linarith only [h0, h1, h2, h3]
  have hw0 : W 0 = 0 := by linarith only [h0, h1, hz0, hz1]
  have hw1 : W 1 = 0 := by linarith only [h0, h1, hz0, hz1]
  have hz' : Z = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hz0
    · exact hz1
    · exact hz2'
  have hw' : W = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2'
  rw [hz'] at hz
  rw [hw'] at hw
  have hh : Tendsto (fun k => ‖w k‖ + ‖z k‖) atTop (𝓝 0) := by
    simpa only [norm_zero, add_zero] using hw.norm.add hz.norm
  obtain ⟨δ, hδ, hb⟩ := hbound
  exact (not_le_of_gt hδ) (ge_of_tendsto hh hb)

private abbrev Q := ℝ × ℝ × ℝ × ℝ
private abbrev Q' := ℝ × ℝ × ℝ × ℝ × ℝ

private noncomputable def controls (x : E) : Q :=
  (x 0, x 1, Real.sin (x 2), Real.exp (-(x 2)))

private noncomputable def data (x : E) : Q' :=
  (x 0, x 1, Real.sin (x 2), Real.exp (-(x 2)), Real.cos (x 2))

private def dataFirst (q : Q') : Q := (q.1, q.2.1, q.2.2.1, q.2.2.2.1)

private noncomputable def controlsJac (q : Q') : E →L[ℝ] Q :=
  (proj 0).prod ((proj 1).prod ((q.2.2.2.2 • proj 2).prod
    (-q.2.2.2.1 • proj 2)))

private theorem continuous_clm_prod {X V W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : X → E →L[ℝ] V} {g : X → E →L[ℝ] W} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (f x).prod (g x) :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hf.prodMk hg)

private theorem controlsJac_continuous : Continuous controlsJac := by
  exact continuous_clm_prod continuous_const
    (continuous_clm_prod continuous_const (continuous_clm_prod
      ((continuous_snd.snd.snd.snd).smul continuous_const)
      ((continuous_snd.snd.snd.fst).neg.smul continuous_const)))

private noncomputable def uFrom (p : ℝ) := (1 - ((2 + p) / 4) ^ 2) / (1 + ((2 + p) / 4) ^ 2)
private noncomputable def vFrom (p : ℝ) := (2 * ((2 + p) / 4)) / (1 + ((2 + p) / 4) ^ 2)

private noncomputable def rowFrom (w : ℝ → ℝ) (q : Q) :=
  -(1 + q.2.2.2 / 16) * w q.2.2.1 -
    (w q.2.2.1 / 2) * (uFrom q.2.2.1 * q.1 + vFrom q.2.2.1 * q.2.1)

private noncomputable def FFrom (q : Q) : E := vec (rowFrom uFrom q) (rowFrom vFrom q) 0

private theorem FFrom_smooth : ContDiff ℝ 1 FFrom := by
  have hq : ContDiff ℝ 1 (fun p : ℝ => (2 + p) / 4) :=
    (contDiff_const.add contDiff_id).div_const 4
  have hd := (contDiff_const (c := (1 : ℝ))).add (hq.pow 2)
  have hu : ContDiff ℝ 1 uFrom :=
    (contDiff_const.sub (hq.pow 2)).div hd (fun _ => by positivity)
  have hv : ContDiff ℝ 1 vFrom :=
    (contDiff_const.mul hq).div hd (fun _ => by positivity)
  have hw {w : ℝ → ℝ} (h : ContDiff ℝ 1 w) : ContDiff ℝ 1 (rowFrom w) := by
    unfold rowFrom
    fun_prop
  refine (contDiff_piLp 2).mpr fun i => ?_
  fin_cases i
  · exact hw hu
  · exact hw hv
  · exact contDiff_const

private theorem controls_hasFDerivAt (x : E) :
    HasFDerivAt controls (controlsJac (data x)) x := by
  have hsin := (Real.hasDerivAt_sin (x 2)).hasFDerivAt.comp x (proj 2).hasFDerivAt
  have hexp := ((Real.hasDerivAt_exp (-(x 2))).comp (x 2)
    (hasDerivAt_neg (x 2))).hasFDerivAt.comp x (proj 2).hasFDerivAt
  have hh := (proj 0).hasFDerivAt.prodMk ((proj 1).hasFDerivAt.prodMk (hsin.prodMk hexp))
  convert hh using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro d
    change ((d 0, d 1, Real.cos (x 2) * d 2, -Real.exp (-(x 2)) * d 2) : Q) =
      (d 0, d 1, d 2 * Real.cos (x 2), d 2 * (Real.exp (-(x 2)) * -1))
    simp only [Prod.mk.injEq, true_and]
    constructor <;> ring

private noncomputable def DFrom (q : Q') : E →L[ℝ] E :=
  (fderiv ℝ FFrom (dataFirst q)).comp (controlsJac q)

private theorem DFrom_continuous : Continuous DFrom :=
  ((FFrom_smooth.continuous_fderiv one_ne_zero).comp
    (by unfold dataFirst; fun_prop)).clm_comp controlsJac_continuous

private theorem fderiv_from_data (x : E) : fderiv ℝ F x = DFrom (data x) := by
  exact (((FFrom_smooth.differentiable one_ne_zero (controls x)).hasFDerivAt).comp x
    (controls_hasFDerivAt x)).fderiv

private theorem data_lipschitz :
    LipschitzOnWith 1 data {x : E | 0 ≤ x 2} := by
  have hp (i : Fin 3) : LipschitzWith 1 (fun x : E => x i) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact PiLp.norm_apply_le (x - y) i
  have he : LipschitzOnWith 1 (fun t : ℝ => Real.exp (-t)) (Ici 0) := by
    have h (t : ℝ) : HasDerivAt (fun t' : ℝ => Real.exp (-t')) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ => (h x).differentiableAt) (fun x hx => ?_)
    change ‖deriv (fun t : ℝ => Real.exp (-t)) x‖ ≤ 1
    rw [(h x).deriv, norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hex := he.comp (hp 2).lipschitzOnWith
    (show MapsTo (fun x : E => x 2) {x : E | 0 ≤ x 2} (Ici 0) from fun _ hx => hx)
  unfold data
  simpa only [Function.comp_def, one_mul, sup_idem] using (hp 0).lipschitzOnWith.prodMk
    ((hp 1).lipschitzOnWith.prodMk ((Real.lipschitzWith_sin.comp (hp 2)).lipschitzOnWith.prodMk
      (hex.prodMk (Real.lipschitzWith_cos.comp (hp 2)).lipschitzOnWith)))

private theorem data_mem_ball {x : E} (h0 : |x 0| ≤ 1) (h1 : |x 1| ≤ 1) (h2 : 0 ≤ x 2) :
    data x ∈ closedBall (0 : Q') 1 := by
  have he : |Real.exp (-(x 2))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h2)
  rw [mem_closedBall, dist_zero_right]
  change max |x 0| (max |x 1| (max |Real.sin (x 2)|
    (max |Real.exp (-(x 2))| |Real.cos (x 2)|))) ≤ 1
  exact max_le h0 (max_le h1 (max_le (Real.abs_sin_le_one _) (max_le he (Real.abs_cos_le_one _))))

private theorem state_ge_one (k : ℕ) : 1 ≤ state k := state_mono.monotone (Nat.zero_le k)

private theorem uniform_axis : UniformlyContinuousNearSet (fderiv ℝ F) (range xn) := by
  have hc := (isCompact_closedBall (0 : Q') 1).uniformContinuousOn_of_continuous
    DFrom_continuous.continuousOn
  intro ε hε
  obtain ⟨d, hd, hh⟩ := Metric.uniformContinuousOn_iff_le.mp hc ε hε
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  rintro _ ⟨k, rfl⟩ y hy
  have hdxy := hy.trans (min_le_right _ _)
  have hcoord (i : Fin 3) : |y i - xn k i| ≤ 1 :=
    show ‖(y - xn k) i‖ ≤ 1 from (PiLp.norm_apply_le (y - xn k) i).trans
      (by simpa only [dist_eq_norm] using hdxy)
  have hy0 : |y 0| ≤ 1 := by simpa [xn, vec] using hcoord 0
  have hy1 : |y 1| ≤ 1 := by simpa [xn, vec] using hcoord 1
  have hy2 : 0 ≤ y 2 := by
    have ht := (abs_le.mp (hcoord 2)).1
    change -(1 : ℝ) ≤ y 2 - state k at ht
    linarith [state_ge_one k]
  rw [fderiv_from_data, fderiv_from_data]
  have hx : data (xn k) ∈ closedBall (0 : Q') 1 :=
    data_mem_ball (by norm_num [xn, vec]) (by norm_num [xn, vec]) (state_pos k).le
  apply hh _ (data_mem_ball hy0 hy1 hy2) _ hx
  exact (data_lipschitz.dist_le_mul y hy2 (xn k) (state_pos k).le).trans
    (by simpa only [NNReal.coe_one, one_mul] using hy.trans (min_le_left _ _))

private theorem bounded_axis : IsBounded (fderiv ℝ F '' range xn) := by
  refine ((isCompact_closedBall (0 : Q') 1).image DFrom_continuous).isBounded.subset ?_
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨data (xn k), data_mem_ball (by norm_num [xn, vec]) (by norm_num [xn, vec])
    (state_pos k).le, (fderiv_from_data _).symm⟩

private theorem sign_axis : HasFischerBurmeisterConstantSignPattern F xn := by
  intro k i
  have hr (j : ℕ) :
      r F (xn j) = vec (2 * radius (state j) * u (state j))
        (2 * radius (state j) * v (state j)) 0 := residual_axis _ (state_pos j)
  dsimp only
  rw [hr k, hr 0]
  have hsign {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      (a = 0 ↔ b = 0) ∧ (a < 0 ↔ b < 0) ∧ (0 < a ↔ 0 < b) := by
    simp only [ha.ne', hb.ne', not_lt.mpr ha.le, not_lt.mpr hb.le, ha, hb, iff_self, and_self]
  fin_cases i
  · exact hsign (mul_pos (mul_pos (by norm_num) (radius_pos _)) (u_pos _))
      (mul_pos (mul_pos (by norm_num) (radius_pos _)) (u_pos _))
  · exact hsign (mul_pos (mul_pos (by norm_num) (radius_pos _)) (v_pos _))
      (mul_pos (mul_pos (by norm_num) (radius_pos _)) (v_pos _))
  · norm_num [vec]

/-- The conclusion of the printed Theorem 9.1.19 can fail along an actual infinite
run satisfying ordinary sequential FB regularity and the stated Jacobian bounds. -/
theorem theorem_9_1_19_algorithm_counterexample :
    ∃ (G : E → E) (U : E → Set (E →L[ℝ] E)) (x d : ℕ → E)
      (A : ℕ → E →L[ℝ] E) (i : ℕ → ℕ),
      ContDiff ℝ 1 G ∧ (∀ y, Newton.IsLinearApproximationAt (r G) U y) ∧
      algorithm_9_1_10 G U 1 2 (1 / 4) x d A i ∧
      (∀ k, IsFischerBurmeisterDiagonalModel G (x k) (A k)) ∧
      UniformlyContinuousNearSet (fderiv ℝ G) (range x) ∧
      IsBounded (fderiv ℝ G '' range x) ∧
      (∀ k, ¬ IsNonlinearSolution G (x k)) ∧ HasFischerBurmeisterConstantSignPattern G x ∧
      IsFischerBurmeisterSequentiallyRegular G x ∧
      Tendsto (fun k => θ G (x k)) atTop (𝓝 2) := by
  refine ⟨F, T, xn, dn, H ∘ state, fun _ => 0, field_smooth, T_approximation, exact_run,
    fun k => (H_model _ (state_pos k)).isFischerBurmeisterDiagonalModel, uniform_axis,
    bounded_axis, ?_, sign_axis, regular_axis, ?_⟩
  · intro k hk
    exact exact_run.nonstationary k (gradient_fischerBurmeisterMerit_eq_zero_of_residual_eq_zero
      (field_smooth.differentiable one_ne_zero _)
      ((isNonlinearSolution_iff_fischerBurmeisterResidual_eq_zero _ _).mp hk))
  · convert state_merit_tendsto using 1
    funext k
    exact merit_axis _ (state_pos k)

end FacchineiPang.Chapter09.RotatingFB
