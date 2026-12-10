/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Numlib.Nonlinear.Order
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.ConstrainedLineSearch

/-!
# A constrained FB fallback with a linear rate

Source: [facchinei2003finite], Volume II, Theorem 9.1.40(c)(ii)–(iii), pp. 847–848.
The remote solution of each linearized complementarity problem fails the
descent test, and the gradient-projection fallback accepts half steps only.
-/

open Complementarity Filter InnerProductSpace Metric Optimization LineSearch Set Topology
  Numlib.Optimization

namespace FacchineiPang.Chapter09

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "K" => nonnegOrthant (Fin 1)

private noncomputable def clColumn : ℝ →L[ℝ] E :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap

@[simp] private theorem clColumn_apply (t : ℝ) (j : Fin 1) : clColumn t j = t := rfl

private theorem clColumn_of_coordinate (z : E) : clColumn (z 0) = z := by
  ext j
  rw [clColumn_apply, show j = 0 from Subsingleton.elim _ _]

private theorem clColumn_norm (t : ℝ) : ‖clColumn t‖ = |t| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, clColumn_apply, sq_abs]

private theorem clColumn_sub_norm (s t : ℝ) : ‖clColumn s - clColumn t‖ = |s - t| := by
  rw [← map_sub, clColumn_norm]

private noncomputable def clEnvelope (t : ℝ) : ℝ := 3 / 4 + (5 / 4) * (t - 1) ^ 2

private theorem clEnvelope_pos (t : ℝ) : 0 < clEnvelope t := by
  unfold clEnvelope
  positivity

private noncomputable def clScalar (t : ℝ) : ℝ :=
  (t ^ 2 - clEnvelope t ^ 2) / (2 * clEnvelope t)

private noncomputable def clField (x : E) : E := clColumn (clScalar (x 0))

private theorem clScalar_smooth : ContDiff ℝ ⊤ clScalar := by
  have hL : ContDiff ℝ ⊤ clEnvelope := by unfold clEnvelope; fun_prop
  have hDenom : ContDiff ℝ ⊤ (fun t ↦ 2 * clEnvelope t) := contDiff_const.mul hL
  unfold clScalar
  exact ((contDiff_id.pow 2).sub (hL.pow 2)).div hDenom
    (fun t ↦ mul_ne_zero two_ne_zero (clEnvelope_pos t).ne')

private theorem clScalar_contDiff : ContDiff ℝ 1 clScalar :=
  clScalar_smooth.of_le le_top

private theorem clField_smooth : ContDiff ℝ ⊤ clField := by
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  exact clColumn.contDiff.comp (clScalar_smooth.comp P.contDiff)

private theorem clScalar_root : clScalar 2 = 0 := by norm_num [clScalar, clEnvelope]

private theorem clScalar_deriv_root : deriv clScalar 2 = -(3 / 2) := by
  have hL : HasDerivAt clEnvelope (5 / 2) 2 := by
    unfold clEnvelope
    convert ((((hasDerivAt_id (2 : ℝ)).sub_const 1).pow 2).const_mul (5 / 4)).const_add (3 / 4)
      using 1 <;> norm_num [id]
  unfold clScalar
  have hh := ((hasDerivAt_pow 2 (2 : ℝ)).sub (hL.pow 2)).div (hL.const_mul 2)
    (by norm_num [clEnvelope])
  change deriv (((fun x : ℝ ↦ x ^ 2) - clEnvelope ^ 2) / fun y ↦ 2 * clEnvelope y) 2 = _
  rw [hh.deriv]
  norm_num [clEnvelope, Pi.sub_apply, Pi.pow_apply]

private theorem clField_fderiv (x v : E) (j : Fin 1) :
    fderiv ℝ clField x v j = deriv clScalar (x 0) * v 0 := by
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hf := (clScalar_contDiff.differentiable one_ne_zero (x 0)).hasDerivAt
  have hC := hf.comp_hasFDerivAt x P.hasFDerivAt
  have hD := clColumn.hasFDerivAt.comp x hC
  change fderiv ℝ (clColumn ∘ clScalar ∘ P) x v j = _
  rw [hD.fderiv]
  simp [P, smul_eq_mul]

private theorem clScalar_residual (t : ℝ) :
    fischerBurmeister t (clScalar t) = clEnvelope t - t := by
  have hL := clEnvelope_pos t
  have hsum : clEnvelope t + clScalar t =
      (t ^ 2 + clEnvelope t ^ 2) / (2 * clEnvelope t) := by
    unfold clScalar
    field_simp
    ring
  have hp : 0 ≤ clEnvelope t + clScalar t := by rw [hsum]; positivity
  have hs : t ^ 2 + clScalar t ^ 2 = (clEnvelope t + clScalar t) ^ 2 := by
    unfold clScalar
    field_simp [hL.ne']
    ring
  unfold fischerBurmeister
  rw [hs, Real.sqrt_sq hp]
  ring

private noncomputable def clFactor (s : ℝ) : ℝ :=
  9 / 4 + (45 / 8) * s + (25 / 8) * s ^ 2

private noncomputable def clSlope (s : ℝ) : ℝ := s * clFactor s

private noncomputable def clMerit (t : ℝ) : ℝ :=
  ((t - 2) * (3 / 2 + (5 / 4) * (t - 2))) ^ 2 / 2

private theorem clMerit_formula (x : E) :
    fischerBurmeisterMerit clField x = clMerit (x 0) := by
  rw [fischerBurmeisterMerit_eq_sum, Fin.sum_univ_one]
  change fischerBurmeister (x 0) (clScalar (x 0)) ^ 2 / 2 = _
  rw [clScalar_residual]
  unfold clMerit clEnvelope
  ring

private theorem clMerit_fderiv (x v : E) :
    fderiv ℝ (fischerBurmeisterMerit clField) x v = clSlope (x 0 - 2) * v 0 := by
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hd₁ := (hasDerivAt_id (x 0)).sub_const 2
  have hd₂ := (hd₁.const_mul (5 / 4 : ℝ)).const_add (3 / 2)
  have hd : HasDerivAt clMerit (clSlope (x 0 - 2)) (x 0) := by
    unfold clMerit clSlope clFactor
    convert ((hd₁.mul hd₂).pow 2).div_const 2 using 1
    · funext t
      simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [Pi.mul_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
  rw [funext clMerit_formula]
  change fderiv ℝ (clMerit ∘ P) x v = _
  rw [(hd.comp_hasFDerivAt x P.hasFDerivAt).fderiv]
  simp [P, smul_eq_mul]

private theorem clMerit_gradient (x : E) (j : Fin 1) :
    gradient (fischerBurmeisterMerit clField) x j = clSlope (x 0 - 2) := by
  have h := inner_gradient_left (f := fischerBurmeisterMerit clField) (x := x) (y := clColumn 1)
  simp only [PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply, clColumn_apply,
    clMerit_fderiv, mul_one] at h
  rwa [show j = 0 from Subsingleton.elim _ _]

private theorem clField_stronglyStable : IsVIStronglyStableSolution K clField (clColumn 2) := by
  let a := clColumn 2
  have hsol : IsVariationalInequalitySolution clField 0 0 K a := by
    apply isVariationalInequalitySolution_iff_isNonlinearSolution.mpr
    exact isNonlinearSolution_iff.mpr (by intro j; norm_num [a, clField, clScalar_root])
  have hdc := clScalar_contDiff.continuous_deriv le_rfl
  obtain ⟨δ, hδ, hdb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hdc.continuousAt.eventually (gt_mem_nhds (show deriv clScalar 2 < -1 by
      rw [clScalar_deriv_root]; norm_num)))
  let r := min (δ / 2) 1
  have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr₁ : r ≤ 1 := min_le_right _ _
  have hSlope (s t : ℝ) (hs : s ∈ Icc (2 - r) (2 + r))
      (ht : t ∈ Icc (2 - r) (2 + r)) (hst : s < t) :
      clScalar t - clScalar s ≤ -(t - s) := by
    obtain ⟨w, hw, hEq⟩ := exists_hasDerivAt_eq_slope clScalar (deriv clScalar) hst
      clScalar_contDiff.continuous.continuousOn (fun u _ ↦
        (clScalar_contDiff.differentiable one_ne_zero u).hasDerivAt)
    have hwδ : w ∈ ball 2 δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [hs.1, ht.2, hw.1, hw.2, hrδ]
    have hd := (hdb w hwδ).le
    rw [hEq, div_le_iff₀ (sub_pos.mpr hst)] at hd
    simpa only [neg_one_mul] using hd
  have hInterval {s : ℝ} (hs : |s - 2| ≤ r) : s ∈ Icc (2 - r) (2 + r) := by
    rw [abs_le] at hs
    exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have hScalarDiff (s t : ℝ) (hs : |s - 2| ≤ r) (ht : |t - 2| ≤ r) :
      |s - t| ≤ |clScalar s - clScalar t| := by
    rcases lt_trichotomy s t with hst | rfl | hts
    · rw [abs_of_neg (sub_neg.mpr hst)]
      exact (show -(s - t) ≤ clScalar s - clScalar t by
        linarith only [hSlope s t (hInterval hs) (hInterval ht) hst]).trans (le_abs_self _)
    · simp
    · rw [abs_of_pos (sub_pos.mpr hts)]
      exact (show s - t ≤ -(clScalar s - clScalar t) by
        linarith only [hSlope t s (hInterval ht) (hInterval hs) hts]).trans (neg_le_abs _)
  refine ⟨hsol, 1, one_pos, r, hr, r / 4, by positivity, ?_, ?_⟩
  · intro G hG
    let g (s : ℝ) := G (clColumn s) 0
    have hgc : Continuous g := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (hG.1.comp clColumn.continuous)
    let l := 2 - r / 2
    let u := 2 + r / 2
    have hlr : |l - 2| ≤ r := by dsimp [l]; rw [abs_le]; constructor <;> linarith
    have hur : |u - 2| ≤ r := by dsimp [u]; rw [abs_le]; constructor <;> linarith
    have har : |(2 : ℝ) - 2| ≤ r := by simpa using hr.le
    have hl : l < 2 := by dsimp [l]; linarith
    have hu : 2 < u := by dsimp [u]; linarith
    have hf₁ : r / 2 ≤ clScalar l := by
      have hh := hSlope l 2 (hInterval hlr) (hInterval har) hl
      rw [clScalar_root] at hh
      dsimp [l] at hh
      linarith only [hh]
    have hf₂ : clScalar u ≤ -(r / 2) := by
      have hh := hSlope 2 u (hInterval har) (hInterval hur) hu
      rw [clScalar_root, sub_zero] at hh
      dsimp [u] at hh
      linarith only [hh]
    have hPert (s : ℝ) (hs : |s - 2| ≤ r) : |g s - clScalar s| < r / 4 := by
      have hp := hInterval hs
      have hm : clColumn s ∈ K ∩ closedBall a r := by
        refine ⟨fun j ↦ ?_, ?_⟩
        · rw [clColumn_apply]
          linarith only [hp.1, hr₁]
        · rw [mem_closedBall, dist_eq_norm, clColumn_sub_norm]
          exact hs
      have hb := (PiLp.norm_apply_le (G (clColumn s) - clField (clColumn s)) (0 : Fin 1)).trans_lt
        (hG.2 _ hm)
      exact hb
    have hgl : 0 ≤ g l := by
      have hp := abs_lt.mp (hPert l hlr)
      linarith only [hp.1, hf₁, hr]
    have hgu : g u ≤ 0 := by
      have hp := abs_lt.mp (hPert u hur)
      linarith only [hp.2, hf₂, hr]
    obtain ⟨s, hs, hs₀⟩ := intermediate_value_Icc' (hl.le.trans hu.le) hgc.continuousOn
      (show 0 ∈ Icc (g u) (g l) from ⟨hgu, hgl⟩)
    refine ⟨clColumn s, ?_, isVariationalInequalitySolution_iff_isNonlinearSolution.mpr
      (isNonlinearSolution_iff.mpr fun j ↦ ?_)⟩
    · rw [mem_ball, dist_eq_norm, clColumn_sub_norm, abs_lt]
      have hsl := hs.1
      have hsu := hs.2
      dsimp [l, u] at hsl hsu
      constructor <;> linarith only [hsl, hsu, hr]
    · have hs' : 0 ≤ s := by have hh := hs.1; dsimp [l] at hh; linarith only [hh, hr₁]
      have hj : j = 0 := Subsingleton.elim _ _
      rw [clColumn_apply, hj]
      change 0 ≤ s ∧ 0 ≤ g s ∧ s * g s = 0
      rw [hs₀, mul_zero]
      exact ⟨hs', le_rfl, rfl⟩
  · intro G _ H _ x hx y hy hxS hyS
    let s := x 0
    let t := y 0
    have hxcol : clColumn s = x := clColumn_of_coordinate _
    have hycol : clColumn t = y := clColumn_of_coordinate _
    have hs : |s - 2| ≤ r := by
      rw [← hxcol, mem_ball, dist_eq_norm, clColumn_sub_norm] at hx
      exact hx.le
    have ht : |t - 2| ≤ r := by
      rw [← hycol, mem_ball, dist_eq_norm, clColumn_sub_norm] at hy
      exact hy.le
    have hxs := isNonlinearSolution_iff.mp
      (isVariationalInequalitySolution_iff_isNonlinearSolution.mp hxS) 0
    have hys := isNonlinearSolution_iff.mp
      (isVariationalInequalitySolution_iff_isNonlinearSolution.mp hyS) 0
    have hs' : 0 < s := by linarith only [(hInterval hs).1, hr₁]
    have ht' : 0 < t := by linarith only [(hInterval ht).1, hr₁]
    have hG : G x 0 = 0 := (mul_eq_zero.mp hxs.2.2).resolve_left hs'.ne'
    have hH : H y 0 = 0 := (mul_eq_zero.mp hys.2.2).resolve_left ht'.ne'
    have hEq : (G x - clField x) - (H y - clField y) = clColumn (clScalar t - clScalar s) := by
      ext j
      rw [show j = 0 from Subsingleton.elim _ _, clColumn_apply,
        PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, hG, hH]
      change (0 - clScalar s) - (0 - clScalar t) = clScalar t - clScalar s
      ring
    rw [hEq, clColumn_norm, one_mul, ← hxcol, ← hycol, clColumn_sub_norm, abs_sub_comm]
    exact hScalarDiff t s ht hs

private theorem clFactor_bounds {s : ℝ} (hs : |s| ≤ 1 / 128) :
    17 / 8 ≤ clFactor s ∧ clFactor s ≤ 19 / 8 := by
  have hb := abs_le.mp hs
  have hsq := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs] at hsq
  unfold clFactor
  constructor <;> linarith only [hb.1, hb.2, hsq, sq_nonneg s]

private noncomputable def clNext (s : ℝ) : ℝ := (1 - clFactor s / 2) * s

private theorem clNext_bounds {s : ℝ} (hs : |s| ≤ 1 / 128) :
    |s| / 16 ≤ |clNext s| ∧ |clNext s| ≤ 3 / 16 * |s| := by
  have h := clFactor_bounds hs
  have hn : 1 - clFactor s / 2 ≤ 0 := by linarith only [h.1]
  rw [clNext, abs_mul, abs_of_nonpos hn]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right h.1 (abs_nonneg s)]
  · nlinarith only [mul_le_mul_of_nonneg_right h.2 (abs_nonneg s)]

private noncomputable def clFull (s : ℝ) : ℝ := (1 - clFactor s) * s

private theorem clFull_bounds {s : ℝ} (hs : |s| ≤ 1 / 128) :
    9 / 8 * |s| ≤ |clFull s| ∧ |clFull s| ≤ 11 / 8 * |s| := by
  have h := clFactor_bounds hs
  have hn : 1 - clFactor s ≤ 0 := by linarith only [h.1]
  rw [clFull, abs_mul, abs_of_nonpos hn]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right h.1 (abs_nonneg s)]
  · nlinarith only [mul_le_mul_of_nonneg_right h.2 (abs_nonneg s)]

private noncomputable def clRelativeResidual (s : ℝ) : ℝ := s * (3 / 2 + (5 / 4) * s)

private theorem clRelativeResidual_bounds {s : ℝ} (hs : |s| ≤ 1 / 64) :
    47 / 32 * |s| ≤ |clRelativeResidual s| ∧ |clRelativeResidual s| ≤ 49 / 32 * |s| := by
  have hb := abs_le.mp hs
  have hp : 0 ≤ (3 / 2 : ℝ) + (5 / 4) * s := by linarith only [hb.1]
  have hl : (47 / 32 : ℝ) ≤ 3 / 2 + (5 / 4) * s := by linarith only [hb.1]
  have hu : (3 / 2 : ℝ) + (5 / 4) * s ≤ 49 / 32 := by linarith only [hb.2]
  rw [clRelativeResidual, abs_mul, abs_of_nonneg hp]
  constructor
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hl (abs_nonneg s)
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu (abs_nonneg s)

private theorem clMerit_centered (s : ℝ) : clMerit (2 + s) = |clRelativeResidual s| ^ 2 / 2 := by
  rw [sq_abs]
  unfold clMerit clRelativeResidual
  ring

private theorem clFull_fails {s : ℝ} (hs : |s| ≤ 1 / 128) (hs₀ : s ≠ 0) :
    clMerit (2 + s) < clMerit (2 + clFull s) := by
  have hf := clFull_bounds hs
  have hsmall : |clFull s| ≤ 1 / 64 := by linarith only [hf.2, hs]
  have hr := (clRelativeResidual_bounds hsmall).1
  have hr' := (clRelativeResidual_bounds (show |s| ≤ 1 / 64 by linarith only [hs])).2
  have hmul := mul_le_mul_of_nonneg_left hf.1 (by norm_num : (0 : ℝ) ≤ 47 / 32)
  have hb : |clRelativeResidual s| < |clRelativeResidual (clFull s)| := by
    linarith only [hmul, hr, hr', abs_pos.mpr hs₀]
  have hh := pow_lt_pow_left₀ hb (abs_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
  rw [clMerit_centered, clMerit_centered]
  linarith only [hh]

private theorem clHalf_passes {s : ℝ} (hs : |s| ≤ 1 / 128) :
    clMerit (2 + clNext s) ≤ (1 / 4) * clMerit (2 + s) := by
  have hf := clNext_bounds hs
  have hsmall : |clNext s| ≤ 1 / 64 := by linarith only [hf.2, hs]
  have hr := (clRelativeResidual_bounds hsmall).2
  have hr' := (clRelativeResidual_bounds (show |s| ≤ 1 / 64 by linarith only [hs])).1
  have hmul := mul_le_mul_of_nonneg_left hf.2 (by norm_num : (0 : ℝ) ≤ 49 / 32)
  have hb : |clRelativeResidual (clNext s)| ≤ (1 / 2) * |clRelativeResidual s| := by
    linarith only [hmul, hr, hr', abs_nonneg s]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [mul_pow] at hh
  rw [clMerit_centered, clMerit_centered]
  linarith only [hh]

private noncomputable def clSequence (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | k + 1 => clNext (clSequence initial k)

private theorem clSequence_bounds {initial : ℝ} (hi : initial ≠ 0) (hsmall : |initial| ≤ 1 / 128)
    (k : ℕ) : clSequence initial k ≠ 0 ∧ |clSequence initial k| ≤ |initial| * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => exact ⟨hi, by simp [clSequence]⟩
  | succ k ih =>
    have hh : |initial| * (1 / 2 : ℝ) ^ k ≤ |initial| := mul_le_of_le_one_right
      (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    have hstep := clNext_bounds ((ih.2.trans hh).trans hsmall)
    have hne : clNext (clSequence initial k) ≠ 0 := abs_pos.mp
      ((div_pos (abs_pos.mpr ih.1) (by norm_num : (0 : ℝ) < 16)).trans_le hstep.1)
    refine ⟨hne, hstep.2.trans ?_⟩
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [h, abs_nonneg (clSequence initial k)]

/-- Under unrestricted LCP selection, even an interior strongly stable solution
can attract the constrained FB run with half steps and a rate bounded away
from Q-superlinear. This refutes the unit-step and rate claims of 9.1.40(c). -/
theorem counterexample_9_1_40_c_unrestricted_rates :
    ∃ (F : E → E) (a : E) (x d : ℕ → E) (i : ℕ → ℕ),
      ContDiff ℝ ⊤ F ∧ IsVIStronglyStableSolution K F a ∧
      algorithm_9_1_39 F 1 3 (1 / 4) x d i ∧ Tendsto x atTop (𝓝 a) ∧
      (∀ k, i k = 1) ∧ ¬ ConvergesSuperlinearly x a ∧ ¬ ConvergesWithOrder x a 2 := by
  let q (t : ℝ) := clScalar t - deriv clScalar t * t
  have hq : Continuous q :=
    clScalar_contDiff.continuous.sub ((clScalar_contDiff.continuous_deriv le_rfl).mul continuous_id)
  obtain ⟨δ, hδ, hqδ⟩ := Metric.eventually_nhds_iff_ball.mp
    (hq.continuousAt.eventually (lt_mem_nhds (show 0 < q 2 by
      dsimp [q]; rw [clScalar_root, clScalar_deriv_root]; norm_num)))
  let init := min (δ / 2) (1 / 128)
  have hi : 0 < init := lt_min (half_pos hδ) (by norm_num)
  have hib : |init| ≤ 1 / 128 := by rw [abs_of_pos hi]; exact min_le_right _ _
  let s := clSequence init
  let x k := clColumn (2 + s k)
  let d k := clColumn (-clSlope (s k))
  let i (_ : ℕ) := 1
  have hs (k : ℕ) : |s k| ≤ |init| := (clSequence_bounds hi.ne' hib k).2.trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
  have hb (k : ℕ) : |s k| ≤ 1 / 128 := (hs k).trans hib
  have hne (k : ℕ) : s k ≠ 0 := (clSequence_bounds hi.ne' hib k).1
  have ht (k : ℕ) : 1 < 2 + s k := by linarith only [(abs_le.mp (hb k)).1]
  have hg (k : ℕ) : |clSlope (s k)| ≤ 1 / 16 := by
    have hfac := clFactor_bounds (hb k)
    rw [clSlope, abs_mul, abs_of_nonneg (show 0 ≤ clFactor (s k) by linarith only [hfac.1])]
    have hh := mul_le_mul (hb k) hfac.2 (by linarith only [hfac.1])
      (by norm_num : (0 : ℝ) ≤ 1 / 128)
    linarith only [hh]
  have hx (k : ℕ) (j : Fin 1) : x k j = 2 + s k := clColumn_apply _ _
  have hd (k : ℕ) (j : Fin 1) : d k j = -clSlope (s k) := clColumn_apply _ _
  have hcand (k : ℕ) (t : ℝ) :
      x k + t • d k = clColumn (2 + (1 - t * clFactor (s k)) * s k) := by
    ext j
    rw [PiLp.add_apply, PiLp.smul_apply, hx, hd, clColumn_apply]
    unfold clSlope
    simp only [smul_eq_mul]
    ring
  have hMerit (k : ℕ) (t : ℝ) :
      fischerBurmeisterMerit clField (x k + t • d k) =
        clMerit (2 + (1 - t * clFactor (s k)) * s k) := by
    rw [hcand, clMerit_formula, clColumn_apply]
  have hS (k : ℕ) : fderiv ℝ (fischerBurmeisterMerit clField) (x k) (d k) =
      -(clSlope (s k)) ^ 2 := by
    rw [clMerit_fderiv, hx, hd, add_sub_cancel_left]
    ring
  have herror (k : ℕ) : ‖x k - clColumn 2‖ = |s k| := by
    change ‖clColumn (2 + s k) - clColumn 2‖ = _
    rw [clColumn_sub_norm, add_sub_cancel_left]
  refine ⟨clField, clColumn 2, x, d, i, clField_smooth, clField_stronglyStable,
    ?_, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · refine ⟨fun k j ↦ by rw [hx]; exact zero_le_one.trans (ht k).le, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hprod := (isNonlinearSolution_iff.mp hk 0).2.2
      rw [clMerit_gradient, hx, add_sub_cancel_left] at hprod
      have hSlope : clSlope (s k) ≠ 0 :=
        mul_ne_zero (hne k) (by have hh := (clFactor_bounds (hb k)).1; linarith)
      exact (mul_ne_zero (ne_of_gt (zero_lt_one.trans (ht k))) hSlope) hprod
    · intro k
      refine Or.inr ⟨?_, Or.inr ?_⟩
      · ext j
        rw [hd]
        change -clSlope (s k) = -min (x k j) (gradient (fischerBurmeisterMerit clField) (x k) j)
        rw [hx, clMerit_gradient, hx, add_sub_cancel_left, min_eq_right]
        linarith only [(le_abs_self _).trans (hg k), ht k]
      · let w := -x k
        have hqk : 0 < q (2 + s k) := by
          apply hqδ
          rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
          exact (hs k).trans_lt (by rw [abs_of_pos hi]; exact
            (min_le_left _ _).trans_lt (by linarith))
        refine ⟨w, ?_, ?_⟩
        · apply isNonlinearSolution_iff.mpr
          intro j
          have hj : j = 0 := Subsingleton.elim _ _
          have hF : (clField (x k) + fderiv ℝ clField (x k) w) j = q (2 + s k) := by
            rw [PiLp.add_apply, clField_fderiv, show w 0 = -(2 + s k) by simp [w, hx]]
            simp only [clField, clColumn_apply, hx, q]
            ring
          rw [show x k + w = 0 by simp [w], PiLp.zero_apply, hF, zero_mul]
          exact ⟨le_rfl, hqk.le, rfl⟩
        · have hpow : ‖w‖ ^ (3 : ℝ) = ‖w‖ ^ (3 : ℕ) := Real.rpow_natCast _ 3
          rw [hpow, clMerit_fderiv, hx, add_sub_cancel_left, show w 0 = -(2 + s k) by simp [w, hx]]
          have hw : ‖w‖ = 2 + s k := by
            rw [show w = -clColumn (2 + s k) from rfl, norm_neg, clColumn_norm,
              abs_of_pos (zero_lt_one.trans (ht k))]
          rw [hw]
          have hgs := (le_abs_self _).trans (hg k)
          have hsq : clSlope (s k) < (2 + s k) ^ 2 := by
            nlinarith only [hgs, ht k, mul_pos (sub_pos.mpr (ht k)) (zero_lt_one.trans (ht k))]
          have hm := mul_lt_mul_of_pos_right hsq (zero_lt_one.trans (ht k))
          nlinarith only [hm]
    · intro k
      have haccept : ModifiedDiniArmijo (fischerBurmeisterMerit clField) (1 / 4)
          (-fderiv ℝ (fischerBurmeisterMerit clField) (x k) (d k)) (x k) (d k) (dyadicStep 1) := by
        norm_num [dyadicStep]
        change fischerBurmeisterMerit clField (x k + (1 / 2 : ℝ) • d k) ≤
          fischerBurmeisterMerit clField (x k) - min
            ((1 / 4 : ℝ) * (1 / 2) * -fderiv ℝ (fischerBurmeisterMerit clField) (x k) (d k))
            ((1 - 1 / 4) * fischerBurmeisterMerit clField (x k))
        have hl := clHalf_passes (hb k)
        rw [hMerit, clMerit_formula, hx, show (1 - (1 / 2 : ℝ) * clFactor (s k)) * s k =
          clNext (s k) by unfold clNext; ring]
        have hm := min_le_right
          ((1 / 4 : ℝ) * (1 / 2) * -fderiv ℝ (fischerBurmeisterMerit clField) (x k) (d k))
          ((1 - 1 / 4) * clMerit (2 + s k))
        linarith only [hl, hm]
      have hreject : ¬ ModifiedDiniArmijo (fischerBurmeisterMerit clField) (1 / 4)
          (-fderiv ℝ (fischerBurmeisterMerit clField) (x k) (d k)) (x k) (d k) (dyadicStep 0) := by
        intro htest
        rw [dyadicStep, pow_zero, ModifiedDiniArmijo, hMerit, clMerit_formula, hx, hS] at htest
        rw [one_mul, ← clFull] at htest
        have hmin : 0 ≤ min ((1 / 4 : ℝ) * 1 * -(-(clSlope (s k)) ^ 2))
            ((1 - 1 / 4) * clMerit (2 + s k))  := by
          apply le_min
          · nlinarith only [sq_nonneg (clSlope (s k))]
          · unfold clMerit
            positivity
        have hf := clFull_fails (hb k) (hne k)
        linarith only [hmin, hf, htest]
      refine ⟨haccept, fun j hj ↦ Nat.one_le_iff_ne_zero.mpr ?_⟩
      intro hj₀
      exact hreject (hj₀ ▸ hj)
    · intro k
      change clColumn (2 + s (k + 1)) = x k + dyadicStep 1 • d k
      norm_num [dyadicStep]
      rw [hcand, ← clColumn.map_add]
      congr 1
      change 2 + clNext (s k) = _
      unfold clNext
      ring
  · have hzero : Tendsto s atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (clSequence_bounds hi.ne' hib k).2) ?_
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul |init|
      rwa [mul_zero] at h
    have hsum : Tendsto (fun k ↦ 2 + s k) atTop (𝓝 2) := by
      simpa only [add_zero] using tendsto_const_nhds.add hzero
    exact clColumn.continuous.continuousAt.tendsto.comp hsum
  · rintro ⟨c, hc, hrate⟩
    obtain ⟨k, hk⟩ := (hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).exists
    have hl := (clNext_bounds (hb k)).1
    have hr := hrate k
    rw [herror, herror] at hr
    have hm := mul_lt_mul_of_pos_right hk (abs_pos.mpr (hne k))
    change |s k| / 16 ≤ |s (k + 1)| at hl
    linarith only [hl, hr, hm]
  · rintro ⟨hc, C, _, hrate⟩
    have hz : Tendsto (fun k ↦ C * ‖x k - clColumn 2‖) atTop (𝓝 0) := by
      have hn := tendsto_zero_iff_norm_tendsto_zero.mp
        (show Tendsto (fun k ↦ x k - clColumn 2) atTop (𝓝 0) by
          simpa only [sub_self] using hc.sub
            (tendsto_const_nhds (x := clColumn 2)))
      simpa only [mul_zero] using hn.const_mul C
    obtain ⟨k, hk, hr⟩ := ((hz.eventually (gt_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 16))).and hrate).exists
    rw [herror] at hk
    rw [herror, herror, Real.rpow_two, pow_two, ← mul_assoc] at hr
    have hl := (clNext_bounds (hb k)).1
    change |s k| / 16 ≤ |s (k + 1)| at hl
    linarith only [hl, hr, mul_lt_mul_of_pos_right hk (abs_pos.mpr (hne k))]

end FacchineiPang.Chapter09
