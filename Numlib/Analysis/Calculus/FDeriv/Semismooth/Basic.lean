/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations

/-!
# Semismoothness and radial remainder estimates
-/

open Asymptotics Filter Metric Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : E}

/-- Difference of the directional derivatives at the endpoint and the base point,
both evaluated in the direction of the step. -/
noncomputable def radialDerivativeError (f : E → F) (a y : E) : F :=
  bouligandDerivative f y (y - a) - bouligandDerivative f a (y - a)

/-- Error in the function's first-order Bouligand model. -/
noncomputable def radialFunctionError (f : E → F) (a y : E) : F :=
  f y - f a - bouligandDerivative f a (y - a)

/-- Semismoothness is nearby Bouligand differentiability and a little-o radial
derivative error. At the base point the radial difference is zero. -/
def IsSemismoothAt (f : E → F) (a : E) : Prop :=
  (∀ᶠ y in 𝓝 a, BouligandDifferentiableAt f y) ∧
    (fun y ↦ radialDerivativeError f a y) =o[𝓝 a] (fun y ↦ y - a)

/-- Strong semismoothness is nearby Bouligand differentiability with a quadratic
bound on the radial derivative error. -/
def IsStronglySemismoothAt (f : E → F) (a : E) : Prop :=
  (∀ᶠ y in 𝓝 a, BouligandDifferentiableAt f y) ∧
    ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝 a, ‖radialDerivativeError f a y‖ ≤ C * ‖y - a‖ ^ 2

/-- A strongly semismooth function is semismooth. -/
theorem IsStronglySemismoothAt.isSemismoothAt (h : IsStronglySemismoothAt f a) :
    IsSemismoothAt f a := by
  refine ⟨h.1, IsLittleO.of_bound fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := h.2
  have hh : ball a (ε / (C + 1)) ∈ 𝓝 a := ball_mem_nhds _ (by positivity)
  filter_upwards [hh, hb] with y hy hbound
  have hy' : ‖y - a‖ < ε / (C + 1) := by simpa only [mem_ball, dist_eq_norm] using hy
  have hCy : C * ‖y - a‖ ≤ ε := by
    have hm : ‖y - a‖ * (C + 1) < ε := (lt_div_iff₀ (by positivity)).mp hy'
    nlinarith only [hm, norm_nonneg (y - a)]
  exact hbound.trans (by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCy (norm_nonneg _))

/-- Bouligand differentiability gives the right derivative along a ray at each
parameter whose image is a Bouligand differentiability point. -/
theorem BouligandDifferentiableAt.hasDerivWithinAt_on_ray {d : E} {t : ℝ}
    (h : BouligandDifferentiableAt f (a + t • d)) :
    HasDerivWithinAt (fun s : ℝ ↦ f (a + s • d))
      (bouligandDerivative f (a + t • d) d) (Ici t) t := by
  have h₁ := h.hasBouligandDerivativeAt.2 d
  change HasDerivWithinAt (fun s : ℝ ↦ f ((a + t • d) + s • d))
    (bouligandDerivative f (a + t • d) d) (Ici 0) 0 at h₁
  have htrans : HasDerivAt (fun s : ℝ ↦ s - t) 1 t :=
    (hasDerivAt_id t).sub_const t
  have hmap : MapsTo (fun s : ℝ ↦ s - t) (Ici t) (Ici 0) := by
    intro s hs
    exact mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hs))
  have hc := h₁.scomp_of_eq t htrans.hasDerivWithinAt
    hmap (sub_self t).symm
  have he : (fun s : ℝ ↦ f ((a + t • d) + s • d)) ∘ (fun s : ℝ ↦ s - t) =
      fun s : ℝ ↦ f (a + s • d) := by
    funext s
    simp only [Function.comp_apply, add_assoc, ← add_smul, add_sub_cancel]
  simpa only [he, one_smul] using hc

/-- A power bound of order at least one on the radial derivative error
gives a bound of the same order on the model error in function values. -/
theorem eventually_norm_radialFunctionError_le {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᶠ y in 𝓝 a, BouligandDifferentiableAt f y)
    (hb : ∀ᶠ y in 𝓝 a, ‖radialDerivativeError f a y‖ ≤ C * ‖y - a‖ ^ (k + 1)) :
    ∀ᶠ y in 𝓝 a, ‖radialFunctionError f a y‖ ≤ C * ‖y - a‖ ^ (k + 1) := by
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff_ball.mp (hB.and hb)
  filter_upwards [ball_mem_nhds a hr] with y hy
  let d := y - a
  let D := bouligandDerivative f a
  let path (t : ℝ) := a + t • d
  have hpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hpathB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ ball a r := by
    change dist (a + t • d) a < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa only [mem_ball, dist_eq_norm] using hy)
  let q (t : ℝ) := f (path t) - t • D d
  have hq : ContinuousOn q (Icc 0 1) := by
    refine ContinuousOn.sub ?_ (continuous_id.smul continuous_const).continuousOn
    intro t ht
    exact (((hnear (path t) (hpathB t ht)).1.hasBouligandDerivativeAt.continuousAt).comp
      hpath.continuousAt).continuousWithinAt
  let q' (t : ℝ) := bouligandDerivative f (path t) d - D d
  have hq' (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt q (q' t) (Ici t) t := by
    have hf' := BouligandDifferentiableAt.hasDerivWithinAt_on_ray (d := d)
      ((hnear (path t) (hpathB t (Ico_subset_Icc_self ht))).1)
    have hlin := (hasDerivAt_id t).smul_const (D d)
    have hs := hf'.sub (one_smul ℝ (D d) ▸ hlin.hasDerivWithinAt (s := Ici t))
    exact hs
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖q' t‖ ≤ C * ‖d‖ ^ (k + 1) := by
    obtain hzero | htpos := ht.1.eq_or_lt
    · subst t
      simp only [q', path, zero_smul, add_zero, D, sub_self, norm_zero]
      positivity
    have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    obtain ⟨hd, hb'⟩ := hnear (path t) (hpathB t htI)
    have he : path t - a = t • d := add_sub_cancel_left _ _
    rw [radialDerivativeError, he, hd.hasBouligandDerivativeAt.map_nonneg_smul ht.1,
      hB.self_of_nhds.hasBouligandDerivativeAt.map_nonneg_smul ht.1, ← smul_sub, norm_smul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_pow, pow_succ t] at hb'
    have hb'' : t * ‖q' t‖ ≤ t * (t ^ k * (C * ‖d‖ ^ (k + 1))) := by
      change t * ‖bouligandDerivative f (path t) d - bouligandDerivative f a d‖ ≤ _
      calc
        _ ≤ C * (t ^ k * t * ‖d‖ ^ (k + 1)) := hb'
        _ = _ := by ring
    have hp : t ^ k ≤ 1 := pow_le_one₀ ht.1 htI.2
    exact ((mul_le_mul_iff_right₀ htpos).mp hb'').trans
      (mul_le_of_le_one_left (by positivity) hp)
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hq hq' hbound 1
    (right_mem_Icc.mpr zero_le_one)
  simpa only [q, path, D, d, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, mul_one,
    radialFunctionError, sub_right_comm] using hmv

/-- A strongly semismooth map has a quadratic remainder in its Bouligand model. -/
theorem IsStronglySemismoothAt.isBigO_radialFunctionError (h : IsStronglySemismoothAt f a) :
    (fun y ↦ radialFunctionError f a y) =O[𝓝 a] (fun y ↦ ‖y - a‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := h.2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_norm_radialFunctionError_le (k := 1) hC h.1 hb] with y hy
  simpa only [Real.norm_of_nonneg (sq_nonneg ‖y - a‖)] using hy
