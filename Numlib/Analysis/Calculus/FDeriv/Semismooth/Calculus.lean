/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Basic
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth

/-!
# Calculus of semismooth maps
-/

open Asymptotics Filter Metric Set Topology
open scoped NNReal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {a : E}

private theorem eventually_bouligandDifferentiableAt_comp
    (hf : ∀ᶠ x in 𝓝 a, BouligandDifferentiableAt f x)
    (hg : ∀ᶠ y in 𝓝 (f a), BouligandDifferentiableAt g y) :
    ∀ᶠ x in 𝓝 a, BouligandDifferentiableAt (g ∘ f) x := by
  have hc := hf.self_of_nhds.hasBouligandDerivativeAt.continuousAt
  filter_upwards [hf, hc.eventually hg] with x hx hgx
  exact hgx.comp hx

omit [NormedSpace ℝ G] in
private theorem norm_sub_le_three_steps {A B C D : G} :
    ‖A - D‖ ≤ ‖A - B‖ + ‖B - C‖ + ‖C - D‖ := by
  exact (norm_sub_le_norm_sub_add_norm_sub A C D).trans
    (add_le_add (norm_sub_le_norm_sub_add_norm_sub A B C) le_rfl)

private theorem eventually_radialDerivativeError_comp_le {k : ℕ} {Cf Cg : ℝ}
    {U : Set E} {V : Set F} {Kf Kg : ℝ≥0}
    (hf : ∀ᶠ x in 𝓝 a, BouligandDifferentiableAt f x)
    (hg : ∀ᶠ y in 𝓝 (f a), BouligandDifferentiableAt g y)
    (hU : U ∈ 𝓝 a) (hLf : LipschitzOnWith Kf f U)
    (hV : IsOpen V) (hfa : f a ∈ V) (hLg : LipschitzOnWith Kg g V)
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hbf : ∀ᶠ x in 𝓝 a, ‖radialDerivativeError f a x‖ ≤ Cf * ‖x - a‖ ^ (k + 1))
    (hbg : ∀ᶠ y in 𝓝 (f a), ‖radialDerivativeError g (f a) y‖ ≤ Cg * ‖y - f a‖ ^ (k + 1)) :
    ∀ᶠ x in 𝓝 a, ‖radialDerivativeError (g ∘ f) a x‖ ≤
      (3 * (Kg : ℝ) * Cf + Cg * (Kf : ℝ) ^ (k + 1)) * ‖x - a‖ ^ (k + 1) := by
  have hBaseF := hf.self_of_nhds.hasBouligandDerivativeAt
  have hBaseG := hg.self_of_nhds.hasBouligandDerivativeAt
  have hBaseComp := (hBaseG.comp hBaseF).bouligandDerivative_eq
  have hNear := hBaseF.continuousAt.eventually (hV.mem_nhds hfa)
  have hBaseLip := hBaseG.lipschitzWith (hV.mem_nhds hfa) hLg
  have hmodel := eventually_norm_radialFunctionError_le hCf hf hbf
  filter_upwards [hf, hBaseF.continuousAt.eventually hg, hU, hNear,
    hbf, hmodel, hBaseF.continuousAt.eventually hbg]
    with x hFx hGx hxU hfxV hxF hxModel hxG
  let p := x - a
  let v := f x - f a
  let D := bouligandDerivative f a p
  let Dx := bouligandDerivative f x p
  let A := bouligandDerivative g (f a)
  let Ax := bouligandDerivative g (f x)
  have hxComp :=
    (hGx.hasBouligandDerivativeAt.comp hFx.hasBouligandDerivativeAt).bouligandDerivative_eq
  have hxLip := hGx.hasBouligandDerivativeAt.lipschitzWith (hV.mem_nhds hfxV) hLg
  have hnormv : ‖v‖ ≤ (Kf : ℝ) * ‖p‖ := hLf.norm_sub_le hxU (mem_of_mem_nhds hU)
  have hDxv : ‖Dx - v‖ ≤ (2 * Cf) * ‖p‖ ^ (k + 1) := by
    have he : Dx - v = (Dx - D) - (v - D) := by abel
    rw [he]
    calc
      _ ≤ ‖Dx - D‖ + ‖v - D‖ := norm_sub_le _ _
      _ ≤ Cf * ‖p‖ ^ (k + 1) + Cf * ‖p‖ ^ (k + 1) := add_le_add hxF hxModel
      _ = _ := by ring
  calc
    ‖radialDerivativeError (g ∘ f) a x‖ = ‖Ax Dx - A D‖ := by
      rw [radialDerivativeError, hxComp, hBaseComp]
      rfl
    _ ≤ ‖Ax Dx - Ax v‖ + ‖Ax v - A v‖ + ‖A v - A D‖ := norm_sub_le_three_steps
    _ ≤ (Kg : ℝ) * ‖Dx - v‖ + Cg * ‖v‖ ^ (k + 1) + (Kg : ℝ) * ‖v - D‖ :=
      add_le_add (add_le_add (hxLip.norm_sub_le _ _) hxG) (hBaseLip.norm_sub_le _ _)
    _ ≤ (Kg : ℝ) * ((2 * Cf) * ‖p‖ ^ (k + 1)) +
        Cg * ((Kf : ℝ) * ‖p‖) ^ (k + 1) + (Kg : ℝ) * (Cf * ‖p‖ ^ (k + 1)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hDxv Kg.2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnormv _) hCg))
        (mul_le_mul_of_nonneg_left hxModel Kg.2)
    _ = _ := by rw [mul_pow]; ring

/-- Composing two maps semismooth at the corresponding points preserves semismoothness. -/
theorem IsSemismoothAt.comp (hg : IsSemismoothAt g (f a)) (hf : IsSemismoothAt f a) :
    IsSemismoothAt (g ∘ f) a := by
  refine ⟨eventually_bouligandDifferentiableAt_comp hf.1 hg.1, IsLittleO.of_bound fun ε hε ↦ ?_⟩
  obtain ⟨Kf, U, hU, hLf⟩ := hf.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨Kg, V, hV, hLg⟩ := hg.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  let C := ε / (3 * (Kg : ℝ) + (Kf : ℝ) + 1)
  have hC : 0 < C := div_pos hε (by positivity)
  have hbf := hf.2.bound hC
  have hbg := hg.2.bound hC
  have hh := eventually_radialDerivativeError_comp_le (k := 0) hf.1 hg.1 hU hLf
    isOpen_ball (mem_ball_self hr) (hLg.mono hrV) hC.le hC.le
    (by simpa only [zero_add, pow_one] using hbf) (by simpa only [zero_add, pow_one] using hbg)
  have hcoeff : 3 * (Kg : ℝ) * C + C * (Kf : ℝ) ≤ ε := by
    have he : C * (3 * (Kg : ℝ) + (Kf : ℝ) + 1) = ε :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [he, hC.le]
  filter_upwards [hh] with x hx
  simp only [zero_add, pow_one] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

/-- Composing two strongly semismooth maps preserves the quadratic radial estimate. -/
theorem IsStronglySemismoothAt.comp (hg : IsStronglySemismoothAt g (f a))
    (hf : IsStronglySemismoothAt f a) : IsStronglySemismoothAt (g ∘ f) a := by
  obtain ⟨Kf, U, hU, hLf⟩ := hf.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨Kg, V, hV, hLg⟩ := hg.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨Cf, hCf, hbf⟩ := hf.2
  obtain ⟨Cg, hCg, hbg⟩ := hg.2
  refine ⟨eventually_bouligandDifferentiableAt_comp hf.1 hg.1,
    3 * (Kg : ℝ) * Cf + Cg * (Kf : ℝ) ^ 2, by positivity, ?_⟩
  exact eventually_radialDerivativeError_comp_le (k := 1) hf.1 hg.1 hU hLf isOpen_ball
    (mem_ball_self hr) (hLg.mono hrV) hCf hCg hbf hbg

/-- A continuously Fréchet differentiable map is semismooth. -/
theorem ContDiffAt.isSemismoothAt (h : ContDiffAt ℝ 1 f a) : IsSemismoothAt f a := by
  have hdiff := h.eventually (by simp)
  refine ⟨hdiff.mono fun x hx ↦ hx.bouligandDifferentiableAt one_ne_zero,
    IsLittleO.of_bound fun ε hε ↦ ?_⟩
  have hcont := h.continuousAt_fderiv one_ne_zero
  have hnear : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ f x - fderiv ℝ f a‖ < ε := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp hcont.tendsto ε hε)
  filter_upwards [hdiff, hnear] with x hx hbound
  have haD := h.differentiableAt one_ne_zero
  have hxD := hx.differentiableAt one_ne_zero
  have eqD (y : E) (hy : DifferentiableAt ℝ f y) :
      bouligandDerivative f y = fderiv ℝ f y :=
    funext fun d ↦ (hy.hasFDerivAt.hasRightLineDerivAt d).bouligandDerivative_eq
  rw [radialDerivativeError, eqD x hxD, eqD a haD, ← sub_apply]
  exact ((fderiv ℝ f x - fderiv ℝ f a).le_opNorm (x - a)).trans
    (mul_le_mul_of_nonneg_right hbound.le (norm_nonneg _))

/-- A continuously Fréchet differentiable map with locally Lipschitz derivative
is strongly semismooth. -/
theorem ContDiffAt.isStronglySemismoothAt_of_lipschitzOnWith_fderiv
    {U : Set E} {K : ℝ≥0} (h : ContDiffAt ℝ 1 f a)
    (hU : U ∈ 𝓝 a) (hLip : LipschitzOnWith K (fderiv ℝ f) U) :
    IsStronglySemismoothAt f a := by
  have hdiff := h.eventually (by simp)
  refine ⟨hdiff.mono fun x hx ↦ hx.bouligandDifferentiableAt one_ne_zero, K, K.2, ?_⟩
  filter_upwards [hdiff, hU] with x hx hxU
  have eqD (y : E) (hy : DifferentiableAt ℝ f y) :
      bouligandDerivative f y = fderiv ℝ f y :=
    funext fun d ↦ (hy.hasFDerivAt.hasRightLineDerivAt d).bouligandDerivative_eq
  rw [radialDerivativeError, eqD x (hx.differentiableAt one_ne_zero),
    eqD a (h.differentiableAt one_ne_zero), ← sub_apply, pow_two, ← mul_assoc]
  exact ((fderiv ℝ f x - fderiv ℝ f a).le_opNorm (x - a)).trans
    (mul_le_mul_of_nonneg_right (hLip.norm_sub_le hxU (mem_of_mem_nhds hU)) (norm_nonneg _))
