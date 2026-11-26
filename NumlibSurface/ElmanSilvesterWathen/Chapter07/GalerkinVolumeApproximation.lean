/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section04

/-! # Volume-norm Galerkin error for the convection–diffusion inverse

The adjoint weak problem uses the transposed form on the same homogeneous trace
space. In particular this formulation retains the adjoint boundary condition
associated with a free outflow boundary.
-/

open MeasureTheory SobolevMultiIndex TopologicalSpace
open scoped InnerProductSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter06

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω
local notation "V₂" => poissonVolumeValue

variable {Ω : Opens V}

/-- Continuous primal and adjoint Hessian regularity of the same weak operator
on the homogeneous essential trace space. Sources are arbitrary physical
volume loads. -/
structure GalerkinHessianRegularity (a : H₁[Ω] →ₗ[ℝ] H₁[Ω] →ₗ[ℝ] ℝ)
    (K : Submodule ℝ H₁[Ω]) (Cp Ca : ℝ) : Prop where
  primal : ∀ f : poissonL2 Ω, ∃ u : H₂[Ω],
    poissonH2ToH1 u ∈ K ∧
    (∀ v ∈ K, a (poissonH2ToH1 u) v = ⟪f, V₂ v⟫_ℝ) ∧
    Real.sqrt (poissonHessianSq u) ≤ Cp * ‖f‖
  adjoint : ∀ f : poissonL2 Ω, ∃ u : H₂[Ω],
    poissonH2ToH1 u ∈ K ∧
    (∀ v ∈ K, a v (poissonH2ToH1 u) = ⟪f, V₂ v⟫_ℝ) ∧
    Real.sqrt (poissonHessianSq u) ≤ Ca * ‖f‖

/-- Galerkin orthogonality gives a second-order volume-norm error by testing the
adjoint weak equation with the primal error. The two factors of the gradient
interpolation constant come from the primal and adjoint approximations. -/
theorem convectionDiffusionGalerkin_volumeError
    (a : H₁[Ω] →ₗ[ℝ] H₁[Ω] →ₗ[ℝ] ℝ) {K S : Submodule ℝ H₁[Ω]}
    (hS : S ≤ K) {ε M b Ca : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hb : 0 ≤ b) (hCa : 0 ≤ Ca)
    (hcoer : ∀ v ∈ K, ε * gradNorm v ^ 2 ≤ a v v)
    (hbound : ∀ v ∈ K, ∀ w ∈ K, |a v w| ≤ M * gradNorm v * gradNorm w)
    (happrox : ∀ u : H₂[Ω], poissonH2ToH1 u ∈ K →
      ∃ ih ∈ S, gradNorm (poissonH2ToH1 u - ih) ≤ b * Real.sqrt (poissonHessianSq u))
    (hadj : ∀ f : poissonL2 Ω, ∃ z : H₂[Ω], poissonH2ToH1 z ∈ K ∧
      (∀ v ∈ K, a v (poissonH2ToH1 z) = ⟪f, V₂ v⟫_ℝ) ∧
      Real.sqrt (poissonHessianSq z) ≤ Ca * ‖f‖)
    (f : poissonL2 Ω) (u : H₂[Ω]) (uh : H₁[Ω])
    (hu : poissonH2ToH1 u ∈ K)
    (hweak : ∀ v ∈ K, a (poissonH2ToH1 u) v = ⟪f, V₂ v⟫_ℝ)
    (huh : uh ∈ S) (hgal : ∀ v ∈ S, a uh v = ⟪f, V₂ v⟫_ℝ) :
    ‖V₂ (poissonH2ToH1 u - uh)‖ ≤
      (M ^ 2 / ε) * b ^ 2 * Ca * Real.sqrt (poissonHessianSq u) := by
  let e := poissonH2ToH1 u - uh
  have he : e ∈ K := K.sub_mem hu (hS huh)
  have horth (v : H₁[Ω]) (hv : v ∈ S) : a e v = 0 := by
    rw [show e = poissonH2ToH1 u - uh from rfl, map_sub, LinearMap.sub_apply,
      hweak v (hS hv), hgal v hv, sub_self]
  obtain ⟨ih, hih, herr⟩ := happrox u hu
  have hdiff : a e e = a e (poissonH2ToH1 u - ih) := by
    have hid : e = (poissonH2ToH1 u - ih) + (ih - uh) := by simp [e]
    conv_lhs => arg 2; rw [hid]
    rw [map_add, horth _ (S.sub_mem hih huh), add_zero]
  have hgrad : gradNorm e ≤ (M / ε) * b * Real.sqrt (poissonHessianSq u) := by
    by_cases hzero : gradNorm e = 0
    · rw [hzero]
      positivity
    · have hgpos := lt_of_le_of_ne (gradNorm_nonneg e) (Ne.symm hzero)
      have h := calc
        ε * gradNorm e ^ 2 ≤ a e e := hcoer e he
        _ = a e (poissonH2ToH1 u - ih) := hdiff
        _ ≤ |a e (poissonH2ToH1 u - ih)| := le_abs_self _
        _ ≤ M * gradNorm e * gradNorm (poissonH2ToH1 u - ih) :=
          hbound e he _ (K.sub_mem hu (hS hih))
        _ ≤ M * gradNorm e * (b * Real.sqrt (poissonHessianSq u)) :=
          mul_le_mul_of_nonneg_left herr (mul_nonneg hM (gradNorm_nonneg e))
      have hc : gradNorm e * (ε * gradNorm e) ≤
          gradNorm e * (M * (b * Real.sqrt (poissonHessianSq u))) := by
        convert h using 1 <;> ring
      have hc' := (le_of_mul_le_mul_left hc hgpos)
      calc
        gradNorm e ≤ (M * (b * Real.sqrt (poissonHessianSq u))) / ε :=
          (le_div_iff₀ hε).2 (by simpa only [mul_comm (gradNorm e) ε] using hc')
        _ = _ := by ring
  obtain ⟨z, hz, hdual, hzest⟩ := hadj (V₂ e)
  obtain ⟨zh, hzh, hzerr⟩ := happrox z hz
  have hzd : gradNorm (poissonH2ToH1 z - zh) ≤ b * (Ca * ‖V₂ e‖) :=
    hzerr.trans (mul_le_mul_of_nonneg_left hzest hb)
  have hzid : a e (poissonH2ToH1 z - zh) = ‖V₂ e‖ ^ 2 := by
    rw [map_sub, horth _ hzh, sub_zero, hdual e he, real_inner_self_eq_norm_sq]
  have hevol := calc
    ‖V₂ e‖ ^ 2 = a e (poissonH2ToH1 z - zh) := hzid.symm
    _ ≤ |a e (poissonH2ToH1 z - zh)| := le_abs_self _
    _ ≤ M * gradNorm e * gradNorm (poissonH2ToH1 z - zh) :=
      hbound e he _ (K.sub_mem hz (hS hzh))
    _ ≤ M * ((M / ε) * b * Real.sqrt (poissonHessianSq u)) * (b * (Ca * ‖V₂ e‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgrad hM) hzd (gradNorm_nonneg _)
        (by positivity)
  change ‖V₂ e‖ ≤ _
  by_cases hzero : ‖V₂ e‖ = 0
  · rw [hzero]
    positivity
  · have hpos := lt_of_le_of_ne (norm_nonneg (V₂ e)) (Ne.symm hzero)
    refine le_of_mul_le_mul_right ?_ hpos
    convert hevol using 1 <;> ring

end

end ElmanSilvesterWathen.Chapter07
