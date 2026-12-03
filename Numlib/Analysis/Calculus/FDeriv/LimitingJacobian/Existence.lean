/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Rademacher
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian

/-!
# Nonemptiness of the limiting Jacobian

Rademacher's theorem gives nearby classical differentiability points.
A local Lipschitz modulus bounds the Jacobians, which therefore admit
a convergent subsequence in finite dimensions.
-/

open Set Metric Filter Topology MeasureTheory Module
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {f : E → F} {U W : Set E} {a : E} {K : ℝ≥0}

/-- A locally Lipschitz map between finite-dimensional real normed spaces has
a nonempty limiting Jacobian at an interior point of its domain. -/
theorem limitingJacobianWithin_nonempty_of_lipschitzOnWith
    (hU : IsOpen U) (ha : a ∈ U) (hW : W ∈ 𝓝 a) (hK : LipschitzOnWith K f W) :
    (limitingJacobianWithin f U a).Nonempty := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds ha) hW)
  let V := ball a r
  have hV : IsOpen V := isOpen_ball
  have hVU : V ⊆ U := hball.trans inter_subset_left
  have hKV : LipschitzOnWith K f V := hK.mono (hball.trans inter_subset_right)
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ := (Basis.ofVectorSpace ℝ E).addHaar
  have hDiff : ∀ᵐ y ∂μ, y ∈ V → DifferentiableAt ℝ f y := by
    filter_upwards [hKV.ae_differentiableWithinAt_of_mem (μ := μ)] with y hy hyV
    exact (hy hyV).differentiableAt (hV.mem_nhds hyV)
  let D := {y | y ∈ V → DifferentiableAt ℝ f y}
  have hdense : Dense D := Measure.dense_of_ae hDiff
  have haD : a ∈ closure (D ∩ V) := hV.closure_inter ⟨hdense a, mem_ball_self hr⟩
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp haD
  have hbound (j : ℕ) : fderiv ℝ f (x j) ∈ closedBall 0 (K : ℝ) := by
    rw [mem_closedBall, dist_zero_right]
    exact norm_fderiv_le_of_lipschitzOn ℝ (hV.mem_nhds (hx j).2) hKV
  obtain ⟨A, _, φ, hφ, hA⟩ := (isCompact_closedBall _ _).tendsto_subseq hbound
  exact ⟨A, x ∘ φ, fun j ↦ ⟨hVU (hx (φ j)).2, (hx (φ j)).1 (hx (φ j)).2⟩,
    hlim.comp hφ.tendsto_atTop, hA⟩
