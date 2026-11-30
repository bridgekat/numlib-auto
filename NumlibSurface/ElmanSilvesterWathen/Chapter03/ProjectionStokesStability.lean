/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.CenteredPressureInverse
import NumlibSurface.ElmanSilvesterWathen.Chapter03.UniformPressureStabilization
import NumlibSurface.ElmanSilvesterWathen.Chapter03.ContinuousPressureTest
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PressureProjectionForm
import Numlib.Analysis.Variational.Galerkin.Stabilized.StabilizedPressureControl

/-!
# Elman, Silvester and Wathen, Chapter 3: Uniform stability of the enclosed pressure-projected method

This module accompanies Chapter 3 of [elman2014finite]. The physical bilinear pressure space in the
enclosed mean-zero gauge.
-/

open ContinuousLinearMap EuclideanSpace MeasureTheory SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2

variable {Ω : Opens V}

local notation "H" => SobolevEuclidean 2 1 2 Ω
local notation "U" => StokesVelocity Ω
local notation "P" => StokesPressure Ω
local notation "X" => stokesZeroBoundaryVelocity Ω
local notation "Q" => stokesMeanZeroPressure Ω
local notation "Pair" => StokesDiscretePair Ω

/-- The physical bilinear pressure space in the enclosed mean-zero gauge. -/
def stokesRectangleQ1MeanZero [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {I : Type*} (M : PoissonRectangleQ1Mesh Ω I) : Submodule ℝ P :=
  M.q1Space.map (fnL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume).toLinearMap ⊓ Q

/-- Lift the cell-average projection penalty to the signed mixed pair. -/
def stokesRectanglePressureProjectionPenalty {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh Ω I) (Y : Submodule ℝ U) (Z : Submodule ℝ P) :
    Pair Y Z →L[ℝ] Pair Y Z →L[ℝ] ℝ :=
  let p := Z.subtypeL.comp ((ContinuousLinearMap.snd ℝ Y Z).comp
    (WithLp.prodContinuousLinearEquiv 1 ℝ Y Z).toContinuousLinearMap)
  (stokesRectanglePressureProjectionForm M).bilinearComp p p

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 14000000 in
-- The weak divergence estimate and cell-centered inverse use different pressure representations.
/-- Uniform mixed stability for the pressure-projected Q1–Q1 method on
fitted enclosed rectangles with a common cell size at each level. -/
theorem exists_stokesRectangleQ1Projection_bStable
    [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (M : ∀ n, PoissonRectangleQ1Mesh Ω (I n))
    (R : ∀ n, PoissonRectangleSideRefinement (M n))
    (Xh : ℕ → Submodule ℝ U) (hX : ∀ n, Xh n ≤ X)
    {B : BoundaryData Ω} (tr : B.TraceFamily)
    (hmem : ∀ n (v : U),
      (∀ a, v a ∈ (M n).q1TestSpace tr (poissonRectangleDirichletSides (M n) (R n))) → v ∈ Xh n)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (ha : ∀ n i, ((M n).cells i).aspect ≤ ρ)
    (hh : ∀ n, (M n).meshSize ≤ 1) (hs : ∀ n i, ((M n).cells i).size = (M n).meshSize)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hΩ : (Ω : Set V) ⊆ Metric.ball 0 r)
    (hdiv : ∀ p : Q, ∃ u : X, ‖u‖ ≤ L * ‖p‖ ∧ ‖p‖ ^ 2 ≤ stokesPressureForm Ω (p : P) u) :
    ∃ γ > 0, ∀ n (z : Pair (Xh n) (stokesRectangleQ1MeanZero (M n))),
      γ * ‖z‖ ≤ ‖(stokesDiscreteMixedForm Ω (Xh n) (stokesRectangleQ1MeanZero (M n)) -
        stokesRectanglePressureProjectionPenalty (M n) (Xh n) (stokesRectangleQ1MeanZero (M n))) z‖ := by
  let Qh (n : ℕ) := stokesRectangleQ1MeanZero (M n)
  let A (n : ℕ) := (stokesVelocityForm Ω).bilinearComp (Xh n).subtypeL (Xh n).subtypeL
  let Bₕ (n : ℕ) := (stokesPressureForm Ω).bilinearComp (Qh n).subtypeL (Xh n).subtypeL
  let C (n : ℕ) := (stokesRectanglePressureProjectionForm (M n)).bilinearComp
    (Qh n).subtypeL (Qh n).subtypeL
  let err (n : ℕ) (p : Qh n) := ‖(p : P) - stokesRectanglePZeroProjection (M n) p‖
  -- The proof of the weak inf-sup estimate chooses constants from the common aspect and size caps.
  obtain ⟨c₁, hc₁, c₂, hc₂, hb⟩ := exists_lemma_3_15_dual_norm_uniform ρ L hρ hL
  obtain ⟨D, hD, hd⟩ := exists_stokesRectangleQ1Projection_inverse
  have hrb (n : ℕ) (p : Qh n) : c₁ * ‖p‖ - (c₂ * D * ρ) * err n p ≤ ‖Bₕ n p‖ := by
    obtain ⟨w, hw, he⟩ := p.property.1
    let q : (M n).q1Space := ⟨w, hw⟩
    have heq : weakDeriv w 0 = (p : P) := he
    have hsize : 0 ≤ (M n).meshSize := by
      obtain ⟨i⟩ := (inferInstance : Nonempty (I n))
      exact (((M n).cells i).width_pos.le.trans (le_max_left _ _)).trans ((M n).size_le_meshSize i)
    have hfluct := hd (M n) q hρ hsize (ha n) (hs n)
    change (M n).meshSize * gradNorm w ≤ D * ρ *
      ‖weakDeriv w 0 - stokesRectanglePZeroProjection (M n) (weakDeriv w 0)‖ at hfluct
    rw [heq] at hfluct
    have hp₀ : weakDeriv w 0 ∈ Q := heq.symm ▸ p.property.2
    have hwk := hb (M n) (R n) (Xh n) (hX n) tr (hmem n) (ha n) (hh n) hdiv w hp₀
    rw [heq] at hwk
    change c₁ * ‖p‖ - c₂ * (M n).meshSize * gradNorm w ≤ ‖Bₕ n p‖ at hwk
    have hmul := mul_le_mul_of_nonneg_left hfluct hc₂.le
    change c₂ * ((M n).meshSize * gradNorm w) ≤ c₂ * (D * ρ * err n p) at hmul
    linarith only [hmul, hwk]
  have hc (n : ℕ) (p : Qh n) : C n p p = err n p ^ 2 :=
    stokesRectanglePressureProjectionForm_self (M n) p
  have he (n : ℕ) (p : Qh n) : err n p ≤ Real.sqrt (C n p p) := by
    rw [hc, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨δ, hδ, hcontrol⟩ := stokesUniformStabilization_of_projection_bound Bₕ C err hc₁
    (mul_nonneg (mul_nonneg hc₂.le hD.le) (zero_le_one.trans hρ)) hrb he
  obtain ⟨α, hα, hcoer⟩ := exists_stokesZeroBoundaryVelocity_coercivity hr hΩ
  obtain ⟨γ, hγ, hstab⟩ := NonlinearGalerkin.exists_mixed_bStable_of_pressure_control
    hα hδ (norm_nonneg (stokesVelocityForm Ω))
  refine ⟨γ, hγ, fun n z => ?_⟩
  have hA₀ : ‖A n‖ ≤ ‖stokesVelocityForm Ω‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro u
    apply opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    exact (stokesVelocityForm Ω).le_opNorm₂ (u : U) (v : U)
  have hc₀ (p : Qh n) : 0 ≤ C n p p := by rw [hc]; exact sq_nonneg _
  have hp₀ (p : Qh n) : δ * ‖p‖ ≤ ‖Bₕ n p‖ + Real.sqrt (C n p p) := hcontrol n p
  have hγz := hstab (A n) (Bₕ n) (C n) hA₀
    (fun u => hcoer (u : U) (hX n u.property)) hc₀ hp₀ z
  let t := (WithLp.prodContinuousLinearEquiv 1 ℝ (Xh n) (Qh n)).toContinuousLinearMap
  have hform : (NonlinearGalerkin.stabilizedMixedForm (A n) (Bₕ n) (C n)).bilinearComp t t z =
      (stokesDiscreteMixedForm Ω (Xh n) (Qh n) -
        stokesRectanglePressureProjectionPenalty (M n) (Xh n) (Qh n)) z := by
    apply ContinuousLinearMap.ext
    intro w
    change NonlinearGalerkin.stabilizedMixedForm (A n) (Bₕ n) (C n) (z.fst, z.snd) (w.fst, w.snd) =
      stokesDiscreteMixedForm Ω (Xh n) (Qh n) z w -
        stokesRectanglePressureProjectionPenalty (M n) (Xh n) (Qh n) z w
    rw [NonlinearGalerkin.stabilizedMixedForm_apply, stokesDiscreteMixedForm_apply, stokesMixedForms_apply]
    change A n z.fst w.fst - Bₕ n z.snd w.fst - Bₕ n w.snd z.fst - C n z.snd w.snd =
      A n z.fst w.fst - Bₕ n w.snd z.fst - Bₕ n z.snd w.fst - C n z.snd w.snd
    ring
  change γ * ‖z‖ ≤ ‖(NonlinearGalerkin.stabilizedMixedForm (A n) (Bₕ n) (C n)).bilinearComp t t z‖
    at hγz
  exact hform ▸ hγz

end
end ElmanSilvesterWathen.Chapter03
