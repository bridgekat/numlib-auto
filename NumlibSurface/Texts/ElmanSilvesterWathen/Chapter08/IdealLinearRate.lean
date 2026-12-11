/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter08.IdealPairBestApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularVelocityApproximation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.PressureApproximation

/-!
# Elman, Silvester and Wathen, Chapter 8: First-order error of the stable rectangular Stokes pair

This module accompanies Chapter 8 of [elman2014finite]. With a discrete stability lower bound, the
physical ideally stabilized Stokes projection has a first-order velocity and pressure error on
fitted rectangular four-cell macroelements.
-/

open MeasureTheory Module SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter08

open Chapter01 Chapter03
open scoped Chapter08

noncomputable section

local notation "V" => FlowSpace 2

set_option maxHeartbeats 10000000 in
-- The gauged coarse pressure and fine velocity inhabit different conforming subspaces.
set_option synthInstance.maxHeartbeats 220000 in
/-- With a discrete stability lower bound, the physical ideally
stabilized Stokes projection has a first-order velocity and pressure
error on fitted rectangular four-cell macroelements. -/
theorem exists_stokesRectangleIdeal_linear_error_le :
    ∃ C > 0, ∀ {Ω : Opens V} [IsFiniteMeasure (volume.restrict (Ω : Set V))]
      {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
      {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
      (A : StokesRectangleMacroelementPartition (J := J) M R)
      (_G : StokesRectangleMacroelementGeometry A)
      (_hcard : ∀ j, (stokesRectangleMacroelementCells A j).card ≤ 4)
      {X Xh : Submodule ℝ (StokesVelocity Ω)} [FiniteDimensional ℝ Xh] (hX : Xh ≤ X)
      {γ : ℝ} (_hγ : 0 < γ)
      (_hB : ∀ y : StokesDiscretePair Ω Xh (stokesRectanglePZeroMeanZero M),
        γ * ‖y‖ ≤ ‖(stokesDiscreteMixedForm Ω Xh (stokesRectanglePZeroMeanZero M) -
          scaledIdealNavierStokesPressurePenalty Ω Xh (stokesRectanglePZeroMeanZero M) A) y‖)
      {ρ : ℝ} (_hρ : 1 ≤ ρ) (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (_hh : M.meshSize ≤ 1)
      (u : Fin 2 → SobolevEuclidean 2 2 2 Ω) (p : SobolevEuclidean 2 1 2 Ω)
      (f : Fin 2 → V → ℝ)
      (_hf : ∀ k, fn (u k) =ᵐ[volume.restrict (Ω : Set V)] f k)
      (_hcont : ∀ k, ContinuousOn (f k) (closure (Ω : Set V)))
      (_hI : stokesRectangleQ1VelocityInterpolant M f ∈ Xh)
      (hu : stokesVelocityOfH2 Ω u ∈ X) (hp : weakDeriv p 0 ∈ stokesMeanZeroPressure Ω),
      let Q := stokesMeanZeroPressure Ω
      let Qh := stokesRectanglePZeroMeanZero M
      let x : StokesDiscretePair Ω X Q := WithLp.toLp 1 (⟨stokesVelocityOfH2 Ω u, hu⟩,
        ⟨weakDeriv p 0, hp⟩)
      let i := stokesConformingPair Ω hX (show Qh ≤ Q from inf_le_right)
      let B := stokesDiscreteMixedForm Ω X Q
      ∃ y : StokesDiscretePair Ω Xh Qh,
        (∀ z : StokesDiscretePair Ω Xh Qh,
          stokesDiscreteMixedForm Ω Xh Qh y z -
            scaledIdealNavierStokesPressurePenalty Ω Xh Qh A y z = B x (i z)) ∧
        ‖i y - x‖ ≤ (1 + ‖B‖ / γ) * C * ρ * M.meshSize *
          (Real.sqrt (∑ k : Fin 2, poissonHessianSq (u k)) + gradNorm p) := by
  obtain ⟨Cv, hCv, hvv⟩ := exists_stokesRectangleVelocity_inclusion_infDist_le
  obtain ⟨Cp, hCp, hpp⟩ := exists_stokesRectangleMacroelementProjection_fine_error_le
  refine ⟨Cv + Cp, add_pos hCv hCp, ?_⟩
  intro Ω _ I J _ _ _ M R A G hcard X Xh _ hX γ hγ hB ρ hρ ha hh u p f hf hcont hI hu hp
  let Q := stokesMeanZeroPressure Ω
  let Qh := stokesRectanglePZeroMeanZero M
  let Qc := stokesRectangleCoarseMeanZero A
  let x : StokesDiscretePair Ω X Q := WithLp.toLp 1 (⟨stokesVelocityOfH2 Ω u, hu⟩,
    ⟨weakDeriv p 0, hp⟩)
  obtain ⟨y, hy, he, -⟩ := existsUnique_stokesRectangleIdeal_linearApproximation A hX hγ hB x
  let H := Real.sqrt (∑ k : Fin 2, poissonHessianSq (u k))
  let h := M.meshSize
  have hnon : 0 ≤ h := by
    obtain ⟨j⟩ := (inferInstance : Nonempty I)
    exact ((M.cells j).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize j)
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hv : Metric.infDist x.fst (Set.range (Submodule.inclusion hX)) ≤ Cv * ρ * h * H :=
    hvv M hX u hu f hI hf hcont hρ hh ha
  have hd : Metric.infDist x.snd (Set.range (Submodule.inclusion (show Qc ≤ Q from inf_le_right))) ≤
      Cp * h * gradNorm p :=
    (stokesRectangleCoarseMeanZero_infDist_le A x.snd).trans (hpp A G hcard p)
  have hsum : Cv * ρ * h * H + Cp * h * gradNorm p ≤ (Cv + Cp) * ρ * h * (H + gradNorm p) := by
    have hp' : Cp * h * gradNorm p ≤ Cp * ρ * h * gradNorm p := by
      have hp₀ := mul_le_mul_of_nonneg_left hρ hCp.le
      rw [mul_one] at hp₀
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₀ hnon) (gradNorm_nonneg _)
    have hH : 0 ≤ H := Real.sqrt_nonneg _
    nlinarith only [hp', mul_nonneg (mul_nonneg (mul_nonneg hCp.le hρ₀) hnon) hH,
      mul_nonneg (mul_nonneg (mul_nonneg hCv.le hρ₀) hnon) (gradNorm_nonneg p)]
  let B := stokesDiscreteMixedForm Ω X Q
  have hn : 0 ≤ 1 + ‖B‖ / γ := by positivity
  have hbound := mul_le_mul_of_nonneg_left ((add_le_add hv hd).trans hsum) hn
  refine ⟨y, hy, he.trans (hbound.trans_eq ?_)⟩
  ring

end
end ElmanSilvesterWathen.Chapter08
