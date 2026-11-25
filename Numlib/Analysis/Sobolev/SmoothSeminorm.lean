/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Density

/-! # Sobolev seminorms of smooth functions -/

open MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {p : ℝ≥0∞} {μ : Measure E} [Measure.IsAddHaarMeasure μ]

/-- The weak seminorm of a smooth function is the integral seminorm of its classical derivative. -/
theorem ContDiff.sobolevSeminorm_eq_eLpNorm_iteratedFDeriv {u : E → F} {m : ℕ}
    (hu : ContDiff ℝ m u) (D : Opens E) :
    sobolevSeminorm u m p D μ =
      eLpNorm (iteratedFDeriv ℝ m u) p (μ.restrict (D : Set E)) :=
  (hu.contDiffOn.hasWeakIteratedFDerivOn le_rfl).eLpNorm_weakIteratedFDeriv

/-- In order one, the weak seminorm equals the integral seminorm of the Fréchet derivative. -/
theorem ContDiff.sobolevSeminorm_one_eq_eLpNorm_fderiv {u : E → F}
    (hu : ContDiff ℝ 1 u) (D : Opens E) :
    sobolevSeminorm u 1 p D μ = eLpNorm (fderiv ℝ u) p (μ.restrict (D : Set E)) := by
  rw [hu.sobolevSeminorm_eq_eLpNorm_iteratedFDeriv D]
  exact eLpNorm_congr_norm_ae
    (hu.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
    (.of_forall fun x => norm_iteratedFDeriv_one u)

