/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ye, Section 6.3.2: Densities of pairwise minima and maxima

This module proves Lemma 6.22 of [ye1997interior]: if $\zeta$ and $\eta$ are real random variables
with densities $f_\zeta$ and $f_\eta$, then $\min(\zeta, \eta)$ and $\max(\zeta, \eta)$ have
densities bounded by $f_\zeta + f_\eta$.

## Main results

* Lemma 6.22, `Ye.lemma_6_22`: the density bounds for the minimum and the maximum.

## Deviations from the source

* **Lemma 6.22** (generalization). The source takes continuous variables on $(0, \infty)$; the lemma
  holds for real variables with densities, possibly dependent, and almost everywhere. See
  `Ye.lemma_6_22`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Ye

private theorem map_le_add_of_select {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hsel : ∀ ω, Z ω = X ω ∨ Z ω = Y ω) :
    μ.map Z ≤ μ.map X + μ.map Y := by
  apply Measure.le_iff.2
  intro A hA
  rw [Measure.add_apply, Measure.map_apply hX hA, Measure.map_apply hY hA, Measure.map_apply hZ hA]
  refine (measure_mono ?_).trans (measure_union_le (X ⁻¹' A) (Y ⁻¹' A))
  intro ω hω
  change Z ω ∈ A at hω
  rcases hsel ω with h | h
  · exact Or.inl (show X ω ∈ A from h ▸ hω)
  · exact Or.inr (show Y ω ∈ A from h ▸ hω)

private theorem density_of_select_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) (hsel : ∀ ω, Z ω = X ω ∨ Z ω = Y ω)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfx : μ.map X = volume.withDensity f) (hgy : μ.map Y = volume.withDensity g) :
    let ρ := μ.map Z
    volume.withDensity (ρ.rnDeriv volume) = ρ ∧ ρ.rnDeriv volume ≤ᵐ[volume] f + g := by
  intro ρ
  have hle : ρ ≤ volume.withDensity (f + g) := by
    rw [withDensity_add_left hf, ← hfx, ← hgy]
    exact map_le_add_of_select hX hY hZ hsel
  have hAC : ρ ≪ volume := (Measure.absolutelyContinuous_of_le hle).trans
    (withDensity_absolutelyContinuous _ _)
  refine ⟨Measure.withDensity_rnDeriv_eq ρ volume hAC, ?_⟩
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ρ volume)
  intro A hA _
  rw [← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq _ _ hAC,
    ← withDensity_apply _ hA]
  exact hle A

/-- **Lemma 6.22** of [ye1997interior]. Let $X$ and $Y$ be real random variables on a finite measure
space whose laws have densities $f$ and $g$ with respect to Lebesgue measure. Then the laws of
$\min(X, Y)$ and $\max(X, Y)$ have densities, and these densities are at most $f + g$ almost
everywhere.

**Generalization.** The source assumes continuous random variables with values in $(0, \infty)$.
Neither positivity nor independence is needed. -/
theorem lemma_6_22 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfx : μ.map X = volume.withDensity f) (hgy : μ.map Y = volume.withDensity g) :
    let μmin := μ.map (fun ω ↦ min (X ω) (Y ω))
    let μmax := μ.map (fun ω ↦ max (X ω) (Y ω))
    (volume.withDensity (μmin.rnDeriv volume) = μmin ∧ μmin.rnDeriv volume ≤ᵐ[volume] f + g) ∧
      (volume.withDensity (μmax.rnDeriv volume) = μmax ∧ μmax.rnDeriv volume ≤ᵐ[volume] f + g) := by
  exact ⟨density_of_select_le hX hY (hX.min hY) (fun _ ↦ min_choice _ _) hf hfx hgy,
    density_of_select_le hX hY (hX.max hY) (fun _ ↦ max_choice _ _) hf hfx hgy⟩

end Ye
