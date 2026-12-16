/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianDilationBounds
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianTranslation
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianWitnessGeometry
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Ye, Section 6.2.2: The Gaussian translation shell

This module supports the proof of Theorem 6.15 of [ye1997interior]. Whatever the law of the centered
columns, an independent Gaussian shift falls in the shell between the contracted and enlarged column
hulls with probability at most $2m(1-t)$.
-/

open ConvexAnalysis Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix Pointwise Topology ENNReal

namespace Ye

/-- An independent translation can fail to certify a polynomial witness
only in the shell between the enlarged and contracted centered hulls. -/
def gaussianWitnessShell (m n : ℕ) (t : ℝ) : Set ((Fin m → ℝ) × Matrix (Fin m) (Fin n) ℝ) :=
  {p | -p.1 ∈ t⁻¹ • gaussianFeasibilityHull p.2 \
    t • gaussianFeasibilityHull p.2}

private theorem isClosed_scaledGaussianWitnessHull (m n : ℕ) (t : ℝ) :
    IsClosed {p : (Fin m → ℝ) × Matrix (Fin m) (Fin n) ℝ |
      -p.1 ∈ t • gaussianFeasibilityHull p.2} := by
  let S := stdSimplexSet (Fin n)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_stdSimplexSet (Fin n))
  let Ω := (Fin m → ℝ) × Matrix (Fin m) (Fin n) ℝ
  let F (a : Ω × S) := t • (a.1.2 *ᵥ (a.2 : Fin n → ℝ))
  let D : Set (Ω × S) := {a | F a = -a.1.1}
  have hF : Continuous F := by
    apply Continuous.const_smul _ t
    apply continuous_pi
    intro i
    change Continuous fun a : Ω × S ↦ ∑ j, a.1.2 i j * (a.2 : Fin n → ℝ) j
    apply continuous_finsetSum
    intro j _
    have h₁ : Continuous (fun a : Ω × S ↦ a.1.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
    have h₂ : Continuous (fun a : Ω × S ↦ (a.2 : Fin n → ℝ) j) :=
      (continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd)
    exact h₁.mul h₂
  have hD : IsClosed D := isClosed_eq hF (continuous_fst.comp continuous_fst).neg
  have he : {p : Ω | -p.1 ∈ t • gaussianFeasibilityHull p.2} = Prod.fst '' D := by
    ext p
    simp only [mem_ofPred_eq, gaussianFeasibilityHull_eq_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨(p, ⟨w, hw⟩), h, rfl⟩
    · rintro ⟨⟨p', w⟩, hw, rfl⟩
      exact ⟨_, ⟨w, w.property, rfl⟩, hw⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hD

/-- The shell event is measurable jointly in the centered columns and the
independent Gaussian translation. -/
theorem measurableSet_gaussianWitnessShell (m n : ℕ) (t : ℝ) :
    MeasurableSet (gaussianWitnessShell m n t) :=
  (isClosed_scaledGaussianWitnessHull m n t⁻¹).measurableSet.diff
    (isClosed_scaledGaussianWitnessHull m n t).measurableSet

private theorem gaussianWitnessShell_neg_preimage (m : ℕ) (c : ℝ) (s : Set (Fin m → ℝ))
    (hs : MeasurableSet s) :
    scaledScalarGaussianLaw m c ((fun v : Fin m → ℝ ↦ -v) ⁻¹' s) =
      scaledScalarGaussianLaw m (-c) s := by
  rw [← Measure.map_apply (by fun_prop : Measurable (fun v : Fin m → ℝ ↦ -v)) hs]
  unfold scaledScalarGaussianLaw
  rw [Measure.map_map (by fun_prop) (measurable_const_smul _)]
  congr 2
  funext v
  exact (neg_smul c v).symm

/-- Under any probability law of centered matrices, the independent Gaussian
translation falls in the uncertainty shell with probability at most `2m(1-t)`. -/
theorem gaussianWitnessShell_prod_le {m n : ℕ} (c : ℝ) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ G ∂ν, (0 : Fin m → ℝ) ∈ gaussianFeasibilityHull G) :
    ((scaledScalarGaussianLaw m c).prod ν).real (gaussianWitnessShell m n t) ≤
      (2 * (m : ℝ)) * (1 - t) := by
  let M := scaledScalarGaussianLaw m c
  let K (G : Matrix (Fin m) (Fin n) ℝ) := gaussianFeasibilityHull G
  let Q := (2 * (m : ℝ)) * (1 - t)
  have hQ : 0 ≤ Q := mul_nonneg (by positivity) (sub_nonneg.mpr ht₁)
  have hi : ∀ᵐ G ∂ν, M ((fun x ↦ (x, G)) ⁻¹' gaussianWitnessShell m n t) ≤ ENNReal.ofReal Q := by
    filter_upwards [hν] with G hG
    let S := (t⁻¹ • K G) \ (t • K G)
    have hcompact : IsCompact (K G) := gaussianFeasibilityHull_isCompact G
    have hs : MeasurableSet S :=
      (hcompact.smul _).isClosed.measurableSet.diff (hcompact.smul _).isClosed.measurableSet
    have he : (fun x ↦ (x, G)) ⁻¹' gaussianWitnessShell m n t =
        (fun v : Fin m → ℝ ↦ -v) ⁻¹' S := rfl
    rw [he, gaussianWitnessShell_neg_preimage m c S hs]
    have hh : (scaledScalarGaussianLaw m (-c)).real S ≤ Q :=
      scaledScalarGaussianLaw_shell_le (-c) ht ht₁ (convex_convexHull _ _) hG hcompact
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hQ]
    exact hh
  have hn : (M.prod ν) (gaussianWitnessShell m n t) ≤ ENNReal.ofReal Q := by
    rw [Measure.prod_apply_symm (measurableSet_gaussianWitnessShell m n t)]
    exact (lintegral_mono_ae hi).trans_eq (by simp)
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  rwa [ENNReal.toReal_ofReal hQ] at hh

end Ye
