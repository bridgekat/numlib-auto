/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth parametric integrals over compact sets
-/

open ContinuousLinearMap Filter Set
open scoped Topology

namespace MeasureTheory

universe u

variable {E G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {K : Set ℝ}

private theorem hasFDerivAt_setIntegral_of_continuous
    {F : E × ℝ → G} {D : E × ℝ → E →L[ℝ] G}
    (hK : IsCompact K) (hF : Continuous F) (hD : Continuous D)
    (hFD : ∀ x t, HasFDerivAt (fun y ↦ F (y, t)) (D (x, t)) x) (x : E) :
    HasFDerivAt (fun y ↦ ∫ t in K, F (y, t) ∂μ) (∫ t in K, D (x, t) ∂μ) x := by
  obtain ⟨U, hU, hUx⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC⟩ := (hU.prod hK).bddAbove_image hD.norm.continuousOn
  have hF' (y : E) : Continuous (fun t ↦ F (y, t)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hUx
    (Eventually.of_forall fun y ↦ (hF' y).aestronglyMeasurable)
    ((hF' x).continuousOn.integrableOn_compact hK)
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((ae_restrict_mem hK.measurableSet).mono fun t ht y hy ↦ hC
      (mem_image_of_mem _ (mk_mem_prod hy ht)))
    (integrableOn_const hK.measure_ne_top)
    (Eventually.of_forall fun t y _ ↦ hFD y t)

/-- Integrating a jointly continuously differentiable function over a fixed
compact set preserves its finite order of continuous differentiability. -/
theorem contDiff_setIntegral_of_contDiff (hK : IsCompact K) (n : ℕ)
    {F : E × ℝ → G} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun x ↦ ∫ t in K, F (x, t) ∂μ) := by
  induction n generalizing G with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero] at hF ⊢
      exact continuous_parametric_integral_of_continuous (f := fun x t ↦ F (x, t)) hF hK
  | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at hF ⊢
      let D (p : E × ℝ) : E →L[ℝ] G :=
        (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
      have hD : ContDiff ℝ n D := hF.2.2.clm_comp contDiff_const
      have hFD (x : E) (t : ℝ) : HasFDerivAt (fun y ↦ F (y, t)) (D (x, t)) x :=
        (hF.1 (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
      have hx := hasFDerivAt_setIntegral_of_continuous hK hF.1.continuous hD.continuous hFD
        (μ := μ)
      refine ⟨fun x ↦ (hx x).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (fun x ↦ ∫ t in K, F (x, t) ∂μ) = (fun x ↦ ∫ t in K, D (x, t) ∂μ)
        from funext fun x ↦ (hx x).fderiv]
      exact ih hD

end MeasureTheory
