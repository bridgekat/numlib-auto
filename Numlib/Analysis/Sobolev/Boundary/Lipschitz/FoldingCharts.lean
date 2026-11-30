/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.Lipschitz.GraphReflection

/-!
# Local volume control for folding across a Lipschitz boundary
-/

open Filter MeasureTheory Set EuclideanSpace
open scoped NNReal

noncomputable section

namespace IsLipschitzDomain

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin (d + 1))

set_option maxHeartbeats 1500000 in
-- The physical measure calculation transports the fold along a rigid motion.
/-- Each boundary point has a neighborhood with a Lipschitz fold fixing the
domain inside that neighborhood. The pushforward of volume from any
measurable subset of the neighborhood is bounded by twice domain volume. -/
theorem exists_local_fold {Ω : Set V} (hΩ : IsLipschitzDomain Ω) (ho : IsOpen Ω)
    {x₀ : V} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ r > 0, ∃ (L : ℝ≥0) (F : V → V), LipschitzWith L F ∧
      (∀ z ∈ Ω ∩ Metric.ball x₀ r, F z = z) ∧
      ∀ S, MeasurableSet S → S ⊆ Metric.ball x₀ r →
        Measure.map F (volume.restrict S) ≤ (2 : ℕ) • volume.restrict Ω := by
  obtain ⟨s, hs, T, g, ⟨K, hg⟩, hchart⟩ := hΩ.isBoundaryOfClass x₀ hx₀
  let L : ℝ≥0 := 2 + 2 * K
  let G := graphVerticalFold g
  let F : V → V := T.symm ∘ G ∘ T
  let A := T ⁻¹' epigraph g
  have hAg : IsOpen A := (isOpen_epigraph hg.continuous).preimage T.continuous
  have hf : LipschitzWith L F := by
    simpa only [one_mul, mul_one] using
      T.symm.isometry.lipschitzWith.comp
        ((lipschitzWith_graphVerticalFold hg).comp T.isometry.lipschitzWith)
  have hgraph : Ω ∩ Metric.ball x₀ s = Metric.ball x₀ s ∩ A := hchart
  have htop := IsBoundaryGraphAt.last_eq_of_mem_frontier hg.continuous ho hx₀ hs hchart
  have hcenter : F x₀ = x₀ := by
    change T.symm (graphVerticalFold g (T x₀)) = x₀
    rw [graphVerticalFold_of_ge htop.ge, T.symm_apply_apply]
  let r := s / ((L : ℝ) + 1)
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have hr : 0 < r := div_pos hs hL
  have hrs : r ≤ s := div_le_self hs.le (by linarith only [L.coe_nonneg])
  have hstay (x : V) (hx : x ∈ Metric.ball x₀ r) : F x ∈ Metric.ball x₀ s := by
    rw [Metric.mem_ball] at hx ⊢
    rw [← hcenter]
    calc
      dist (F x) (F x₀) ≤ (L : ℝ) * dist x x₀ := hf.dist_le_mul _ _
      _ ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_left hx.le L.coe_nonneg
      _ < ((L : ℝ) + 1) * r := by nlinarith only [hr]
      _ = s := by dsimp only [r]; field_simp
  have hmap : Measure.map F volume = (2 : ℕ) • volume.restrict A := by
    have hT : Measure.map (T : V → V) volume = volume := T.measurePreserving.map_eq
    have hTs : Measure.map (T.symm : V → V) volume = volume := T.symm.measurePreserving.map_eq
    have hG : Measurable G := (lipschitzWith_graphVerticalFold hg).continuous.measurable
    have hpre : (T.symm : V → V) ⁻¹' A = epigraph g := by
      ext y
      simp only [A, mem_preimage, T.apply_symm_apply]
    have hres : Measure.map (T.symm : V → V) (volume.restrict (epigraph g)) =
        volume.restrict A := by
      rw [← hpre, ← Measure.restrict_map T.symm.continuous.measurable hAg.measurableSet, hTs]
    unfold F
    rw [← Measure.map_map T.symm.continuous.measurable (hG.comp T.continuous.measurable),
      ← Measure.map_map hG T.continuous.measurable, hT, map_volume_graphVerticalFold hg,
      two_nsmul, Measure.map_add _ _ T.symm.continuous.measurable, hres, two_nsmul]
  refine ⟨r, hr, L, F, hf, ?_, ?_⟩
  · rintro x ⟨hxΩ, hxr⟩
    have hx := (show x ∈ Ω ∩ Metric.ball x₀ s from ⟨hxΩ, Metric.ball_subset_ball hrs hxr⟩)
    rw [hgraph] at hx
    change T.symm (graphVerticalFold g (T x)) = x
    rw [graphVerticalFold_of_ge (mem_epigraph.mp hx.2).le, T.symm_apply_apply]
  · intro S hS hsub
    let ν := Measure.map F (volume.restrict S)
    have hν : ν ≤ (2 : ℕ) • volume.restrict A :=
      (Measure.map_mono Measure.restrict_le_self hf.continuous.measurable).trans_eq hmap
    have hνAA : ∀ᵐ y ∂((2 : ℕ) • volume.restrict A), y ∈ A := by
      rw [two_nsmul]
      exact ae_add_measure_iff.mpr
        ⟨ae_restrict_mem hAg.measurableSet, ae_restrict_mem hAg.measurableSet⟩
    have hνA : ∀ᵐ y ∂ν, y ∈ A := ae_mono hν hνAA
    have hνs : ∀ᵐ y ∂ν, y ∈ Metric.ball x₀ s :=
      (ae_map_iff hf.continuous.measurable.aemeasurable Metric.isOpen_ball.measurableSet).2
        ((ae_restrict_mem hS).mono fun x hx ↦ hstay x (hsub hx))
    have hνΩ : ∀ᵐ y ∂ν, y ∈ Ω := by
      filter_upwards [hνA, hνs] with y hyA hys
      exact (hgraph ▸ ⟨hys, hyA⟩ : y ∈ Ω ∩ Metric.ball x₀ s).1
    change ν ≤ _
    rw [← Measure.restrict_eq_self_of_ae_mem hνΩ]
    refine (Measure.restrict_mono Subset.rfl hν).trans ?_
    simp only [two_nsmul, Measure.restrict_add]
    gcongr
    all_goals exact Measure.restrict_le_self

end IsLipschitzDomain
