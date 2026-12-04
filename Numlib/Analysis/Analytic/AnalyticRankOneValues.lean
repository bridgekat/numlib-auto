/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticRankZeroValues
import Numlib.Analysis.Analytic.RankOnePlanarImages

/-!
# Meagerness of planar images of analytic maps of rank at most one
-/

open Filter Set Topology

namespace RealAnalyticGeometry

/-- An analytic planar map of rank at most one on an open set has meagre image
if its zero-derivative points have countable image. -/
theorem isMeagre_image_of_analyticOnNhd_range_finrank_le_one_of_countable_zero_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ × ℝ} (hf : AnalyticOnNhd ℝ f U)
    (hrank : ∀ x ∈ U, Module.finrank ℝ (fderiv ℝ f x).range ≤ 1)
    (hzero : (f '' (U ∩ {x | fderiv ℝ f x = 0})).Countable) :
    IsMeagre (f '' U) := by
  let Z := U ∩ {x | fderiv ℝ f x = 0}
  let S := U ∩ {x | fderiv ℝ f x ≠ 0}
  have hZe : f '' Z = ⋃ y ∈ f '' Z, ({y} : Set (ℝ × ℝ)) := by
    ext x
    simp only [mem_iUnion₂, mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hZm : IsMeagre (f '' Z) := by
    rw [hZe]
    exact isMeagre_biUnion hzero fun y _ =>
      (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton y)).isMeagre
  have hSm : IsMeagre (f '' S) := by
    apply isMeagre_image_of_analytic_rank_one
    · exact fun x hx => hf x hx.1
    · exact fun _ hx => hx.2
    · intro x hx
      have hn : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx.1
      filter_upwards [hn] with y hy
      intro he
      have h := hrank y hy
      have he' : (fderiv ℝ f y).toLinearMap.range = ⊤ := he
      rw [he', finrank_top] at h
      simp [Module.finrank_prod] at h
  have he : U = Z ∪ S := by
    ext x
    constructor
    · intro hx
      by_cases h : fderiv ℝ f x = 0
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
  rw [he, image_union]
  exact hZm.union hSm

/-- An analytic map into the plane whose derivative has rank at most one
everywhere on an open region has meagre image on that region. -/
theorem isMeagre_image_of_analyticOnNhd_range_finrank_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ × ℝ} (hf : AnalyticOnNhd ℝ f U)
    (hrank : ∀ x ∈ U, Module.finrank ℝ (fderiv ℝ f x).range ≤ 1) :
    IsMeagre (f '' U) :=
  isMeagre_image_of_analyticOnNhd_range_finrank_le_one_of_countable_zero_image
    hU hf hrank (countable_image_of_fderiv_eq_zero hU hf)

end RealAnalyticGeometry
