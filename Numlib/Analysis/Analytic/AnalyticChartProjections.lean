/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Interior and vertical minimality in local analytic section charts
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [NormedSpace ℝ E] in
/-- A surjective derivative in a local section chart makes the image
of the set a neighborhood of the image point. -/
theorem mem_interior_image_of_surjective_chart_derivative
    {S : Set E} {x : E} (hx : x ∈ S) {π : E → H} {g : H → E} {f : E → F}
    (hg : ContinuousAt g (π x))
    (hπ : ∀ᶠ t in 𝓝 (π x), π (g t) = t)
    (hchart : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z)
    {D : H →L[ℝ] F} (hd : HasStrictFDerivAt (f ∘ g) D (π x))
    (hD : D.range = ⊤) : f x ∈ interior (f '' S) := by
  have hg₀ : g (π x) = x := hchart.self_of_nhds.mp hx
  have ht : Tendsto g (𝓝 (π x)) (𝓝 x) := by
    have h := hg.tendsto
    rwa [hg₀] at h
  have hNear : g ⁻¹' S ∈ 𝓝 (π x) := by
    filter_upwards [hπ, ht.eventually hchart] with t hsect hmem
    exact hmem.mpr (congrArg g hsect)
  have hImage : (f ∘ g) '' (g ⁻¹' S) ∈ 𝓝 (f x) := by
    have h := image_mem_map (m := f ∘ g) hNear
    rwa [hd.map_nhds_eq_of_surj hD, Function.comp_apply, hg₀] at h
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset hImage ?_
  rintro _ ⟨t, htS, rfl⟩
  exact ⟨g t, htS, rfl⟩

/-- At a vertical minimum of a linear image there is no surjective projected
derivative on an analytic section chart. -/
theorem range_chart_derivative_ne_top_of_vertical_min
    {S : Set E} {x : E} (hx : x ∈ S) {π : E → H} {g : H → E}
    (hg : AnalyticAt ℝ g (π x))
    (hπ : ∀ᶠ t in 𝓝 (π x), π (g t) = t)
    (hchart : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z)
    (L : E →L[ℝ] ℝ × ℝ)
    (hmin : ∀ y ∈ S, (L y).1 = (L x).1 → (L x).2 ≤ (L y).2) :
    (L.comp (fderiv ℝ g (π x))).range ≠ ⊤ := by
  intro hD
  have hd : HasStrictFDerivAt (L ∘ g) (L.comp (fderiv ℝ g (π x))) (π x) :=
    L.hasStrictFDerivAt.comp (π x) hg.hasStrictFDerivAt
  have hi := mem_interior_image_of_surjective_chart_derivative
    hx hg.continuousAt hπ hchart hd hD
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let q := ((L x).1, (L x).2 - r / 2)
  have hq : q ∈ ball (L x) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa only [q, dist_self] using hr, ?_⟩
    change dist ((L x).2 - r / 2) (L x).2 < r
    rw [Real.dist_eq, sub_right_comm (L x).2, sub_self, zero_sub, abs_neg,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  obtain ⟨y, hy, hyq⟩ := hball hq
  have hfst := congrArg Prod.fst hyq
  have hle := hmin y hy hfst
  have he : (L y).2 = (L x).2 - r / 2 := congrArg Prod.snd hyq
  linarith

end RealAnalyticGeometry
