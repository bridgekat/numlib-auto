/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.IsLocalHomeomorph
import Numlib.Analysis.Analytic.EmbeddedAnalyticCharts

/-!
# Local homeomorphisms on embedded analytic charts
-/

open Filter Set Topology

namespace RealAnalyticGeometry

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- An invertible strict derivative in an analytic section chart gives a
local homeomorphism from the original subset to the target. -/
theorem exists_openPartialHomeomorph_domRestrict_of_bijective_chart_derivative
    {S : Set E} {x : E} (hx : x ∈ S) {π : E →L[ℝ] H} {g : H → E}
    (hg : AnalyticAt ℝ g (π x))
    (hπ : ∀ᶠ t in 𝓝 (π x), π (g t) = t)
    (hchart : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z)
    {f : E → F} (hf : Continuous f) {D : H →L[ℝ] F}
    (hd : HasStrictFDerivAt (f ∘ g) D (π x)) (hD : Function.Bijective D) :
    ∃ e : OpenPartialHomeomorph S F, (⟨x, hx⟩ : S) ∈ e.source ∧ S.domRestrict f = e := by
  classical
  obtain ⟨U, hUsub, hU, hxU⟩ := _root_.mem_nhds_iff.mp hchart
  have hg₀ : g (π x) = x := (hUsub hxU).mp hx
  have hNear : ∀ᶠ t in 𝓝 (π x), g t ∈ U := by
    have ht : Tendsto g (𝓝 (π x)) (𝓝 x) := by
      have ht := hg.continuousAt.tendsto
      rwa [hg₀] at ht
    exact ht.eventually (hU.mem_nhds hxU)
  let d : H ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  have hd' : HasStrictFDerivAt (f ∘ g) (d : H →L[ℝ] F) (π x) := by
    simpa only [d, ContinuousLinearEquiv.coe_ofBijective] using hd
  let q := hd'.toOpenPartialHomeomorph (f ∘ g)
  have hxq : π x ∈ q.source := hd'.mem_toOpenPartialHomeomorph_source
  have hVevent : ∀ᶠ t in 𝓝 (π x), (π (g t) = t ∧ g t ∈ U ∧ ContinuousAt g t) ∧
      t ∈ q.source :=
    (hπ.and (hNear.and hg.eventually_continuousAt)).and (q.open_source.mem_nhds hxq)
  obtain ⟨V, hVsub, hV, hxV⟩ := _root_.mem_nhds_iff.mp hVevent
  have hV₁ {t : H} (ht : t ∈ V) : π (g t) = t := (hVsub ht).1.1
  have hV₂ {t : H} (ht : t ∈ V) : g t ∈ U := (hVsub ht).1.2.1
  have hV₃ {t : H} (ht : t ∈ V) : g t ∈ S :=
    (hUsub (hV₂ ht)).mpr (congrArg g (hV₁ ht))
  let r := q.restrOpen V hV
  have hr : r.source = V := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.mpr (fun _ ht => (hVsub ht).2)]
  have hrV {y : F} (hy : y ∈ r.target) : r.symm y ∈ V := hr ▸ r.map_target hy
  let W : Set S := Subtype.val ⁻¹' U ∩ (S.domRestrict π) ⁻¹' V
  let G (y : F) : S :=
    if hy : y ∈ r.target then ⟨g (r.symm y), hV₃ (hrV hy)⟩ else ⟨x, hx⟩
  have hG {y : F} (hy : y ∈ r.target) : (G y : E) = g (r.symm y) := by
    simp only [G, dite_eq_left hy]
  have hW {z : S} (hz : z ∈ W) : g (π z) = z := (hUsub hz.1).mp z.property
  have hMap {z : S} (hz : z ∈ W) : r (π z) = f z := by
    change f (g (π z)) = f z
    rw [hW hz]
  let e : OpenPartialHomeomorph S F :=
    { toFun := S.domRestrict f
      invFun := G
      source := W
      target := r.target
      map_source' := fun z hz => by
        change f z ∈ r.target
        rw [← hMap hz]
        exact r.map_source (hr.symm ▸ hz.2)
      map_target' := fun y hy => by
        change (G y : E) ∈ U ∧ π (G y) ∈ V
        rw [hG hy, hV₁ (hrV hy)]
        exact ⟨hV₂ (hrV hy), hrV hy⟩
      left_inv' := fun z hz => by
        have hy := r.map_source (hr.symm ▸ hz.2)
        change G (f z) = z
        rw [← hMap hz]
        exact Subtype.ext ((hG hy).trans
          ((congrArg g (r.left_inv (hr.symm ▸ hz.2))).trans (hW hz)))
      right_inv' := fun y hy => by
        change f (G y) = y
        rw [hG hy]
        exact r.right_inv hy
      continuousOn_toFun := (hf.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.mpr <| by
        have hgV : ContinuousOn g V := fun t ht => (hVsub ht).1.2.2.continuousWithinAt
        exact (hgV.comp r.continuousOn_symm fun _ ht => hrV ht).congr fun _ ht => hG ht
      open_source := (hU.preimage continuous_subtype_val).inter
        (hV.preimage (π.continuous.comp continuous_subtype_val))
      open_target := r.open_target }
  exact ⟨e, ⟨hxU, hxV⟩, rfl⟩

/-- A linear map with bijective derivative in a section chart at each point
restricts to a local homeomorphism on the embedded set. -/
theorem isLocalHomeomorph_domRestrict_of_bijective_chart_derivative
    {S : Set E} (L : E →L[ℝ] F)
    (hS : ∀ x ∈ S, ∃ (n : ℕ) (π : E →L[ℝ] EuclideanSpace ℝ (Fin n))
      (g : EuclideanSpace ℝ (Fin n) → E),
      AnalyticAt ℝ g (π x) ∧ (∀ᶠ t in 𝓝 (π x), π (g t) = t) ∧
      (∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z) ∧
      Function.Bijective (L.comp (fderiv ℝ g (π x)))) :
    IsLocalHomeomorph (S.domRestrict L) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, π, g, hg, hπ, hchart, hD⟩ := hS x hx
  exact exists_openPartialHomeomorph_domRestrict_of_bijective_chart_derivative hx hg hπ hchart
    L.continuous (L.hasStrictFDerivAt.comp (π x) hg.hasStrictFDerivAt) hD

end RealAnalyticGeometry
