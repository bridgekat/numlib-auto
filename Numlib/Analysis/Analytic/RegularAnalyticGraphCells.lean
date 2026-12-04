/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.RegularAnalyticEquations

/-!
# Regular equations for a graph cut out by a vertical equation
-/

open Filter Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
private theorem prod_fst_surjective_with_vertical {A : E →L[ℝ] F} {B : E × ℝ →L[ℝ] ℝ}
    (hA : Function.Surjective A) (hB : B (0, 1) ≠ 0) :
    Function.Surjective ((A.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod B) := by
  intro y
  obtain ⟨u, hu⟩ := hA y.1
  let v := (y.2 - B (u, 0)) / B (0, 1)
  refine ⟨(u, v), Prod.ext hu ?_⟩
  change B (u, v) = y.2
  have h : ((u, v) : E × ℝ) = (u, 0) + v • (0, 1) := by simp
  rw [h, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hB]
  ring

/-- A regular vertical equation for a continuous graph extends the regular
equations of the base by one equation. -/
theorem RegularAnalyticEquationsOn.graphOn
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G) {r : E → ℝ}
    (hr : ContinuousOn r S) {q : E × ℝ → ℝ}
    (ha : AnalyticOnNhd ℝ q (closure (S.graphOn r)))
    (hq : ∀ x ∈ S, q (x, r x) = 0)
    (hreg : ∀ x ∈ S, fderiv ℝ q (x, r x) (0, 1) ≠ 0) :
    RegularAnalyticEquationsOn (S.graphOn r) (fun z => (G z.1, q z)) := by
  have hcl : MapsTo (Prod.fst : E × ℝ → E) (closure (S.graphOn r)) (closure S) := by
    intro z hz
    have hsub : Prod.fst '' S.graphOn r ⊆ S := by
      rintro _ ⟨w, hw, rfl⟩
      exact (mem_graphOn.mp hw).1
    exact closure_mono hsub (image_closure_subset_closure_image continuous_fst
      (mem_image_of_mem Prod.fst hz))
  have hfst : AnalyticOnNhd ℝ (G ∘ Prod.fst) (closure (S.graphOn r)) :=
    hG.analyticOnNhd_closure.comp analyticOnNhd_fst hcl
  refine ⟨hfst.prod ha, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ hx
    obtain ⟨hxS, hy⟩ := mem_graphOn.mp hx
    change r x = y at hy
    subst y
    have hx : x ∈ S := hxS
    exact Prod.ext (hG.zero x hx) (hq x hx)
  · rintro ⟨x, y⟩ hx
    obtain ⟨hxS, hy⟩ := mem_graphOn.mp hx
    change r x = y at hy
    subst y
    have hx : x ∈ S := hxS
    have hxΓ : (x, r x) ∈ S.graphOn r := mem_graphOn.mpr ⟨hx, rfl⟩
    have hf : HasFDerivAt (Prod.fst : E × ℝ → E) (ContinuousLinearMap.fst ℝ E ℝ) (x, r x) :=
      hasFDerivAt_fst
    have hfst' := (hG.analyticOnNhd_closure x (subset_closure hx)).differentiableAt.hasFDerivAt.comp
      (x, r x) hf
    have hd := (hfst'.prodMk (ha _ (subset_closure hxΓ)).differentiableAt.hasFDerivAt).fderiv
    rw [show (fun z : E × ℝ => (G z.1, q z)) = fun z => ((G ∘ Prod.fst) z, q z) from rfl, hd]
    exact prod_fst_surjective_with_vertical (hG.surjective_fderiv x hx) (hreg x hx)
  · rintro ⟨x, y⟩ hx
    obtain ⟨hxS, hy⟩ := mem_graphOn.mp hx
    change r x = y at hy
    subst y
    have hx : x ∈ S := hxS
    let p := (x, r x)
    have hp : p ∈ S.graphOn r := mem_graphOn.mpr ⟨hx, rfl⟩
    let D := fderiv ℝ q p
    have hD : Function.Injective (D.comp (ContinuousLinearMap.inr ℝ E ℝ)) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      change D (0, v) = 0 at hv
      rw [show ((0, v) : E × ℝ) = v • (0, 1) by simp, map_smul, smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_right (hreg x hx)
    obtain ⟨a, _, hgraph⟩ := (ha p (subset_closure hp)).exists_analytic_fiber_graph hD
    have ht : Tendsto (fun y => (y, r y)) (𝓝[S] x) (𝓝 p) :=
      (continuousWithinAt_id.prodMk (hr x hx)).tendsto
    have hroot : ∀ᶠ y in 𝓝 x, y ∈ S → a y = r y := by
      apply eventually_nhdsWithin_iff.mp
      filter_upwards [ht.eventually hgraph, self_mem_nhdsWithin] with y hy hyS
      exact congrArg Prod.snd (hy ((hq y hyS).trans (hq x hx).symm))
    have hproj : Tendsto (Prod.fst : E × ℝ → E) (𝓝 p) (𝓝 x) :=
      continuous_fst.continuousAt
    filter_upwards [hgraph, hproj.eventually hroot,
      hproj.eventually (hG.eventually_mem_iff x hx)] with z hz hzr hzG
    constructor
    · intro hzS
      obtain ⟨hzS, hzy⟩ := mem_graphOn.mp hzS
      refine Prod.ext (hzG.mp hzS) ?_
      change q (z.1, z.2) = 0
      rw [← hzy]
      exact hq z.1 hzS
    · intro hz0
      have hzS : z.1 ∈ S := hzG.mpr (congrArg Prod.fst hz0)
      exact mem_graphOn.mpr ⟨hzS, (hzr hzS).symm.trans
        (congrArg Prod.snd (hz ((congrArg Prod.snd hz0).trans (hq x hx).symm)))⟩

end RealAnalyticGeometry
