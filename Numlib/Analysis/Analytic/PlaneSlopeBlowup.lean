/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SemianalyticArcs

/-!
# Curve selection in a plane slope chart

An equation with a radius factor reduces to a regular fiber at a simple
slope root. An arc selected in the lifted semianalytic set descends through
the chart, staying in the prescribed punctured germ.
-/

open Bornology Filter Metric Set Topology

namespace RealAnalyticGeometry

/-- An analytic map carries an analytic arc into a set that contains the
image of its positive part. -/
theorem HasAnalyticArcWithinAt.mapsTo
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {T : Set F} {x : E} {f : E → F}
    (h : HasAnalyticArcWithinAt S x) (hf : AnalyticOnNhd ℝ f univ) (hm : MapsTo f S T) :
    HasAnalyticArcWithinAt T (f x) := by
  obtain ⟨ε, hε, γ, hγ, hγ0, hγS⟩ := h
  exact ⟨ε, hε, f ∘ γ, hf.comp hγ (mapsTo_univ _ _), congrArg f hγ0, hm.comp hγS⟩

/-- The plane blow-up chart in which the first coordinate is the radius
and the second is the slope. -/
def planeSlopeBlowup (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.1 * z.2)

/-- The inverse image in the slope chart with the exceptional divisor removed. -/
def planeSlopeLift (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  planeSlopeBlowup ⁻¹' S ∩ {z | z.1 ≠ 0}

private theorem analyticOnNhd_planeSlopeBlowup :
    AnalyticOnNhd ℝ planeSlopeBlowup univ :=
  analyticOnNhd_fst.prod (analyticOnNhd_fst.mul analyticOnNhd_snd)

/-- A semianalytic germ lifts to a semianalytic set in the slope chart. -/
theorem IsSemianalytic.slopeLift {S : Set (ℝ × ℝ)} (hS : IsSemianalytic S) :
    IsSemianalytic (planeSlopeLift S) := by
  have hR : IsSemianalytic {z : ℝ × ℝ | z.1 ≠ 0} := by
    convert (isSemianalytic_setOf_lt analyticOnNhd_fst (analyticOnNhd_const (v := (0 : ℝ)))).union
      (isSemianalytic_setOf_lt (analyticOnNhd_const (v := (0 : ℝ))) analyticOnNhd_fst) using 1
    ext z
    exact ne_iff_lt_or_gt
  exact (hS.preimage analyticOnNhd_planeSlopeBlowup).inter hR

/-- A germ accumulating at zero through a bounded set of slopes has a lift
accumulating at a point of the exceptional divisor. -/
theorem exists_mem_closure_planeSlopeLift_of_bounded_slope {S : Set (ℝ × ℝ)} {C : ℝ}
    (h : (0, 0) ∈ closure (S ∩ {z | z.1 ≠ 0 ∧ |z.2| ≤ C * |z.1|})) :
    ∃ s : ℝ, |s| ≤ C ∧ (0, s) ∈ closure (planeSlopeLift S) := by
  let K := S ∩ {z : ℝ × ℝ | z.1 ≠ 0 ∧ |z.2| ≤ C * |z.1|}
  let U : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo (-1 : ℝ) 1
  let R := Icc (-1 : ℝ) 1 ×ˢ Icc (-C) C
  let T := planeSlopeLift S ∩ R
  have hUn : U ∈ 𝓝[K] ((0, 0) : ℝ × ℝ) := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (isOpen_Ioo.preimage continuous_fst).mem_nhds (by change (0 : ℝ) ∈ Ioo (-1) 1; norm_num)
  have hcl : (0, 0) ∈ closure (K ∩ U) := by
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem' hUn]
    exact mem_closure_iff_nhdsWithin_neBot.mp h
  have hT : IsCompact (closure T) :=
    (((isBounded_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isBounded_Icc (a := -C) (b := C))).subset
      (show T ⊆ R from inter_subset_right)).isCompact_closure
  have hc : Continuous planeSlopeBlowup :=
    continuousOn_univ.mp analyticOnNhd_planeSlopeBlowup.continuousOn
  have hsub : K ∩ U ⊆ planeSlopeBlowup '' closure T := by
    intro z hz
    have hn : z.1 ≠ 0 := hz.1.2.1
    have hsl : |z.2 / z.1| ≤ C := by
      rw [abs_div]
      exact (div_le_iff₀ (abs_pos.mpr hn)).mpr hz.1.2.2
    have hfirst : z.1 ∈ Ioo (-1 : ℝ) 1 := hz.2
    have he : planeSlopeBlowup (z.1, z.2 / z.1) = z := by
      refine Prod.ext rfl ?_
      change z.1 * (z.2 / z.1) = z.2
      rw [mul_comm, div_mul_cancel₀ _ hn]
    have ht : (z.1, z.2 / z.1) ∈ T :=
      ⟨⟨by change planeSlopeBlowup (z.1, z.2 / z.1) ∈ S; simpa only [he] using hz.1.1, hn⟩,
        ⟨⟨hfirst.1.le, hfirst.2.le⟩, abs_le.mp hsl⟩⟩
    exact ⟨_, subset_closure ht, he⟩
  obtain ⟨z, hz, he⟩ := closure_minimal hsub (hT.image hc).isClosed hcl
  have hzR : z ∈ R := closure_minimal
    (show T ⊆ R from inter_subset_right) (isClosed_Icc.prod isClosed_Icc) hz
  have hz₀ : z.1 = 0 := congrArg Prod.fst he
  have hLift : z ∈ closure (planeSlopeLift S) := closure_mono inter_subset_left hz
  exact ⟨z.2, abs_le.mpr hzR.2, (Prod.ext hz₀ rfl : z = (0, z.2)) ▸ hLift⟩

/-- If a plane equation factors by a power of the radius in the slope
chart and its remaining factor has a simple zero in the slope variable,
a lifted semianalytic accumulation point yields an analytic arc. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_slope_factor {S : Set (ℝ × ℝ)}
    (hS : IsSemianalytic S) {s : ℝ} (hcl : (0, s) ∈ closure (planeSlopeLift S))
    {f H : ℝ × ℝ → ℝ} (hzero : ∀ᶠ y in 𝓝[S] ((0, 0) : ℝ × ℝ), f y = 0)
    (m : ℕ) (hfactor : ∀ᶠ z in 𝓝 ((0, s) : ℝ × ℝ),
      f (planeSlopeBlowup z) = z.1 ^ m * H z)
    (hH : AnalyticAt ℝ H (0, s))
    (hsimple : H (0, s) = 0 → deriv (fun t ↦ H (0, t)) s ≠ 0) :
    HasAnalyticArcWithinAt (S ∩ {z : ℝ × ℝ | z.1 ≠ 0}) (0, 0) := by
  let T := planeSlopeLift S
  have hb : planeSlopeBlowup (0, s) = (0, 0) := by simp [planeSlopeBlowup]
  have hcont : Tendsto planeSlopeBlowup (𝓝[T] (0, s)) (𝓝 (0, 0)) := by
    rw [← hb]
    exact (analyticOnNhd_planeSlopeBlowup _ (mem_univ _)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hmem : ∀ᶠ z in 𝓝[T] (0, s), z ∈ T := self_mem_nhdsWithin
  have hmap : Tendsto planeSlopeBlowup (𝓝[T] (0, s)) (𝓝[S] (0, 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, hmem.mono fun _ hz ↦ hz.1⟩
  have hHnear : H =ᶠ[𝓝[T] (0, s)] fun _ ↦ 0 := by
    filter_upwards [hmap.eventually hzero, hfactor.filter_mono nhdsWithin_le_nhds, hmem]
      with z hz hf ht
    exact (mul_eq_zero.mp (hf.symm.trans hz)).resolve_left (pow_ne_zero m ht.2)
  have hbase : H (0, s) = 0 := by
    have : NeBot (𝓝[T] (0, s)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique_of_eventuallyEq
      (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hHnear
  let L := (fderiv ℝ H (0, s)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hD : HasFDerivAt (fun t : ℝ ↦ H (0, t)) L s :=
    hH.differentiableAt.hasFDerivAt.comp s (hasFDerivAt_prodMk_right 0 s)
  have hL1 : L 1 ≠ 0 := by
    rw [← hD.hasDerivAt.deriv]
    exact hsimple hbase
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun t ht ↦ ?_
    have he : L t = t * L 1 := by
      have h := L.map_smul t (1 : ℝ)
      simpa only [smul_eq_mul, mul_one] using h
    exact (mul_eq_zero.mp (he.symm.trans ht)).resolve_right hL1
  have hnot : (0, s) ∉ T := fun hz ↦ hz.2 rfl
  have hl := hS.slopeLift.hasAnalyticArcWithinAt_of_regular_fiber hcl hnot hH
    (hHnear.mono fun _ hz ↦ hz.trans hbase.symm) hL
  rw [← hb]
  exact hl.mapsTo analyticOnNhd_planeSlopeBlowup (fun z hz ↦ ⟨hz.1, hz.2⟩)

/-- The vertical chart exchanges the two Cartesian coordinates. -/
def planeSlopeAxes (vertical : Bool) : (ℝ × ℝ) → ℝ × ℝ :=
  if vertical then Prod.swap else id

/-- The coordinate order of either slope chart is an analytic linear map. -/
theorem analyticOnNhd_planeSlopeAxes (vertical : Bool) :
    AnalyticOnNhd ℝ (planeSlopeAxes vertical) univ := by
  cases vertical
  · exact analyticOnNhd_id
  · exact analyticOnNhd_snd.prod analyticOnNhd_fst

/-- An accumulating punctured plane germ has an accumulating lift in at
least one slope chart, with absolute slope at most one. -/
theorem exists_mem_closure_planeSlopeLift_of_mem_closure {S : Set (ℝ × ℝ)}
    (hcl : (0, 0) ∈ closure S) (hmiss : (0, 0) ∉ S) :
    ∃ (vertical : Bool) (s : ℝ), |s| ≤ 1 ∧
      (0, s) ∈ closure (planeSlopeLift (planeSlopeAxes vertical ⁻¹' S)) := by
  let P := {z : ℝ × ℝ | z.1 ≠ 0 ∧ |z.2| ≤ |z.1|}
  let e := Homeomorph.prodComm ℝ ℝ
  have hfst {z : ℝ × ℝ} (hz : z ≠ (0, 0)) (h : |z.2| ≤ |z.1|) : z.1 ≠ 0 := by
    intro h₁
    have h₂ : z.2 = 0 := abs_eq_zero.mp (le_antisymm
      (h.trans_eq (by rw [h₁, abs_zero])) (abs_nonneg _))
    exact hz (Prod.ext h₁ h₂)
  have hcover : S = (S ∩ P) ∪ (e ⁻¹' (e ⁻¹' S ∩ P)) := by
    ext z
    constructor
    · intro hz
      have hn : z ≠ (0, 0) := fun he ↦ hmiss (he ▸ hz)
      by_cases hl : |z.2| ≤ |z.1|
      · exact Or.inl ⟨hz, hfst hn hl, hl⟩
      · have hn' : e z ≠ (0, 0) := fun hz' ↦ hn (e.injective hz')
        have hl' : |(e z).2| ≤ |(e z).1| := (lt_of_not_ge hl).le
        have hmem : e z ∈ e ⁻¹' S := by simpa only [mem_preimage, e, Homeomorph.coe_prodComm,
          Prod.swap_swap] using hz
        exact Or.inr ⟨hmem, hfst hn' hl', hl'⟩
    · rintro (hz | hz)
      · exact hz.1
      · have hmem : e z ∈ e ⁻¹' S := hz.1
        simpa only [mem_preimage, e, Homeomorph.coe_prodComm, Prod.swap_swap] using hmem
  rw [hcover, closure_union] at hcl
  rcases hcl with hleft | hright
  · obtain ⟨s, hs, hLift⟩ := exists_mem_closure_planeSlopeLift_of_bounded_slope
      (C := 1) (by simpa only [P, one_mul] using hleft)
    exact ⟨false, s, hs, hLift⟩
  · have heng : (0, 0) ∈ e ⁻¹' closure (e ⁻¹' S ∩ P) := by
      rw [e.preimage_closure]
      exact hright
    have hright' : (0, 0) ∈ closure (e ⁻¹' S ∩ P) := heng
    obtain ⟨s, hs, hLift⟩ := exists_mem_closure_planeSlopeLift_of_bounded_slope
      (C := 1) (by simpa only [P, one_mul] using hright')
    exact ⟨true, s, hs, hLift⟩

end RealAnalyticGeometry
