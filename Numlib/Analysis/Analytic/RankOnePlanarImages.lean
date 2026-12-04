/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.GDelta.Basic

/-!
# Local planar images of analytic maps of rank at most one
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

private theorem second_coordinate_eq_zero_of_range_ne_top
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {D : ℝ × K →L[ℝ] ℝ × ℝ} (hfirst : ∀ z, (D z).1 = z.1)
    (hD : D.range ≠ ⊤) (v : K) :
    (D (0, v)).2 = 0 := by
  by_contra hc
  apply hD
  apply LinearMap.range_eq_top.mpr
  rintro ⟨a, b⟩
  let c := (D (0, v)).2
  let t := (b - (D (a, 0)).2) / c
  refine ⟨(a, t • v), Prod.ext (hfirst _) ?_⟩
  change (D (a, t • v)).2 = b
  have he : (a, t • v) = (a, 0) + t • ((0, v) : ℝ × K) := by simp
  rw [he, map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  change (D (a, 0)).2 + (b - (D (a, 0)).2) / c * c = b
  rw [div_mul_cancel₀ _ hc]
  ring

/-- If an analytic map into the plane has rank at most one near a point and
the derivative of its first coordinate is nonzero there, its nearby image
lies in the graph of a continuous function of the first coordinate. -/
theorem exists_local_image_subset_graph_of_rank_one_first
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ × ℝ} {x : E} (hf : AnalyticAt ℝ f x)
    (hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ f x) ≠ 0)
    (hrank : ∀ᶠ y in 𝓝 x, (fderiv ℝ f y).range ≠ ⊤) :
    ∃ U : Set E, U ∈ 𝓝 x ∧ ∃ V : Set ℝ, V ∈ 𝓝 (f x).1 ∧ ∃ g : ℝ → ℝ,
      ContinuousOn g V ∧ f '' U ⊆ V.graphOn g := by
  let ℓ : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ f x)
  obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
    by_contra h
    apply hfst
    ext v
    exact Classical.byContradiction fun hv => h ⟨v, hv⟩
  let j : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight ((ℓ u)⁻¹ • u)
  have hj : Function.RightInverse j ℓ := by
    intro a
    change ℓ (a • ((ℓ u)⁻¹ • u)) = a
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hu, mul_one]
  let K := ℓ.ker
  let e : E ≃L[ℝ] (ℝ × K) := ContinuousLinearEquiv.equivOfRightInverse ℓ j hj
  let Φ (y : E) : ℝ × K := ((f y).1, (e y).2)
  have hΦA : AnalyticAt ℝ Φ x :=
    (analyticAt_fst.comp hf).prod (analyticAt_snd.comp (e.toContinuousLinearMap.analyticAt x))
  have hΦ : HasStrictFDerivAt Φ (e : E →L[ℝ] ℝ × K) x := by
    have h₁ : HasStrictFDerivAt (fun y => (f y).1) ℓ x :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.comp x hf.hasStrictFDerivAt
    have h₂ : HasStrictFDerivAt (fun y => (e y).2)
        ((ContinuousLinearMap.snd ℝ ℝ K).comp e.toContinuousLinearMap) x :=
      (ContinuousLinearMap.snd ℝ ℝ K).hasStrictFDerivAt.comp x
        e.toContinuousLinearMap.hasStrictFDerivAt
    convert h₁.prodMk h₂ using 1
    ext v <;> rfl
  let eLoc := hΦ.toOpenPartialHomeomorph Φ
  let ψ : ℝ × K → E := eLoc.symm
  have hsource : x ∈ eLoc.source := hΦ.mem_toOpenPartialHomeomorph_source
  have htarget : Φ x ∈ eLoc.target := hΦ.image_mem_toOpenPartialHomeomorph_target
  have hψ₀ : ψ (Φ x) = x := eLoc.left_inv hsource
  have hψA : AnalyticAt ℝ ψ (Φ x) :=
    eLoc.analyticAt_symm' hsource hΦA hΦ.hasFDerivAt.fderiv
  have hψ : Tendsto ψ (𝓝 (Φ x)) (𝓝 x) := by
    have h := hψA.continuousAt.tendsto
    rwa [hψ₀] at h
  let P : ℝ × K → ℝ × ℝ := f ∘ ψ
  have hPA : AnalyticAt ℝ P (Φ x) := hf.comp_of_eq hψA hψ₀
  have hlocal : ∀ᶠ z in 𝓝 (Φ x), AnalyticAt ℝ P z ∧
      (fderiv ℝ P z).range ≠ ⊤ ∧ z ∈ eLoc.target := by
    filter_upwards [hPA.eventually_analyticAt, hψA.eventually_analyticAt,
      hψ.eventually hf.eventually_analyticAt, hψ.eventually hrank,
      eLoc.open_target.mem_nhds htarget] with z hPa hψa hfa hr ht
    refine ⟨hPa, ?_, ht⟩
    have hder := (hfa.differentiableAt.hasFDerivAt.comp z
      hψa.differentiableAt.hasFDerivAt).fderiv
    intro h
    apply hr
    apply top_unique
    rw [← h, hder]
    rintro _ ⟨v, rfl⟩
    exact ⟨fderiv ℝ ψ z v, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  let V := ball (Φ x).1 r
  let W := ball (Φ x).2 r
  have hbox : V ×ˢ W ⊆ ball (Φ x) r := by
    intro z hz
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact hz
  have hPfirst {z : ℝ × K} (hz : z ∈ eLoc.target) : (P z).1 = z.1 :=
    congrArg Prod.fst (eLoc.right_inv hz)
  have hzero {z : ℝ × K} (hz : z ∈ V ×ˢ W) (v : K) :
      (fderiv ℝ P z (0, v)).2 = 0 := by
    have h := hball (hbox hz)
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ eLoc.target := eLoc.open_target.mem_nhds h.2.2
    have hEq : (fun w => (P w).1) =ᶠ[𝓝 z] Prod.fst :=
      hnear.mono fun _ hw => hPfirst hw
    have hfder : HasFDerivAt Prod.fst
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ P z)) z :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z
        h.1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hEq.symm
    have he := hfder.unique (ContinuousLinearMap.fst ℝ ℝ K).hasFDerivAt
    exact second_coordinate_eq_zero_of_range_ne_top
      (fun u => congrArg (fun M : ℝ × K →L[ℝ] ℝ => M u) he) h.2.1 v
  let g (a : ℝ) := (P (a, (Φ x).2)).2
  let U := eLoc.source ∩ Φ ⁻¹' (V ×ˢ W)
  have hVN : V ∈ 𝓝 (f x).1 := ball_mem_nhds _ hr
  have hW₀ : (Φ x).2 ∈ W := mem_ball_self hr
  have hU : U ∈ 𝓝 x :=
    inter_mem (eLoc.open_source.mem_nhds hsource)
      (hΦA.continuousAt.preimage_mem_nhds (mem_nhds_prod_iff.mpr
        ⟨V, hVN, W, ball_mem_nhds _ hr, subset_rfl⟩))
  have hg : ContinuousOn g V := by
    intro a ha
    have hpair : (a, (Φ x).2) ∈ V ×ˢ W := ⟨ha, hW₀⟩
    have hPa := (hball (hbox hpair)).1
    have hp : Continuous (fun t : ℝ => (t, (Φ x).2)) :=
      continuous_id.prodMk continuous_const
    have hCp : ContinuousAt (fun t : ℝ => P (t, (Φ x).2)) a :=
      hPa.continuousAt.comp_of_eq hp.continuousAt rfl
    exact (continuous_snd.continuousAt.comp hCp).continuousWithinAt
  have hconst (a : ℝ) (ha : a ∈ V) : ∀ w ∈ W, (P (a, w)).2 = g a := by
    let F (w : K) := (P (a, w)).2
    have hDer (w : K) (hw : w ∈ W) : HasFDerivAt F (0 : K →L[ℝ] ℝ) w := by
      have hpair : (a, w) ∈ V ×ˢ W := ⟨ha, hw⟩
      have hPa := (hball (hbox hpair)).1
      have hline : HasFDerivAt (fun u : K => (a, u)) (ContinuousLinearMap.inr ℝ ℝ K) w :=
        (hasFDerivAt_const a w).prodMk (hasFDerivAt_id w)
      let D := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ P (a, w))).comp
        (ContinuousLinearMap.inr ℝ ℝ K)
      have hd : HasFDerivAt F D w := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (a, w)
        hPa.differentiableAt.hasFDerivAt).comp w hline
      have hDz : D = 0 := ContinuousLinearMap.ext fun v => hzero hpair v
      rwa [hDz] at hd
    have hDiff : DifferentiableOn ℝ F W :=
      fun w hw => (hDer w hw).differentiableAt.differentiableWithinAt
    have hWd : ∀ w ∈ W, fderivWithin ℝ F W w = 0 := fun w hw =>
      (hDer w hw).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hw)
    have hWc : Convex ℝ W := convex_ball _ _
    exact fun w hw => hWc.is_const_of_fderivWithin_eq_zero (f := F) hDiff hWd hw hW₀
  refine ⟨U, hU, V, hVN, g, hg, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hEq : ψ (Φ y) = y := eLoc.left_inv hy.1
  rw [mem_graphOn]
  change (Φ y).1 ∈ V ∧ g (Φ y).1 = (f y).2
  refine ⟨hy.2.1, ?_⟩
  have hc := hconst (Φ y).1 hy.2.1 (Φ y).2 hy.2.2
  exact hc.symm.trans (congrArg (fun z => (f z).2) hEq)


private theorem interior_eq_empty_of_injOn_fst {C : Set (ℝ × ℝ)}
    (hC : InjOn Prod.fst C) : interior C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let w := (z.1, z.2 + r / 2)
  have hw : w ∈ ball z r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa only [w, dist_self] using hr, ?_⟩
    change dist (z.2 + r / 2) z.2 < r
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have he := hC (interior_subset hz) (hball hw) (rfl : z.1 = w.1)
  have h₂ : z.2 = z.2 + r / 2 := congrArg Prod.snd he
  linarith

/-- On a smaller neighborhood a rank-one planar image in graph form is
contained in a compact planar set with empty interior. -/
theorem exists_local_image_subset_compact_emptyInterior_of_rank_one_first
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ × ℝ} {x : E} (hf : AnalyticAt ℝ f x)
    (hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ f x) ≠ 0)
    (hrank : ∀ᶠ y in 𝓝 x, (fderiv ℝ f y).range ≠ ⊤) :
    ∃ U : Set E, U ∈ 𝓝 x ∧ ∃ C : Set (ℝ × ℝ), IsCompact C ∧
      interior C = ∅ ∧ f '' U ⊆ C := by
  obtain ⟨V, hV, W, hW, g, hg, hsub⟩ :=
    exists_local_image_subset_graph_of_rank_one_first hf hfst hrank
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  let B := closedBall (f x).1 (r / 2)
  have hB : B ⊆ W := (closedBall_subset_ball (half_lt_self hr)).trans hrW
  let C := (fun a : ℝ => (a, g a)) '' B
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hc : IsCompact C :=
    hBc.image_of_continuousOn (continuous_id.continuousOn.prodMk (hg.mono hB))
  have hci : InjOn Prod.fst C := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hab
    change a = b at hab
    rw [hab]
  let U := V ∩ (fun y : E => (f y).1) ⁻¹' B
  have hU : U ∈ 𝓝 x := inter_mem hV
    ((continuous_fst.continuousAt.comp hf.continuousAt).preimage_mem_nhds
      (closedBall_mem_nhds _ (half_pos hr)))
  refine ⟨U, hU, C, hc, interior_eq_empty_of_injOn_fst hci, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hFy := mem_graphOn.mp (hsub ⟨y, hy.1, rfl⟩)
  exact ⟨(f y).1, hy.2, Prod.ext rfl hFy.2⟩

/-- An analytic planar image of rank one at a point and of rank at most
one nearby is locally contained in a compact set with empty interior.
The first or second output coordinate can supply the nonzero derivative. -/
theorem exists_local_image_subset_compact_emptyInterior_of_rank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ × ℝ} {x : E} (hf : AnalyticAt ℝ f x)
    (hD : fderiv ℝ f x ≠ 0)
    (hrank : ∀ᶠ y in 𝓝 x, (fderiv ℝ f y).range ≠ ⊤) :
    ∃ U : Set E, U ∈ 𝓝 x ∧ ∃ C : Set (ℝ × ℝ), IsCompact C ∧
      interior C = ∅ ∧ f '' U ⊆ C := by
  by_cases hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ f x) = 0
  · let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
    let f' : E → ℝ × ℝ := fun y => e (f y)
    have hf' : AnalyticAt ℝ f' x := (e.toContinuousLinearMap.analyticAt _).comp hf
    have hre (y : E) (hy : AnalyticAt ℝ f y) :
        fderiv ℝ f' y = e.toContinuousLinearMap.comp (fderiv ℝ f y) :=
      (e.toContinuousLinearMap.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv
    have hfst' : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ f' x) ≠ 0 := by
      intro h
      apply hD
      rw [hre x hf] at h
      apply ContinuousLinearMap.ext
      intro v
      apply Prod.ext
      · exact congrArg (fun L : E →L[ℝ] ℝ => L v) hfst
      · exact congrArg (fun L : E →L[ℝ] ℝ => L v) h
    have hrank' : ∀ᶠ y in 𝓝 x, (fderiv ℝ f' y).range ≠ ⊤ := by
      filter_upwards [hf.eventually_analyticAt, hrank] with y hy h
      rw [hre y hy]
      intro he
      apply h
      apply LinearMap.range_eq_top.mpr
      intro z
      obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp he (e z)
      exact ⟨w, e.injective hw⟩
    obtain ⟨U, hU, C, hc, he, hs⟩ :=
      exists_local_image_subset_compact_emptyInterior_of_rank_one_first hf' hfst' hrank'
    let τ := Homeomorph.prodComm ℝ ℝ
    refine ⟨U, hU, τ '' C, hc.image τ.continuous, ?_, ?_⟩
    · rw [← τ.image_interior, he, image_empty]
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨f' y, hs ⟨y, hy, rfl⟩, Prod.swap_swap _⟩
  · exact exists_local_image_subset_compact_emptyInterior_of_rank_one_first hf hfst hrank

/-- On a second-countable source, the image of points where the derivative
has rank one and stays of rank at most one nearby is meagre in the plane. -/
theorem isMeagre_image_of_analytic_rank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] {f : E → ℝ × ℝ} {S : Set E}
    (hf : ∀ x ∈ S, AnalyticAt ℝ f x)
    (hD : ∀ x ∈ S, fderiv ℝ f x ≠ 0)
    (hrank : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, (fderiv ℝ f y).range ≠ ⊤) :
    IsMeagre (f '' S) := by
  classical
  have hcar (x : S) := exists_local_image_subset_compact_emptyInterior_of_rank_one
    (hf x x.property) (hD x x.property) (hrank x x.property)
  choose U hU C hc hi hsub using hcar
  have hV' (x : S) := _root_.mem_nhds_iff.mp (hU x)
  choose V hvsub hvo hvmem using hV'
  obtain ⟨J, hJ, he⟩ := TopologicalSpace.isOpen_iUnion_countable V hvo
  have hM : IsMeagre (⋃ j ∈ J, C j) := isMeagre_biUnion hJ fun j _ =>
    ((hc j).isClosed.isNowhereDense_iff.mpr (hi j)).isMeagre
  refine IsMeagre.mono ?_ hM
  rintro _ ⟨x, hx, rfl⟩
  have hxU : x ∈ ⋃ j : S, V j := mem_iUnion.mpr ⟨⟨x, hx⟩, hvmem ⟨x, hx⟩⟩
  obtain ⟨j, hj, hxV⟩ := mem_iUnion₂.mp (he.symm ▸ hxU)
  exact mem_iUnion₂.mpr ⟨j, hj, hsub j ⟨x, hvsub j hxV, rfl⟩⟩

end RealAnalyticGeometry
