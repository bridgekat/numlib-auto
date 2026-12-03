/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Directional derivatives of indexed suprema
-/

open Set Filter
open scoped Topology

namespace Danskin

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U N : Set E} {K : Set Y} {f : E → Y → ℝ} {D : E → Y → E →L[ℝ] ℝ} {x : E}

/-- The real supremum of the objective, used at parameters where it is attained. -/
noncomputable def value (f : E → Y → ℝ) (K : Set Y) (x : E) : ℝ :=
  sSup (f x '' K)

/-- The set of feasible points maximizing the objective at a fixed parameter. -/
def maximizers (f : E → Y → ℝ) (K : Set Y) (x : E) : Set Y :=
  {y ∈ K | IsMaxOn (f x) K y}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- A maximizing point attains the value. -/
theorem value_eq_of_mem_maximizers {y : Y} (hy : y ∈ maximizers f K x) :
    value f K x = f x y := by
  apply IsGreatest.csSup_eq
  refine ⟨mem_image_of_mem _ hy.1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (isMaxOn_iff.mp hy.2) z hz

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
private theorem eval_tendsto {ι Z : Type*} [TopologicalSpace Z] {φ : E × Y → Z}
    (hc : ContinuousOn φ (U ×ˢ K)) {l : Filter ι} {u : ι → E} {v : ι → Y} {y : Y}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) (hx : x ∈ U) (hy : y ∈ K)
    (hu' : ∀ᶠ i in l, u i ∈ U) (hv' : ∀ᶠ i in l, v i ∈ K) :
    Tendsto (fun i => φ (u i, v i)) l (𝓝 (φ (x, y))) := by
  apply (hc (x, y) ⟨hx, hy⟩).tendsto.comp
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hu.prodMk_nhds hv)
  exact (hu'.and hv')

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
private theorem mem_maximizers_of_tendsto (hf : ContinuousOn (Function.uncurry f) (U ×ˢ K))
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → E} {v : ι → Y} {y : Y}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) (hx : x ∈ U) (hy : y ∈ K)
    (hu' : ∀ᶠ i in l, u i ∈ U) (hv' : ∀ᶠ i in l, v i ∈ maximizers f K (u i)) :
    y ∈ maximizers f K x := by
  refine ⟨hy, isMaxOn_iff.mpr fun z hz => ?_⟩
  have h₁ := eval_tendsto hf hu tendsto_const_nhds hx hz hu' (Eventually.of_forall fun _ => hz)
  have h₂ := eval_tendsto hf hu hv hx hy hu' (hv'.mono fun _ hi => hi.1)
  exact le_of_tendsto_of_tendsto h₁ h₂
    (hv'.mono fun _ hi => (isMaxOn_iff.mp hi.2) z hz)

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
private theorem isClosed_maximizers (hK : IsClosed K)
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ K)) (hx : x ∈ U) :
    IsClosed (maximizers f K x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  have huK : ∀ j, u j ∈ K := fun j => (hu j).1
  have hy : y ∈ K := hK.mem_of_tendsto hlim (Eventually.of_forall huK)
  exact mem_maximizers_of_tendsto hf tendsto_const_nhds hlim hx hy
    (Eventually.of_forall fun _ => hx) (Eventually.of_forall hu)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
private theorem exists_slopeBound
    (hd : ∀ p ∈ U, ∀ y ∈ K, HasFDerivAt (fun z => f z y) (D p y) p)
    {t δ : ℝ} {d : E} (ht : 0 < t) (hδ : t < δ)
    (hpath : ∀ s : ℝ, ‖s‖ < δ → x + s • d ∈ U) {y : Y}
    (hy : y ∈ maximizers f K (x + t • d)) (hne : (maximizers f K x).Nonempty) :
    ∃ s ∈ Ioo 0 t, rightLineSlope (value f K) x t d ≤ D (x + s • d) y d := by
  have hyK : y ∈ K := hy.1
  have hp (s : ℝ) (hs : x + s • d ∈ U) :
      HasDerivAt (fun r : ℝ => f (x + r • d) y) (D (x + s • d) y d) s := by
    have hline : HasDerivAt (fun r : ℝ => x + r • d) d s := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const d).const_add x
    exact (hd _ hs y hyK).comp_hasDerivAt s hline
  have hpath' : ∀ s ∈ Icc (0 : ℝ) t, x + s • d ∈ U := fun s hs =>
    hpath s (by simpa only [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2.trans_lt hδ)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => f (x + r • d) y)
    (fun r => D (x + r • d) y d) ht
    (fun r hr => (hp r (hpath' r hr)).continuousAt.continuousWithinAt)
    (fun r hr => hp r (hpath' r ⟨hr.1.le, hr.2.le⟩))
  refine ⟨s, hs, ?_⟩
  obtain ⟨z, hz⟩ := hne
  have hzle := (isMaxOn_iff.mp hz.2) y hyK
  rw [rightLineSlope, smul_eq_mul, ← div_eq_inv_mul, value_eq_of_mem_maximizers hy,
    value_eq_of_mem_maximizers hz, he, sub_zero, zero_smul, add_zero]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hzle _) ht.le

/-- The right directional derivative of an attained supremum is the maximum of the
partial directional derivatives at the maximizing points. -/
theorem hasRightLineDerivAt_value [FiniteDimensional ℝ Y] (hU : IsOpen U) (hK : IsClosed K)
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ K))
    (hd : ∀ p ∈ U, ∀ y ∈ K, HasFDerivAt (fun z => f z y) (D p y) p)
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ K))
    (hN : N ∈ 𝓝 x) (hNU : N ⊆ U) (hM : ∀ p ∈ N, (maximizers f K p).Nonempty)
    (hB : Bornology.IsBounded (⋃ p ∈ N, maximizers f K p)) (d : E) :
    HasRightLineDerivAt (value f K) (sSup ((fun y => D x y d) '' maximizers f K x)) x d := by
  have hxN := mem_of_mem_nhds hN
  have hx := hNU hxN
  have hne := hM x hxN
  have hsub : ∀ p ∈ N, maximizers f K p ⊆ ⋃ p ∈ N, maximizers f K p :=
    fun p hp y hy => mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hy⟩⟩
  let _ := FiniteDimensional.proper ℝ Y
  have hc := Metric.isCompact_of_isClosed_isBounded (isClosed_maximizers hK hf hx)
    (hB.subset (hsub x hxN))
  have hcD : ContinuousOn (fun y => D x y d) (maximizers f K x) := by
    have hp : MapsTo (fun y : Y => (x, y)) (maximizers f K x) (U ×ˢ K) :=
      fun _ hy => ⟨hx, hy.1⟩
    exact (hD.comp (continuous_const.prodMk continuous_id).continuousOn hp).clm_apply
      continuousOn_const
  obtain ⟨y₀, hy₀, hm₀⟩ := hc.exists_isMaxOn hne hcD
  have he : sSup ((fun y => D x y d) '' maximizers f K x) = D x y₀ d := by
    apply IsGreatest.csSup_eq
    refine ⟨mem_image_of_mem _ hy₀, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (isMaxOn_iff.mp hm₀) y hy
  rw [he, hasRightLineDerivAt_iff_tendsto, tendsto_order]
  have hline : Continuous (fun t : ℝ => x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • d ∈ N := by
    apply hline.continuousAt.tendsto
    simpa using hN
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hpath (t : ℝ) (ht : ‖t‖ < δ) : x + t • d ∈ N := hball (by
    simpa only [Metric.mem_ball, dist_zero_right] using ht)
  constructor
  · intro a ha
    have hlo := ((hd x hx y₀ hy₀.1).hasLineDerivAt d).tendsto_slope_zero_right
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a < rightLineSlope (fun x => f x y₀) x t d :=
      (tendsto_order.mp hlo).1 a ha
    filter_upwards [hlt, hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hn hp
    refine ht.trans_le ?_
    obtain ⟨y, hy⟩ := hM _ hn
    rw [rightLineSlope, rightLineSlope, value_eq_of_mem_maximizers hy,
      value_eq_of_mem_maximizers hy₀, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right ((isMaxOn_iff.mp hy.2) _ hy₀.1) _) (inv_nonneg.mpr (le_of_lt hp))
  · intro a ha
    by_contra! hbad
    have hbad' : ∃ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (a ≤ rightLineSlope (value f K) x t d) ∧ t ∈ Ioo 0 δ :=
      (show ∃ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a ≤ rightLineSlope (value f K) x t d from
        hbad).and_eventually (Ioo_mem_nhdsGT hδ)
    obtain ⟨t, hlim, ht⟩ := exists_seq_forall_of_frequently hbad'
    have hp j : x + t j • d ∈ N :=
      hpath _ (by simpa [Real.norm_eq_abs, abs_of_pos (ht j).2.1] using (ht j).2.2)
    choose y hy using fun j => hM _ (hp j)
    choose s hs hsd using fun j => exists_slopeBound hd (ht j).2.1 (ht j).2.2
      (fun r hr => hNU (hpath r hr)) (hy j) hne
    let B := closure (⋃ p ∈ N, maximizers f K p)
    have hBc : IsCompact B := hB.isCompact_closure
    have hBK : B ⊆ K := closure_minimal (by
      intro z hz
      rcases mem_iUnion.mp hz with ⟨p, hz⟩
      rcases mem_iUnion.mp hz with ⟨_, hz⟩
      exact hz.1) hK
    obtain ⟨y₁, hy₁, k, hk, hylim⟩ := hBc.tendsto_subseq
      (fun j => subset_closure (hsub _ (hp j) (hy j)) : ∀ j, y j ∈ B)
    have htlim := ((hlim.mono_right nhdsWithin_le_nhds).comp hk.tendsto_atTop)
    have hslim : Tendsto (s ∘ k) atTop (𝓝 (0 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htlim
        (Eventually.of_forall fun j => (hs (k j)).1.le)
        (Eventually.of_forall fun j => (hs (k j)).2.le)
    have hxt : Tendsto (fun j => x + t (k j) • d) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero, Function.comp_def] using (hline.tendsto 0).comp htlim
    have hxs : Tendsto (fun j => x + s (k j) • d) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero, Function.comp_def] using (hline.tendsto 0).comp hslim
    have hy₁M := mem_maximizers_of_tendsto hf hxt hylim hx (hBK hy₁)
      (Eventually.of_forall fun j => hNU (hp (k j))) (Eventually.of_forall fun j => hy (k j))
    have hxsU : ∀ᶠ j in atTop, x + s (k j) • d ∈ U :=
      hxs.eventually_mem (hU.mem_nhds hx)
    have hlimD := eval_tendsto hD hxs hylim hx (hBK hy₁) hxsU
      (Eventually.of_forall fun j => (hy (k j)).1)
    have hlimDd : Tendsto (fun j => D (x + s (k j) • d) (y (k j)) d) atTop (𝓝 (D x y₁ d)) :=
      ((ContinuousLinearMap.apply ℝ ℝ d).continuous.tendsto _).comp hlimD
    have hale : a ≤ D x y₁ d := ge_of_tendsto hlimDd <|
      Eventually.of_forall fun j => (ht (k j)).1.trans (hsd (k j))
    exact (not_le_of_gt ha) (hale.trans ((isMaxOn_iff.mp hm₀) y₁ hy₁M))

/-- A unique maximizer gives the two-sided directional derivatives represented by
a single continuous linear map. -/
theorem hasLineDerivAt_value_of_unique [FiniteDimensional ℝ Y] (hU : IsOpen U) (hK : IsClosed K)
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ K))
    (hd : ∀ p ∈ U, ∀ y ∈ K, HasFDerivAt (fun z => f z y) (D p y) p)
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ K))
    (hN : N ∈ 𝓝 x) (hNU : N ⊆ U) (hM : ∀ p ∈ N, (maximizers f K p).Nonempty)
    (hB : Bornology.IsBounded (⋃ p ∈ N, maximizers f K p)) {y : Y}
    (hy : maximizers f K x = {y}) (d : E) :
    HasLineDerivAt ℝ (value f K) (D x y d) x d := by
  have hr (v : E) := hasRightLineDerivAt_value hU hK hf hd hD hN hNU hM hB v
  simp only [hy, image_singleton, csSup_singleton, hasRightLineDerivAt_iff_tendsto] at hr
  rw [hasLineDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  refine ⟨?_, hr d⟩
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    simpa using (tendsto_neg_nhdsLT_neg (a := (0 : ℝ)))
  have ht := ((hr (-d)).comp hn).neg
  simpa only [Function.comp_def, map_neg, neg_neg, rightLineSlope, smul_neg, neg_smul, inv_neg,
    neg_add_rev] using ht

end Danskin
