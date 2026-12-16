/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Order.Filter.EventuallyConst
import Numlib.Analysis.Analytic.SemianalyticClosure

/-!
# Analytic arcs in semianalytic sets

Membership in a semianalytic set stabilizes on one side along any analytic
curve. This gives curve selection wherever the local set is carried by a
regular one-dimensional analytic fiber.
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An analytic arc starts at a prescribed point and stays in the set at
all strictly positive times of a compact parameter interval. -/
def HasAnalyticArcWithinAt (S : Set E) (x : E) : Prop :=
  ∃ ε > (0 : ℝ), ∃ γ : ℝ → E,
    AnalyticOnNhd ℝ γ (Icc 0 ε) ∧ γ 0 = x ∧ MapsTo γ (Ioc 0 ε) S

private theorem eventuallyConst_analytic_sign {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) :
    EventuallyConst (fun t ↦ f t = 0) (𝓝[>] t₀) ∧
      EventuallyConst (fun t ↦ 0 < f t) (𝓝[>] t₀) := by
  by_cases hz : analyticOrderAt f t₀ = ⊤
  · have he := (analyticOrderAt_eq_top.mp hz).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] t₀ ≤ 𝓝 t₀)
    exact ⟨eventuallyConst_pred.mpr (Or.inl he),
      eventuallyConst_pred.mpr (Or.inr (he.mono fun _ h ↦ by rw [h]; exact lt_irrefl 0))⟩
  · obtain ⟨g, hg, hg0, hfactor⟩ := (hf.analyticOrderNatAt_eq_iff hz).mp rfl
    have hfactor' := hfactor.filter_mono (nhdsWithin_le_nhds : 𝓝[>] t₀ ≤ 𝓝 t₀)
    have hright : ∀ᶠ t in 𝓝[>] t₀, t₀ < t := self_mem_nhdsWithin
    rcases lt_or_gt_of_ne hg0 with hnegative | hpositive
    · have hnear : ∀ᶠ t in 𝓝[>] t₀, g t < 0 :=
        (hg.continuousAt.eventually_mem (Iio_mem_nhds hnegative)).filter_mono nhdsWithin_le_nhds
      have hneg : ∀ᶠ t in 𝓝[>] t₀, f t < 0 := by
        filter_upwards [hfactor', hright, hnear] with t he ht hg'
        rw [he, smul_eq_mul]
        exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr ht) _) hg'
      exact ⟨eventuallyConst_pred.mpr (Or.inr (hneg.mono fun _ h ↦ h.ne)),
        eventuallyConst_pred.mpr (Or.inr (hneg.mono fun _ h ↦ not_lt_of_ge h.le))⟩
    · have hnear : ∀ᶠ t in 𝓝[>] t₀, 0 < g t :=
        (hg.continuousAt.eventually_mem (Ioi_mem_nhds hpositive)).filter_mono nhdsWithin_le_nhds
      have hpos : ∀ᶠ t in 𝓝[>] t₀, 0 < f t := by
        filter_upwards [hfactor', hright, hnear] with t he ht hg'
        rw [he, smul_eq_mul]
        exact mul_pos (pow_pos (sub_pos.mpr ht) _) hg'
      exact ⟨eventuallyConst_pred.mpr (Or.inr (hpos.mono fun _ h ↦ h.ne')),
        eventuallyConst_pred.mpr (Or.inl hpos)⟩

private theorem eventuallyConst_finset_forall {α ι : Type*} {l : Filter α}
    (F : Finset ι) {p : ι → α → Prop}
    (h : ∀ i ∈ F, EventuallyConst (p i) l) :
    EventuallyConst (fun t ↦ ∀ i ∈ F, p i t) l := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, false_implies, implies_true] using
      (EventuallyConst.const (l := l) True)
  | insert i F _ ih =>
      have hi := h i (Finset.mem_insert_self i F)
      have hF := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      refine (hi.comp₂ And hF).congr (Eventually.of_forall fun t ↦ ?_)
      simp only [Finset.forall_mem_insert]

private theorem IsBasicSemianalyticOn.eventuallyConst_mem_analyticAt {U S : Set E}
    (hS : IsBasicSemianalyticOn U S) (hU : IsOpen U)
    {γ : ℝ → E} {t₀ : ℝ} (hγ : AnalyticAt ℝ γ t₀) (hγU : γ t₀ ∈ U) :
    EventuallyConst (fun t ↦ γ t ∈ S) (𝓝[>] t₀) := by
  obtain ⟨eqs, ineqs, heqs, hine, rfl⟩ := hS
  have hnear : ∀ᶠ t in 𝓝[>] t₀, γ t ∈ U :=
    (hγ.continuousAt.eventually_mem (hU.mem_nhds hγU)).filter_mono nhdsWithin_le_nhds
  have hE := eventuallyConst_finset_forall eqs fun f hf ↦
    (eventuallyConst_analytic_sign ((heqs f hf _ hγU).comp hγ)).1
  have hI := eventuallyConst_finset_forall ineqs fun f hf ↦
    (eventuallyConst_analytic_sign ((hine f hf _ hγU).comp hγ)).2
  refine (hE.comp₂ And hI).congr ?_
  exact hnear.mono fun t ht ↦ propext ⟨fun hp ↦ ⟨ht, hp⟩, fun hp ↦ hp.2⟩

/-- Along an analytic germ approaching a time from the right, membership
in a semianalytic set eventually has a constant truth value. -/
theorem IsSemianalytic.eventuallyConst_mem_analyticAt {S : Set E} (hS : IsSemianalytic S)
    {γ : ℝ → E} {t₀ : ℝ} (hγ : AnalyticAt ℝ γ t₀) :
    EventuallyConst (fun t ↦ γ t ∈ S) (𝓝[>] t₀) := by
  classical
  obtain ⟨U, hU, hγU, pieces, hpieces, hcover⟩ := hS (γ t₀)
  have hnear : ∀ᶠ t in 𝓝[>] t₀, γ t ∈ U :=
    (hγ.continuousAt.eventually_mem (hU.mem_nhds hγU)).filter_mono nhdsWithin_le_nhds
  have h := eventuallyConst_finset_forall pieces fun A hA ↦
    ((hpieces A hA).eventuallyConst_mem_analyticAt hU hγ hγU).comp Not
  refine (h.comp Not).congr (hnear.mono fun t ht ↦ propext ?_)
  have he : γ t ∈ S ∩ U ↔ ∃ A ∈ pieces, γ t ∈ A := by
    rw [hcover]
    simp only [mem_iUnion, exists_prop]
  change (¬∀ A ∈ pieces, γ t ∉ A) ↔ γ t ∈ S
  push Not
  simpa only [mem_inter_iff, ht, and_true] using he.symm

/-- A germ analytic at zero produces a compact analytic arc if its
positive parameters eventually lie in the prescribed set. -/
theorem HasAnalyticArcWithinAt.of_analyticAt_eventually_mem [CompleteSpace E] {S : Set E} {x : E}
    {γ : ℝ → E} (hγ : AnalyticAt ℝ γ 0) (hγ0 : γ 0 = x)
    (hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S) : HasAnalyticArcWithinAt S x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hγ.eventually_analyticAt
  obtain ⟨r, hr, hright⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hmem
  let ε := min (δ / 2) r
  have hε : 0 < ε := lt_min (half_pos hδ) hr
  refine ⟨ε, hε, γ, ?_, hγ0, fun t ht ↦ hright ⟨ht.1, ht.2.trans (min_le_right _ _)⟩⟩
  intro t ht
  apply hball
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)

/-- A semianalytic set admits analytic curve selection wherever a
one-dimensional analytic chart with a continuous parameter covers its germ. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_local_chart [CompleteSpace E] {S : Set E} {x : E}
    (hS : IsSemianalytic S) (hx : x ∈ closure S) (hxS : x ∉ S)
    {γ : ℝ → E} (hγ : AnalyticAt ℝ γ 0) (hγ0 : γ 0 = x)
    {parameter : E → ℝ} (hp : ContinuousAt parameter x) (hp0 : parameter x = 0)
    (hchart : ∀ᶠ y in 𝓝[S] x, γ (parameter y) = y) : HasAnalyticArcWithinAt S x := by
  let reverse (t : ℝ) := γ (-t)
  have hreverse : AnalyticAt ℝ reverse 0 :=
    hγ.fun_comp_of_eq analyticAt_id.neg (neg_zero : -(0 : ℝ) = 0)
  have hreverse0 : reverse 0 = x := by simpa only [reverse, neg_zero] using hγ0
  rcases eventuallyConst_pred.mp (hS.eventuallyConst_mem_analyticAt hγ) with hpos | hpos
  · exact HasAnalyticArcWithinAt.of_analyticAt_eventually_mem hγ hγ0 hpos
  rcases eventuallyConst_pred.mp (hS.eventuallyConst_mem_analyticAt hreverse) with hneg | hneg
  · exact HasAnalyticArcWithinAt.of_analyticAt_eventually_mem hreverse hreverse0 hneg
  obtain ⟨r, hr, hright⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hpos
  obtain ⟨s, hs, hleft⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hneg
  have hin : parameter x ∈ Ioo (-s) r := by rw [hp0]; exact ⟨neg_lt_zero.mpr hs, hr⟩
  have hpNear : ∀ᶠ y in 𝓝[S] x, parameter y ∈ Ioo (-s) r :=
    (hp.eventually_mem (isOpen_Ioo.mem_nhds hin)).filter_mono nhdsWithin_le_nhds
  exfalso
  have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hmemS : ∀ᶠ y in 𝓝[S] x, y ∈ S := self_mem_nhdsWithin
  obtain ⟨y, he, hy, hmem⟩ := (hchart.and (hpNear.and hmemS)).exists
  rcases lt_trichotomy (parameter y) 0 with hlt | hzero | hgt
  · exact hleft ⟨neg_pos.mpr hlt, (neg_lt.mp hy.1).le⟩
      (by simpa only [reverse, neg_neg, he] using hmem)
  · rw [hzero, hγ0] at he
    exact hxS (he ▸ hmem)
  · exact hright ⟨hgt, hy.2.le⟩ (he.symm ▸ hmem)

/-- Every missing boundary point of a semianalytic subset of the real
line can be reached by an analytic arc. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_real {S : Set ℝ} (hS : IsSemianalytic S)
    {x : ℝ} (hx : x ∈ closure S) (hxS : x ∉ S) : HasAnalyticArcWithinAt S x :=
  hS.hasAnalyticArcWithinAt_of_local_chart hx hxS
    (γ := fun t ↦ t + x) (analyticAt_id.add analyticAt_const) (zero_add x)
    (parameter := fun y ↦ y - x) (continuous_id.sub continuous_const).continuousAt
    (sub_self x) (Eventually.of_forall fun y ↦ sub_add_cancel y x)

/-- A semianalytic germ carried by a regular one-dimensional analytic
fiber admits analytic curve selection at every missing closure point. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_regular_fiber
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set (ℝ × F)} {x : ℝ × F} (hS : IsSemianalytic S)
    (hx : x ∈ closure S) (hxS : x ∉ S) {f : ℝ × F → F}
    (hf : AnalyticAt ℝ f x) (hfiber : ∀ᶠ y in 𝓝[S] x, f y = f x)
    (hvertical : Function.Injective ((fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ ℝ F))) :
    HasAnalyticArcWithinAt S x := by
  let := FiniteDimensional.completeSpace ℝ F
  let Φ (y : ℝ × F) := (y.1, f y)
  let L := (ContinuousLinearMap.fst ℝ ℝ F).prod (fderiv ℝ f x)
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro y hy
    have hfirst : y.1 = 0 := congrArg Prod.fst hy
    have hlast : (fderiv ℝ f x) y = 0 := congrArg Prod.snd hy
    have hvert : ((fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ ℝ F)) y.2 = 0 := by
      change (fderiv ℝ f x) (0, y.2) = 0
      rwa [← hfirst]
    exact Prod.ext hfirst (hvertical (hvert.trans (map_zero _).symm))
  let eL := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
  have hD : HasStrictFDerivAt Φ (eL : (ℝ × F) →L[ℝ] (ℝ × F)) x :=
    hasStrictFDerivAt_fst.prodMk hf.hasStrictFDerivAt
  let e := hD.toOpenPartialHomeomorph Φ
  have hxSource : x ∈ e.source := hD.mem_toOpenPartialHomeomorph_source
  have hΦ : AnalyticAt ℝ e x := analyticAt_fst.prod hf
  have hInv : AnalyticAt ℝ e.symm (Φ x) := e.analyticAt_symm' hxSource hΦ hD.hasFDerivAt.fderiv
  let γ (t : ℝ) := e.symm (t + x.1, f x)
  have hγ : AnalyticAt ℝ γ 0 := hInv.fun_comp_of_eq
    ((analyticAt_id.add analyticAt_const).prod analyticAt_const) (by simp [Φ])
  have hγ0 : γ 0 = x := by
    change e.symm (0 + x.1, f x) = x
    rw [zero_add]
    exact e.left_inv hxSource
  let parameter (y : ℝ × F) := y.1 - x.1
  have hp : ContinuousAt parameter x := (continuous_fst.sub continuous_const).continuousAt
  have hsource : ∀ᶠ y in 𝓝[S] x, y ∈ e.source :=
    (show ∀ᶠ y in 𝓝 x, y ∈ e.source from e.open_source.mem_nhds hxSource).filter_mono
      nhdsWithin_le_nhds
  refine hS.hasAnalyticArcWithinAt_of_local_chart hx hxS hγ hγ0 hp (sub_self _) ?_
  filter_upwards [hfiber, hsource] with y hy hySource
  have he : γ (parameter y) = e.symm (Φ y) := by simp [γ, parameter, Φ, hy]
  exact he.trans (e.left_inv hySource)

end RealAnalyticGeometry
