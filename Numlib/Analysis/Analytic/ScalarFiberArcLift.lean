/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PlanarCurveSelection

/-!
# Lifting analytic arcs through one bounded semianalytic fiber
-/

open Bornology Filter Metric Set Topology

namespace RealAnalyticGeometry

/-- An analytic arc in the projection of a bounded semianalytic set lifts
to an analytic arc approaching a point of the limiting scalar fiber.
The lifted arc may reparametrize the original arc. -/
theorem IsSemianalytic.exists_analyticArc_lift_scalar_fiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set (E × ℝ)} (hS : IsSemianalytic S) (hSb : IsBounded S)
    {x : E} {ε : ℝ} (hε : 0 < ε) {γ : ℝ → E}
    (hγ : AnalyticOnNhd ℝ γ (Icc 0 ε)) (hγ₀ : γ 0 = x)
    (hproj : MapsTo γ (Ioc 0 ε) (Prod.fst '' S)) :
    ∃ y : ℝ, (x, y) ∈ closure S ∧ HasAnalyticArcWithinAt S (x, y) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hVert : IsBounded ((Prod.snd : E × ℝ → ℝ) '' S) :=
    (ContinuousLinearMap.snd ℝ E ℝ).lipschitzWith.isBounded_image hSb
  obtain ⟨R, _, hbound⟩ := hVert.subset_ball_lt 0 (0 : ℝ)
  let U := Icc (0 : ℝ) ε ×ˢ closedBall (0 : ℝ) R
  let Φ (z : ℝ × ℝ) := (γ z.1, z.2)
  let B := (U ∩ Φ ⁻¹' S) ∩ {z : ℝ × ℝ | 0 < z.1}
  have hUcl : IsClosed U := isClosed_Icc.prod isClosed_closedBall
  have hUb : IsBounded U :=
    (isBounded_Icc (a := (0 : ℝ)) (b := ε)).prod isBounded_closedBall
  have hUs : IsSemianalytic U := by
    have hIcc : IsSemianalytic (Icc (0 : ℝ) ε) := by
      exact (isSemianalytic_setOf_le analyticOnNhd_const analyticOnNhd_id).inter
        (isSemianalytic_setOf_le analyticOnNhd_id analyticOnNhd_const)
    exact hIcc.prod (isSemianalytic_closedBall _ _)
  have hFst : AnalyticOnNhd ℝ (Prod.fst : ℝ × ℝ → ℝ) U :=
    analyticOnNhd_fst.mono (subset_univ _)
  have hΦ : AnalyticOnNhd ℝ Φ U :=
    (hγ.comp hFst (fun _ hz => hz.1)).prod
      (analyticOnNhd_snd.mono (subset_univ _))
  have hpos : IsSemianalytic {z : ℝ × ℝ | 0 < z.1} :=
    isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_fst
  have hB : IsSemianalytic B := (hS.inter_preimage_of_isClosed hUs hUcl hΦ).inter hpos
  have hBU : B ⊆ U := fun _ hz => hz.1.1
  have hBUcl : closure B ⊆ U := closure_minimal hBU hUcl
  have hBc : IsCompact (closure B) := (hUb.subset hBU).isCompact_closure
  have hsubset : Ioc (0 : ℝ) ε ⊆ Prod.fst '' B := by
    intro t ht
    obtain ⟨w, hw, he⟩ := hproj ht
    refine ⟨(t, w.2), ⟨⟨⟨⟨ht.1.le, ht.2⟩, ?_⟩, ?_⟩, ht.1⟩, rfl⟩
    · exact ball_subset_closedBall (hbound ⟨w, hw, rfl⟩)
    · change (γ t, w.2) ∈ S
      rwa [← he, Prod.eta]
  have h0 : (0 : ℝ) ∈ closure (Prod.fst '' B) := by
    apply closure_mono hsubset
    rw [closure_Ioc hε.ne]
    exact ⟨le_rfl, hε.le⟩
  have h0' : (0 : ℝ) ∈ Prod.fst '' closure B :=
    closure_minimal (image_mono subset_closure) (hBc.image continuous_fst).isClosed h0
  obtain ⟨⟨t, y⟩, hy, ht⟩ := h0'
  change t = 0 at ht
  subst t
  have hlim : (x, y) ∈ closure S := by
    have hcont : ContinuousWithinAt Φ B (0, y) := hΦ.continuousOn.continuousWithinAt (hBUcl hy)
      |>.mono hBU
    have hout := hcont.mem_closure_image hy
    have hsub : Φ '' B ⊆ S := by
      rintro q ⟨z, hz, rfl⟩
      exact hz.1.2
    have hEq : Φ (0, y) = (x, y) := Prod.ext hγ₀ rfl
    exact hEq ▸ closure_mono hsub hout
  have hyB : (0, y) ∉ B := by
    intro h
    exact (lt_irrefl (0 : ℝ)) h.2
  obtain ⟨δ, hδ, β, hβ, hβ₀, hβB⟩ := hB.hasAnalyticArcWithinAt hy hyB
  have hβU : MapsTo β (Icc 0 δ) U := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with hzero | hpos
    · rw [← hzero, hβ₀]
      exact hBUcl hy
    · exact hBU (hβB ⟨hpos, hs.2⟩)
  exact ⟨y, hlim, δ, hδ, Φ ∘ β, hΦ.comp hβ hβU, by simp [Φ, hβ₀, hγ₀],
    fun s hs => (hβB hs).1.2⟩

/-- If the limiting scalar fiber is a singleton, an analytic arc in the
base lifts to the prescribed point. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_singleton_scalar_fiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set (E × ℝ)} (hS : IsSemianalytic S) (hSb : IsBounded S)
    {x : E} {y : ℝ} (hFiber : ∀ t : ℝ, (x, t) ∈ closure S → t = y)
    (hArc : HasAnalyticArcWithinAt (Prod.fst '' S) x) : HasAnalyticArcWithinAt S (x, y) := by
  obtain ⟨ε, hε, γ, hγ, hγ₀, hproj⟩ := hArc
  obtain ⟨t, ht, hLift⟩ := hS.exists_analyticArc_lift_scalar_fiber hSb hε hγ hγ₀ hproj
  rwa [hFiber t ht] at hLift

/-- A set carried by a distinguished polynomial has a unique limiting
vertical root over the center. Curve selection for its projected germ
therefore lifts to the polynomial zero set. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_prepared_scalar_projection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set (E × ℝ)} (hS : IsSemianalytic S) (hSb : IsBounded S)
    {d : ℕ} (hd : 0 < d) {a : ℕ → E → ℝ}
    (ha : ∀ j < d, ContinuousAt (a j) 0) (ha₀ : ∀ j < d, a j 0 = 0)
    (hzero : ∀ z ∈ S, z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j = 0)
    (hArc : HasAnalyticArcWithinAt (Prod.fst '' S) (0 : E)) :
    HasAnalyticArcWithinAt S (0, 0) := by
  refine hS.hasAnalyticArcWithinAt_of_singleton_scalar_fiber hSb ?_ hArc
  intro t ht
  let P (z : E × ℝ) := z.2 ^ d + ∑ j ∈ Finset.range d, a j z.1 * z.2 ^ j
  have hP : ContinuousAt P (0, t) := by
    refine (continuous_snd.continuousAt.pow _).add ?_
    have hfst : ContinuousAt (Prod.fst : E × ℝ → E) (0, t) := continuous_fst.continuousAt
    exact tendsto_finsetSum _ (fun j hj =>
      ((ContinuousAt.comp' (f := Prod.fst) (x := (0, t)) (ha j (Finset.mem_range.mp hj)) hfst).mul
        (continuous_snd.continuousAt.pow _)).tendsto)
  have : (𝓝[S] ((0, t) : E × ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
  have h0 : P (0, t) ∈ ({0} : Set ℝ) :=
    isClosed_singleton.mem_of_tendsto hP.continuousWithinAt.tendsto
      (Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => mem_singleton_iff.mpr (hzero z hz)))
  have htPow : t ^ d = 0 := by
    have he : ∑ j ∈ Finset.range d, a j (0 : E) * t ^ j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [ha₀ j (Finset.mem_range.mp hj), zero_mul]
    simpa only [P, mem_singleton_iff, Prod.fst, Prod.snd, he, add_zero] using h0
  exact (pow_eq_zero_iff hd.ne').mp htPow

end RealAnalyticGeometry
