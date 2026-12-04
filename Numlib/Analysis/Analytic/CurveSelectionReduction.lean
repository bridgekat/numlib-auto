/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Topology
import Numlib.Analysis.Analytic.FiniteCurveWitness
import Numlib.Analysis.Analytic.SemianalyticLevelGerm

/-!
# Local basic-piece reduction for semianalytic curve selection
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For semianalytic curve selection in finite dimension, it suffices to
select arcs in thin sets and in germs defined by finitely many strict
analytic inequalities. -/
theorem IsSemianalytic.hasAnalyticArcWithinAt_of_thin_and_strict
    {S : Set E} (hS : IsSemianalytic S) {x : E}
    (hcl : x ∈ closure S) (hmiss : x ∉ S)
    (hThin : ∀ {T : Set E} {y : E}, IsSemianalytic T → interior T = ∅ →
      y ∈ closure T → y ∉ T → HasAnalyticArcWithinAt T y)
    (hStrict : ∀ {T : Set E} {y : E}, IsSemianalytic T →
      y ∈ closure T → y ∉ T → ∀ I : Finset (E → ℝ),
      (∀ f ∈ I, AnalyticAt ℝ f y) →
      (∀ᶠ z in 𝓝 y, z ∈ T ↔ ∀ f ∈ I, 0 < f z) → HasAnalyticArcWithinAt T y) :
    HasAnalyticArcWithinAt S x := by
  classical
  obtain ⟨U, hU, hxU, pieces, hp, he⟩ := hS x
  have hclU : x ∈ closure (S ∩ U) := by
    have hmem : U ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem' hmem]
    exact mem_closure_iff_nhdsWithin_neBot.mp hcl
  rw [he, Finset.closure_biUnion] at hclU
  obtain ⟨B, hB, hclB⟩ := mem_iUnion₂.mp hclU
  have hBS : B ⊆ S := fun y hy =>
    (show y ∈ S ∩ U from he ▸ mem_iUnion₂.mpr ⟨B, hB, hy⟩).1
  have hbasic := hp B hB
  obtain ⟨eqs, ineqs, heqs, hiqs, hBE⟩ := hp B hB
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  obtain ⟨K, hKm, hKO, hKc, hKs⟩ :=
    exists_closed_semianalytic_nhds_subset (ball_mem_nhds x hr)
  have hKU : K ⊆ U := hKO.trans hBall
  let T := B ∩ K
  have hT : IsSemianalytic T := IsBasicSemianalyticOn.inter_closed_patch hbasic hKU hKs hKc
  have hclT : x ∈ closure T := by
    change x ∈ closure (B ∩ K)
    have hmem : K ∈ 𝓝[B] x := mem_nhdsWithin_of_mem_nhds hKm
    rw [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_inter_of_mem' hmem]
    exact mem_closure_iff_nhdsWithin_neBot.mp hclB
  have hTS : T ⊆ S := inter_subset_left.trans hBS
  have hmissT : x ∉ T := fun h => hmiss (hTS h)
  have hArc : HasAnalyticArcWithinAt T x := by
    by_cases hn : ∃ f ∈ eqs, ¬ f =ᶠ[𝓝 x] 0
    · obtain ⟨f, hf, hfn⟩ := hn
      apply hThin hT _ hclT hmissT
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyO : y ∈ ball x r := hKO (interior_subset hy).2
      have hyF : f =ᶠ[𝓝 y] 0 :=
        (show ∀ᶠ z in 𝓝 y, z ∈ T from mem_interior_iff_mem_nhds.mp hy).mono
          fun _ hz => (hBE ▸ hz.1).2.1 f hf
      have hfa : AnalyticOnNhd ℝ f (ball x r) := (heqs f hf).mono hBall
      have hEq := hfa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected hyO hyF
      exact hfn ((show ∀ᶠ z in 𝓝 x, z ∈ ball x r from ball_mem_nhds _ hr).mono
        (fun _ hz => hEq hz))
    · push Not at hn
      have hzero : ∀ᶠ z in 𝓝 x, ∀ f ∈ eqs, f z = 0 := (eventually_all_finset eqs).mpr hn
      have hk : ∀ᶠ z in 𝓝 x, z ∈ K := hKm
      refine hStrict hT hclT hmissT ineqs (fun f hf => hiqs f hf x hxU) ?_
      filter_upwards [hzero, hk] with z hz hzK
      change z ∈ B ∩ K ↔ _
      rw [hBE]
      exact ⟨fun h => h.1.2.2, fun h => ⟨⟨hKU hzK, hz, h⟩, hzK⟩⟩
  exact hArc.mapsTo analyticOnNhd_id hTS

end RealAnalyticGeometry
