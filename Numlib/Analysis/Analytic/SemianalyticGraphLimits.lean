/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Ultrafilter
import Numlib.Analysis.Analytic.FiniteDimensionalCurveSelection

/-!
# One-sided limits of semianalytic graphs

Analytic curve selection lifts a cluster point to an arc in the graph.
The intermediate value theorem applied to the arc's first coordinate
then identifies the whole graph near the endpoint.
-/

open Filter Metric Set Topology

namespace RealAnalyticGeometry

/-- A right-sided cluster point of a function with semianalytic graph is
its right-sided limit. -/
theorem IsSemianalytic.tendsto_of_mapClusterPt_graphOn_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℝ → E} {a : E}
    (hgraph : IsSemianalytic ((Ioi (0 : ℝ)).graphOn p))
    (ha : MapClusterPt a (𝓝[>] (0 : ℝ)) p) :
    Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp ha
  have hμlim : Tendsto id (U : Filter ℝ) (𝓝 (0 : ℝ)) :=
    (tendsto_id.mono_left hU).mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ μ in (U : Filter ℝ), 0 < μ := hU self_mem_nhdsWithin
  have hcl : ((0 : ℝ), a) ∈ closure ((Ioi (0 : ℝ)).graphOn p) := by
    apply mem_closure_of_tendsto (hμlim.prodMk_nhds hlim)
    exact hpos.mono fun _ ht ↦ mem_graphOn.mpr ⟨ht, rfl⟩
  obtain ⟨δ, hδ, γ, hγ, hγ₀, hmap⟩ :=
    hgraph.hasAnalyticArcWithinAt_finiteDimensional hcl (by simp)
  have hγ₀₁ : (γ 0).1 = 0 := congrArg Prod.fst hγ₀
  have hγ₀₂ : (γ 0).2 = a := congrArg Prod.snd hγ₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (Prod.snd ∘ γ) 0 :=
    continuous_snd.continuousAt.comp (hγ 0 ⟨le_rfl, hδ.le⟩).continuousAt
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually_mem (ball_mem_nhds _ hε))
  let t₀ := min (η / 2) δ
  have ht₀ : t₀ ∈ Ioc 0 δ := ⟨lt_min (half_pos hη) hδ, min_le_right _ _⟩
  have hpos₀ : 0 < (γ t₀).1 := (mem_graphOn.mp (hmap ht₀)).1
  have hIoc : Ioc (0 : ℝ) (γ t₀).1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨_, hpos₀, subset_rfl⟩
  filter_upwards [hIoc] with μ hμ
  have hcont₁ : ContinuousOn (Prod.fst ∘ γ) (Icc 0 t₀) :=
    (continuous_fst.continuousOn.comp hγ.continuousOn (mapsTo_univ _ _)).mono
      (Icc_subset_Icc_right ht₀.2)
  have hIVT := intermediate_value_Icc ht₀.1.le hcont₁
  obtain ⟨t, ht, htμ⟩ := hIVT (show μ ∈ Icc ((γ 0).1) ((γ t₀).1) by
    rw [hγ₀₁]
    exact ⟨hμ.1.le, hμ.2⟩)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 fun he ↦
    hμ.1.ne' (htμ.symm.trans (he ▸ hγ₀₁))
  have hpt : p μ = (γ t).2 := by
    rw [← htμ]
    exact (mem_graphOn.mp (hmap ⟨htpos, ht.2.trans ht₀.2⟩)).2
  rw [hpt, ← hγ₀₂]
  apply hball
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hη)

end RealAnalyticGeometry
