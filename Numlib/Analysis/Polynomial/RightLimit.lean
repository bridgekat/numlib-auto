/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue

/-!
# Right limits of bounded continuous selections of rational functions
-/

open Bornology Filter Metric Module Polynomial Set Topology
open scoped Topology

private theorem eventually_eval_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p.eval t ≠ 0 := by
  have hfinite := (p.rootSet ℝ).toFinite
  have hopen : IsOpen ((p.rootSet ℝ \ {(0 : ℝ)})ᶜ) :=
    (hfinite.subset sdiff_subset).isClosed.isOpen_compl
  have hn : ((p.rootSet ℝ \ {(0 : ℝ)})ᶜ) ∈ 𝓝 (0 : ℝ) :=
    hopen.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with t ht hpos hzero
  exact ht ⟨(mem_rootSet_of_ne hp).mpr hzero, fun hz => (mem_Ioi.mp hpos).ne' hz⟩

private theorem exists_eventually_avoided_value {ι : Type*} [Finite ι]
    {u : ℝ → ℝ} (p q : ι → ℝ[X]) (hq : ∀ j, q j ≠ 0)
    (hrel : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ j, (q j).eval t * u t = (p j).eval t)
    {a b : ℝ} (hab : a < b) : ∃ c ∈ Ioo a b, ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ≠ c := by
  classical
  choose r hr using fun j => (eventually_eval_ne_zero (hq j)).exists
  let c₀ (j : ι) := (p j).eval (r j) / (q j).eval (r j)
  obtain ⟨c, hc, hc'⟩ := (Ioo_infinite hab).exists_notMem_finite (finite_range c₀)
  have hpoly (j : ι) : p j - C c * q j ≠ 0 := by
    intro he
    have hx := congrArg (eval (r j)) he
    simp only [eval_sub, eval_mul, eval_C, eval_zero, sub_eq_zero] at hx
    exact hc' ⟨j, (div_eq_iff (hr j)).mpr hx⟩
  have hnonzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, (p j - C c * q j).eval t ≠ 0 :=
    eventually_all.mpr (fun j => eventually_eval_ne_zero (hpoly j))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hrel, hnonzero] with t ht hn he
  obtain ⟨j, hj⟩ := ht
  apply hn j
  simp only [eval_sub, eval_mul, eval_C, sub_eq_zero]
  rw [← hj, he, mul_comm]

/-- A bounded continuous curve converges at the right endpoint if every coordinate
locally satisfies one of finitely many rational equations. -/
theorem tendsto_right_of_eventually_polynomial_relation
    {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite J] (b : Basis ι ℝ E) {u : ℝ → E} (hu : ContinuousOn u (Ioi 0))
    (p : J → ι → ℝ[X]) (q : J → ℝ[X]) (hq : ∀ j, q j ≠ 0)
    (hrel : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ j, ∀ i, (q j).eval t * b.coord i (u t) = (p j i).eval t)
    {R : ℝ} (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ closedBall 0 R) :
    ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  have hcompare {z w : E} (hz : MapClusterPt z (𝓝[>] (0 : ℝ)) u)
      (hw : MapClusterPt w (𝓝[>] (0 : ℝ)) u) (i : ι) : b.coord i z ≤ b.coord i w := by
    by_contra! hlt
    let f := (b.coord i).toContinuousLinearMap
    let v := f ∘ u
    have hv : ContinuousOn v (Ioi 0) := f.continuous.comp_continuousOn hu
    have hrel' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ j, (q j).eval t * v t = (p j i).eval t :=
      hrel.mono fun _ ⟨j, hj⟩ => ⟨j, hj i⟩
    obtain ⟨c, ⟨hcw, hcz⟩, havoid⟩ :=
      exists_eventually_avoided_value (fun j => p j i) q hq hrel' hlt
    obtain ⟨δ, hδ, hne⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp havoid
    have htime : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 δ :=
      Ioo_mem_nhdsGT (mem_Ioi.mp hδ)
    have hfz : ∀ᶠ y in 𝓝 z, c < f y :=
      f.continuous.continuousAt.eventually (eventually_gt_nhds hcz)
    have hfw : ∀ᶠ y in 𝓝 w, f y < c :=
      f.continuous.continuousAt.eventually (eventually_lt_nhds hcw)
    obtain ⟨r, hr, hrδ⟩ := ((hz.frequently hfz).and_eventually htime).exists
    obtain ⟨s, hs, hsδ⟩ := ((hw.frequently hfw).and_eventually htime).exists
    have huI : uIcc r s ⊆ Ioo 0 δ := (ordConnected_Ioo).uIcc_subset hrδ hsδ
    have hcont : ContinuousOn v (uIcc r s) := hv.mono (huI.trans Ioo_subset_Ioi_self)
    have himage := intermediate_value_uIcc hcont
    have hsr : v s ≤ v r := (hs.trans hr).le
    obtain ⟨t, ht, hvt⟩ := himage (show c ∈ uIcc (v r) (v s) by
      rw [uIcc_comm, uIcc_of_le hsr]
      exact ⟨hs.le, hr.le⟩)
    exact hne (huI ht) hvt
  have hunique {z w : E} (hz : MapClusterPt z (𝓝[>] (0 : ℝ)) u)
      (hw : MapClusterPt w (𝓝[>] (0 : ℝ)) u) : z = w := by
    apply b.repr.injective
    ext i
    exact (hcompare hz hw i).antisymm (hcompare hw hz i)
  have hc := isCompact_closedBall (0 : E) R
  obtain ⟨z, _, hz⟩ := hc.exists_mapClusterPt_of_frequently hb.frequently
  exact ⟨z, hc.tendsto_nhds_of_unique_mapClusterPt hb (fun _ _ hy => hunique hy hz)⟩
