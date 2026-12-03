/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Localization of a graph with compactly bounded fibers
-/

open Filter Set Topology

/-- If nearby fibers are contained in a common compact set and their graph
is sequentially closed at the base fiber, any neighborhood of the base
fiber contains the nearby graph. -/
theorem eventually_graph_subset_of_compact_fibers
    {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]
    (S : X → Set V) {x : X} {K : Set V} (hK : IsCompact K)
    (hbd : ∀ᶠ y in 𝓝 x, S y ⊆ K)
    (hcl : ∀ {u : ℕ → X} {v : ℕ → V} {l : V},
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 l) → (∀ᶠ n in atTop, v n ∈ S (u n)) →
      l ∈ S x)
    {W : Set (X × V)} (hW : ∀ l ∈ S x, W ∈ 𝓝 (x, l)) :
    ∀ᶠ y in 𝓝 x, ∀ l ∈ S y, (y, l) ∈ W := by
  classical
  by_contra hbad
  have hfreq : ∃ᶠ y in 𝓝 x, ¬ ∀ l ∈ S y, (y, l) ∈ W := not_eventually.mp hbad
  have hbad' : ∃ᶠ y in 𝓝 x, ∃ l ∈ S y, (y, l) ∉ W := by
    refine hfreq.mono fun y hy => ?_
    obtain ⟨l, hl⟩ := not_forall.mp hy
    exact ⟨l, (Classical.not_imp.mp hl).1, (Classical.not_imp.mp hl).2⟩
  have hmem : x ∈ closure {y | ∃ l ∈ S y, (y, l) ∉ W} := mem_closure_iff_frequently.mpr hbad'
  obtain ⟨u, hseq, hu⟩ := mem_closure_iff_seq_limit.mp hmem
  choose v hv hWv using hseq
  have hvK : ∀ᶠ n in atTop, v n ∈ K := (hu.eventually hbd).mono fun n hn => hn (hv n)
  obtain ⟨l, -, σ, hσ, hl⟩ := hK.tendsto_subseq' hvK.frequently
  have huσ := hu.comp hσ.tendsto_atTop
  have hSy : l ∈ S x := hcl huσ hl (Eventually.of_forall fun n => hv (σ n))
  have hnear := (huσ.prodMk_nhds hl).eventually (hW l hSy)
  obtain ⟨n, hn⟩ := hnear.exists
  exact hWv (σ n) hn
