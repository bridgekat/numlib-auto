/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.Topology.Connected.LocallyConnected`.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Connected components of closed sets and of sublevel sets

This file proves two facts about the connected component `connectedComponentIn F x` of a point $x$
in a set $F$: if $F$ is closed, then the component is closed; and if the space is locally
connected, then the frontier of the component is contained in the frontier of $F$. For a
continuous function $f$ to $\mathbb{R}$ and the sublevel set $\mathcal{L} = \{y \mid f(y) \le c\}$,
the second fact gives Lemma 3.10 of [welzel2025local]: every point $y$ on the frontier of a
connected component of $\mathcal{L}$ satisfies $f(y) = c$. The corresponding statement for
$\mathcal{L}$ itself is Mathlib's `frontier_le_subset_eq`.

## Main results

* `IsClosed.connectedComponentIn`: a connected component of a closed set is closed.
* `frontier_connectedComponentIn_subset`: in a locally connected space, the frontier of a
  connected component of $F$ is contained in the frontier of $F$.
* `frontier_connectedComponentIn_setOf_le_subset`: in a locally connected space, $f$ equals $c$
  on the frontier of every connected component of the sublevel set $\{y \mid f(y) \le c\}$ of a
  continuous function $f$.
-/

open Set Topology

variable {α : Type*} [TopologicalSpace α] {F : Set α} {x : α}

/-- Let $F$ be a closed subset of a topological space. Then the connected component of every
point $x$ in $F$ is closed.

If $x \notin F$, the component is empty. Otherwise its closure is preconnected, contains $x$ and
lies in $F$, so it lies in the component. -/
theorem IsClosed.connectedComponentIn (hF : IsClosed F) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · refine closure_subset_iff_isClosed.1 <| isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx)) ?_
    exact closure_minimal (connectedComponentIn_subset F x) hF
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- Let $\alpha$ be a locally connected space, $F \subseteq \alpha$ and $x \in \alpha$. Then the
frontier of the connected component of $x$ in $F$ is contained in the frontier of $F$.

A point of the interior of $F$ has a connected neighbourhood inside $F$. If that point lies in the
closure of the component, the neighbourhood meets the component and therefore lies in it. -/
theorem frontier_connectedComponentIn_subset [LocallyConnectedSpace α] :
    frontier (connectedComponentIn F x) ⊆ frontier F := by
  intro y hy
  refine ⟨closure_mono (connectedComponentIn_subset F x) hy.1, fun hyF => hy.2 ?_⟩
  obtain ⟨z, hzy, hzx⟩ := mem_closure_iff_nhds.1 hy.1 _
    (connectedComponentIn_mem_nhds (mem_interior_iff_mem_nhds.1 hyF))
  rw [mem_interior_iff_mem_nhds, connectedComponentIn_eq hzx, ← connectedComponentIn_eq hzy]
  exact connectedComponentIn_mem_nhds (mem_interior_iff_mem_nhds.1 hyF)

/-- **Lemma 3.10** of [welzel2025local], for connected components. Let $\alpha$ be a locally
connected space, $f \colon \alpha \to \mathbb{R}$ continuous, $c \in \mathbb{R}$ and
$x \in \alpha$. Then every point $y$ on the frontier of the connected component of $x$ in the
sublevel set $\{y \mid f(y) \le c\}$ satisfies $f(y) = c$.

The source states the lemma on $\mathbb{R}^n$. The proof combines
`frontier_connectedComponentIn_subset` with Mathlib's `frontier_le_subset_eq`, which is the part
of the lemma about the sublevel set itself. -/
theorem frontier_connectedComponentIn_setOf_le_subset [LocallyConnectedSpace α] {f : α → ℝ}
    (hf : Continuous f) (c : ℝ) :
    frontier (connectedComponentIn {y | f y ≤ c} x) ⊆ {y | f y = c} :=
  frontier_connectedComponentIn_subset.trans (frontier_le_subset_eq hf continuous_const)
