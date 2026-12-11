/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.Topology.Order.LocalExtr`.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Local minima inside compact sets

Let $K$ be a compact subset of a Hausdorff space and $f$ a real function continuous on $K$. If
$f \ge c$ on the part of the frontier of $K$ that lies in $K$, and $f(x) < c$ at some $x \in K$,
then every minimizer of $f$ on $K$ lies in the interior of $K$, and hence is a local minimizer of
$f$ with value below $c$. This is the existence argument in Lemmas 3.11 and 3.12 of
[welzel2025local].

## Main results

* `IsCompact.exists_isLocalMin_lt_of_le_on_frontier`: under the conditions above, $f$ has a local
  minimizer $z$ in the interior of $K$ with $f(z) < c$, and $z$ minimizes $f$ on $K$.
-/

open Set Topology

variable {α : Type*} [TopologicalSpace α] [T2Space α] {K : Set α} {f : α → ℝ} {c : ℝ}

/-- Let $\alpha$ be a Hausdorff space, $K \subseteq \alpha$ compact, $f \colon \alpha \to
\mathbb{R}$ continuous on $K$ and $c \in \mathbb{R}$. Suppose that $c \le f(y)$ for every
$y \in K$ on the frontier of $K$, and that $f(x) < c$ for some $x \in K$. Then there is a point
$z$ in the interior of $K$ that minimizes $f$ on $K$, is a local minimizer of $f$, and satisfies
$f(z) < c$.

A minimizer $z$ of $f$ on $K$ has $f(z) \le f(x) < c$, so it is not on the frontier; since $K$ is
closed, $z$ lies in the interior of $K$. -/
theorem IsCompact.exists_isLocalMin_lt_of_le_on_frontier (hK : IsCompact K)
    (hf : ContinuousOn f K) (hfr : ∀ y ∈ K ∩ frontier K, c ≤ f y) {x : α} (hx : x ∈ K)
    (hfx : f x < c) : ∃ z ∈ interior K, IsLocalMin f z ∧ f z < c ∧ IsMinOn f K z := by
  obtain ⟨z, hzK, hmin⟩ := hK.exists_isMinOn ⟨x, hx⟩ hf
  have hzc : f z < c := (hmin hx).trans_lt hfx
  have hz : z ∈ interior K := by
    by_contra h
    exact (hfr z ⟨hzK, hK.isClosed.closure_eq.symm ▸ hzK, h⟩).not_gt hzc
  exact ⟨z, hz, hmin.isLocalMin (mem_interior_iff_mem_nhds.1 hz), hzc, hmin⟩
