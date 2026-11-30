/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Set.RelativeInterior
import Numlib.Analysis.Convex.Saddle.Equiv

/-!
# Kernels of saddle-functions

The **kernel** of a concave-convex function $K \colon U \times X \to [-\infty, +\infty]$ is its
restriction to the relative interior $\operatorname{ri}(\operatorname{dom} K)$ of its effective
domain. This module proves, for finite-dimensional $U$ and $X$, that two closed proper
concave-convex functions are equivalent if and only if they have the same kernel, and that the
kernel of a *simple* proper concave-convex function is the kernel of exactly one equivalence class
of closed proper concave-convex functions. These are Theorems 34.4 and 34.5 of
[rockafellar1970convex]. The module also proves Theorem 34.3, which characterizes the closed proper
concave-convex functions by the behaviour of their slices, and it compares the two brackets of a
convex bifunction (Corollaries 33.2.1 and 33.2.2).

A function $K$ is concave-convex if $K(\cdot, x)$ is concave for every $x$ and $K(u, \cdot)$ is
convex for every $u$. Its effective domain is $\operatorname{dom} K = C \times D$, with $C =
\operatorname{dom}_1 K = \{u \mid K(u, x) > -\infty \text{ for all } x\}$ and $D =
\operatorname{dom}_2 K = \{x \mid K(u, x) < +\infty \text{ for all } u\}$, and $K$ is proper if $C$
and $D$ are nonempty. The partial closure $\operatorname{cl}_2 K$ replaces each convex slice
$K(u, \cdot)$ by its convex closure, and $\operatorname{cl}_1 K$ replaces each concave slice
$K(\cdot, x)$ by its concave closure. Two functions $K$ and $L$ are equivalent if
$\operatorname{cl}_1 K = \operatorname{cl}_1 L$ and $\operatorname{cl}_2 K = \operatorname{cl}_2 L$,
and $K$ is closed if $\operatorname{cl}_1 \operatorname{cl}_2 K = \operatorname{cl}_1 K$ and
$\operatorname{cl}_2 \operatorname{cl}_1 K = \operatorname{cl}_2 K$. The lower closure is
$\operatorname{cl}_2 \operatorname{cl}_1 K$ and the upper closure is
$\operatorname{cl}_1 \operatorname{cl}_2 K$. The swapped function of $K$ is
$(x, u) \mapsto -K(u, x)$.

## Main definitions

* `ConvexAnalysis.domSaddle`: the effective domain $\operatorname{dom} K = \operatorname{dom}_1 K
  \times \operatorname{dom}_2 K$.
* `ConvexAnalysis.ProperSaddleFn`: $K$ is proper, that is, $\operatorname{dom}_1 K$ and
  $\operatorname{dom}_2 K$ are nonempty.
* `ConvexAnalysis.ConvexSliceStructure`: properties (a)–(c) of Theorem 34.3 of
  [rockafellar1970convex], which describe the convex slices $K(u, \cdot)$ for
  $u \in \operatorname{ri} C$, for $u \in C \setminus \operatorname{ri} C$ and for $u \notin C$.
* `ConvexAnalysis.SaddleStructure`: the six properties (a)–(f) of Theorem 34.3, that is, the convex
  slice structure of $K$ and of the swapped function.
* `ConvexAnalysis.kernelSet`: the rectangle $\operatorname{ri} C \times \operatorname{ri} D =
  \operatorname{ri}(\operatorname{dom} K)$.
* `ConvexAnalysis.kernel`: the kernel, $K$ on $\operatorname{ri} C \times \operatorname{ri} D$ and
  $+\infty$ elsewhere.
* `ConvexAnalysis.SimpleSaddleFn`: $K$ is simple, that is, $\operatorname{dom}(K(u, \cdot))
  \subseteq \operatorname{cl} D$ for $u \in \operatorname{ri} C$ and $\operatorname{dom}(K(\cdot,
  x)) \subseteq \operatorname{cl} C$ for $x \in \operatorname{ri} D$.
* `ConvexAnalysis.lowerSimpleExt`, `ConvexAnalysis.upperSimpleExt`: the lower and upper simple
  extensions of a finite function on $C \times D$.

## Main results

* `ConvexAnalysis.closedSaddleFn_iff_saddleStructure`: a proper concave-convex function is closed if
  and only if it has the six properties of Theorem 34.3.
* `ConvexAnalysis.SaddleEquiv.eq_of_mem_relint_dom₁`,
  `ConvexAnalysis.SaddleEquiv.eq_of_mem_relint_dom₂`: two equivalent closed proper concave-convex
  functions agree on $\operatorname{ri}(\operatorname{dom}_1 K) \times X$ and on $U \times
  \operatorname{ri}(\operatorname{dom}_2 K)$.
* `ConvexAnalysis.saddleEquiv_iff_kernel_eq`: two closed proper concave-convex functions are
  equivalent if and only if they have the same kernel (Theorem 34.4).
* `ConvexAnalysis.SimpleSaddleFn.partialCl₂`, `ConvexAnalysis.kernel_partialCl₂`,
  `ConvexAnalysis.SimpleSaddleFn.partialCl₁`, `ConvexAnalysis.kernel_partialCl₁`: for a simple
  proper concave-convex $K$, the partial closures $\operatorname{cl}_2 K$ and
  $\operatorname{cl}_1 K$ are again simple and have the kernel of $K$.
* `ConvexAnalysis.exists_unique_saddleEquiv_class_of_kernel`: the kernel of a simple proper
  concave-convex function is the kernel of exactly one equivalence class of closed proper
  concave-convex functions (Theorem 34.5).
* `ConvexAnalysis.exists_unique_saddleEquiv_class_of_finite`: the same for the restriction to
  $\operatorname{ri}(C \times D)$ of a finite concave-convex function on a nonempty product of
  convex sets (Corollary 34.5.1).
* `ConvexAnalysis.mem_saddleClass_simpleExt_iff_saddleEquiv`: for a finite function on a nonempty
  closed $C \times D$ that is continuous in each variable, the order interval between its two simple
  extensions is the equivalence class of the lower simple extension (Corollary 34.2.4).
* `ConvexAnalysis.concaveDom_bracket`: the effective domain of the concave function
  $u \mapsto \langle Fu, y \rangle$ is $\operatorname{dom} F$.
* `ConvexAnalysis.bracket_eq_concaveBracket_convexAdjointBifun_of_mem_relint`,
  `ConvexAnalysis.bracket_eq_concaveBracket_convexAdjointBifun_of_mem_relint_concaveDomBifun`:
  $\langle Fu, y \rangle = \langle u, F^* y \rangle$ for
  $u \in \operatorname{ri}(\operatorname{dom} F)$, and for closed $F$ also for $y \in
  \operatorname{ri}(\operatorname{dom} F^*)$ (Corollary 33.2.1).
* `ConvexAnalysis.bracket_eq_concaveBracket_convexAdjointBifun_of_polyhedral`: for a proper
  polyhedral convex bifunction the two brackets agree unless $u \notin \operatorname{dom} F$ and
  $y \notin \operatorname{dom} F^*$ (Corollary 33.2.2).
* `ConvexAnalysis.exists_unique_bifun_of_simpleExt`: the two simple extensions of a finite
  continuous concave-convex function on a nonempty closed convex $C \times D$ are the two brackets
  of exactly one closed convex bifunction.

## Proof outline

Equivalent closed proper functions have the same effective domains, and they agree with
$\operatorname{cl}_2 K$ on $\operatorname{ri} C \times X$, because there the concave slices of
$\operatorname{cl}_2 K$ have the effective domain $C$ and a concave function agrees with its closure
on the relative interior of its effective domain. So they have the same kernel. Conversely, if two
closed proper functions have the same kernel, then their convex slices over $\operatorname{ri} C$
agree, because a closed convex function is determined by its values on the relative interior of its
effective domain (`ConvexAnalysis.convexCl_eq_of_eqOn_relint_convexDom`); from this they have the
same $\operatorname{cl}_1$ and the same $\operatorname{cl}_2$. For Theorem 34.5,
$\operatorname{cl}_1$ and $\operatorname{cl}_2$ preserve properness, simplicity and the kernel of a
simple proper $K$, so the lower and upper closures are closed proper functions with the kernel of
$K$. By Theorem 34.4 they are equivalent, and their order interval is the whole class.

## Implementation notes

* `ConvexAnalysis.kernel` is a total function, not a restriction to a subset. Its rectangle depends
  on $K$, so an equation between restrictions of two functions to their own rectangles would be hard
  to use. The single equation `kernel K = kernel L` says "the same rectangle, and the same values
  there" (`ConvexAnalysis.kernel_eq_iff`). The rectangle alone is not an invariant: $K$ and $K + 1$
  have the same rectangle.
* Finite dimension is assumed only where a relative interior appears. No pairing appears in the
  statements about saddle-functions: the only input from duality is that the partial closures of a
  concave-convex function are concave-convex, and over a normed space the continuous dual gives a
  compatible pairing inside the proof.
* Each statement about the concave variable is proved from the corresponding statement about the
  convex variable, applied to the swapped function `ConvexAnalysis.saddleSwap K`. The upper simple
  extension is the swapped lower simple extension of the swapped function
  (`ConvexAnalysis.upperSimpleExt_eq_saddleSwap`).
-/

namespace ConvexAnalysis

open Filter Topology

/-! ### Closedness under the swap involution -/

section SwapClosed

variable {U X : Type*} [TopologicalSpace U] [TopologicalSpace X] {K : U × X → EReal}

/-- A function $K \colon U \times X \to [-\infty, +\infty]$ is closed if and only if its swapped
function $(x, u) \mapsto -K(u, x)$ is closed: the swap exchanges the two equations of
closedness. -/
theorem closedSaddleFn_saddleSwap_iff : ClosedSaddleFn (saddleSwap K) ↔ ClosedSaddleFn K := by
  have e1 : partialCl₁ (partialCl₂ (saddleSwap K)) = saddleSwap (partialCl₂ (partialCl₁ K)) := by
    rw [partialCl₂_saddleSwap, partialCl₁_saddleSwap]
  have e2 : partialCl₂ (partialCl₁ (saddleSwap K)) = saddleSwap (partialCl₁ (partialCl₂ K)) := by
    rw [partialCl₁_saddleSwap, partialCl₂_saddleSwap]
  constructor
  · rintro ⟨ha, hb⟩
    rw [e1, partialCl₁_saddleSwap] at ha
    rw [e2, partialCl₂_saddleSwap] at hb
    exact ⟨saddleSwap_injective hb, saddleSwap_injective ha⟩
  · rintro ⟨ha, hb⟩
    exact ⟨by rw [e1, partialCl₁_saddleSwap, hb], by rw [e2, partialCl₂_saddleSwap, ha]⟩

end SwapClosed

/-! ### The effective domains of the partial closures -/

section DomainsAlgebraic

variable {U X : Type*} {K : U × X → EReal} {u : U}

/-- For every $u$, the effective domain of the convex slice $K(u, \cdot)$ contains
$\operatorname{dom}_2 K$. -/
theorem dom₂_subset_convexDom_slice (K : U × X → EReal)
    (u : U) : dom₂ K ⊆ convexDom fun x => K (u, x) :=
  fun _ hx => hx u

/-- For every $x$, the effective domain of the concave slice $K(\cdot, x)$ contains
$\operatorname{dom}_1 K$. -/
theorem dom₁_subset_concaveDom_slice (K : U × X → EReal) (x : X) :
    dom₁ K ⊆ concaveDom fun u => K (u, x) :=
  fun _ hu => hu x

/-- If $\operatorname{dom}_2 K$ is nonempty and $u \in \operatorname{dom}_1 K$, then the slice
$K(u, \cdot)$ is a proper convex function. -/
theorem properConvex_slice_of_mem_dom₁ (hne : (dom₂ K).Nonempty) (hu : u ∈ dom₁ K) :
    ProperConvex fun x => K (u, x) := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨⟨x₀, hx₀ u⟩, fun x => (hu x).ne'⟩

/-- If $\operatorname{dom}_1 K$ is nonempty and $x \in \operatorname{dom}_2 K$, then the slice
$K(\cdot, x)$ is a proper concave function. -/
theorem properConcave_slice_of_mem_dom₂ {x : X} (hne : (dom₁ K).Nonempty) (hx : x ∈ dom₂ K) :
    ProperConcave fun u => K (u, x) := by
  obtain ⟨u₀, hu₀⟩ := hne
  exact ⟨⟨u₀, hu₀ x⟩, fun u => (hx u).ne⟩

end DomainsAlgebraic

section DomainsCl₂

variable {U X : Type*} [NormedAddCommGroup X] {K : U × X → EReal} {u : U}

/-- Let $X$ be a normed group. If $u \notin \operatorname{dom}_1 K$, then
$(\operatorname{cl}_2 K)(u, x) = -\infty$ for every $x$: the slice $K(u, \cdot)$ takes the value
$-\infty$ somewhere, so its convex closure is the constant $-\infty$. -/
theorem partialCl₂_slice_eq_bot_of_notMem_dom₁ (hu : u ∉ dom₁ K) :
    (fun x => partialCl₂ K (u, x)) = fun _ => (⊥ : EReal) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, K (u, x₀) = ⊥ := by
    rw [mem_dom₁] at hu
    push Not at hu
    obtain ⟨x₀, hx₀⟩ := hu
    exact ⟨x₀, le_bot_iff.1 hx₀⟩
  have h1 : lscHull (fun x => K (u, x)) x₀ = ⊥ := by
    refine le_bot_iff.1 ?_
    calc lscHull (fun x => K (u, x)) x₀ ≤ K (u, x₀) := lscHull_le _ x₀
      _ = ⊥ := hx₀
  rw [partialCl₂_slice]
  exact convexCl_of_exists_eq_bot ⟨x₀, h1⟩

/-- The partial closure $\operatorname{cl}_2 K$ has a larger second effective domain:
$\operatorname{dom}_2 K \subseteq \operatorname{dom}_2(\operatorname{cl}_2 K)$, because
$\operatorname{cl}_2 K \le K$. -/
theorem dom₂_subset_dom₂_partialCl₂ (K : U × X → EReal) : dom₂ K ⊆ dom₂ (partialCl₂ K) :=
  fun _ hx u => lt_of_le_of_lt (partialCl₂_le K (u, _)) (hx u)

end DomainsCl₂

section DomainsCl₂FD

variable {U X : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {K : U × X → EReal} {u : U}

/-- Let $X$ be a finite-dimensional real normed space and let $K$ be concave-convex with
$\operatorname{dom}_2 K$ nonempty. For $u \in \operatorname{dom}_1 K$, the slice
$(\operatorname{cl}_2 K)(u, \cdot)$ is a proper convex function. -/
theorem properConvex_partialCl₂_slice (hK : ConcaveConvexFn K) (hne : (dom₂ K).Nonempty)
    (hu : u ∈ dom₁ K) : ProperConvex fun x => partialCl₂ K (u, x) := by
  rw [partialCl₂_slice]
  exact (hK.convex_snd u).properConvex_convexCl (properConvex_slice_of_mem_dom₁ hne hu)

/-- Let $X$ be a finite-dimensional real normed space and let $K$ be concave-convex with
$\operatorname{dom}_2 K$ nonempty. For every $x$, the effective domain of the concave slice
$(\operatorname{cl}_2 K)(\cdot, x)$ is exactly $\operatorname{dom}_1 K$. -/
theorem concaveDom_partialCl₂_slice (hK : ConcaveConvexFn K) (hne : (dom₂ K).Nonempty) (x : X) :
    concaveDom (fun u => partialCl₂ K (u, x)) = dom₁ K := by
  ext u
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hu
    have h' : (⊥ : EReal) < partialCl₂ K (u, x) := h
    rw [congrFun (partialCl₂_slice_eq_bot_of_notMem_dom₁ hu) x] at h'
    exact absurd h' (lt_irrefl ⊥)
  · exact bot_lt_iff_ne_bot.2 ((properConvex_partialCl₂_slice hK hne h).ne_bot x)

/-- Let $X$ be a finite-dimensional real normed space and let $K$ be concave-convex with
$\operatorname{dom}_2 K$ nonempty. Then $\operatorname{dom}_1(\operatorname{cl}_2 K) =
\operatorname{dom}_1 K$. -/
theorem dom₁_partialCl₂ (hK : ConcaveConvexFn K) (hne : (dom₂ K).Nonempty) :
    dom₁ (partialCl₂ K) = dom₁ K := by
  ext u
  constructor
  · intro hu
    have h : u ∈ concaveDom fun u => partialCl₂ K (u, 0) := hu 0
    rwa [concaveDom_partialCl₂_slice hK hne (0 : X)] at h
  · intro hu x
    have h : u ∈ concaveDom fun u => partialCl₂ K (u, x) := by
      rw [concaveDom_partialCl₂_slice hK hne x]; exact hu
    exact h

/-- Let $X$ be a finite-dimensional real normed space and let $K$ be concave-convex with
$\operatorname{dom}_2 K$ nonempty. For $u \in \operatorname{dom}_1 K$, the effective domain of
$(\operatorname{cl}_2 K)(u, \cdot)$ lies in the closure of the effective domain of
$K(u, \cdot)$. -/
theorem convexDom_partialCl₂_slice_subset_closure (hK : ConcaveConvexFn K) (hne : (dom₂ K).Nonempty)
    (hu : u ∈ dom₁ K) :
    convexDom (fun x => partialCl₂ K (u, x)) ⊆ closure (convexDom fun x => K (u, x)) := by
  rw [partialCl₂_slice,
      (hK.convex_snd u).convexCl_eq_lscHull (properConvex_slice_of_mem_dom₁ hne hu)]
  exact convexDom_lscHull_subset_closure_convexDom _

end DomainsCl₂FD

section DomainsCl₁

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [AddCommGroup X] [Module ℝ X]
  {K : U × X → EReal} {x : X}

omit [NormedSpace ℝ U] [AddCommGroup X] [Module ℝ X] in
/-- Let $U$ be a normed group. If $x \notin \operatorname{dom}_2 K$, then
$(\operatorname{cl}_1 K)(u, x) = +\infty$ for every $u$: the slice $K(\cdot, x)$ takes the value
$+\infty$ somewhere, so its concave closure is the constant $+\infty$. This is the mirror of
`ConvexAnalysis.partialCl₂_slice_eq_bot_of_notMem_dom₁`. -/
theorem partialCl₁_slice_eq_top_of_notMem_dom₂ (hx : x ∉ dom₂ K) :
    (fun u => partialCl₁ K (u, x)) = fun _ => (⊤ : EReal) := by
  have h := partialCl₂_slice_eq_bot_of_notMem_dom₁ (K := saddleSwap K) (u := x)
    (by rwa [dom₁_saddleSwap])
  funext u
  have h' : partialCl₂ (saddleSwap K) (x, u) = ⊥ := congrFun h u
  rw [congrFun (partialCl₂_saddleSwap K) (x, u)] at h'
  change -(partialCl₁ K (u, x)) = ⊥ at h'
  simpa using congrArg (fun z : EReal => -z) h'

omit [NormedSpace ℝ U] [AddCommGroup X] [Module ℝ X] in
/-- The partial closure $\operatorname{cl}_1 K$ has a larger first effective domain:
$\operatorname{dom}_1 K \subseteq \operatorname{dom}_1(\operatorname{cl}_1 K)$, because
$K \le \operatorname{cl}_1 K$. -/
theorem dom₁_subset_dom₁_partialCl₁ (K : U × X → EReal) : dom₁ K ⊆ dom₁ (partialCl₁ K) :=
  fun _ hu x => lt_of_lt_of_le (hu x) (le_partialCl₁ K (_, x))

omit [NormedSpace ℝ U] [AddCommGroup X] [Module ℝ X] in
/-- For every $x$, the slice $u \mapsto (\operatorname{cl}_2 \tilde K)(x, u)$ of the swapped
function $\tilde K(x, u) = -K(u, x)$ is $u \mapsto -(\operatorname{cl}_1 K)(u, x)$.

The statements about $\operatorname{cl}_1$ below are derived through this identity from the
statements about $\operatorname{cl}_2$ for the swapped function. -/
theorem partialCl₂_saddleSwap_slice (K : U × X → EReal) (x : X) :
    (fun u => partialCl₂ (saddleSwap K) (x, u)) = fun u => -(partialCl₁ K (u, x)) :=
  funext fun u => congrFun (partialCl₂_saddleSwap K) (x, u)

variable [FiniteDimensional ℝ U]

/-- Let $U$ be a finite-dimensional real normed space and let $K$ be concave-convex with
$\operatorname{dom}_1 K$ nonempty. For $x \in \operatorname{dom}_2 K$, the slice
$(\operatorname{cl}_1 K)(\cdot, x)$ is a proper concave function. This is the mirror of
`ConvexAnalysis.properConvex_partialCl₂_slice`. -/
theorem properConcave_partialCl₁_slice (hK : ConcaveConvexFn K) (hne : (dom₁ K).Nonempty)
    (hx : x ∈ dom₂ K) : ProperConcave fun u => partialCl₁ K (u, x) := by
  have h := properConvex_partialCl₂_slice hK.saddleSwap
    (by rwa [dom₂_saddleSwap]) (u := x) (by rwa [dom₁_saddleSwap])
  rw [partialCl₂_saddleSwap_slice] at h
  exact properConcave_iff_properConvex_neg.2 h

/-- Let $U$ be a finite-dimensional real normed space and let $K$ be concave-convex with
$\operatorname{dom}_1 K$ nonempty. For every $u$, the effective domain of the convex slice
$(\operatorname{cl}_1 K)(u, \cdot)$ is exactly $\operatorname{dom}_2 K$. -/
theorem convexDom_partialCl₁_slice (hK : ConcaveConvexFn K) (hne : (dom₁ K).Nonempty) (u : U) :
    convexDom (fun x => partialCl₁ K (u, x)) = dom₂ K := by
  have h := concaveDom_partialCl₂_slice hK.saddleSwap
    (by rwa [dom₂_saddleSwap]) u
  rw [dom₁_saddleSwap] at h
  rw [← h]
  ext x
  change partialCl₁ K (u, x) < ⊤ ↔ ⊥ < partialCl₂ (saddleSwap K) (x, u)
  rw [congrFun (partialCl₂_saddleSwap K) (x, u)]
  change partialCl₁ K (u, x) < ⊤ ↔ ⊥ < -(partialCl₁ K (u, x))
  rw [← EReal.neg_top, EReal.neg_lt_neg_iff]

/-- Let $U$ be a finite-dimensional real normed space and let $K$ be concave-convex with
$\operatorname{dom}_1 K$ nonempty. Then $\operatorname{dom}_2(\operatorname{cl}_1 K) =
\operatorname{dom}_2 K$. -/
theorem dom₂_partialCl₁ (hK : ConcaveConvexFn K) (hne : (dom₁ K).Nonempty) :
    dom₂ (partialCl₁ K) = dom₂ K := by
  have h := dom₁_partialCl₂ hK.saddleSwap (by rwa [dom₂_saddleSwap])
  rw [partialCl₂_saddleSwap, dom₁_saddleSwap, dom₁_saddleSwap] at h
  exact h

/-- Let $U$ be a finite-dimensional real normed space and let $K$ be concave-convex with
$\operatorname{dom}_1 K$ nonempty. For $x \in \operatorname{dom}_2 K$, the effective domain of
$(\operatorname{cl}_1 K)(\cdot, x)$ lies in the closure of the effective domain of
$K(\cdot, x)$. -/
theorem concaveDom_partialCl₁_slice_subset_closure (hK : ConcaveConvexFn K)
    (hne : (dom₁ K).Nonempty) (hx : x ∈ dom₂ K) :
    concaveDom (fun u => partialCl₁ K (u, x)) ⊆ closure (concaveDom fun u => K (u, x)) := by
  have h := convexDom_partialCl₂_slice_subset_closure hK.saddleSwap
    (by rwa [dom₂_saddleSwap]) (u := x) (by rwa [dom₁_saddleSwap])
  have e1 : convexDom (fun u => partialCl₂ (saddleSwap K) (x, u))
      = concaveDom fun u => partialCl₁ K (u, x) := by
    ext u
    change partialCl₂ (saddleSwap K) (x, u) < ⊤ ↔ ⊥ < partialCl₁ K (u, x)
    rw [congrFun (partialCl₂_saddleSwap K) (x, u)]
    change -(partialCl₁ K (u, x)) < ⊤ ↔ ⊥ < partialCl₁ K (u, x)
    rw [← EReal.neg_bot, EReal.neg_lt_neg_iff]
  have e2 : convexDom (fun u => saddleSwap K (x, u)) = concaveDom fun u => K (u, x) :=
    (concaveDom_eq_convexDom_neg _).symm
  rw [e1, e2] at h
  exact h

end DomainsCl₁

/-! ### Proper saddle-functions and their effective domain -/

section ProperConvex

variable {U X : Type*} {K : U × X → EReal}

/-- The **effective domain** of a function $K \colon U \times X \to [-\infty, +\infty]$ is the
product
$$\operatorname{dom} K = \operatorname{dom}_1 K \times \operatorname{dom}_2 K,$$
where $\operatorname{dom}_1 K = \{u \mid K(u, x) > -\infty \text{ for all } x\}$ and
$\operatorname{dom}_2 K = \{x \mid K(u, x) < +\infty \text{ for all } u\}$. The function $K$ is
finite on $\operatorname{dom} K$.

This is the effective domain of a saddle-function in §34 of [rockafellar1970convex]. -/
def domSaddle (K : U × X → EReal) : Set (U × X) := dom₁ K ×ˢ dom₂ K

/-- A pair $p$ lies in $\operatorname{dom} K$ if and only if $p_1 \in \operatorname{dom}_1 K$ and
$p_2 \in \operatorname{dom}_2 K$. -/
@[simp] theorem mem_domSaddle {p : U × X} : p ∈ domSaddle K ↔ p.1 ∈ dom₁ K ∧ p.2 ∈ dom₂ K :=
  Iff.rfl

/-- A function $K \colon U \times X \to [-\infty, +\infty]$ is **proper** if both
$\operatorname{dom}_1 K$ and $\operatorname{dom}_2 K$ are nonempty, that is, if its effective
domain $\operatorname{dom} K$ is nonempty
(`ConvexAnalysis.properSaddleFn_iff_domSaddle_nonempty`).

This is the properness of a saddle-function in §34 of [rockafellar1970convex]. -/
structure ProperSaddleFn (K : U × X → EReal) : Prop where
  /-- The set $\operatorname{dom}_1 K$ is nonempty. -/
  dom₁_nonempty : (dom₁ K).Nonempty
  /-- The set $\operatorname{dom}_2 K$ is nonempty. -/
  dom₂_nonempty : (dom₂ K).Nonempty

/-- The effective domain of a proper $K$ is nonempty. -/
theorem ProperSaddleFn.domSaddle_nonempty (hp : ProperSaddleFn K) : (domSaddle K).Nonempty := by
  obtain ⟨u, hu⟩ := hp.dom₁_nonempty
  obtain ⟨x, hx⟩ := hp.dom₂_nonempty
  exact ⟨(u, x), hu, hx⟩

/-- $K$ is proper if and only if its effective domain $\operatorname{dom} K$ is nonempty. -/
theorem properSaddleFn_iff_domSaddle_nonempty :
    ProperSaddleFn K ↔ (domSaddle K).Nonempty :=
  ⟨ProperSaddleFn.domSaddle_nonempty, fun ⟨p, hp⟩ => ⟨⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩⟩⟩

/-- The swapped function $(x, u) \mapsto -K(u, x)$ of a proper $K$ is proper. -/
theorem ProperSaddleFn.saddleSwap (hp : ProperSaddleFn K) :
    ProperSaddleFn (ConvexAnalysis.saddleSwap K) :=
  ⟨by rw [dom₁_saddleSwap]; exact hp.dom₂_nonempty,
    by rw [dom₂_saddleSwap]; exact hp.dom₁_nonempty⟩

/-- If $p \in \operatorname{dom} K$, then $K(p) < +\infty$. -/
theorem lt_top_of_mem_domSaddle {p : U × X} (hp : p ∈ domSaddle K) : K p < ⊤ := hp.2 p.1

/-- If $p \in \operatorname{dom} K$, then $K(p) > -\infty$. -/
theorem bot_lt_of_mem_domSaddle {p : U × X} (hp : p ∈ domSaddle K) : ⊥ < K p := hp.1 p.2

end ProperConvex

section ProperRelint

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : U × X → EReal}

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- Let $U$ and $X$ be real normed spaces. Then $\operatorname{ri}(\operatorname{dom} K) =
\operatorname{ri}(\operatorname{dom}_1 K) \times \operatorname{ri}(\operatorname{dom}_2 K)$. -/
theorem relint_domSaddle (K : U × X → EReal) :
    ri (domSaddle K) = ri (dom₁ K) ×ˢ ri (dom₂ K) :=
  intrinsicInterior_prod_eq _ _

omit [FiniteDimensional ℝ X] in
/-- Let $U$ be a finite-dimensional real normed space. If $K$ is concave-convex and proper, then
$\operatorname{ri}(\operatorname{dom}_1 K)$ is nonempty. -/
theorem ProperSaddleFn.relint_dom₁_nonempty (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) :
    (ri (dom₁ K)).Nonempty :=
  Convex.relint_nonempty hK.convex_dom₁ hp.dom₁_nonempty

omit [FiniteDimensional ℝ U] in
/-- Let $X$ be a finite-dimensional real normed space. If $K$ is concave-convex and proper, then
$\operatorname{ri}(\operatorname{dom}_2 K)$ is nonempty. -/
theorem ProperSaddleFn.relint_dom₂_nonempty (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) :
    (ri (dom₂ K)).Nonempty :=
  Convex.relint_nonempty hK.convex_dom₂ hp.dom₂_nonempty

end ProperRelint

/-! ### The partial closures are again concave-convex, with no pairing to choose -/

section CorFiniteDim

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {K : U × X → EReal}

/-- Let $U$ and $X$ be real normed spaces. If $K$ is concave-convex, then $\operatorname{cl}_2 K$ is
concave-convex.

The proof uses the continuous dual of $X$ as a compatible pairing, so no pairing appears in the
statement. -/
theorem ConcaveConvexFn.partialCl₂ (hK : ConcaveConvexFn K) :
    ConcaveConvexFn (ConvexAnalysis.partialCl₂ K) :=
  concaveConvexFn_partialCl₂ (X := StrongDual ℝ X) (topDualPairing ℝ X) hK

/-- Let $U$ and $X$ be real normed spaces. If $K$ is concave-convex, then $\operatorname{cl}_1 K$ is
concave-convex. -/
theorem ConcaveConvexFn.partialCl₁ (hK : ConcaveConvexFn K) :
    ConcaveConvexFn (ConvexAnalysis.partialCl₁ K) :=
  concaveConvexFn_partialCl₁ (V := StrongDual ℝ U) (topDualPairing ℝ U).flip hK

end CorFiniteDim

/-!
### Effective domains and the relative-interior clauses

Unless a statement says otherwise, $U$ and $X$ are finite-dimensional real normed spaces in this
section.
-/

section DomainsRelint

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K L : U × X → EReal}

/-- Let $K$ be a closed proper concave-convex function. Then
$\operatorname{dom}_2(\operatorname{cl}_2 K) = \operatorname{dom}_2 K$.

The equation $\operatorname{dom}_1(\operatorname{cl}_2 K) = \operatorname{dom}_1 K$ needs no
closedness; it is `ConvexAnalysis.dom₁_partialCl₂`. -/
theorem ClosedSaddleFn.dom₂_partialCl₂ (hcl : ClosedSaddleFn K) (hK : ConcaveConvexFn K)
    (hp : ProperSaddleFn K) : dom₂ (partialCl₂ K) = dom₂ K := by
  have hne₁ : (dom₁ (partialCl₂ K)).Nonempty := by
    rw [dom₁_partialCl₂ hK hp.dom₂_nonempty]; exact hp.dom₁_nonempty
  have h1 : dom₂ (partialCl₁ (partialCl₂ K)) = dom₂ (partialCl₂ K) :=
    dom₂_partialCl₁ hK.partialCl₂ hne₁
  rw [hcl.1, dom₂_partialCl₁ hK hp.dom₁_nonempty] at h1
  exact h1.symm

/-- Let $K$ be a closed proper concave-convex function. Then
$\operatorname{dom}_1(\operatorname{cl}_1 K) = \operatorname{dom}_1 K$. -/
theorem ClosedSaddleFn.dom₁_partialCl₁ (hcl : ClosedSaddleFn K) (hK : ConcaveConvexFn K)
    (hp : ProperSaddleFn K) : dom₁ (partialCl₁ K) = dom₁ K := by
  have hne₂ : (dom₂ (partialCl₁ K)).Nonempty := by
    rw [dom₂_partialCl₁ hK hp.dom₁_nonempty]; exact hp.dom₂_nonempty
  have h1 : dom₁ (partialCl₂ (partialCl₁ K)) = dom₁ (partialCl₁ K) :=
    dom₁_partialCl₂ hK.partialCl₁ hne₂
  rw [hcl.2, dom₁_partialCl₂ hK hp.dom₂_nonempty] at h1
  exact h1.symm

omit [NormedSpace ℝ U] [FiniteDimensional ℝ U] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- Let $U$ and $X$ be normed groups. If $(\operatorname{cl}_1 K)(p) = (\operatorname{cl}_2 K)(p)$,
then $K(p) = (\operatorname{cl}_2 K)(p)$, because $\operatorname{cl}_2 K \le K \le
\operatorname{cl}_1 K$. -/
theorem eq_partialCl₂_of_partialCl₁_eq {p : U × X} (h : partialCl₁ K p = partialCl₂ K p) :
    K p = partialCl₂ K p := by
  refine le_antisymm ?_ (partialCl₂_le K p)
  rw [← h]
  exact le_partialCl₁ K p

/-- Let $K$ be a closed proper concave-convex function. For $u \in
\operatorname{ri}(\operatorname{dom}_1 K)$ and every $x$,
$$(\operatorname{cl}_1 K)(u, x) = (\operatorname{cl}_2 K)(u, x).$$

Closedness gives $\operatorname{cl}_1 K = \operatorname{cl}_1 \operatorname{cl}_2 K$. The
concave slice $(\operatorname{cl}_2 K)(\cdot, x)$ has the effective domain
$\operatorname{dom}_1 K$, and a concave function agrees with its closure on the relative
interior of its effective domain. -/
theorem ClosedSaddleFn.partialCl₁_eq_partialCl₂_of_mem_relint_dom₁ (hcl : ClosedSaddleFn K)
    (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) {u : U} (hu : u ∈ ri (dom₁ K)) (x : X) :
    partialCl₁ K (u, x) = partialCl₂ K (u, x) := by
  have hslice : ConcaveFn fun u => partialCl₂ K (u, x) := hK.partialCl₂.concave_fst x
  have hdom : concaveDom (fun u => partialCl₂ K (u, x)) = dom₁ K :=
    concaveDom_partialCl₂_slice hK hp.dom₂_nonempty x
  have h := hslice.concaveCl_eq_of_mem_relint_concaveDom (x := u) (by rw [hdom]; exact hu)
  calc partialCl₁ K (u, x) = partialCl₁ (partialCl₂ K) (u, x) := by rw [hcl.1]
    _ = concaveCl (fun u => partialCl₂ K (u, x)) u := congrFun (partialCl₁_slice _ x) u
    _ = partialCl₂ K (u, x) := h

/-- Let $K$ be a closed proper concave-convex function. For $x \in
\operatorname{ri}(\operatorname{dom}_2 K)$ and every $u$, $(\operatorname{cl}_1 K)(u, x) =
(\operatorname{cl}_2 K)(u, x)$. The proof applies
`ConvexAnalysis.ClosedSaddleFn.partialCl₁_eq_partialCl₂_of_mem_relint_dom₁` to the swapped
function. -/
theorem ClosedSaddleFn.partialCl₁_eq_partialCl₂_of_mem_relint_dom₂ (hcl : ClosedSaddleFn K)
    (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) {x : X} (hx : x ∈ ri (dom₂ K)) (u : U) :
    partialCl₁ K (u, x) = partialCl₂ K (u, x) := by
  have h := (closedSaddleFn_saddleSwap_iff.2 hcl).partialCl₁_eq_partialCl₂_of_mem_relint_dom₁
    hK.saddleSwap hp.saddleSwap (by rwa [dom₁_saddleSwap]) u
  rw [congrFun (partialCl₁_saddleSwap K) (x, u), congrFun (partialCl₂_saddleSwap K) (x, u)] at h
  change -(partialCl₂ K (u, x)) = -(partialCl₁ K (u, x)) at h
  simpa using (congrArg (fun z : EReal => -z) h).symm

/-- Let $K$ be a closed proper concave-convex function. For $u \in
\operatorname{ri}(\operatorname{dom}_1 K)$ and every $x$,
$K(u, x) = (\operatorname{cl}_2 K)(u, x)$. Since equivalent functions have the same
$\operatorname{cl}_2$, all closed members of the equivalence class of $K$ agree there. -/
theorem ClosedSaddleFn.eq_partialCl₂_of_mem_relint_dom₁ (hcl : ClosedSaddleFn K)
    (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) {u : U} (hu : u ∈ ri (dom₁ K)) (x : X) :
    K (u, x) = partialCl₂ K (u, x) :=
  eq_partialCl₂_of_partialCl₁_eq (hcl.partialCl₁_eq_partialCl₂_of_mem_relint_dom₁ hK hp hu x)

/-- Let $K$ be a closed proper concave-convex function. For $x \in
\operatorname{ri}(\operatorname{dom}_2 K)$ and every $u$,
$K(u, x) = (\operatorname{cl}_2 K)(u, x)$. -/
theorem ClosedSaddleFn.eq_partialCl₂_of_mem_relint_dom₂ (hcl : ClosedSaddleFn K)
    (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) {x : X} (hx : x ∈ ri (dom₂ K)) (u : U) :
    K (u, x) = partialCl₂ K (u, x) :=
  eq_partialCl₂_of_partialCl₁_eq (hcl.partialCl₁_eq_partialCl₂_of_mem_relint_dom₂ hK hp hx u)

/-! ### Equivalent saddle-functions: shared domains, agreement on relative interiors -/

omit [FiniteDimensional ℝ U] in
/-- Let $X$ be a finite-dimensional real normed space and let $K$ and $L$ be equivalent proper
concave-convex functions. Then $\operatorname{dom}_1 K = \operatorname{dom}_1 L$. No closedness
is needed, because $\operatorname{dom}_1 K = \operatorname{dom}_1(\operatorname{cl}_2 K)$. -/
theorem SaddleEquiv.dom₁_eq (h : SaddleEquiv K L) (hK : ConcaveConvexFn K)
    (hpK : ProperSaddleFn K) (hL : ConcaveConvexFn L) (hpL : ProperSaddleFn L) :
    dom₁ K = dom₁ L := by
  rw [← dom₁_partialCl₂ hK hpK.dom₂_nonempty, ← dom₁_partialCl₂ hL hpL.dom₂_nonempty, h.2]

omit [FiniteDimensional ℝ X] in
/-- Let $U$ be a finite-dimensional real normed space and let $K$ and $L$ be equivalent proper
concave-convex functions. Then $\operatorname{dom}_2 K = \operatorname{dom}_2 L$. -/
theorem SaddleEquiv.dom₂_eq (h : SaddleEquiv K L) (hK : ConcaveConvexFn K)
    (hpK : ProperSaddleFn K) (hL : ConcaveConvexFn L) (hpL : ProperSaddleFn L) :
    dom₂ K = dom₂ L := by
  rw [← dom₂_partialCl₁ hK hpK.dom₁_nonempty, ← dom₂_partialCl₁ hL hpL.dom₁_nonempty, h.1]

/-- Let $K$ and $L$ be equivalent proper concave-convex functions. Then
$\operatorname{dom} K = \operatorname{dom} L$. -/
theorem SaddleEquiv.domSaddle_eq (h : SaddleEquiv K L) (hK : ConcaveConvexFn K)
    (hpK : ProperSaddleFn K) (hL : ConcaveConvexFn L) (hpL : ProperSaddleFn L) :
    domSaddle K = domSaddle L := by
  rw [domSaddle, domSaddle, h.dom₁_eq hK hpK hL hpL, h.dom₂_eq hK hpK hL hpL]

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, and let
$K, L \colon U \times X \to [-\infty, +\infty]$ be closed proper concave-convex functions that
are equivalent. Then for every $u \in \operatorname{ri}(\operatorname{dom}_1 K)$ and every
$x \in X$,
$$K(u, x) = L(u, x).$$

This is the second assertion of Corollary 34.2.1 of [rockafellar1970convex], for the first
variable. Both functions agree with $\operatorname{cl}_2 K = \operatorname{cl}_2 L$ there
(`ConvexAnalysis.ClosedSaddleFn.eq_partialCl₂_of_mem_relint_dom₁`). -/
theorem SaddleEquiv.eq_of_mem_relint_dom₁ (h : SaddleEquiv K L) (hclK : ClosedSaddleFn K)
    (hK : ConcaveConvexFn K) (hpK : ProperSaddleFn K) (hclL : ClosedSaddleFn L)
    (hL : ConcaveConvexFn L) (hpL : ProperSaddleFn L) {u : U} (hu : u ∈ ri (dom₁ K)) (x : X) :
    K (u, x) = L (u, x) := by
  have hu' : u ∈ ri (dom₁ L) := by rwa [← h.dom₁_eq hK hpK hL hpL]
  rw [hclK.eq_partialCl₂_of_mem_relint_dom₁ hK hpK hu x,
    hclL.eq_partialCl₂_of_mem_relint_dom₁ hL hpL hu' x, h.2]

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, and let
$K, L \colon U \times X \to [-\infty, +\infty]$ be closed proper concave-convex functions that
are equivalent. Then for every $x \in \operatorname{ri}(\operatorname{dom}_2 K)$ and every
$u \in U$,
$$K(u, x) = L(u, x).$$

This is the second assertion of Corollary 34.2.1 of [rockafellar1970convex], for the second
variable. -/
theorem SaddleEquiv.eq_of_mem_relint_dom₂ (h : SaddleEquiv K L) (hclK : ClosedSaddleFn K)
    (hK : ConcaveConvexFn K) (hpK : ProperSaddleFn K) (hclL : ClosedSaddleFn L)
    (hL : ConcaveConvexFn L) (hpL : ProperSaddleFn L) {x : X} (hx : x ∈ ri (dom₂ K)) (u : U) :
    K (u, x) = L (u, x) := by
  have hx' : x ∈ ri (dom₂ L) := by rwa [← h.dom₂_eq hK hpK hL hpL]
  rw [hclK.eq_partialCl₂_of_mem_relint_dom₂ hK hpK hx u,
    hclL.eq_partialCl₂_of_mem_relint_dom₂ hL hpL hx' u, h.2]

end DomainsRelint

/-! ### Lower and upper closed representatives -/

section ClosedRepresentatives

variable {U X : Type*} [TopologicalSpace U] [AddCommGroup U] [IsTopologicalAddGroup U]
  [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] {K L : U × X → EReal}

omit [AddCommGroup U] [IsTopologicalAddGroup U] in
/-- A lower closed function ($\operatorname{cl}_2 \operatorname{cl}_1 K = K$) is closed. -/
theorem LowerClosedFn.closedSaddleFn (h : LowerClosedFn K) : ClosedSaddleFn K := by
  have h' : partialCl₂ (partialCl₁ K) = K := h
  have hc : partialCl₂ K = K := h.partialClosed₂
  exact ⟨by rw [hc], by rw [h', hc]⟩

omit [AddCommGroup X] [IsTopologicalAddGroup X] in
/-- An upper closed function ($\operatorname{cl}_1 \operatorname{cl}_2 K = K$) is closed. -/
theorem UpperClosedFn.closedSaddleFn (h : UpperClosedFn K) : ClosedSaddleFn K := by
  have h' : partialCl₁ (partialCl₂ K) = K := h
  have hc : partialCl₁ K = K := h.partialClosed₁
  exact ⟨by rw [h', hc], by rw [hc]⟩

omit [AddCommGroup U] [IsTopologicalAddGroup U] [AddCommGroup X] [IsTopologicalAddGroup X] in
/-- If $K$ is closed, then $\operatorname{cl}_2 K$ is lower closed. It is the least member of the
equivalence class of $K$. -/
theorem ClosedSaddleFn.lowerClosedFn_partialCl₂ (hcl : ClosedSaddleFn K) :
    LowerClosedFn (partialCl₂ K) := by
  change partialCl₂ (partialCl₁ (partialCl₂ K)) = partialCl₂ K
  rw [hcl.1, hcl.2]

omit [AddCommGroup U] [IsTopologicalAddGroup U] [AddCommGroup X] [IsTopologicalAddGroup X] in
/-- If $K$ is closed, then $\operatorname{cl}_1 K$ is upper closed. It is the greatest member of the
equivalence class of $K$. -/
theorem ClosedSaddleFn.upperClosedFn_partialCl₁ (hcl : ClosedSaddleFn K) :
    UpperClosedFn (partialCl₁ K) := by
  change partialCl₁ (partialCl₂ (partialCl₁ K)) = partialCl₁ K
  rw [hcl.2, hcl.1]

omit [AddCommGroup U] [IsTopologicalAddGroup U] in
/-- If $L$ is equivalent to $K$ and lower closed, then $L = \operatorname{cl}_2 K$. So an
equivalence class has at most one lower closed member. -/
theorem SaddleEquiv.eq_partialCl₂_of_lowerClosedFn (h : SaddleEquiv K L)
    (hL : LowerClosedFn L) : L = partialCl₂ K := by
  have hc : partialCl₂ L = L := hL.partialClosed₂
  rw [← hc, ← h.2]

omit [AddCommGroup X] [IsTopologicalAddGroup X] in
/-- If $L$ is equivalent to $K$ and upper closed, then $L = \operatorname{cl}_1 K$. So an
equivalence class has at most one upper closed member. -/
theorem SaddleEquiv.eq_partialCl₁_of_upperClosedFn (h : SaddleEquiv K L)
    (hL : UpperClosedFn L) : L = partialCl₁ K := by
  have hc : partialCl₁ L = L := hL.partialClosed₁
  rw [← hc, ← h.1]

end ClosedRepresentatives

/-! ### The improper closed saddle-functions -/

section Improper

variable {U X : Type*} [NormedAddCommGroup U] [NormedAddCommGroup X] {K : U × X → EReal}

/-- Let $U$ and $X$ be normed groups. A closed function $K$ with
$\operatorname{dom}_1 K = \emptyset$ is the constant $-\infty$. -/
theorem ClosedSaddleFn.eq_const_bot_of_dom₁_eq_empty (hcl : ClosedSaddleFn K)
    (h : dom₁ K = ∅) : K = fun _ => (⊥ : EReal) := by
  have h2 : partialCl₂ K = fun _ => (⊥ : EReal) := by
    funext p
    have hu : p.1 ∉ dom₁ K := by rw [h]; exact Set.notMem_empty _
    exact congrFun (partialCl₂_slice_eq_bot_of_notMem_dom₁ hu) p.2
  have h1 : partialCl₁ K = fun _ => (⊥ : EReal) := by
    rw [← hcl.1, h2]
    funext p
    exact (congrFun (partialCl₁_slice (fun _ : U × X => (⊥ : EReal)) p.2) p.1).trans
      (congrFun concaveCl_const_bot p.1)
  funext p
  refine le_antisymm ?_ bot_le
  rw [← congrFun h1 p]
  exact le_partialCl₁ K p

/-- Let $U$ and $X$ be normed groups. A closed function $K$ with
$\operatorname{dom}_2 K = \emptyset$ is the constant $+\infty$. -/
theorem ClosedSaddleFn.eq_const_top_of_dom₂_eq_empty (hcl : ClosedSaddleFn K)
    (h : dom₂ K = ∅) : K = fun _ => (⊤ : EReal) := by
  have hs := (closedSaddleFn_saddleSwap_iff.2 hcl).eq_const_bot_of_dom₁_eq_empty
    (by rwa [dom₁_saddleSwap])
  funext p
  have hp : saddleSwap K (p.2, p.1) = ⊥ := congrFun hs (p.2, p.1)
  change -(K (p.1, p.2)) = ⊥ at hp
  simpa using congrArg (fun z : EReal => -z) hp

/-- Let $U$ and $X$ be normed groups. A closed function that is not proper is the constant $-\infty$
or the constant $+\infty$. -/
theorem ClosedSaddleFn.eq_const_of_not_properSaddleFn (hcl : ClosedSaddleFn K)
    (hp : ¬ ProperSaddleFn K) : K = (fun _ => (⊥ : EReal)) ∨ K = fun _ => (⊤ : EReal) := by
  by_cases h1 : (dom₁ K).Nonempty
  · by_cases h2 : (dom₂ K).Nonempty
    · exact absurd ⟨h1, h2⟩ hp
    · exact Or.inr (hcl.eq_const_top_of_dom₂_eq_empty (Set.not_nonempty_iff_eq_empty.1 h2))
  · exact Or.inl (hcl.eq_const_bot_of_dom₁_eq_empty (Set.not_nonempty_iff_eq_empty.1 h1))

/-- Let $U$ and $X$ be nonempty normed groups. The constant functions $-\infty$ and $+\infty$ on
$U \times X$ are not equivalent. -/
theorem not_saddleEquiv_const_bot_const_top [Nonempty U] [Nonempty X] :
    ¬ SaddleEquiv (fun _ : U × X => (⊥ : EReal)) (fun _ : U × X => (⊤ : EReal)) := by
  intro h
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨x⟩ := ‹Nonempty X›
  have hbot : partialCl₂ (fun _ : U × X => (⊥ : EReal)) (u, x) = ⊥ :=
    congrFun (convexCl_eq_bot_of_eq_bot (f := fun _ : X => (⊥ : EReal)) (x₀ := x) rfl) x
  have htop : partialCl₂ (fun _ : U × X => (⊤ : EReal)) (u, x) = ⊤ :=
    congrFun (convexCl_const_top (E := X)) x
  rw [h.2, htop] at hbot
  exact absurd hbot.symm (by simp)

end Improper

/-!
### The structure of a closed proper saddle-function

Unless a statement says otherwise, $U$ and $X$ are finite-dimensional real normed spaces in this
section. Throughout, $C = \operatorname{dom}_1 K$ and $D = \operatorname{dom}_2 K$.
-/

section Structure

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : U × X → EReal}

/-- The **convex slice structure** of $K \colon U \times X \to [-\infty, +\infty]$, with
$C = \operatorname{dom}_1 K$ and $D = \operatorname{dom}_2 K$, consists of these properties:

* for $u \in C$, the slice $K(u, \cdot)$ is a proper convex function whose effective domain lies
  in $\operatorname{cl} D$;
* for $u \in \operatorname{ri} C$, the slice $K(u, \cdot)$ is moreover closed, with effective
  domain exactly $D$;
* for $u \notin C$, $K(u, x) = -\infty$ for all $x \in \operatorname{ri} D$;
* for $u \notin \operatorname{cl} C$, $K(u, x) = -\infty$ for all $x \in D$.

These are properties (a)–(c) of Theorem 34.3 of [rockafellar1970convex].

The inclusion of $D$ in the effective domain of $K(u, \cdot)$ holds for every $u$
(`ConvexAnalysis.dom₂_subset_convexDom_slice`), so it is not a field. The source states in (c)
that $K(u, \cdot)$ is improper for $u \notin C$; here this is recorded through the two $-\infty$
clauses, not as a separate property. -/
structure ConvexSliceStructure (K : U × X → EReal) : Prop where
  /-- For $u \in \operatorname{dom}_1 K$, the slice $K(u, \cdot)$ is a proper convex function. -/
  properConvex_slice : ∀ u ∈ dom₁ K, ProperConvex fun x => K (u, x)
  /-- For $u \in \operatorname{ri}(\operatorname{dom}_1 K)$, the slice $K(u, \cdot)$ is a closed
  convex function. -/
  closedConvex_slice : ∀ u ∈ ri (dom₁ K), ClosedConvex fun x => K (u, x)
  /-- For $u \in \operatorname{ri}(\operatorname{dom}_1 K)$, the effective domain of $K(u, \cdot)$
  is $\operatorname{dom}_2 K$. -/
  convexDom_slice : ∀ u ∈ ri (dom₁ K), convexDom (fun x => K (u, x)) = dom₂ K
  /-- For $u \in \operatorname{dom}_1 K$, the effective domain of $K(u, \cdot)$ lies in
  $\operatorname{cl}(\operatorname{dom}_2 K)$. -/
  convexDom_slice_subset_closure : ∀ u ∈ dom₁ K, convexDom (fun x => K (u, x)) ⊆ closure (dom₂ K)
  /-- For $u \notin \operatorname{dom}_1 K$, $K(u, x) = -\infty$ for every $x \in
  \operatorname{ri}(\operatorname{dom}_2 K)$. -/
  eq_bot_of_notMem_dom₁ : ∀ u ∉ dom₁ K, ∀ x ∈ ri (dom₂ K), K (u, x) = ⊥
  /-- For $u \notin \operatorname{cl}(\operatorname{dom}_1 K)$, $K(u, x) = -\infty$ for every
  $x \in \operatorname{dom}_2 K$. -/
  eq_bot_of_notMem_closure_dom₁ : ∀ u ∉ closure (dom₁ K), ∀ x ∈ dom₂ K, K (u, x) = ⊥

/-- The **saddle structure** of $K$: $K$ has the convex slice structure
(`ConvexAnalysis.ConvexSliceStructure`), and so does its swapped function
$(x, u) \mapsto -K(u, x)$.

These are the six properties (a)–(f) of Theorem 34.3 of [rockafellar1970convex]. Properties
(d)–(f) describe the concave slices $K(\cdot, x)$; they are the properties (a)–(c) of the
swapped function. The lemmas `ConvexAnalysis.SaddleStructure.properConcave_slice` to
`ConvexAnalysis.SaddleStructure.eq_top_of_notMem_closure_dom₂` state them in terms of $K$. -/
def SaddleStructure (K : U × X → EReal) : Prop :=
  ConvexSliceStructure K ∧ ConvexSliceStructure (saddleSwap K)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- Let $U$ and $X$ be real normed spaces. If $K$ has the saddle structure, then so does its swapped
function $(x, u) \mapsto -K(u, x)$. -/
theorem SaddleStructure.saddleSwap (hs : SaddleStructure K) :
    SaddleStructure (ConvexAnalysis.saddleSwap K) :=
  ⟨hs.2, by rw [saddleSwap_saddleSwap]; exact hs.1⟩

/-!
### The swapped clauses, read in concave language

These lemmas need only real normed spaces $U$ and $X$.
-/

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- If $K$ has the saddle structure and $x \in \operatorname{dom}_2 K$, then $K(\cdot, x)$ is a
proper concave function. -/
theorem SaddleStructure.properConcave_slice (hs : SaddleStructure K) {x : X} (hx : x ∈ dom₂ K) :
    ProperConcave fun u => K (u, x) :=
  properConcave_iff_properConvex_neg.2 (hs.2.properConvex_slice x (by rwa [dom₁_saddleSwap]))

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- If $K$ has the saddle structure and $x \in \operatorname{ri}(\operatorname{dom}_2 K)$, then
$K(\cdot, x)$ is a closed concave function. -/
theorem SaddleStructure.closedConcave_slice (hs : SaddleStructure K) {x : X}
    (hx : x ∈ ri (dom₂ K)) : ClosedConcave fun u => K (u, x) :=
  closedConcave_iff_closedConvex_neg.2 (hs.2.closedConvex_slice x (by rwa [dom₁_saddleSwap]))

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- If $K$ has the saddle structure and $x \in \operatorname{ri}(\operatorname{dom}_2 K)$, then the
effective domain of $K(\cdot, x)$ is $\operatorname{dom}_1 K$. -/
theorem SaddleStructure.concaveDom_slice (hs : SaddleStructure K) {x : X}
    (hx : x ∈ ri (dom₂ K)) : concaveDom (fun u => K (u, x)) = dom₁ K := by
  have h := hs.2.convexDom_slice x (by rwa [dom₁_saddleSwap])
  rw [dom₂_saddleSwap] at h
  rw [concaveDom_eq_convexDom_neg]
  exact h

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- If $K$ has the saddle structure and $x \in \operatorname{dom}_2 K$, then the effective domain of
$K(\cdot, x)$ lies in $\operatorname{cl}(\operatorname{dom}_1 K)$. -/
theorem SaddleStructure.concaveDom_slice_subset_closure (hs : SaddleStructure K) {x : X}
    (hx : x ∈ dom₂ K) : concaveDom (fun u => K (u, x)) ⊆ closure (dom₁ K) := by
  have h := hs.2.convexDom_slice_subset_closure x (by rwa [dom₁_saddleSwap])
  rw [dom₂_saddleSwap] at h
  rw [concaveDom_eq_convexDom_neg]
  exact h

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- If $K$ has the saddle structure, $x \notin \operatorname{dom}_2 K$ and $u \in
\operatorname{ri}(\operatorname{dom}_1 K)$, then $K(u, x) = +\infty$. -/
theorem SaddleStructure.eq_top_of_notMem_dom₂ (hs : SaddleStructure K) {x : X}
    (hx : x ∉ dom₂ K) {u : U} (hu : u ∈ ri (dom₁ K)) : K (u, x) = ⊤ := by
  have h := hs.2.eq_bot_of_notMem_dom₁ x (by rwa [dom₁_saddleSwap]) u
    (by rwa [dom₂_saddleSwap])
  change -(K (u, x)) = ⊥ at h
  simpa using congrArg (fun z : EReal => -z) h

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- If $K$ has the saddle structure, $x \notin \operatorname{cl}(\operatorname{dom}_2 K)$ and
$u \in \operatorname{dom}_1 K$, then $K(u, x) = +\infty$. -/
theorem SaddleStructure.eq_top_of_notMem_closure_dom₂ (hs : SaddleStructure K) {x : X}
    (hx : x ∉ closure (dom₂ K)) {u : U} (hu : u ∈ dom₁ K) : K (u, x) = ⊤ := by
  have h := hs.2.eq_bot_of_notMem_closure_dom₁ x (by rwa [dom₁_saddleSwap]) u
    (by rwa [dom₂_saddleSwap])
  change -(K (u, x)) = ⊥ at h
  simpa using congrArg (fun z : EReal => -z) h

/-! ### Necessity: a closed proper saddle-function is structured -/

/-- A closed proper concave-convex function has the convex slice structure. -/
theorem ClosedSaddleFn.convexSliceStructure (hcl : ClosedSaddleFn K) (hK : ConcaveConvexFn K)
    (hp : ProperSaddleFn K) : ConvexSliceStructure K := by
  refine ⟨fun u hu => properConvex_slice_of_mem_dom₁ hp.dom₂_nonempty hu, fun u hu => ?_,
    fun u hu => ?_, fun u hu => ?_, fun u hu x hx => ?_, fun u hu x hx => ?_⟩
  · funext x
    exact (hcl.eq_partialCl₂_of_mem_relint_dom₁ hK hp hu x).symm
  · have hfun : (fun x => K (u, x)) = fun x => partialCl₁ K (u, x) := by
      funext x
      exact (hcl.eq_partialCl₂_of_mem_relint_dom₁ hK hp hu x).trans
        (hcl.partialCl₁_eq_partialCl₂_of_mem_relint_dom₁ hK hp hu x).symm
    rw [hfun, convexDom_partialCl₁_slice hK hp.dom₁_nonempty u]
  · have hMne : (dom₂ (partialCl₁ K)).Nonempty := by
      rw [dom₂_partialCl₁ hK hp.dom₁_nonempty]; exact hp.dom₂_nonempty
    have h := convexDom_partialCl₂_slice_subset_closure hK.partialCl₁ hMne
      (dom₁_subset_dom₁_partialCl₁ K hu)
    rw [convexDom_partialCl₁_slice hK hp.dom₁_nonempty u, hcl.2] at h
    have hsub : convexDom (fun x => K (u, x)) ⊆ convexDom fun x => partialCl₂ K (u, x) :=
      fun x hx => lt_of_le_of_lt (partialCl₂_le K (u, x)) hx
    exact fun x hx => h (hsub hx)
  · rw [hcl.eq_partialCl₂_of_mem_relint_dom₂ hK hp hx u]
    exact congrFun (partialCl₂_slice_eq_bot_of_notMem_dom₁ hu) x
  · have hunotin : u ∉ dom₁ K := fun h => hu (subset_closure h)
    have hMconc : ConcaveFn fun u => partialCl₂ K (u, x) := hK.partialCl₂.concave_fst x
    have hMdom : concaveDom (fun u => partialCl₂ K (u, x)) = dom₁ K :=
      concaveDom_partialCl₂_slice hK hp.dom₂_nonempty x
    have hMbot : partialCl₂ K (u, x) = ⊥ :=
      congrFun (partialCl₂_slice_eq_bot_of_notMem_dom₁ hunotin) x
    have hMproper : ProperConcave fun u => partialCl₂ K (u, x) := by
      refine ⟨?_, fun u' => ?_⟩
      · rw [hMdom]; exact hp.dom₁_nonempty
      · exact (lt_of_le_of_lt (partialCl₂_le K (u', x)) (hx u')).ne
    have h := hMconc.concaveCl_eq_of_notMem_closure_concaveDom hMproper
      (x := u) (by rw [hMdom]; exact hu)
    have h2 : partialCl₁ K (u, x) = ⊥ := by
      rw [← hcl.1, congrFun (partialCl₁_slice (partialCl₂ K) x) u, h, hMbot]
    refine le_antisymm ?_ bot_le
    rw [← h2]
    exact le_partialCl₁ K (u, x)

/-- A closed proper concave-convex function has the saddle structure, that is, all six properties of
Theorem 34.3 of [rockafellar1970convex]. -/
theorem ClosedSaddleFn.saddleStructure (hcl : ClosedSaddleFn K) (hK : ConcaveConvexFn K)
    (hp : ProperSaddleFn K) : SaddleStructure K :=
  ⟨hcl.convexSliceStructure hK hp,
    (closedSaddleFn_saddleSwap_iff.2 hcl).convexSliceStructure hK.saddleSwap
      hp.saddleSwap⟩

/-! ### Sufficiency: a structured saddle-function is closed -/

/-- Let $K$ be a proper concave-convex function with the saddle structure. For every $x$, the
concave slices $(\operatorname{cl}_2 K)(\cdot, x)$ and $K(\cdot, x)$ have the same concave
closure. -/
theorem SaddleStructure.concaveCl_partialCl₂_slice (hs : SaddleStructure K)
    (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) (x : X) :
    concaveCl (fun u => partialCl₂ K (u, x)) = concaveCl fun u => K (u, x) := by
  have hagree : ∀ u ∈ ri (dom₁ K), partialCl₂ K (u, x) = K (u, x) := by
    intro u hu
    exact congrFun (hs.1.closedConvex_slice u hu) x
  by_cases hx : x ∈ dom₂ K
  · have hf : ConcaveFn fun u => partialCl₂ K (u, x) := hK.partialCl₂.concave_fst x
    have hg : ConcaveFn fun u => K (u, x) := hK.concave_fst x
    have hfdom : concaveDom (fun u => partialCl₂ K (u, x)) = dom₁ K :=
      concaveDom_partialCl₂_slice hK hp.dom₂_nonempty x
    have hgdom : ri (concaveDom fun u => K (u, x)) = ri (dom₁ K) :=
      Convex.relint_eq_of_subset_of_subset_closure hK.convex_dom₁ hg.convex_concaveDom
        (dom₁_subset_concaveDom_slice K x) (hs.concaveDom_slice_subset_closure hx)
    refine concaveCl_eq_of_eqOn_relint_concaveDom hf hg (by rw [hfdom, hgdom]) ?_
    intro u hu
    rw [hfdom] at hu
    exact hagree u hu
  · obtain ⟨u₀, hu₀⟩ := hp.relint_dom₁_nonempty hK
    have htop : K (u₀, x) = ⊤ := hs.eq_top_of_notMem_dom₂ hx hu₀
    rw [concaveCl_eq_top_of_eq_top (x₀ := u₀) (g := fun u => partialCl₂ K (u, x))
        ((hagree u₀ hu₀).trans htop),
      concaveCl_eq_top_of_eq_top (x₀ := u₀) (g := fun u => K (u, x)) htop]

/-- Let $K$ be a proper concave-convex function with the saddle structure. Then $\operatorname{cl}_1
\operatorname{cl}_2 K = \operatorname{cl}_1 K$, which is the first equation of closedness. -/
theorem SaddleStructure.partialCl₁_partialCl₂ (hs : SaddleStructure K) (hK : ConcaveConvexFn K)
    (hp : ProperSaddleFn K) : partialCl₁ (partialCl₂ K) = partialCl₁ K := by
  funext p
  calc partialCl₁ (partialCl₂ K) p
      = concaveCl (fun u => partialCl₂ K (u, p.2)) p.1 := rfl
    _ = concaveCl (fun u => K (u, p.2)) p.1 := by
        rw [hs.concaveCl_partialCl₂_slice hK hp p.2]
    _ = partialCl₁ K p := rfl

/-- A proper concave-convex function with the saddle structure is closed. -/
theorem SaddleStructure.closedSaddleFn (hs : SaddleStructure K) (hK : ConcaveConvexFn K)
    (hp : ProperSaddleFn K) : ClosedSaddleFn K := by
  refine ⟨hs.partialCl₁_partialCl₂ hK hp, ?_⟩
  have h := hs.saddleSwap.partialCl₁_partialCl₂ hK.saddleSwap hp.saddleSwap
  rw [partialCl₂_saddleSwap, partialCl₁_saddleSwap, partialCl₁_saddleSwap] at h
  exact saddleSwap_injective h

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, and let
$K \colon U \times X \to [-\infty, +\infty]$ be a proper concave-convex function. Then $K$ is
closed if and only if it has the saddle structure (`ConvexAnalysis.SaddleStructure`): with
$C = \operatorname{dom}_1 K$ and $D = \operatorname{dom}_2 K$,

* (a) for $u \in \operatorname{ri} C$, $K(u, \cdot)$ is a closed proper convex function with
  effective domain $D$;
* (b) for $u \in C$, $K(u, \cdot)$ is a proper convex function whose effective domain lies in
  $\operatorname{cl} D$;
* (c) for $u \notin C$, $K(u, \cdot) = -\infty$ on $\operatorname{ri} D$, and for
  $u \notin \operatorname{cl} C$ also on $D$;
* (d)–(f) the same three properties for the concave slices $K(\cdot, x)$, with $C$ and $D$
  exchanged and $+\infty$ in place of $-\infty$.

This is Theorem 34.3 of [rockafellar1970convex], which is stated in
$\mathbb{R}^m \times \mathbb{R}^n$. The source states (b) for
$u \in C \setminus \operatorname{ri} C$; here (b) is stated for all $u \in C$, which includes
the case $u \in \operatorname{ri} C$ of (a). -/
theorem closedSaddleFn_iff_saddleStructure (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) :
    ClosedSaddleFn K ↔ SaddleStructure K :=
  ⟨fun hcl => hcl.saddleStructure hK hp, fun hs => hs.closedSaddleFn hK hp⟩

end Structure

/-! ### The kernel -/

section Kernel

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K L : U × X → EReal}

/-- The **kernel rectangle** of $K$ is $\operatorname{ri}(\operatorname{dom}_1 K) \times
\operatorname{ri}(\operatorname{dom}_2 K)$, which equals
$\operatorname{ri}(\operatorname{dom} K)$ (`ConvexAnalysis.kernelSet_eq_relint_domSaddle`).

The kernel `ConvexAnalysis.kernel` of $K$ is the restriction of $K$ to this set. -/
def kernelSet (K : U × X → EReal) : Set (U × X) := ri (dom₁ K) ×ˢ ri (dom₂ K)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- The kernel rectangle is $\operatorname{ri}(\operatorname{dom} K)$. -/
theorem kernelSet_eq_relint_domSaddle (K : U × X → EReal) :
    kernelSet K = ri (domSaddle K) := (relint_domSaddle K).symm

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- A pair $p$ lies in the kernel rectangle if and only if $p_1 \in
\operatorname{ri}(\operatorname{dom}_1 K)$ and $p_2 \in \operatorname{ri}(\operatorname{dom}_2
K)$. -/
@[simp] theorem mem_kernelSet {p : U × X} :
    p ∈ kernelSet K ↔ p.1 ∈ ri (dom₁ K) ∧ p.2 ∈ ri (dom₂ K) := Iff.rfl

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- The kernel rectangle lies in the effective domain $\operatorname{dom} K$. -/
theorem kernelSet_subset_domSaddle (K : U × X → EReal) : kernelSet K ⊆ domSaddle K :=
  fun _ hp => ⟨intrinsicInterior_subset hp.1, intrinsicInterior_subset hp.2⟩

/-- The **kernel** of $K \colon U \times X \to [-\infty, +\infty]$ is the restriction of $K$ to
$\operatorname{ri}(\operatorname{dom} K) = \operatorname{ri}(\operatorname{dom}_1 K) \times
\operatorname{ri}(\operatorname{dom}_2 K)$, extended by $+\infty$:
$$(\ker K)(u, x) = \begin{cases} K(u, x) & \text{if } (u, x) \in
  \operatorname{ri}(\operatorname{dom} K), \\ +\infty & \text{otherwise.} \end{cases}$$

In §34 of [rockafellar1970convex] the kernel is a function defined only on
$\operatorname{ri}(\operatorname{dom} K)$. The extension by $+\infty$ loses no information: $K$
is finite on $\operatorname{ri}(\operatorname{dom} K)$, so the kernel takes the value $+\infty$
exactly off this set, and `kernel K = kernel L` holds if and only if the two rectangles are
equal and $K$ and $L$ agree on them (`ConvexAnalysis.kernel_eq_iff`). The definition is
`ConvexAnalysis.convexRestrict` of `ConvexAnalysis.kernelSet K`. -/
noncomputable def kernel (K : U × X → EReal) : U × X → EReal :=
  ConvexAnalysis.convexRestrict (kernelSet K) K

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- On the kernel rectangle, the kernel of $K$ equals $K$. -/
@[simp] theorem kernel_of_mem {p : U × X} (hp : p ∈ kernelSet K) : kernel K p = K p :=
  convexRestrict_of_mem hp

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- Off the kernel rectangle, the kernel of $K$ is $+\infty$. -/
@[simp] theorem kernel_of_notMem {p : U × X} (hp : p ∉ kernelSet K) : kernel K p = ⊤ :=
  convexRestrict_of_notMem hp

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- $K$ is less than $+\infty$ on its kernel rectangle. For this reason the kernel determines its
rectangle. -/
theorem lt_top_of_mem_kernelSet {p : U × X} (hp : p ∈ kernelSet K) : K p < ⊤ :=
  lt_top_of_mem_domSaddle (kernelSet_subset_domSaddle K hp)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- The kernels of $K$ and $L$ are equal if and only if $K$ and $L$ have the same kernel rectangle
and agree on it. -/
theorem kernel_eq_iff :
    kernel K = kernel L ↔ kernelSet K = kernelSet L ∧ Set.EqOn K L (kernelSet K) := by
  constructor
  · intro h
    have hset : kernelSet K = kernelSet L := by
      ext p
      constructor
      · intro hp
        by_contra hq
        have h1 : K p = ⊤ := by rw [← kernel_of_mem hp, h, kernel_of_notMem hq]
        exact absurd h1 (lt_top_of_mem_kernelSet hp).ne
      · intro hp
        by_contra hq
        have h1 : L p = ⊤ := by rw [← kernel_of_mem hp, ← h, kernel_of_notMem hq]
        exact absurd h1 (lt_top_of_mem_kernelSet hp).ne
    refine ⟨hset, fun p hp => ?_⟩
    rw [← kernel_of_mem hp, h, kernel_of_mem (hset ▸ hp)]
  · rintro ⟨hset, heq⟩
    funext p
    by_cases hp : p ∈ kernelSet K
    · rw [kernel_of_mem hp, kernel_of_mem (hset ▸ hp), heq hp]
    · rw [kernel_of_notMem hp, kernel_of_notMem (fun h => hp (hset ▸ h))]

/-- Let $U$ and $X$ be finite-dimensional real normed spaces. If $K$ is a proper concave-convex
function and $K$ and $L$ have the same kernel rectangle, then
$\operatorname{ri}(\operatorname{dom}_1 K) = \operatorname{ri}(\operatorname{dom}_1 L)$ and
$\operatorname{ri}(\operatorname{dom}_2 K) = \operatorname{ri}(\operatorname{dom}_2 L)$. The
factors are determined by the product because both factors for $K$ are nonempty. -/
theorem relint_dom₁_eq_and_relint_dom₂_eq_of_kernelSet_eq (hK : ConcaveConvexFn K)
    (hpK : ProperSaddleFn K) (h : kernelSet K = kernelSet L) :
    ri (dom₁ K) = ri (dom₁ L) ∧ ri (dom₂ K) = ri (dom₂ L) :=
  (Set.prod_eq_prod_iff_of_nonempty
    ((hpK.relint_dom₁_nonempty hK).prod (hpK.relint_dom₂_nonempty hK))).1 h

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- The kernel rectangle of the swapped function $(x, u) \mapsto -K(u, x)$ is
$\operatorname{ri}(\operatorname{dom}_2 K) \times \operatorname{ri}(\operatorname{dom}_1 K)$. -/
theorem kernelSet_saddleSwap (K : U × X → EReal) :
    kernelSet (saddleSwap K) = ri (dom₂ K) ×ˢ ri (dom₁ K) := by
  rw [kernelSet, dom₁_saddleSwap, dom₂_saddleSwap]

/-- Let $U$ and $X$ be finite-dimensional real normed spaces. If $K$ is a proper concave-convex
function and $K$ and $L$ have the same kernel, then their swapped functions
$(x, u) \mapsto -K(u, x)$ and $(x, u) \mapsto -L(u, x)$ have the same kernel. -/
theorem kernel_saddleSwap_eq_of_kernel_eq (hK : ConcaveConvexFn K) (hpK : ProperSaddleFn K)
    (h : kernel K = kernel L) : kernel (saddleSwap K) = kernel (saddleSwap L) := by
  obtain ⟨hset, heq⟩ := kernel_eq_iff.1 h
  obtain ⟨h1, h2⟩ := relint_dom₁_eq_and_relint_dom₂_eq_of_kernelSet_eq hK hpK hset
  refine kernel_eq_iff.2 ⟨?_, fun q hq => ?_⟩
  · rw [kernelSet_saddleSwap, kernelSet_saddleSwap, h1, h2]
  · rw [kernelSet_saddleSwap] at hq
    have hmem : (q.2, q.1) ∈ kernelSet K := ⟨hq.2, hq.1⟩
    change -(K (q.2, q.1)) = -(L (q.2, q.1))
    rw [heq hmem]

end Kernel

/-!
### Equivalence is equality of kernels

In this section $U$ and $X$ are finite-dimensional real normed spaces.
-/

section KernelEquiv

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K L : U × X → EReal}

/-- Two equivalent closed proper concave-convex functions have the same kernel: they have the same
effective domains, and they agree over the relative interiors. -/
theorem SaddleEquiv.kernel_eq (h : SaddleEquiv K L) (hclK : ClosedSaddleFn K)
    (hK : ConcaveConvexFn K) (hpK : ProperSaddleFn K) (hclL : ClosedSaddleFn L)
    (hL : ConcaveConvexFn L) (hpL : ProperSaddleFn L) : kernel K = kernel L := by
  refine kernel_eq_iff.2 ⟨?_, fun p hp => ?_⟩
  · rw [kernelSet, kernelSet, h.dom₁_eq hK hpK hL hpL, h.dom₂_eq hK hpK hL hpL]
  · exact h.eq_of_mem_relint_dom₁ hclK hK hpK hclL hL hpL hp.1 p.2

/-- Let $K$ and $L$ be closed proper concave-convex functions with the same kernel. For $u \in
\operatorname{ri}(\operatorname{dom}_1 K)$, the slices $K(u, \cdot)$ and $L(u, \cdot)$ are
equal.

A closed convex function is determined by its values on the relative interior of its effective
domain (`ConvexAnalysis.convexCl_eq_of_eqOn_relint_convexDom`). -/
theorem slice_eq_of_kernel_eq (hclK : ClosedSaddleFn K) (hK : ConcaveConvexFn K)
    (hpK : ProperSaddleFn K) (hclL : ClosedSaddleFn L) (hL : ConcaveConvexFn L)
    (hpL : ProperSaddleFn L) (h : kernel K = kernel L) {u : U} (hu : u ∈ ri (dom₁ K)) :
    (fun x => K (u, x)) = fun x => L (u, x) := by
  obtain ⟨hset, heq⟩ := kernel_eq_iff.1 h
  obtain ⟨h1, h2⟩ := relint_dom₁_eq_and_relint_dom₂_eq_of_kernelSet_eq hK hpK hset
  have hu' : u ∈ ri (dom₁ L) := h1 ▸ hu
  have hsK := hclK.saddleStructure hK hpK
  have hsL := hclL.saddleStructure hL hpL
  have hdK : convexDom (fun x => K (u, x)) = dom₂ K := hsK.1.convexDom_slice u hu
  have hdL : convexDom (fun x => L (u, x)) = dom₂ L := hsL.1.convexDom_slice u hu'
  have hcl : convexCl (fun x => K (u, x)) = convexCl fun x => L (u, x) := by
    refine convexCl_eq_of_eqOn_relint_convexDom (hK.convex_snd u) (hL.convex_snd u) ?_ ?_
    · rw [hdK, hdL, h2]
    · intro x hx
      rw [hdK] at hx
      exact heq (⟨hu, hx⟩ : (u, x) ∈ kernelSet K)
  calc (fun x => K (u, x)) = convexCl fun x => K (u, x) := (hsK.1.closedConvex_slice u hu).symm
    _ = convexCl fun x => L (u, x) := hcl
    _ = fun x => L (u, x) := hsL.1.closedConvex_slice u hu'

/-- Two closed proper concave-convex functions with the same kernel have the same second effective
domain. -/
theorem dom₂_eq_of_kernel_eq (hclK : ClosedSaddleFn K) (hK : ConcaveConvexFn K)
    (hpK : ProperSaddleFn K) (hclL : ClosedSaddleFn L) (hL : ConcaveConvexFn L)
    (hpL : ProperSaddleFn L) (h : kernel K = kernel L) : dom₂ K = dom₂ L := by
  obtain ⟨hset, -⟩ := kernel_eq_iff.1 h
  have h1 := (relint_dom₁_eq_and_relint_dom₂_eq_of_kernelSet_eq hK hpK hset).1
  obtain ⟨u₀, hu₀⟩ := hpK.relint_dom₁_nonempty hK
  have hsK := hclK.saddleStructure hK hpK
  have hsL := hclL.saddleStructure hL hpL
  rw [← hsK.1.convexDom_slice u₀ hu₀, ← hsL.1.convexDom_slice u₀ (h1 ▸ hu₀),
    slice_eq_of_kernel_eq hclK hK hpK hclL hL hpL h hu₀]

/-- Two closed proper concave-convex functions with the same kernel have the same partial closure
$\operatorname{cl}_1$. -/
theorem partialCl₁_eq_of_kernel_eq (hclK : ClosedSaddleFn K) (hK : ConcaveConvexFn K)
    (hpK : ProperSaddleFn K) (hclL : ClosedSaddleFn L) (hL : ConcaveConvexFn L)
    (hpL : ProperSaddleFn L) (h : kernel K = kernel L) : partialCl₁ K = partialCl₁ L := by
  obtain ⟨hset, -⟩ := kernel_eq_iff.1 h
  have h1 := (relint_dom₁_eq_and_relint_dom₂_eq_of_kernelSet_eq hK hpK hset).1
  have hd₂ := dom₂_eq_of_kernel_eq hclK hK hpK hclL hL hpL h
  have hsK := hclK.saddleStructure hK hpK
  have hsL := hclL.saddleStructure hL hpL
  obtain ⟨u₀, hu₀⟩ := hpK.relint_dom₁_nonempty hK
  have hagree : ∀ ⦃u⦄, u ∈ ri (dom₁ K) → ∀ x, K (u, x) = L (u, x) := by
    intro u hu x
    exact congrFun (slice_eq_of_kernel_eq hclK hK hpK hclL hL hpL h hu) x
  funext p
  have key : concaveCl (fun u => K (u, p.2)) = concaveCl fun u => L (u, p.2) := by
    by_cases hx : p.2 ∈ dom₂ K
    · have hgK : ConcaveFn fun u => K (u, p.2) := hK.concave_fst p.2
      have hgL : ConcaveFn fun u => L (u, p.2) := hL.concave_fst p.2
      have hrK : ri (concaveDom fun u => K (u, p.2)) = ri (dom₁ K) :=
        Convex.relint_eq_of_subset_of_subset_closure hK.convex_dom₁ hgK.convex_concaveDom
          (dom₁_subset_concaveDom_slice K p.2) (hsK.concaveDom_slice_subset_closure hx)
      have hrL : ri (concaveDom fun u => L (u, p.2)) = ri (dom₁ L) :=
        Convex.relint_eq_of_subset_of_subset_closure hL.convex_dom₁ hgL.convex_concaveDom
          (dom₁_subset_concaveDom_slice L p.2) (hsL.concaveDom_slice_subset_closure (hd₂ ▸ hx))
      refine concaveCl_eq_of_eqOn_relint_concaveDom hgK hgL (by rw [hrK, hrL, h1]) ?_
      intro u hu
      rw [hrK] at hu
      exact hagree hu p.2
    · have htopK : K (u₀, p.2) = ⊤ := hsK.eq_top_of_notMem_dom₂ hx hu₀
      have htopL : L (u₀, p.2) = ⊤ := (hagree hu₀ p.2) ▸ htopK
      rw [concaveCl_eq_top_of_eq_top (x₀ := u₀) (g := fun u => K (u, p.2)) htopK,
        concaveCl_eq_top_of_eq_top (x₀ := u₀) (g := fun u => L (u, p.2)) htopL]
  exact congrFun key p.1

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, and let
$K, L \colon U \times X \to [-\infty, +\infty]$ be closed proper concave-convex functions. Then
$K$ and $L$ are equivalent if and only if they have the same kernel.

This is Theorem 34.4 of [rockafellar1970convex], which is stated in
$\mathbb{R}^m \times \mathbb{R}^n$. The kernel is `ConvexAnalysis.kernel`, the restriction to
$\operatorname{ri}(\operatorname{dom} K)$ extended by $+\infty$. -/
theorem saddleEquiv_iff_kernel_eq (hclK : ClosedSaddleFn K) (hK : ConcaveConvexFn K)
    (hpK : ProperSaddleFn K) (hclL : ClosedSaddleFn L) (hL : ConcaveConvexFn L)
    (hpL : ProperSaddleFn L) : SaddleEquiv K L ↔ kernel K = kernel L := by
  refine ⟨fun h => h.kernel_eq hclK hK hpK hclL hL hpL, fun h => ⟨?_, ?_⟩⟩
  · exact partialCl₁_eq_of_kernel_eq hclK hK hpK hclL hL hpL h
  · have hswap := partialCl₁_eq_of_kernel_eq (closedSaddleFn_saddleSwap_iff.2 hclK)
      hK.saddleSwap hpK.saddleSwap (closedSaddleFn_saddleSwap_iff.2 hclL)
      hL.saddleSwap hpL.saddleSwap
      (kernel_saddleSwap_eq_of_kernel_eq hK hpK h)
    rw [partialCl₁_saddleSwap, partialCl₁_saddleSwap] at hswap
    exact saddleSwap_injective hswap

end KernelEquiv

/-! ### The lower and upper closures are closed -/

section ClosedCl

variable {U X : Type*} [TopologicalSpace U] [AddCommGroup U] [IsTopologicalAddGroup U]
  [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]

/-- Let $U$ and $X$ be topological groups. For every $K$, the lower closure
$\operatorname{cl}_2 \operatorname{cl}_1 K$ is closed. -/
theorem closedSaddleFn_lowerCl (K : U × X → EReal) : ClosedSaddleFn (lowerCl K) :=
  LowerClosedFn.closedSaddleFn (lowerCl_idem K)

/-- Let $U$ and $X$ be topological groups. For every $K$, the upper closure
$\operatorname{cl}_1 \operatorname{cl}_2 K$ is closed. -/
theorem closedSaddleFn_upperCl (K : U × X → EReal) : ClosedSaddleFn (upperCl K) :=
  UpperClosedFn.closedSaddleFn (upperCl_idem K)

end ClosedCl

/-!
### Simple saddle-functions

Unless a statement says otherwise, $U$ and $X$ are finite-dimensional real normed spaces in this
section and the next.
-/

section Simple

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : U × X → EReal}

/-- A function $K \colon U \times X \to [-\infty, +\infty]$ is **simple** if

* for every $u \in \operatorname{ri}(\operatorname{dom}_1 K)$, the effective domain of the
  convex slice $K(u, \cdot)$ lies in $\operatorname{cl}(\operatorname{dom}_2 K)$, and
* for every $x \in \operatorname{ri}(\operatorname{dom}_2 K)$, the effective domain of the
  concave slice $K(\cdot, x)$ lies in $\operatorname{cl}(\operatorname{dom}_1 K)$.

This is the simple saddle-function of §34 of [rockafellar1970convex]. Every closed proper
concave-convex function is simple (`ConvexAnalysis.ClosedSaddleFn.simpleSaddleFn`), and so are
the simple extensions of a finite function on a product of nonempty sets
(`ConvexAnalysis.simpleSaddleFn_lowerSimpleExt`). -/
structure SimpleSaddleFn (K : U × X → EReal) : Prop where
  /-- For $u \in \operatorname{ri}(\operatorname{dom}_1 K)$, the effective domain of $K(u, \cdot)$
  lies in $\operatorname{cl}(\operatorname{dom}_2 K)$. -/
  convexDom_slice_subset_closure : ∀ u ∈ ri (dom₁ K),
      convexDom (fun x => K (u, x)) ⊆ closure (dom₂ K)
  /-- For $x \in \operatorname{ri}(\operatorname{dom}_2 K)$, the effective domain of $K(\cdot, x)$
  lies in $\operatorname{cl}(\operatorname{dom}_1 K)$. -/
  concaveDom_slice_subset_closure :
    ∀ x ∈ ri (dom₂ K), concaveDom (fun u => K (u, x)) ⊆ closure (dom₁ K)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- Let $U$ and $X$ be real normed spaces. The swapped function $(x, u) \mapsto -K(u, x)$ is simple
if and only if $K$ is simple: the two clauses exchange places. -/
theorem simpleSaddleFn_saddleSwap_iff :
    SimpleSaddleFn (saddleSwap K) ↔ SimpleSaddleFn K := by
  constructor
  · intro h
    refine ⟨fun u hu => ?_, fun x hx => ?_⟩
    · have h2 := h.concaveDom_slice_subset_closure u (by rwa [dom₂_saddleSwap])
      rw [dom₁_saddleSwap] at h2
      rw [← concaveDom_neg fun x => K (u, x)]
      exact h2
    · have h1 := h.convexDom_slice_subset_closure x (by rwa [dom₁_saddleSwap])
      rw [dom₂_saddleSwap] at h1
      rw [concaveDom_eq_convexDom_neg]
      exact h1
  · intro h
    refine ⟨fun x hx => ?_, fun u hu => ?_⟩
    · rw [dom₁_saddleSwap] at hx
      rw [dom₂_saddleSwap]
      have h1 := h.concaveDom_slice_subset_closure x hx
      rw [concaveDom_eq_convexDom_neg] at h1
      exact h1
    · rw [dom₂_saddleSwap] at hu
      rw [dom₁_saddleSwap]
      have h2 := h.convexDom_slice_subset_closure u hu
      rw [← concaveDom_neg fun x => K (u, x)] at h2
      exact h2

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- Let $U$ and $X$ be real normed spaces. A function with the saddle structure is simple. -/
theorem SaddleStructure.simpleSaddleFn (hs : SaddleStructure K) : SimpleSaddleFn K :=
  ⟨fun u hu => hs.1.convexDom_slice_subset_closure u (intrinsicInterior_subset hu),
    fun _x hx => hs.concaveDom_slice_subset_closure (intrinsicInterior_subset hx)⟩

/-- A closed proper concave-convex function is simple. -/
theorem ClosedSaddleFn.simpleSaddleFn (hcl : ClosedSaddleFn K) (hK : ConcaveConvexFn K)
    (hp : ProperSaddleFn K) : SimpleSaddleFn K :=
  (hcl.saddleStructure hK hp).simpleSaddleFn

end Simple

/-! ### The partial closures preserve simplicity, properness and the kernel -/

section Preserve

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : U × X → EReal}

omit [FiniteDimensional ℝ U] in
/-- Let $X$ be finite-dimensional, and let $K$ be a simple concave-convex function. For $u \in
\operatorname{ri}(\operatorname{dom}_1 K)$, the effective domain of $K(u, \cdot)$ has the same
relative interior as $\operatorname{dom}_2 K$. -/
theorem relint_convexDom_slice (hK : ConcaveConvexFn K) (hs : SimpleSaddleFn K) {u : U}
    (hu : u ∈ ri (dom₁ K)) : ri (convexDom fun x => K (u, x)) = ri (dom₂ K) :=
  Convex.relint_eq_of_subset_of_subset_closure hK.convex_dom₂ (hK.convex_snd u).convex_convexDom
    (dom₂_subset_convexDom_slice K u) (hs.convexDom_slice_subset_closure u hu)

omit [FiniteDimensional ℝ U] in
/-- Let $X$ be finite-dimensional, and let $K$ be a simple concave-convex function. On the kernel
rectangle $\operatorname{ri}(\operatorname{dom}_1 K) \times
\operatorname{ri}(\operatorname{dom}_2 K)$, $\operatorname{cl}_2 K = K$. -/
theorem partialCl₂_eq_of_mem_kernelSet (hK : ConcaveConvexFn K) (hs : SimpleSaddleFn K)
    {p : U × X} (hmem : p ∈ kernelSet K) : partialCl₂ K p = K p :=
  (hK.convex_snd p.1).convexCl_eq_of_mem_relint_convexDom (x := p.2)
    (by rw [relint_convexDom_slice hK hs hmem.1]; exact hmem.2)

/-- For a simple proper concave-convex $K$, $\operatorname{dom}_2(\operatorname{cl}_2 K) \subseteq
\operatorname{cl}(\operatorname{dom}_2 K)$. -/
theorem dom₂_partialCl₂_subset_closure (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : dom₂ (partialCl₂ K) ⊆ closure (dom₂ K) := by
  obtain ⟨u₀, hu₀⟩ := hp.relint_dom₁_nonempty hK
  intro x hx
  have h2 := convexDom_partialCl₂_slice_subset_closure hK hp.dom₂_nonempty
    (intrinsicInterior_subset hu₀) (hx u₀)
  have h3 : closure (convexDom fun x => K (u₀, x)) ⊆ closure (dom₂ K) := by
    rw [← closure_closure (s := dom₂ K)]
    exact closure_mono (hs.convexDom_slice_subset_closure u₀ hu₀)
  exact h3 h2

/-- For a simple proper concave-convex $K$,
$\operatorname{ri}(\operatorname{dom}_2(\operatorname{cl}_2 K)) =
\operatorname{ri}(\operatorname{dom}_2 K)$. -/
theorem relint_dom₂_partialCl₂ (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : ri (dom₂ (partialCl₂ K)) = ri (dom₂ K) :=
  Convex.relint_eq_of_subset_of_subset_closure hK.convex_dom₂ hK.partialCl₂.convex_dom₂
    (dom₂_subset_dom₂_partialCl₂ K) (dom₂_partialCl₂_subset_closure hK hp hs)

/-- For a simple proper concave-convex $K$,
$\operatorname{cl}(\operatorname{dom}_2(\operatorname{cl}_2 K)) =
\operatorname{cl}(\operatorname{dom}_2 K)$. -/
theorem closure_dom₂_partialCl₂ (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : closure (dom₂ (partialCl₂ K)) = closure (dom₂ K) :=
  (Convex.closure_eq_iff_relint_eq hK.partialCl₂.convex_dom₂ hK.convex_dom₂).2
    (relint_dom₂_partialCl₂ hK hp hs)

omit [FiniteDimensional ℝ U] in
/-- Let $X$ be finite-dimensional. If $K$ is a proper concave-convex function, then
$\operatorname{cl}_2 K$ is proper. -/
theorem ProperSaddleFn.partialCl₂ (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) :
    ProperSaddleFn (ConvexAnalysis.partialCl₂ K) :=
  ⟨by rw [dom₁_partialCl₂ hK hp.dom₂_nonempty]; exact hp.dom₁_nonempty,
    hp.dom₂_nonempty.mono (dom₂_subset_dom₂_partialCl₂ K)⟩

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, and let
$K \colon U \times X \to [-\infty, +\infty]$ be a simple proper concave-convex function. Then
$\operatorname{cl}_2 K$ is simple.

This is a step of the proof of Theorem 34.5 of [rockafellar1970convex]. -/
theorem SimpleSaddleFn.partialCl₂ (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : SimpleSaddleFn (ConvexAnalysis.partialCl₂ K) := by
  constructor
  · intro u hu
    rw [dom₁_partialCl₂ hK hp.dom₂_nonempty] at hu
    rw [closure_dom₂_partialCl₂ hK hp hs]
    intro x hx
    have h2 := convexDom_partialCl₂_slice_subset_closure hK hp.dom₂_nonempty
      (intrinsicInterior_subset hu) hx
    have h3 : closure (convexDom fun x => K (u, x)) ⊆ closure (dom₂ K) := by
      rw [← closure_closure (s := dom₂ K)]
      exact closure_mono (hs.convexDom_slice_subset_closure u hu)
    exact h3 h2
  · intro x _
    rw [concaveDom_partialCl₂_slice hK hp.dom₂_nonempty x, dom₁_partialCl₂ hK hp.dom₂_nonempty]
    exact subset_closure

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, and let
$K \colon U \times X \to [-\infty, +\infty]$ be a simple proper concave-convex function. Then
$\operatorname{cl}_2 K$ has the same kernel as $K$.

This is a step of the proof of Theorem 34.5 of [rockafellar1970convex]: the two functions have
the same kernel rectangle (`ConvexAnalysis.dom₁_partialCl₂`,
`ConvexAnalysis.relint_dom₂_partialCl₂`), and they agree on it
(`ConvexAnalysis.partialCl₂_eq_of_mem_kernelSet`). -/
theorem kernel_partialCl₂ (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : kernel (ConvexAnalysis.partialCl₂ K) = kernel K := by
  have hset : kernelSet (ConvexAnalysis.partialCl₂ K) = kernelSet K := by
    rw [kernelSet, kernelSet, dom₁_partialCl₂ hK hp.dom₂_nonempty,
      relint_dom₂_partialCl₂ hK hp hs]
  refine kernel_eq_iff.2 ⟨hset, fun p hp' => ?_⟩
  rw [hset] at hp'
  exact partialCl₂_eq_of_mem_kernelSet hK hs hp'

omit [FiniteDimensional ℝ X] in
/-- Let $U$ be finite-dimensional. If $K$ is a proper concave-convex function, then
$\operatorname{cl}_1 K$ is proper. -/
theorem ProperSaddleFn.partialCl₁ (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) :
    ProperSaddleFn (ConvexAnalysis.partialCl₁ K) := by
  have h := ProperSaddleFn.partialCl₂ hK.saddleSwap hp.saddleSwap
  rw [partialCl₂_saddleSwap] at h
  exact ⟨by simpa using h.dom₂_nonempty, by simpa using h.dom₁_nonempty⟩

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, and let
$K \colon U \times X \to [-\infty, +\infty]$ be a simple proper concave-convex function. Then
$\operatorname{cl}_1 K$ is simple.

This is the mirror of `ConvexAnalysis.SimpleSaddleFn.partialCl₂`, proved for the swapped
function. -/
theorem SimpleSaddleFn.partialCl₁ (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : SimpleSaddleFn (ConvexAnalysis.partialCl₁ K) := by
  have h := SimpleSaddleFn.partialCl₂ hK.saddleSwap hp.saddleSwap
    (simpleSaddleFn_saddleSwap_iff.2 hs)
  rw [partialCl₂_saddleSwap] at h
  exact simpleSaddleFn_saddleSwap_iff.1 h

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, and let
$K \colon U \times X \to [-\infty, +\infty]$ be a simple proper concave-convex function. Then
$\operatorname{cl}_1 K$ has the same kernel as $K$.

This is the mirror of `ConvexAnalysis.kernel_partialCl₂`, proved for the swapped function. -/
theorem kernel_partialCl₁ (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : kernel (ConvexAnalysis.partialCl₁ K) = kernel K := by
  have h := kernel_partialCl₂ hK.saddleSwap hp.saddleSwap
    (simpleSaddleFn_saddleSwap_iff.2 hs)
  rw [partialCl₂_saddleSwap] at h
  have h2 := kernel_saddleSwap_eq_of_kernel_eq
    (ConcaveConvexFn.saddleSwap (ConcaveConvexFn.partialCl₁ hK))
    (ProperSaddleFn.partialCl₁ hK hp).saddleSwap h
  rwa [saddleSwap_saddleSwap, saddleSwap_saddleSwap] at h2

end Preserve

/-!
### The equivalence class attached to a simple saddle-function

Except in the first two lemmas, $U$ and $X$ are finite-dimensional real normed spaces in this
section, unless a statement says otherwise.
-/

section DomainMono

variable {U X : Type*} {K L : U × X → EReal}

/-- For any two functions $K \le L$ on $U \times X$, $\operatorname{dom}_1 K \subseteq
\operatorname{dom}_1 L$. -/
theorem dom₁_mono (h : K ≤ L) : dom₁ K ⊆ dom₁ L := fun _ hu x => lt_of_lt_of_le (hu x) (h (_, x))

/-- For any two functions $K \le L$ on $U \times X$, $\operatorname{dom}_2 L \subseteq
\operatorname{dom}_2 K$. -/
theorem dom₂_anti (h : K ≤ L) : dom₂ L ⊆ dom₂ K := fun _ hx u => lt_of_le_of_lt (h (u, _)) (hx u)

end DomainMono

section SaddleClass

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K L : U × X → EReal}

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- Let $U$ and $X$ be real normed spaces. If $K$ is concave-convex, then its lower closure
$\operatorname{cl}_2 \operatorname{cl}_1 K$ is concave-convex. -/
theorem ConcaveConvexFn.lowerCl (hK : ConcaveConvexFn K) :
    ConcaveConvexFn (ConvexAnalysis.lowerCl K) :=
  ConcaveConvexFn.partialCl₂ (ConcaveConvexFn.partialCl₁ hK)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- Let $U$ and $X$ be real normed spaces. If $K$ is concave-convex, then its upper closure
$\operatorname{cl}_1 \operatorname{cl}_2 K$ is concave-convex. -/
theorem ConcaveConvexFn.upperCl (hK : ConcaveConvexFn K) :
    ConcaveConvexFn (ConvexAnalysis.upperCl K) :=
  ConcaveConvexFn.partialCl₁ (ConcaveConvexFn.partialCl₂ hK)

/-- If $K$ is a proper concave-convex function, then its lower closure
$\operatorname{cl}_2 \operatorname{cl}_1 K$ is proper. -/
theorem ProperSaddleFn.lowerCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) :
    ProperSaddleFn (ConvexAnalysis.lowerCl K) :=
  ProperSaddleFn.partialCl₂ (ConcaveConvexFn.partialCl₁ hK) (ProperSaddleFn.partialCl₁ hK hp)

/-- If $K$ is a proper concave-convex function, then its upper closure
$\operatorname{cl}_1 \operatorname{cl}_2 K$ is proper. -/
theorem ProperSaddleFn.upperCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) :
    ProperSaddleFn (ConvexAnalysis.upperCl K) :=
  ProperSaddleFn.partialCl₁ (ConcaveConvexFn.partialCl₂ hK) (ProperSaddleFn.partialCl₂ hK hp)

/-- If $K$ is a simple proper concave-convex function, then its lower closure
$\operatorname{cl}_2 \operatorname{cl}_1 K$ is simple. -/
theorem SimpleSaddleFn.lowerCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : SimpleSaddleFn (ConvexAnalysis.lowerCl K) :=
  SimpleSaddleFn.partialCl₂ (ConcaveConvexFn.partialCl₁ hK) (ProperSaddleFn.partialCl₁ hK hp)
    (SimpleSaddleFn.partialCl₁ hK hp hs)

/-- If $K$ is a simple proper concave-convex function, then its upper closure
$\operatorname{cl}_1 \operatorname{cl}_2 K$ is simple. -/
theorem SimpleSaddleFn.upperCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : SimpleSaddleFn (ConvexAnalysis.upperCl K) :=
  SimpleSaddleFn.partialCl₁ (ConcaveConvexFn.partialCl₂ hK) (ProperSaddleFn.partialCl₂ hK hp)
    (SimpleSaddleFn.partialCl₂ hK hp hs)

/-- If $K$ is a simple proper concave-convex function, then its lower closure
$\operatorname{cl}_2 \operatorname{cl}_1 K$ has the same kernel as $K$. -/
theorem kernel_lowerCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) (hs : SimpleSaddleFn K) :
    kernel (ConvexAnalysis.lowerCl K) = kernel K :=
  (kernel_partialCl₂ (ConcaveConvexFn.partialCl₁ hK) (ProperSaddleFn.partialCl₁ hK hp)
    (SimpleSaddleFn.partialCl₁ hK hp hs)).trans (kernel_partialCl₁ hK hp hs)

/-- If $K$ is a simple proper concave-convex function, then its upper closure
$\operatorname{cl}_1 \operatorname{cl}_2 K$ has the same kernel as $K$. -/
theorem kernel_upperCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K) (hs : SimpleSaddleFn K) :
    kernel (ConvexAnalysis.upperCl K) = kernel K :=
  (kernel_partialCl₁ (ConcaveConvexFn.partialCl₂ hK) (ProperSaddleFn.partialCl₂ hK hp)
    (SimpleSaddleFn.partialCl₂ hK hp hs)).trans (kernel_partialCl₂ hK hp hs)

/-- If $K$ is a simple proper concave-convex function, then the lower closure
$\operatorname{cl}_2 \operatorname{cl}_1 K$ and the upper closure
$\operatorname{cl}_1 \operatorname{cl}_2 K$ are equivalent. Both are closed proper
concave-convex functions with the kernel of $K$, so Theorem 34.4 of [rockafellar1970convex]
applies. -/
theorem saddleEquiv_lowerCl_upperCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : SaddleEquiv (lowerCl K) (upperCl K) :=
  (saddleEquiv_iff_kernel_eq (closedSaddleFn_lowerCl K) hK.lowerCl (ProperSaddleFn.lowerCl hK hp)
    (closedSaddleFn_upperCl K) hK.upperCl (ProperSaddleFn.upperCl hK hp)).2
    ((kernel_lowerCl hK hp hs).trans (kernel_upperCl hK hp hs).symm)

/-- If $K$ is a simple proper concave-convex function, then $\operatorname{cl}_1$ of the lower
closure is the upper closure: $\operatorname{cl}_1(\operatorname{cl}_2 \operatorname{cl}_1 K) =
\operatorname{cl}_1 \operatorname{cl}_2 K$. -/
theorem partialCl₁_lowerCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : partialCl₁ (lowerCl K) = upperCl K :=
  ((saddleEquiv_lowerCl_upperCl hK hp hs).1).trans (partialClosed₁_upperCl K)

/-- If $K$ is a simple proper concave-convex function, then $\operatorname{cl}_2$ of the upper
closure is the lower closure: $\operatorname{cl}_2(\operatorname{cl}_1 \operatorname{cl}_2 K) =
\operatorname{cl}_2 \operatorname{cl}_1 K$. -/
theorem partialCl₂_upperCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : partialCl₂ (upperCl K) = lowerCl K :=
  ((saddleEquiv_lowerCl_upperCl hK hp hs).2).symm.trans (partialClosed₂_lowerCl K)

/-- If $K$ is a simple proper concave-convex function, then $\operatorname{cl}_2 \operatorname{cl}_1
K \le \operatorname{cl}_1 \operatorname{cl}_2 K$. -/
theorem lowerCl_le_upperCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) : lowerCl K ≤ upperCl K :=
  le_of_partialCl₂_eq (partialCl₂_upperCl hK hp hs)

/-- Let $K$ be a simple proper concave-convex function. Every $L$ with $\operatorname{cl}_2
\operatorname{cl}_1 K \le L \le \operatorname{cl}_1 \operatorname{cl}_2 K$ is closed. -/
theorem closedSaddleFn_of_mem_saddleClass_lowerCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) (hL : L ∈ saddleClass (lowerCl K) (upperCl K)) : ClosedSaddleFn L :=
  closedSaddleFn_of_mem_saddleClass (partialCl₁_lowerCl hK hp hs) (partialCl₂_upperCl hK hp hs) hL

/-- Let $K$ be a proper concave-convex function. Every $L$ with $\operatorname{cl}_2
\operatorname{cl}_1 K \le L \le \operatorname{cl}_1 \operatorname{cl}_2 K$ is proper. -/
theorem properSaddleFn_of_mem_saddleClass_lowerCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hL : L ∈ saddleClass (lowerCl K) (upperCl K)) : ProperSaddleFn L :=
  ⟨(ProperSaddleFn.lowerCl hK hp).dom₁_nonempty.mono (dom₁_mono hL.1),
    (ProperSaddleFn.upperCl hK hp).dom₂_nonempty.mono (dom₂_anti hL.2)⟩

/-- Let $K$ be a simple proper concave-convex function. Every $L$ with $\operatorname{cl}_2
\operatorname{cl}_1 K \le L \le \operatorname{cl}_1 \operatorname{cl}_2 K$ is equivalent to the
lower closure $\operatorname{cl}_2 \operatorname{cl}_1 K$. -/
theorem saddleEquiv_of_mem_saddleClass_lowerCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) (hL : L ∈ saddleClass (lowerCl K) (upperCl K)) :
    SaddleEquiv (lowerCl K) L :=
  saddleEquiv_of_mem_saddleClass (partialCl₁_lowerCl hK hp hs) (partialCl₂_upperCl hK hp hs)
    (mem_saddleClass_left (partialCl₂_upperCl hK hp hs)) hL

/-- Let $K$ be a simple proper concave-convex function. Every concave-convex $L$ with
$\operatorname{cl}_2 \operatorname{cl}_1 K \le L \le \operatorname{cl}_1 \operatorname{cl}_2 K$
has the same kernel as $K$. -/
theorem kernel_of_mem_saddleClass_lowerCl (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) (hCC : ConcaveConvexFn L)
    (hL : L ∈ saddleClass (lowerCl K) (upperCl K)) : kernel L = kernel K := by
  have hequiv := saddleEquiv_of_mem_saddleClass_lowerCl hK hp hs hL
  have h := hequiv.kernel_eq (closedSaddleFn_lowerCl K) hK.lowerCl (ProperSaddleFn.lowerCl hK hp)
    (closedSaddleFn_of_mem_saddleClass_lowerCl hK hp hs hL) hCC
    (properSaddleFn_of_mem_saddleClass_lowerCl hK hp hL)
  rw [← h, kernel_lowerCl hK hp hs]

/-- Let $K$ be a simple proper concave-convex function. Every closed proper concave-convex $L$ with
the same kernel as $K$ satisfies $\operatorname{cl}_2 \operatorname{cl}_1 K \le L \le
\operatorname{cl}_1 \operatorname{cl}_2 K$. -/
theorem mem_saddleClass_lowerCl_of_kernel_eq (hK : ConcaveConvexFn K) (hp : ProperSaddleFn K)
    (hs : SimpleSaddleFn K) (hclL : ClosedSaddleFn L) (hCC : ConcaveConvexFn L)
    (hpL : ProperSaddleFn L) (hker : kernel L = kernel K) :
    L ∈ saddleClass (lowerCl K) (upperCl K) := by
  have hequiv : SaddleEquiv (lowerCl K) L :=
    (saddleEquiv_iff_kernel_eq (closedSaddleFn_lowerCl K) hK.lowerCl (ProperSaddleFn.lowerCl hK hp)
      hclL hCC hpL).2 ((kernel_lowerCl hK hp hs).trans hker.symm)
  have h2 : partialCl₂ L = lowerCl K := by
    rw [← hequiv.2, partialClosed₂_lowerCl K]
  have h1 : partialCl₁ L = upperCl K := by
    rw [← hequiv.1, partialCl₁_lowerCl hK hp hs]
  have hmem := mem_saddleClass_self L
  rw [h1, h2] at hmem
  exact hmem

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, and let
$K \colon U \times X \to [-\infty, +\infty]$ be a simple proper concave-convex function. Then
there is a closed proper concave-convex function $M$ with the same kernel as $K$ such that every
closed proper concave-convex function $L$ has the same kernel as $K$ if and only if $L$ is
equivalent to $M$. So the kernel of $K$ is the kernel of exactly one equivalence class of closed
proper concave-convex functions.

This is Theorem 34.5 of [rockafellar1970convex], which is stated in
$\mathbb{R}^m \times \mathbb{R}^n$. The function $M$ is the lower closure
$\operatorname{cl}_2 \operatorname{cl}_1 K$, and the class is the order interval between the
lower and the upper closure (`ConvexAnalysis.mem_saddleClass_lowerCl_of_kernel_eq`). -/
theorem exists_unique_saddleEquiv_class_of_kernel (hK : ConcaveConvexFn K)
    (hp : ProperSaddleFn K) (hs : SimpleSaddleFn K) :
    ∃ M : U × X → EReal, (ClosedSaddleFn M ∧ ConcaveConvexFn M ∧ ProperSaddleFn M ∧
      kernel M = kernel K) ∧ ∀ L : U × X → EReal, ClosedSaddleFn L → ConcaveConvexFn L →
      ProperSaddleFn L → (kernel L = kernel K ↔ SaddleEquiv M L) := by
  refine ⟨lowerCl K, ⟨closedSaddleFn_lowerCl K, hK.lowerCl, ProperSaddleFn.lowerCl hK hp,
    kernel_lowerCl hK hp hs⟩, fun L hclL hCC hpL => ?_⟩
  rw [saddleEquiv_iff_kernel_eq (closedSaddleFn_lowerCl K) hK.lowerCl
    (ProperSaddleFn.lowerCl hK hp) hclL hCC hpL, kernel_lowerCl hK hp hs]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end SaddleClass

/-! ### The simple extensions of a finite saddle-function on $C \times D$ -/

section LowerSimpleExt

variable {U X : Type*} {C : Set U} {D : Set X} {K : U × X → ℝ}

/-- The **lower simple extension** $K_1$ of a finite function $K$ on $C \times D$, where
$C \subseteq U$ and $D \subseteq X$:
$$K_1(u, x) = \begin{cases} K(u, x) & \text{if } u \in C,\ x \in D, \\ +\infty & \text{if } u
  \in C,\ x \notin D, \\ -\infty & \text{if } u \notin C. \end{cases}$$

This is the lower simple extension of §34 of [rockafellar1970convex]. The function $K$ is given
on all of $U \times X$ with real values; only its values on $C \times D$ matter. -/
noncomputable def lowerSimpleExt (C : Set U) (D : Set X) (K : U × X → ℝ) : U × X → EReal :=
  fun p => concaveRestrict C (fun u => convexRestrict D (fun x => (K (u, x) : EReal)) p.2) p.1

/-- The lower simple extension satisfies $K_1(u, x) = K(u, x)$ for $u \in C$ and $x \in D$. -/
@[simp] theorem lowerSimpleExt_of_mem {p : U × X} (hu : p.1 ∈ C) (hx : p.2 ∈ D) :
    lowerSimpleExt C D K p = (K p : EReal) := by
  simp [lowerSimpleExt, hu, hx]

/-- The lower simple extension satisfies $K_1(u, x) = -\infty$ for $u \notin C$. -/
@[simp] theorem lowerSimpleExt_of_notMem_left {p : U × X} (hu : p.1 ∉ C) :
    lowerSimpleExt C D K p = ⊥ := by
  simp [lowerSimpleExt, hu]

/-- The lower simple extension satisfies $K_1(u, x) = +\infty$ for $u \in C$ and $x \notin D$. -/
@[simp] theorem lowerSimpleExt_of_notMem_right {p : U × X} (hu : p.1 ∈ C) (hx : p.2 ∉ D) :
    lowerSimpleExt C D K p = ⊤ := by
  simp [lowerSimpleExt, hu, hx]

/-- For $u \in C$, the convex slice $K_1(u, \cdot)$ is $K(u, \cdot)$ on $D$ and $+\infty$ off $D$.
-/
theorem lowerSimpleExt_slice₂_of_mem {u : U} (hu : u ∈ C) :
    (fun x => lowerSimpleExt C D K (u, x)) = convexRestrict D fun x => (K (u, x) : EReal) := by
  funext x
  by_cases hx : x ∈ D <;> simp [lowerSimpleExt, hu, hx]

/-- For $u \notin C$, the convex slice $K_1(u, \cdot)$ is the constant $-\infty$. -/
theorem lowerSimpleExt_slice₂_of_notMem {u : U} (hu : u ∉ C) :
    (fun x => lowerSimpleExt C D K (u, x)) = fun _ => (⊥ : EReal) := by
  funext x
  simp [lowerSimpleExt, hu]

/-- For $x \in D$, the concave slice $K_1(\cdot, x)$ is $K(\cdot, x)$ on $C$ and $-\infty$ off $C$.
-/
theorem lowerSimpleExt_slice₁_of_mem {x : X} (hx : x ∈ D) :
    (fun u => lowerSimpleExt C D K (u, x)) = concaveRestrict C fun u => (K (u, x) : EReal) := by
  funext u
  by_cases hu : u ∈ C <;> simp [lowerSimpleExt, hu, hx]

/-- For $x \notin D$, the concave slice $K_1(\cdot, x)$ is $+\infty$ on $C$ and $-\infty$ off $C$.
-/
theorem lowerSimpleExt_slice₁_of_notMem {x : X} (hx : x ∉ D) :
    (fun u => lowerSimpleExt C D K (u, x)) = concaveRestrict C fun _ => (⊤ : EReal) := by
  funext u
  by_cases hu : u ∈ C <;> simp [lowerSimpleExt, hu, hx]

/-- If $D$ is nonempty, then $\operatorname{dom}_1 K_1 = C$. -/
theorem dom₁_lowerSimpleExt (hD : D.Nonempty) : dom₁ (lowerSimpleExt C D K) = C := by
  obtain ⟨x₀, hx₀⟩ := hD
  ext u
  refine ⟨fun hu => ?_, fun hu x => ?_⟩
  · by_contra h
    have := hu x₀
    rw [lowerSimpleExt_of_notMem_left (p := (u, x₀)) h] at this
    exact absurd this (lt_irrefl ⊥)
  · by_cases hx : x ∈ D
    · rw [lowerSimpleExt_of_mem (p := (u, x)) hu hx]
      exact EReal.bot_lt_coe _
    · rw [lowerSimpleExt_of_notMem_right (p := (u, x)) hu hx]
      exact bot_lt_top

/-- If $C$ is nonempty, then $\operatorname{dom}_2 K_1 = D$. -/
theorem dom₂_lowerSimpleExt (hC : C.Nonempty) : dom₂ (lowerSimpleExt C D K) = D := by
  obtain ⟨u₀, hu₀⟩ := hC
  ext x
  refine ⟨fun hx => ?_, fun hx u => ?_⟩
  · by_contra h
    have := hx u₀
    rw [lowerSimpleExt_of_notMem_right (p := (u₀, x)) hu₀ h] at this
    exact absurd this (lt_irrefl ⊤)
  · by_cases hu : u ∈ C
    · rw [lowerSimpleExt_of_mem (p := (u, x)) hu hx]
      exact EReal.coe_lt_top _
    · rw [lowerSimpleExt_of_notMem_left (p := (u, x)) hu]
      exact bot_lt_top

end LowerSimpleExt

section LowerSimpleExtConvex

variable {U X : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup X] [Module ℝ X]
  {C : Set U} {D : Set X} {K : U × X → ℝ}

/-- Let $C$ be convex, and let $K$ be finite and concave-convex on $C \times D$. Then the lower
simple extension $K_1$ is concave-convex on all of $U \times X$. -/
theorem concaveConvexFn_lowerSimpleExt (hC : Convex ℝ C)
    (hK : ConcaveConvexOn C D K) :
    ConcaveConvexFn (lowerSimpleExt C D K) := by
  constructor
  · intro x
    by_cases hx : x ∈ D
    · rw [lowerSimpleExt_slice₁_of_mem hx]
      exact (concaveOn_iff_concaveFn C fun u => K (u, x)).1 (hK.concave_fst x hx)
    · rw [lowerSimpleExt_slice₁_of_notMem hx]
      exact (concaveFn_const ⊤).concaveRestrict hC
  · intro u
    by_cases hu : u ∈ C
    · rw [lowerSimpleExt_slice₂_of_mem hu]
      exact (convexOn_iff_convexFn D fun x => K (u, x)).1 (hK.convex_snd u hu)
    · rw [lowerSimpleExt_slice₂_of_notMem hu]
      exact convexFn_const ⊥

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup X] [Module ℝ X] in
/-- If $C$ and $D$ are nonempty, then the lower simple extension $K_1$ is proper. -/
theorem properSaddleFn_lowerSimpleExt (hCne : C.Nonempty) (hDne : D.Nonempty) :
    ProperSaddleFn (lowerSimpleExt C D K) :=
  ⟨by rw [dom₁_lowerSimpleExt hDne]; exact hCne, by rw [dom₂_lowerSimpleExt hCne]; exact hDne⟩

end LowerSimpleExtConvex

section LowerSimpleExtFD

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {C : Set U} {D : Set X} {K : U × X → ℝ}

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- Let $U$ and $X$ be real normed spaces. If $C$ and $D$ are nonempty, then the lower simple
extension $K_1$ is simple. Its convex slices over $C$ have the effective domain $D$, and its
concave slices over $D$ have the effective domain $C$, so they do not reach the boundary. -/
theorem simpleSaddleFn_lowerSimpleExt (hCne : C.Nonempty) (hDne : D.Nonempty) :
    SimpleSaddleFn (lowerSimpleExt C D K) := by
  constructor
  · intro u hu
    rw [dom₁_lowerSimpleExt (K := K) hDne] at hu
    rw [dom₂_lowerSimpleExt (K := K) hCne,
      lowerSimpleExt_slice₂_of_mem (intrinsicInterior_subset hu), convexDom_convexRestrict_coe]
    exact subset_closure
  · intro x hx
    rw [dom₂_lowerSimpleExt (K := K) hCne] at hx
    rw [dom₁_lowerSimpleExt (K := K) hDne,
      lowerSimpleExt_slice₁_of_mem (intrinsicInterior_subset hx), concaveDom_concaveRestrict_coe]
    exact subset_closure

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ X] in
/-- Let $U$ and $X$ be real normed spaces. If $C$ and $D$ are nonempty, then the kernel of the lower
simple extension $K_1$ is the restriction of $K$ to $\operatorname{ri}(C \times D)$, extended by
$+\infty$. -/
theorem kernel_lowerSimpleExt (hCne : C.Nonempty) (hDne : D.Nonempty) :
    kernel (lowerSimpleExt C D K) = convexRestrict (ri (C ×ˢ D)) fun p => (K p : EReal) := by
  have hset : kernelSet (lowerSimpleExt C D K) = ri (C ×ˢ D) := by
    rw [kernelSet, dom₁_lowerSimpleExt (K := K) hDne, dom₂_lowerSimpleExt (K := K) hCne,
      intrinsicInterior_prod_eq]
  funext p
  by_cases hp : p ∈ ri (C ×ˢ D)
  · have hp' : p ∈ kernelSet (lowerSimpleExt C D K) := by rw [hset]; exact hp
    rw [kernel_of_mem hp', convexRestrict_of_mem hp,
      lowerSimpleExt_of_mem (intrinsicInterior_subset hp).1
        (intrinsicInterior_subset hp).2]
  · have hp' : p ∉ kernelSet (lowerSimpleExt C D K) := by rw [hset]; exact hp
    rw [kernel_of_notMem hp', convexRestrict_of_notMem hp]

/-- Let $U$ and $X$ be finite-dimensional real normed spaces, let $C \subseteq U$ and
$D \subseteq X$ be nonempty convex sets, and let $K$ be a finite concave-convex function on
$C \times D$. Let $k$ be the restriction of $K$ to $\operatorname{ri}(C \times D)$, extended by
$+\infty$. Then there is a closed proper concave-convex function $M$ with kernel $k$ such that
every closed proper concave-convex function $L$ on $U \times X$ has kernel $k$ if and only if
$L$ is equivalent to $M$. So $k$ is the kernel of exactly one equivalence class of closed proper
concave-convex functions.

This is Corollary 34.5.1 of [rockafellar1970convex], which is stated in
$\mathbb{R}^m \times \mathbb{R}^n$. The class is the one of the lower simple extension of $K$,
by Theorem 34.5 (`ConvexAnalysis.exists_unique_saddleEquiv_class_of_kernel`). The hypothesis
that $K$ is concave-convex on $C \times D$ is `ConvexAnalysis.ConcaveConvexOn`, and the
convexity of $D$ is part of it. -/
theorem exists_unique_saddleEquiv_class_of_finite (hC : Convex ℝ C)
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hK : ConcaveConvexOn C D K) :
    ∃ M : U × X → EReal, (ClosedSaddleFn M ∧ ConcaveConvexFn M ∧ ProperSaddleFn M ∧
      kernel M = convexRestrict (ri (C ×ˢ D)) fun p => (K p : EReal)) ∧
      ∀ L : U × X → EReal, ClosedSaddleFn L → ConcaveConvexFn L → ProperSaddleFn L →
        (kernel L = convexRestrict (ri (C ×ˢ D)) (fun p => (K p : EReal)) ↔ SaddleEquiv M L) := by
  obtain ⟨M, ⟨hclM, hCCM, hpM, hkerM⟩, huniq⟩ :=
    exists_unique_saddleEquiv_class_of_kernel (concaveConvexFn_lowerSimpleExt hC hK)
      (properSaddleFn_lowerSimpleExt hCne hDne) (simpleSaddleFn_lowerSimpleExt hCne hDne)
  rw [kernel_lowerSimpleExt hCne hDne] at hkerM
  refine ⟨M, ⟨hclM, hCCM, hpM, hkerM⟩, fun L hclL hCCL hpL => ?_⟩
  rw [← huniq L hclL hCCL hpL, kernel_lowerSimpleExt hCne hDne]

end LowerSimpleExtFD

/-! ### The upper simple extension -/

section UpperSimpleExt

variable {U X : Type*} {C : Set U} {D : Set X} {K : U × X → ℝ}

/-- The **upper simple extension** $K_2$ of a finite function $K$ on $C \times D$, where
$C \subseteq U$ and $D \subseteq X$:
$$K_2(u, x) = \begin{cases} K(u, x) & \text{if } u \in C,\ x \in D, \\ -\infty & \text{if } u
  \notin C,\ x \in D, \\ +\infty & \text{if } x \notin D. \end{cases}$$

This is the upper simple extension of §34 of [rockafellar1970convex]. The function $K$ is given
on all of $U \times X$ with real values; only its values on $C \times D$ matter. -/
noncomputable def upperSimpleExt (C : Set U) (D : Set X) (K : U × X → ℝ) : U × X → EReal :=
  fun p => convexRestrict D (fun x => concaveRestrict C (fun u => (K (u, x) : EReal)) p.1) p.2

/-- The upper simple extension of $K$ on $C \times D$ is the swapped function of the lower simple
extension of $(x, u) \mapsto -K(u, x)$ on $D \times C$:
$$K_2(u, x) = -\tilde K_1(x, u), \qquad \tilde K_1 = \text{lower simple extension of } (x, u)
  \mapsto -K(u, x) \text{ on } D \times C.$$

The exchange of the two arguments turns $C$ into $D$, the restriction by $-\infty$ into the
restriction by $+\infty$, and $-\infty$ into $+\infty$. The lemmas about $K_2$ below are derived
from the lemmas about $K_1$ through this identity. -/
theorem upperSimpleExt_eq_saddleSwap (C : Set U) (D : Set X) (K : U × X → ℝ) :
    upperSimpleExt C D K = saddleSwap (lowerSimpleExt D C (swapReal K)) := by
  funext p
  obtain ⟨u, x⟩ := p
  by_cases hx : x ∈ D <;> by_cases hu : u ∈ C <;>
    simp [upperSimpleExt, lowerSimpleExt, saddleSwap, swapReal, hu, hx]

/-- The upper simple extension satisfies $K_2(u, x) = K(u, x)$ for $u \in C$ and $x \in D$. -/
@[simp] theorem upperSimpleExt_of_mem {p : U × X} (hu : p.1 ∈ C) (hx : p.2 ∈ D) :
    upperSimpleExt C D K p = (K p : EReal) := by
  rw [upperSimpleExt_eq_saddleSwap, saddleSwap_apply,
    lowerSimpleExt_of_mem (p := (p.2, p.1)) hx hu]
  simp [swapReal]

/-- The upper simple extension satisfies $K_2(u, x) = +\infty$ for $x \notin D$. -/
@[simp] theorem upperSimpleExt_of_notMem_right {p : U × X} (hx : p.2 ∉ D) :
    upperSimpleExt C D K p = ⊤ := by
  rw [upperSimpleExt_eq_saddleSwap, saddleSwap_apply,
    lowerSimpleExt_of_notMem_left (p := (p.2, p.1)) hx]
  simp

/-- The upper simple extension satisfies $K_2(u, x) = -\infty$ for $u \notin C$ and $x \in D$. -/
@[simp] theorem upperSimpleExt_of_notMem_left {p : U × X} (hu : p.1 ∉ C) (hx : p.2 ∈ D) :
    upperSimpleExt C D K p = ⊥ := by
  rw [upperSimpleExt_eq_saddleSwap, saddleSwap_apply,
    lowerSimpleExt_of_notMem_right (p := (p.2, p.1)) hx hu]
  simp

/-- For $u \in C$, the convex slice $K_2(u, \cdot)$ is $K(u, \cdot)$ on $D$ and $+\infty$ off $D$,
as for $K_1$. -/
theorem upperSimpleExt_slice₂_of_mem {u : U} (hu : u ∈ C) :
    (fun x => upperSimpleExt C D K (u, x)) = convexRestrict D fun x => (K (u, x) : EReal) := by
  funext x
  by_cases hx : x ∈ D <;> simp [upperSimpleExt, hu, hx]

/-- For $u \notin C$, the convex slice $K_2(u, \cdot)$ is $-\infty$ on $D$ and $+\infty$ off $D$. -/
theorem upperSimpleExt_slice₂_of_notMem {u : U} (hu : u ∉ C) :
    (fun x => upperSimpleExt C D K (u, x)) = convexRestrict D fun _ => (⊥ : EReal) := by
  funext x
  by_cases hx : x ∈ D <;> simp [upperSimpleExt, hu, hx]

/-- For $x \in D$, the concave slice $K_2(\cdot, x)$ is $K(\cdot, x)$ on $C$ and $-\infty$ off $C$,
as for $K_1$. -/
theorem upperSimpleExt_slice₁_of_mem {x : X} (hx : x ∈ D) :
    (fun u => upperSimpleExt C D K (u, x)) = concaveRestrict C fun u => (K (u, x) : EReal) := by
  funext u
  by_cases hu : u ∈ C <;> simp [upperSimpleExt, hu, hx]

/-- For $x \notin D$, the concave slice $K_2(\cdot, x)$ is the constant $+\infty$. -/
theorem upperSimpleExt_slice₁_of_notMem {x : X} (hx : x ∉ D) :
    (fun u => upperSimpleExt C D K (u, x)) = fun _ => (⊤ : EReal) := by
  funext u
  simp [upperSimpleExt, hx]

/-- If $D$ is nonempty, then $\operatorname{dom}_1 K_2 = C$. -/
theorem dom₁_upperSimpleExt (hD : D.Nonempty) : dom₁ (upperSimpleExt C D K) = C := by
  rw [upperSimpleExt_eq_saddleSwap, dom₁_saddleSwap]
  exact dom₂_lowerSimpleExt hD

/-- If $C$ is nonempty, then $\operatorname{dom}_2 K_2 = D$. -/
theorem dom₂_upperSimpleExt (hC : C.Nonempty) : dom₂ (upperSimpleExt C D K) = D := by
  rw [upperSimpleExt_eq_saddleSwap, dom₂_saddleSwap]
  exact dom₁_lowerSimpleExt hC

/-- Let $K_1$ and $K_2$ be the lower and upper simple extensions of $K$ on $C \times D$. A function
$L \colon U \times X \to [-\infty, +\infty]$ satisfies $K_1 \le L \le K_2$ if and only if
$$L = K \text{ on } C \times D, \qquad L = +\infty \text{ on } C \times (X \setminus D), \qquad
  L = -\infty \text{ on } (U \setminus C) \times D.$$
The values of $L$ on $(U \setminus C) \times (X \setminus D)$ are not constrained. This order
interval is the class $\Omega$ of Corollary 34.2.4 of [rockafellar1970convex], without the
concave-convexity that the source also asks for. -/
theorem mem_saddleClass_simpleExt_iff {L : U × X → EReal} :
    L ∈ saddleClass (lowerSimpleExt C D K) (upperSimpleExt C D K) ↔
      (∀ u ∈ C, ∀ x ∈ D, L (u, x) = (K (u, x) : EReal)) ∧
        (∀ u ∈ C, ∀ x ∉ D, L (u, x) = ⊤) ∧ ∀ u ∉ C, ∀ x ∈ D, L (u, x) = ⊥ := by
  rw [mem_saddleClass]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu x hx => le_antisymm ?_ ?_, fun u hu x hx => ?_, fun u hu x hx => ?_⟩
    · have := h2 (u, x)
      rwa [upperSimpleExt_of_mem (p := (u, x)) hu hx] at this
    · have := h1 (u, x)
      rwa [lowerSimpleExt_of_mem (p := (u, x)) hu hx] at this
    · have := h1 (u, x)
      rw [lowerSimpleExt_of_notMem_right (p := (u, x)) hu hx] at this
      exact top_le_iff.1 this
    · have := h2 (u, x)
      rw [upperSimpleExt_of_notMem_left (p := (u, x)) hu hx] at this
      exact le_bot_iff.1 this
  · rintro ⟨h1, h2, h3⟩
    constructor
    · rintro ⟨u, x⟩
      by_cases hu : u ∈ C
      · by_cases hx : x ∈ D
        · rw [lowerSimpleExt_of_mem (p := (u, x)) hu hx, h1 u hu x hx]
        · rw [lowerSimpleExt_of_notMem_right (p := (u, x)) hu hx, h2 u hu x hx]
      · rw [lowerSimpleExt_of_notMem_left (p := (u, x)) hu]
        exact bot_le
    · rintro ⟨u, x⟩
      by_cases hx : x ∈ D
      · by_cases hu : u ∈ C
        · rw [upperSimpleExt_of_mem (p := (u, x)) hu hx, h1 u hu x hx]
        · rw [upperSimpleExt_of_notMem_left (p := (u, x)) hu hx, h3 u hu x hx]
      · rw [upperSimpleExt_of_notMem_right (p := (u, x)) hx]
        exact le_top

end UpperSimpleExt

section UpperSimpleExtConvex

variable {U X : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup X] [Module ℝ X]
  {C : Set U} {D : Set X} {K : U × X → ℝ}

/-- Let $D$ be convex, and let $K$ be finite and concave-convex on $C \times D$. Then the upper
simple extension $K_2$ is concave-convex on all of $U \times X$.

The proof applies `ConvexAnalysis.concaveConvexFn_lowerSimpleExt` to the swapped function,
through `ConvexAnalysis.upperSimpleExt_eq_saddleSwap` and
`ConvexAnalysis.ConcaveConvexOn.swapReal`. -/
theorem concaveConvexFn_upperSimpleExt (hD : Convex ℝ D)
    (hK : ConcaveConvexOn C D K) :
    ConcaveConvexFn (upperSimpleExt C D K) := by
  rw [upperSimpleExt_eq_saddleSwap]
  exact ConcaveConvexFn.saddleSwap
    (concaveConvexFn_lowerSimpleExt hD hK.swapReal)

end UpperSimpleExtConvex

/-!
### The class $\Omega$ is a full equivalence class

In this section $U$ and $X$ are topological groups, and $\Omega$ is the set of $L$ with
$K_1 \le L \le K_2$.
-/

section FullClass

variable {U X : Type*} [TopologicalSpace U] [AddCommGroup U] [IsTopologicalAddGroup U]
  [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] {C : Set U} {D : Set X}
  {K : U × X → ℝ} {L : U × X → EReal}

omit [TopologicalSpace U] [AddCommGroup U] [IsTopologicalAddGroup U] in
/-- Let $D$ be closed, and let $K(u, \cdot)$ be continuous on $D$ for every $u \in C$. Then the
convex slices of the lower simple extension are closed, so $\operatorname{cl}_2 K_1 = K_1$. -/
theorem partialCl₂_lowerSimpleExt (hDcl : IsClosed D)
    (hcont : ∀ u ∈ C, ContinuousOn (fun x => K (u, x)) D) :
    partialCl₂ (lowerSimpleExt C D K) = lowerSimpleExt C D K := by
  funext p
  obtain ⟨u, x⟩ := p
  by_cases hu : u ∈ C
  · have h : (fun x => partialCl₂ (lowerSimpleExt C D K) (u, x))
        = convexRestrict D fun x => (K (u, x) : EReal) := by
      rw [partialCl₂_slice (lowerSimpleExt C D K) u, lowerSimpleExt_slice₂_of_mem hu]
      exact closedConvex_convexRestrict_coe hDcl (hcont u hu)
    rw [congrFun h x, ← congrFun (lowerSimpleExt_slice₂_of_mem (K := K) hu) x]
  · have h : (fun x => partialCl₂ (lowerSimpleExt C D K) (u, x)) = fun _ => (⊥ : EReal) := by
      rw [partialCl₂_slice (lowerSimpleExt C D K) u, lowerSimpleExt_slice₂_of_notMem hu]
      exact convexCl_const_bot
    rw [congrFun h x, lowerSimpleExt_of_notMem_left (p := (u, x)) hu]

omit [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] in
/-- Let $C$ be closed and nonempty, and let $K(\cdot, x)$ be continuous on $C$ for every $x \in D$.
Then $\operatorname{cl}_1 K_1 = K_2$. -/
theorem partialCl₁_lowerSimpleExt (hCcl : IsClosed C) (hCne : C.Nonempty)
    (hcont : ∀ x ∈ D, ContinuousOn (fun u => K (u, x)) C) :
    partialCl₁ (lowerSimpleExt C D K) = upperSimpleExt C D K := by
  funext p
  obtain ⟨u, x⟩ := p
  by_cases hx : x ∈ D
  · have h : (fun u => partialCl₁ (lowerSimpleExt C D K) (u, x))
        = concaveRestrict C fun u => (K (u, x) : EReal) := by
      rw [partialCl₁_slice (lowerSimpleExt C D K) x, lowerSimpleExt_slice₁_of_mem hx]
      exact closedConcave_concaveRestrict_coe hCcl (hcont x hx)
    rw [congrFun h u, ← congrFun (upperSimpleExt_slice₁_of_mem (K := K) hx) u]
  · obtain ⟨u₀, hu₀⟩ := hCne
    have h : (fun u => partialCl₁ (lowerSimpleExt C D K) (u, x)) = fun _ => (⊤ : EReal) := by
      rw [partialCl₁_slice (lowerSimpleExt C D K) x, lowerSimpleExt_slice₁_of_notMem hx]
      exact concaveCl_eq_top_of_eq_top (x₀ := u₀) (by simp [hu₀])
    rw [congrFun h u, upperSimpleExt_of_notMem_right (p := (u, x)) hx]

omit [TopologicalSpace U] [AddCommGroup U] [IsTopologicalAddGroup U] in
/-- Let $D$ be closed and nonempty, and let $K(u, \cdot)$ be continuous on $D$ for every $u \in C$.
Then $\operatorname{cl}_2 K_2 = K_1$.

The proof applies `ConvexAnalysis.partialCl₁_lowerSimpleExt` to the swapped function:
`ConvexAnalysis.partialCl₂_saddleSwap` exchanges the two closures, and
`ConvexAnalysis.upperSimpleExt_eq_saddleSwap` exchanges the two extensions. -/
theorem partialCl₂_upperSimpleExt (hDcl : IsClosed D) (hDne : D.Nonempty)
    (hcont : ∀ u ∈ C, ContinuousOn (fun x => K (u, x)) D) :
    partialCl₂ (upperSimpleExt C D K) = lowerSimpleExt C D K := by
  rw [upperSimpleExt_eq_saddleSwap, partialCl₂_saddleSwap,
    partialCl₁_lowerSimpleExt hDcl hDne (fun u hu => (hcont u hu).neg),
    upperSimpleExt_eq_saddleSwap, swapReal_swapReal, saddleSwap_saddleSwap]

/-- Let $C$ and $D$ be closed and nonempty, and let $K$ be continuous on $C \times D$ in each
variable separately. Then every member of $\Omega$ is closed. -/
theorem closedSaddleFn_of_mem_saddleClass_simpleExt (hCcl : IsClosed C) (hDcl : IsClosed D)
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hcontD : ∀ u ∈ C, ContinuousOn (fun x => K (u, x)) D)
    (hcontC : ∀ x ∈ D, ContinuousOn (fun u => K (u, x)) C)
    (hL : L ∈ saddleClass (lowerSimpleExt C D K) (upperSimpleExt C D K)) : ClosedSaddleFn L :=
  closedSaddleFn_of_mem_saddleClass (partialCl₁_lowerSimpleExt hCcl hCne hcontC)
    (partialCl₂_upperSimpleExt hDcl hDne hcontD) hL

/-- Let $C$ and $D$ be closed and nonempty, and let $K$ be continuous on $C \times D$ in each
variable separately. Then every member of $\Omega$ is equivalent to the lower simple extension
$K_1$. -/
theorem saddleEquiv_of_mem_saddleClass_simpleExt (hCcl : IsClosed C) (hDcl : IsClosed D)
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hcontD : ∀ u ∈ C, ContinuousOn (fun x => K (u, x)) D)
    (hcontC : ∀ x ∈ D, ContinuousOn (fun u => K (u, x)) C)
    (hL : L ∈ saddleClass (lowerSimpleExt C D K) (upperSimpleExt C D K)) :
    SaddleEquiv (lowerSimpleExt C D K) L :=
  saddleEquiv_of_mem_saddleClass (partialCl₁_lowerSimpleExt hCcl hCne hcontC)
    (partialCl₂_upperSimpleExt hDcl hDne hcontD)
    (mem_saddleClass_left (partialCl₂_upperSimpleExt hDcl hDne hcontD)) hL

/-- Let $U$ and $X$ be topological groups, let $C \subseteq U$ and $D \subseteq X$ be nonempty
closed sets, and let $K \colon U \times X \to \mathbb{R}$ be such that $K(u, \cdot)$ is
continuous on $D$ for every $u \in C$ and $K(\cdot, x)$ is continuous on $C$ for every
$x \in D$. Then for every $L \colon U \times X \to [-\infty, +\infty]$,
$$K_1 \le L \le K_2 \iff L \text{ is equivalent to } K_1.$$
So the extensions of $K$ with the prescribed infinite values off $C \times D$
(`ConvexAnalysis.mem_saddleClass_simpleExt_iff`) form one full equivalence class of closed
functions.

This is Corollary 34.2.4 of [rockafellar1970convex], which asks for $K$ to be continuous on
$C \times D$. Here $K$ needs to be continuous only in each variable separately. The proof uses
the closedness of the slices of the two simple extensions, not the representation by a
bifunction. -/
theorem mem_saddleClass_simpleExt_iff_saddleEquiv (hCcl : IsClosed C) (hDcl : IsClosed D)
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hcontD : ∀ u ∈ C, ContinuousOn (fun x => K (u, x)) D)
    (hcontC : ∀ x ∈ D, ContinuousOn (fun u => K (u, x)) C) :
    L ∈ saddleClass (lowerSimpleExt C D K) (upperSimpleExt C D K) ↔
      SaddleEquiv (lowerSimpleExt C D K) L := by
  refine ⟨saddleEquiv_of_mem_saddleClass_simpleExt hCcl hDcl hCne hDne hcontD hcontC, fun h => ?_⟩
  have h2 : partialCl₂ L = lowerSimpleExt C D K := by
    rw [← h.2, partialCl₂_lowerSimpleExt hDcl hcontD]
  have h1 : partialCl₁ L = upperSimpleExt C D K := by
    rw [← h.1, partialCl₁_lowerSimpleExt hCcl hCne hcontC]
  have hmem := mem_saddleClass_self L
  rw [h1, h2] at hmem
  exact hmem

omit [TopologicalSpace U] [AddCommGroup U] [IsTopologicalAddGroup U] [TopologicalSpace X]
  [AddCommGroup X] [IsTopologicalAddGroup X] in
/-- If $C$ and $D$ are nonempty, then every member of $\Omega$ is proper. -/
theorem properSaddleFn_of_mem_saddleClass_simpleExt (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hL : L ∈ saddleClass (lowerSimpleExt C D K) (upperSimpleExt C D K)) : ProperSaddleFn L :=
  ⟨by
    refine Set.Nonempty.mono (dom₁_mono hL.1) ?_
    rw [dom₁_lowerSimpleExt (K := K) hDne]
    exact hCne, by
    refine Set.Nonempty.mono (dom₂_anti hL.2) ?_
    rw [dom₂_upperSimpleExt (K := K) hCne]
    exact hDne⟩

end FullClass

/-!
### The two brackets of a bifunction on a relative interior

The two brackets $\langle Fu, y \rangle$ and $\langle u, F^* y \rangle$ of a convex bifunction $F$
differ by a concave closure in the first variable. A concave function agrees with its closure on the
relative interior of its effective domain, and the effective domain of
$u \mapsto \langle Fu, y \rangle$ is exactly $\operatorname{dom} F$. So the two brackets are equal
on $\operatorname{ri}(\operatorname{dom} F)$.
-/

section DomBracket

variable {U X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {F : Bifun U X}

/-- Let $F$ be a bifunction from $U$ to $X$, let $\langle \cdot, \cdot \rangle$ be a bilinear
pairing of $X$ with $Y$, and let $y \in Y$. The effective domain of the function $u \mapsto
\langle Fu, y \rangle = \sup_x \bigl(\langle x, y \rangle - (Fu)(x)\bigr)$ is
$$\{u \mid \langle Fu, y \rangle > -\infty\} = \operatorname{dom} F = \{u \mid Fu \not\equiv
  +\infty\}.$$

This is a step of the proof of Corollary 33.2.1 of [rockafellar1970convex]. The bracket is
$-\infty$ exactly where the function $Fu$ is identically $+\infty$. The Lean names are
`ConvexAnalysis.bracket` for the bracket and `ConvexAnalysis.convexDomBifun` for the effective
domain of $F$. -/
theorem concaveDom_bracket (Bx : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (F : Bifun U X) (y : Y) :
    concaveDom (fun u => bracket Bx F u y) = convexDomBifun F := by
  ext u
  change ⊥ < convexConj Bx (F u) y ↔ ∃ x, F u x ≠ ⊤
  rw [bot_lt_iff_ne_bot, ne_eq, convexConj_eq_bot_iff, not_forall]

end DomBracket

section BracketRelint

variable {U V X Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {F : Bifun U X}

/-- Let $U$ be a finite-dimensional real normed space with a compatible pairing $\langle \cdot,
\cdot \rangle \colon U \times V \to \mathbb{R}$, let $\langle \cdot, \cdot \rangle \colon X
\times Y \to \mathbb{R}$ be a bilinear pairing, and let $F$ be a convex bifunction from $U$ to
$X$. For every $u \in \operatorname{ri}(\operatorname{dom} F)$ and every $y \in Y$,
$$\langle Fu, y \rangle = \langle u, F^* y \rangle.$$

This is the first assertion of Corollary 33.2.1 of [rockafellar1970convex]. The left side is
`ConvexAnalysis.bracket`, the supremum $\sup_x (\langle x, y \rangle - (Fu)(x))$. The right side
is `ConvexAnalysis.concaveBracket` of the adjoint $F^*$ (`ConvexAnalysis.convexAdjointBifun`),
the infimum $\inf_v (\langle u, v \rangle - (F^* y)(v))$. -/
theorem bracket_eq_concaveBracket_convexAdjointBifun_of_mem_relint (Bu : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    [IsCompatiblePairing Bu] (Bx : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (hF : ConvexBifun F) {u : U}
    (hu : u ∈ ri (convexDomBifun F)) (y : Y) :
    bracket Bx F u y = concaveBracket Bu (convexAdjointBifun Bu Bx F) u y := by
  rw [congrFun (concaveBracket_convexAdjointBifun_eq_partialCl₁ (Bu := Bu) hF y) u,
    congrFun (partialCl₁_slice (fun p : U × Y => bracket Bx F p.1 p.2) y) u]
  exact ((concaveFn_bracket hF Bx y).concaveCl_eq_of_mem_relint_concaveDom
    (by rw [concaveDom_bracket]; exact hu)).symm

end BracketRelint

section BracketAgreeDual

variable {U V X Y : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [LocallyConvexSpace ℝ U]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  {Bu : U →ₗ[ℝ] V →ₗ[ℝ] ℝ} [IsCompatiblePairing Bu] {Bx : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
  [IsCompatiblePairing Bx] [IsCompatiblePairing Bx.flip] {F : Bifun U X}

/-- Let $U$ and $X$ be locally convex real topological vector spaces, let $\langle \cdot, \cdot
\rangle \colon U \times V \to \mathbb{R}$ be a compatible pairing, let $Y$ be a
finite-dimensional real normed space, and let $\langle \cdot, \cdot \rangle \colon X \times Y
\to \mathbb{R}$ be a pairing that is compatible for both $X$ and $Y$. Let $F$ be a closed convex
bifunction from $U$ to $X$. For every $u \in U$ and every $y \in
\operatorname{ri}(\operatorname{dom} F^*)$,
$$\langle Fu, y \rangle = \langle u, F^* y \rangle.$$

This is the second assertion of Corollary 33.2.1 of [rockafellar1970convex]. The two brackets
differ by the convex closure in $y$. The function $y \mapsto \langle u, F^* y \rangle$ is convex
with effective domain $\operatorname{dom} F^*$, and a convex function agrees with its closure on
the relative interior of its effective domain. Here $Y$ must be finite-dimensional, not $U$. The
set $\operatorname{dom} F^*$ is `ConvexAnalysis.concaveDomBifun` of the adjoint, the $y$ at
which $F^* y$ is not identically $-\infty$. -/
theorem bracket_eq_concaveBracket_convexAdjointBifun_of_mem_relint_concaveDomBifun
    (hF : ConvexBifun F) (hcl : ClosedConvexBifun F) (u : U)
    {y : Y} (hy : y ∈ ri (concaveDomBifun (convexAdjointBifun Bu Bx F))) :
    bracket Bx F u y = concaveBracket Bu (convexAdjointBifun Bu Bx F) u y := by
  have hcl2 : convexCl (fun w => concaveBracket Bu (convexAdjointBifun Bu Bx F) u w) y
      = bracket Bx F u y :=
    congrFun (partialCl₂_concaveBracket_adjoint Bu Bx hF hcl) (u, y)
  rw [← hcl2]
  exact ConvexFn.convexCl_eq_of_mem_relint_convexDom
    (convexFn_concaveBracket (concaveBifun_convexAdjointBifun Bu Bx F) Bu u)
    (by rw [convexDom_concaveBracket]; exact hy)

end BracketAgreeDual

/-!
### The two brackets of a polyhedral bifunction

The previous section proves the equality of the two brackets on the relative interior of an
effective domain, because a convex or concave function agrees with its closure there. A polyhedral
function agrees with its closure on all of its effective domain. So for a polyhedral bifunction the
equality holds on the effective domain itself. Only the pairs with $u \notin \operatorname{dom} F$
and $y \notin \operatorname{dom} F^*$ remain, and there the two brackets are $-\infty$ and
$+\infty$. The half for $u \in \operatorname{dom} F$ needs no properness. The half for
$y \in \operatorname{dom} F^*$ needs it, because it uses $F^{**} = \operatorname{cl} F = F$.
-/

section PolyhedralBrackets

variable {U V X Y : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : Bifun U X}

omit [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- For $u \notin \operatorname{dom} F$ and every $y$, $\langle Fu, y \rangle = -\infty$: the
function $Fu$ is identically $+\infty$, and its conjugate is $-\infty$. -/
theorem bracket_eq_bot_of_notMem_convexDomBifun (Bx : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {u : U}
    (hu : u ∉ convexDomBifun F) (y : Y) : bracket Bx F u y = ⊥ := by
  by_contra hne
  refine hu ?_
  rw [← concaveDom_bracket Bx F y]
  exact bot_lt_iff_ne_bot.2 hne

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- Let $G$ be a bifunction from $Y$ to $V$. For $y \notin \operatorname{dom} G$ and every $u$, the
concave bracket $\langle u, G y \rangle = \inf_v (\langle u, v \rangle - (G y)(v))$ is
$+\infty$. This is the mirror of `ConvexAnalysis.bracket_eq_bot_of_notMem_convexDomBifun`. -/
theorem concaveBracket_eq_top_of_notMem_concaveDomBifun (Bu : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (G : Bifun Y V) (u : U) {y : Y} (hy : y ∉ concaveDomBifun G) :
    concaveBracket Bu G u y = ⊤ := by
  by_contra hne
  refine hy ?_
  rw [← convexDom_concaveBracket Bu G u]
  exact lt_top_iff_ne_top.2 hne

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
/-- Let $U$ and $X$ be finite-dimensional real normed spaces, let $\langle \cdot, \cdot \rangle
\colon U \times V \to \mathbb{R}$ be a compatible pairing, and let $F$ be a polyhedral convex
bifunction from $U$ to $X$. For every $u \in \operatorname{dom} F$ and every $y$, $\langle Fu, y
\rangle = \langle u, F^* y \rangle$. This strengthens
`ConvexAnalysis.bracket_eq_concaveBracket_convexAdjointBifun_of_mem_relint`, which asks for
$u \in \operatorname{ri}(\operatorname{dom} F)$.

The two brackets differ by the concave closure in $u$. The function
$u \mapsto \langle Fu, y \rangle$ is polyhedral concave with effective domain
$\operatorname{dom} F$, and a polyhedral function agrees with its closure on all of its
effective domain. Properness of $F$ is not used. -/
theorem bracket_eq_concaveBracket_convexAdjointBifun_of_mem_convexDomBifun (Bu : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    [IsCompatiblePairing Bu] (Bx : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (hF : PolyhedralBifun F) {u : U}
    (hu : u ∈ convexDomBifun F) (y : Y) :
    bracket Bx F u y = concaveBracket Bu (convexAdjointBifun Bu Bx F) u y := by
  rw [congrFun (concaveBracket_convexAdjointBifun_eq_partialCl₁ (Bu := Bu)
      (PolyhedralBifun.convexBifun hF) y) u,
    congrFun (partialCl₁_slice (fun p : U × Y => bracket Bx F p.1 p.2) y) u]
  exact (concaveCl_eq_of_mem_concaveDom (polyhedralFn_neg_bracket hF Bx y)
    (by rw [concaveDom_bracket]; exact hu)).symm

/-- Let $U$, $V$, $X$ and $Y$ be finite-dimensional real normed spaces with compatible pairings
$U \times V \to \mathbb{R}$ and $X \times Y \to \mathbb{R}$, the second compatible on both
sides. Let $F$ be a proper polyhedral convex bifunction from $U$ to $X$. For every $u$ and every
$y \in \operatorname{dom} F^*$, $\langle Fu, y \rangle = \langle u, F^* y \rangle$.

The brackets differ by the convex closure in $y$ once $\operatorname{cl} F = F$, which follows
from properness and polyhedrality. The function $y \mapsto \langle u, F^* y \rangle$ is
polyhedral convex with effective domain $\operatorname{dom} F^*$, so the closure does not change
it there. -/
theorem bracket_eq_concaveBracket_convexAdjointBifun_of_mem_concaveDomBifun (Bu : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    [IsCompatiblePairing Bu] (Bx : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) [IsCompatiblePairing Bx]
    [IsCompatiblePairing Bx.flip] (hF : PolyhedralBifun F) (hp : ProperConvex (graphFn F)) (u : U)
    {y : Y} (hy : y ∈ concaveDomBifun (convexAdjointBifun Bu Bx F)) :
    bracket Bx F u y = concaveBracket Bu (convexAdjointBifun Bu Bx F) u y := by
  have hcl : convexCl (fun w => concaveBracket Bu (convexAdjointBifun Bu Bx F) u w) y
      = bracket Bx F u y :=
    congrFun (partialCl₂_concaveBracket_adjoint Bu Bx (PolyhedralBifun.convexBifun hF)
      (closedConvexBifun_of_polyhedralBifun hF hp)) (u, y)
  rw [← hcl]
  refine PolyhedralFn.convexCl_eq_of_mem_convexDom
    (polyhedralFn_concaveBracket (polyhedralFn_neg_graphFn_convexAdjointBifun Bu Bx hF) Bu u) ?_
  rw [convexDom_concaveBracket]
  exact hy

/-- Let $U$, $V$, $X$ and $Y$ be finite-dimensional real normed spaces, let $\langle \cdot, \cdot
\rangle \colon U \times V \to \mathbb{R}$ be a compatible pairing, and let $\langle \cdot, \cdot
\rangle \colon X \times Y \to \mathbb{R}$ be a pairing that is compatible for both $X$ and $Y$.
Let $F$ be a polyhedral convex bifunction from $U$ to $X$ whose graph function
$(u, x) \mapsto (Fu)(x)$ is proper. If $u \in \operatorname{dom} F$ or
$y \in \operatorname{dom} F^*$, then
$$\langle Fu, y \rangle = \langle u, F^* y \rangle.$$
For the remaining pairs, $\langle Fu, y \rangle = -\infty$ and
$\langle u, F^* y \rangle = +\infty$
(`ConvexAnalysis.bracket_eq_bot_and_concaveBracket_eq_top`).

This is Corollary 33.2.2 of [rockafellar1970convex]. Polyhedrality is
`ConvexAnalysis.PolyhedralBifun`, the polyhedrality of the graph function. -/
theorem bracket_eq_concaveBracket_convexAdjointBifun_of_polyhedral (Bu : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    [IsCompatiblePairing Bu] (Bx : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) [IsCompatiblePairing Bx]
    [IsCompatiblePairing Bx.flip] (hF : PolyhedralBifun F) (hp : ProperConvex (graphFn F)) (u : U)
    (y : Y) (h : u ∈ convexDomBifun F ∨ y ∈ concaveDomBifun (convexAdjointBifun Bu Bx F)) :
    bracket Bx F u y = concaveBracket Bu (convexAdjointBifun Bu Bx F) u y :=
  h.elim (fun hu => bracket_eq_concaveBracket_convexAdjointBifun_of_mem_convexDomBifun Bu Bx
      hF hu y)
    fun hy => bracket_eq_concaveBracket_convexAdjointBifun_of_mem_concaveDomBifun Bu Bx hF hp u hy

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] in
/-- For $u \notin \operatorname{dom} F$ and $y \notin \operatorname{dom} F^*$,
$\langle Fu, y \rangle = -\infty$ and $\langle u, F^* y \rangle = +\infty$. Neither
polyhedrality nor properness is used. -/
theorem bracket_eq_bot_and_concaveBracket_eq_top (Bu : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (Bx : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {u : U} (hu : u ∉ convexDomBifun F) {y : Y}
    (hy : y ∉ concaveDomBifun (convexAdjointBifun Bu Bx F)) :
    bracket Bx F u y = ⊥ ∧ concaveBracket Bu (convexAdjointBifun Bu Bx F) u y = ⊤ :=
  ⟨bracket_eq_bot_of_notMem_convexDomBifun Bx hu y,
    concaveBracket_eq_top_of_notMem_concaveDomBifun Bu (convexAdjointBifun Bu Bx F) u hy⟩

end PolyhedralBrackets

/-!
### The bifunction behind a finite continuous saddle-function

The two simple extensions of a finite continuous saddle-function on a closed $C \times D$ are
related by $\operatorname{cl}_1 K_1 = K_2$ and $\operatorname{cl}_2 K_2 = K_1$. This is what the
representation by a closed convex bifunction needs, and both equations are proved in the section on
the class $\Omega$.
-/

section SimpleExtClosed

variable {U Y : Type*} [TopologicalSpace U] [AddCommGroup U] [IsTopologicalAddGroup U]
  [TopologicalSpace Y] [AddCommGroup Y] [IsTopologicalAddGroup Y] {C : Set U} {D : Set Y}
  {K : U × Y → ℝ}

/-- Let $C$ and $D$ be closed and nonempty, and let $K$ be continuous on $C \times D$ in each
variable separately. Then the lower simple extension $K_1$ is lower closed: $\operatorname{cl}_2
\operatorname{cl}_1 K_1 = K_1$. -/
theorem lowerClosedFn_lowerSimpleExt (hCcl : IsClosed C) (hDcl : IsClosed D) (hCne : C.Nonempty)
    (hDne : D.Nonempty) (hcontD : ∀ u ∈ C, ContinuousOn (fun x => K (u, x)) D)
    (hcontC : ∀ x ∈ D, ContinuousOn (fun u => K (u, x)) C) :
    LowerClosedFn (lowerSimpleExt C D K) := by
  rw [lowerClosedFn_iff, lowerCl_def, partialCl₁_lowerSimpleExt hCcl hCne hcontC,
    partialCl₂_upperSimpleExt hDcl hDne hcontD]

/-- Let $C$ and $D$ be closed and nonempty, and let $K$ be continuous on $C \times D$ in each
variable separately. Then the upper simple extension $K_2$ is upper closed: $\operatorname{cl}_1
\operatorname{cl}_2 K_2 = K_2$. -/
theorem upperClosedFn_upperSimpleExt (hCcl : IsClosed C) (hDcl : IsClosed D) (hCne : C.Nonempty)
    (hDne : D.Nonempty) (hcontD : ∀ u ∈ C, ContinuousOn (fun x => K (u, x)) D)
    (hcontC : ∀ x ∈ D, ContinuousOn (fun u => K (u, x)) C) :
    UpperClosedFn (upperSimpleExt C D K) := by
  rw [upperClosedFn_iff, upperCl_def, partialCl₂_upperSimpleExt hDcl hDne hcontD,
    partialCl₁_lowerSimpleExt hCcl hCne hcontC]

end SimpleExtClosed

section SimpleExtBifun

variable {U V X Y : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [LocallyConvexSpace ℝ U]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
  {C : Set U} {D : Set Y} {K : U × Y → ℝ}

/-- Let $U$, $X$ and $Y$ be locally convex real topological vector spaces, let $\langle \cdot, \cdot
\rangle \colon U \times V \to \mathbb{R}$ be a compatible pairing, and let $\langle \cdot, \cdot
\rangle \colon X \times Y \to \mathbb{R}$ be a pairing that is compatible for both $X$ and $Y$.
Let $C \subseteq U$ be nonempty, closed and convex, let $D \subseteq Y$ be nonempty and closed,
and let $K \colon U \times Y \to \mathbb{R}$ be concave-convex on $C \times D$, with
$K(u, \cdot)$ continuous on $D$ for every $u \in C$ and $K(\cdot, y)$ continuous on $C$ for
every $y \in D$. Then there is exactly one closed convex bifunction $F$ from $U$ to $X$ whose
brackets are the two simple extensions of $K$:
$$\langle Fu, y \rangle = K_1(u, y), \qquad \langle u, F^* y \rangle = K_2(u, y) \qquad
  \text{for all } u, y.$$

The explicit formulas for $F$ and $F^*$ are the conjugate and the concave conjugate of the
slices of $K_1$ and $K_2$. The convexity of $D$ is part of the hypothesis that $K$ is
concave-convex on $C \times D$ (`ConvexAnalysis.ConcaveConvexOn`). -/
theorem exists_unique_bifun_of_simpleExt (Bu : U →ₗ[ℝ] V →ₗ[ℝ] ℝ) [IsCompatiblePairing Bu]
    (Bx : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) [IsCompatiblePairing Bx] [IsCompatiblePairing Bx.flip]
    (hC : Convex ℝ C) (hCcl : IsClosed C) (hDcl : IsClosed D) (hCne : C.Nonempty)
    (hK : ConcaveConvexOn C D K)
    (hDne : D.Nonempty) (hcontD : ∀ u ∈ C, ContinuousOn (fun x => K (u, x)) D)
    (hcontC : ∀ x ∈ D, ContinuousOn (fun u => K (u, x)) C) :
    ∃! F : Bifun U X, ConvexBifun F ∧ ClosedConvexBifun F ∧
      (fun p : U × Y => bracket Bx F p.1 p.2) = lowerSimpleExt C D K ∧
      (fun p : U × Y => concaveBracket Bu (convexAdjointBifun Bu Bx F) p.1 p.2)
        = upperSimpleExt C D K :=
  exists_unique_bifun_of_closure_pair Bu Bx (concaveConvexFn_lowerSimpleExt hC hK)
    (partialCl₁_lowerSimpleExt hCcl hCne hcontC) (partialCl₂_upperSimpleExt hDcl hDne hcontD)

end SimpleExtBifun

end ConvexAnalysis
