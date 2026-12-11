/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.TietzeExtension
import Numlib.Analysis.Variational.Inequality.Coercivity
import Numlib.Analysis.Variational.Inequality.Existence
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Facchinei and Pang, Section 2.2: Existence results

This section of [facchinei2003finite] develops existence results for standard variational
inequalities. A continuous field on a nonempty compact convex feasible set has a nonempty
compact solution set. Nonnegative radial behavior on a bounded neighborhood's frontier
also yields a solution, and coercivity ensures compactness of the solution set on an unbounded
feasible set. The unrestricted and restricted problems have the same solutions
in the interior of the restriction.

## Main results

* Lemma 2.2.2, `FacchineiPang.Chapter02.lemma_2_2_2` extends a continuous map from a closed set.
* Proposition 2.2.3(a) ⇒ (b), `FacchineiPang.Chapter02.proposition_2_2_3_a_b` passes from a
  bounded negative radial sublevel set to a nonnegative boundary sign.
* Proposition 2.2.3(b) ⇒ (c), `FacchineiPang.Chapter02.proposition_2_2_3_b_c` gives a solution
  from the boundary sign.
* Proposition 2.2.3, `FacchineiPang.Chapter02.proposition_2_2_3_compact` gives a nonempty compact
  solution set under boundedness of the weak radial sublevel set.
* Corollary 2.2.5, `FacchineiPang.Chapter02.corollary_2_2_5` gives compact existence.
* Corollary 2.2.6, `FacchineiPang.Chapter02.corollary_2_2_6` gives existence when the field is
  radially nonnegative throughout the feasible set.
* Proposition 2.2.7, `FacchineiPang.Chapter02.proposition_2_2_7` gives compact existence from
  coercivity at infinity.
* Proposition 2.2.8, `FacchineiPang.Chapter02.proposition_2_2_8` characterizes existence by
  localization.

## Deviations from the source

* **Corollary 2.2.5** (correction). The feasible set is assumed nonempty, since the empty set
  is compact and convex and its variational inequality has no solution.
-/

open Bornology Filter Set

open scoped Topology
open FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n m : ℕ}

/-- **Lemma 2.2.2** of [facchinei2003finite] (Tietze extension theorem). Let $S$ be a nonempty
closed subset of $\mathbb R^n$ and let $\Phi:S\to\mathbb R^m$ be continuous. There exists a
continuous $\bar\Phi:\mathbb R^n\to\mathbb R^m$ that agrees with $\Phi$ on $S$. -/
theorem lemma_2_2_2 {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsClosed S)
    (_hne : S.Nonempty) (Φ : C(S, EuclideanSpace ℝ (Fin m))) :
    ∃ Φ' : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin m)), ∀ x : S, Φ' x = Φ x := by
  let _ : TietzeExtension (EuclideanSpace ℝ (Fin m)) :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin m => ℝ))
  obtain ⟨g, hg⟩ := Φ.exists_restrict_eq hS
  exact ⟨g, fun x => congrArg (fun f : C(S, EuclideanSpace ℝ (Fin m)) => f x) hg⟩

/-- **Proposition 2.2.3(a) ⇒ (b)** of [facchinei2003finite]. Let $K\subseteq\mathbb R^n$ be
closed convex and $F$ continuous on $K$. If the set of $x\in K$ with
$\langle F(x),x-u\rangle<0$ is bounded for some $u\in K$, there is a reference point in
$K\cap\Omega$ for a bounded open set $\Omega$ whose frontier in $K$ has nonnegative radial
component about that reference point. -/
theorem proposition_2_2_3_a_b {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (_hclosed : IsClosed K) (_hK : Convex ℝ K) (_hF : ContinuousOn F K)
    (ha : ∃ u ∈ K, IsBounded {x ∈ K | inner ℝ (F x) (x - u) < 0}) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω ∧ IsBounded Ω ∧
      ∃ u ∈ K ∩ Ω, ∀ x ∈ K, x ∈ frontier Ω → 0 ≤ inner ℝ (F x) (x - u) := by
  obtain ⟨u, hu, hB⟩ := ha
  obtain ⟨Ω, hΩ, hΩb, huΩ, hRad⟩ :=
    exists_bounded_open_radial_nonneg_of_isBounded_radial_neg hu hB
  exact ⟨Ω, hΩ, hΩb, u, huΩ, hRad⟩

/-- **Proposition 2.2.3(b) ⇒ (c)** of [facchinei2003finite]. Let $K\subseteq\mathbb R^n$ be
closed convex and $F$ continuous on $K$. If some reference point $u\in K$ lies in a bounded
open set $\Omega$ such that $\langle F(x),x-u\rangle\ge 0$ along the frontier of $\Omega$
in $K$, then the variational inequality has a solution. -/
theorem proposition_2_2_3_b_c {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hclosed : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (hb : ∃ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω ∧ IsBounded Ω ∧
      ∃ u ∈ K ∩ Ω, ∀ x ∈ K, x ∈ frontier Ω → 0 ≤ inner ℝ (F x) (x - u)) :
    (solutionSet K F).Nonempty := by
  obtain ⟨Ω, hΩ, hΩb, u, hU, hRad⟩ := hb
  obtain ⟨x, -, hx⟩ := exists_isVariationalInequalitySolution_of_frontier
    hclosed hK hF hΩ hΩb hU.1 hU.2 hRad
  exact ⟨x, hx⟩

/-- **Proposition 2.2.3** of [facchinei2003finite], compactness clause. Let $K\subseteq\mathbb R^n$
be closed convex and $F$ continuous on $K$. If some $u\in K$ has a bounded weak radial sublevel
set $\{x\in K\mid \langle F(x),x-u\rangle\le 0\}$, the solution set is nonempty and compact. -/
theorem proposition_2_2_3_compact {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hclosed : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (h : ∃ u ∈ K, IsBounded {x ∈ K | inner ℝ (F x) (x - u) ≤ 0}) :
    (solutionSet K F).Nonempty ∧ IsCompact (solutionSet K F) := by
  obtain ⟨u, hu, hB⟩ := h
  exact compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
    hclosed hK hF hu hB

/-- **Corollary 2.2.5** of [facchinei2003finite]. Let $K$ be a nonempty compact convex subset
of $\mathbb R^n$ and let $F:K\to\mathbb R^n$ be continuous. Then the solution set
$\operatorname{SOL}(K,F)$ is nonempty and compact.

**Correction.** The printed statement omits nonemptiness of $K$. With $K=\varnothing$,
feasibility alone rules out any solution. -/
theorem corollary_2_2_5 {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hne : K.Nonempty) (hc : IsCompact K) (hK : Convex ℝ K) (hF : ContinuousOn F K) :
    (solutionSet K F).Nonempty ∧ IsCompact (solutionSet K F) :=
  compact_nonempty_setOf_isVariationalInequalitySolution hne hc hK hF

/-- **Corollary 2.2.6** of [facchinei2003finite]. Let $K\subseteq\mathbb R^n$ be closed convex
and $F$ continuous on $K$. If $\langle F(x),x-u\rangle\ge 0$ for all $x\in K$ about some
$u\in K$, the variational inequality has a solution. -/
theorem corollary_2_2_6 {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hclosed : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (h : ∃ u ∈ K, ∀ x ∈ K, 0 ≤ inner ℝ (F x) (x - u)) :
    (solutionSet K F).Nonempty := by
  obtain ⟨u, hu, hRad⟩ := h
  apply proposition_2_2_3_b_c hclosed hK hF
  apply proposition_2_2_3_a_b hclosed hK hF
  refine ⟨u, hu, ?_⟩
  have hempty : {x ∈ K | inner ℝ (F x) (x - u) < 0} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact hx.2.not_ge (hRad x hx.1)
  rw [hempty]
  exact isBounded_empty

/-- **Proposition 2.2.7** of [facchinei2003finite]. Let $K\subseteq\mathbb R^n$ be closed convex
and $F$ continuous on $K$. If some $u\in K$ and $\zeta\ge 0$ satisfy
$$\liminf_{\substack{x\in K\\\|x\|\to\infty}}
  \frac{\langle F(x),x-u\rangle}{\|x\|^\zeta}>0,$$
then the variational inequality has a nonempty compact solution set. The values of the
ratio are viewed in the extended real line before taking the liminf. -/
theorem proposition_2_2_7 {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hclosed : IsClosed K) (hK : Convex ℝ K) (hF : ContinuousOn F K)
    (h : ∃ u ∈ K, ∃ ζ : ℝ, 0 ≤ ζ ∧
      0 < liminf (fun x => ((inner ℝ (F x) (x - u) / ‖x‖ ^ ζ : ℝ) : EReal))
        (cobounded _ ⊓ 𝓟 K)) :
    (solutionSet K F).Nonempty ∧ IsCompact (solutionSet K F) := by
  obtain ⟨u, hu, ζ, -, hlim⟩ := h
  refine proposition_2_2_3_compact hclosed hK hF ⟨u, hu, ?_⟩
  rw [isBounded_def]
  have hev := eventually_inf_principal.mp (eventually_lt_of_lt_liminf hlim)
  refine hev.mono fun x hx hmem => ?_
  have hle : inner ℝ (F x) (x - u) / ‖x‖ ^ ζ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hmem.2 (Real.rpow_nonneg (norm_nonneg _) _)
  exact (hx hmem.1).not_ge (by simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr hle)

/-- **Proposition 2.2.8** of [facchinei2003finite]. Let $K\subseteq\mathbb R^n$ be closed convex
and let $F:K\to\mathbb R^n$ be continuous. The solution set of the variational inequality on
$K$ is nonempty if and only if there is a closed set $E\subseteq\mathbb R^n$ with nonempty
interior for which the variational inequality on $K\cap E$ has a solution in $\operatorname{int} E$.
-/
theorem proposition_2_2_8 {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (_hclosed : IsClosed K) (hK : Convex ℝ K) (_hF : ContinuousOn F K) :
    (solutionSet K F).Nonempty ↔
      ∃ E : Set (EuclideanSpace ℝ (Fin n)), IsClosed E ∧ (interior E).Nonempty ∧
        ∃ x ∈ interior E, x ∈ solutionSet (K ∩ E) F :=
  exists_isVariationalInequalitySolution_iff_exists_inter hK

end FacchineiPang.Chapter02
