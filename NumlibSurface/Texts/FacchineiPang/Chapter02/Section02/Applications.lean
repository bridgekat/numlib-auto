/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Saddle.Compact
import Numlib.Analysis.Variational.Inequality.NashEquilibrium
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section04

/-!
# Facchinei and Pang, Section 2.2.1: Applications to source problems

In [facchinei2003finite], compact existence applies to Nash equilibria and saddle points.
Both solution sets are nonempty and compact under the respective convexity hypotheses.

## Main results

* Proposition 2.2.9, `FacchineiPang.Chapter02.proposition_2_2_9` gives existence of Nash equilibria.
* Corollary 2.2.10, `FacchineiPang.Chapter02.corollary_2_2_10` gives saddle-point existence and the
  minimax equality.

## Deviations from the source

* **Proposition 2.2.9** (correction). The strategy sets are assumed nonempty. An empty strategy
  set rules out feasibility of every profile.
* **Corollary 2.2.10** (correction). Both feasible sets are assumed nonempty. An empty factor
  rules out a feasible saddle point.
-/

open Set
open FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

section Nash

variable {N : ℕ} {n : Fin N → ℕ}

local notation "Strategy" => (fun i : Fin N => EuclideanSpace ℝ (Fin (n i)))
local notation "Profile" => PiLp 2 Strategy

/-- **Proposition 2.2.9** of [facchinei2003finite]. In a finite game, suppose each strategy set
$K_i\subseteq\mathbb R^{n_i}$ is nonempty, compact and convex. Suppose each cost $\theta_i$ is
continuously differentiable in the full profile and convex in player $i$'s strategy with the
opponents' strategies fixed. The set of Nash equilibrium profiles is nonempty and compact.

**Correction.** The printed statement omits the nonemptiness of the strategy sets. A player with
an empty strategy set makes every profile infeasible. -/
theorem proposition_2_2_9 {K : ∀ i, Set (Strategy i)} {cost : Fin N → Profile → ℝ}
    (hne : ∀ i, (K i).Nonempty) (hc : ∀ i, IsCompact (K i))
    (hconv : ∀ i z, ConvexOn ℝ (K i) (NashGame.unilateralCost cost i z))
    (hsmooth : ∀ i, ContDiff ℝ 1 (cost i)) :
    {x | IsNashEquilibrium K cost x}.Nonempty ∧ IsCompact {x | IsNashEquilibrium K cost x} :=
  NashGame.compact_nonempty_isEquilibrium hne hc hconv hsmooth

end Nash

section Saddle

variable {n m : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)
local notation "Rᵐ" => EuclideanSpace ℝ (Fin m)

/-- **Corollary 2.2.10** of [facchinei2003finite]. Let $X\subseteq\mathbb R^n$ and
$Y\subseteq\mathbb R^m$ be nonempty compact convex sets. If $L:X\times Y\to\mathbb R$ is
continuously differentiable, convex in the first variable and concave in the second,
then its saddle-point set is nonempty and compact, and
$$\min_{x\in X}\max_{y\in Y} L(x,y)=\max_{y\in Y}\min_{x\in X}L(x,y).$$

**Correction.** Both feasible sets must be nonempty, since a saddle point is a feasible pair. -/
theorem corollary_2_2_10 {X : Set (Rⁿ)}
    {Y : Set (Rᵐ)}
    {L : Rⁿ → Rᵐ → ℝ}
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hXv : Convex ℝ X) (hYv : Convex ℝ Y)
    (hXc : IsCompact X) (hYc : IsCompact Y)
    (hL : ContDiffOn ℝ 1 (fun p => L p.1 p.2) (X ×ˢ Y))
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x => L x y))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (L x)) :
    {p : Rⁿ × Rᵐ | IsSaddlePoint X Y L p.1 p.2}.Nonempty ∧
      IsCompact {p : Rⁿ × Rᵐ | IsSaddlePoint X Y L p.1 p.2} ∧
      (⨅ x ∈ X, saddleUpperValue Y L x) = ⨆ y ∈ Y, saddleLowerValue X L y := by
  have hLx (y) (hy : y ∈ Y) : ContinuousOn (fun x => L x y) X :=
    hL.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, hy⟩)
  have hLy (x) (hx : x ∈ X) : ContinuousOn (L x) Y :=
    hL.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hx, hy⟩)
  have hEq : {p : Rⁿ × Rᵐ | IsSaddlePoint X Y L p.1 p.2} =
      {p | p ∈ X ×ˢ Y ∧ IsSaddlePointOn X Y L p.1 p.2} := by
    ext p
    exact and_assoc.symm
  have ⟨hne, hc⟩ := compact_nonempty_setOf_isSaddlePointOn hXne hYne
    hXv hYv hXc hYc hLx hLy hconv hconc
  rw [← hEq] at hne hc
  obtain ⟨p, hp⟩ := hne
  exact ⟨⟨p, hp⟩, hc, ((theorem_1_4_1 hp.1 hp.2.1).1.mp hp).2.2⟩

end Saddle

end FacchineiPang.Chapter02
