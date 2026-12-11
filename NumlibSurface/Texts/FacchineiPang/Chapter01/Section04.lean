/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.EReal.Basic
import Mathlib.Order.SaddlePoint
import Numlib.Analysis.Variational.Inequality.NashEquilibrium
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section04.Semidefinite

/-!
# Saddle problems and Nash equilibrium

Section 1.4 of [facchinei2003finite] gives applications of variational inequalities.
The saddle point theorem uses extended real partial values. For Nash equilibrium, the ambient
Euclidean space is represented as a finite Hilbert product with one block per player.
-/

namespace FacchineiPang.Chapter01

section Saddle

variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}

/-- A saddle point in §1.4.1 of [facchinei2003finite] belongs to $X \times Y$ and minimizes the
first argument and maximizes the second argument separately. -/
def IsSaddlePoint (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ IsSaddlePointOn X Y L x y

/-- Equation (1.4.1) of [facchinei2003finite] expresses the saddle condition as two inequalities
between values at feasible points. -/
theorem equation_1_4_1 {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    IsSaddlePoint X Y L x y ↔
      x ∈ X ∧ y ∈ Y ∧ ∀ u ∈ X, ∀ v ∈ Y, L x v ≤ L x y ∧ L x y ≤ L u y := by
  constructor
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, fun u hu v hv => ⟨h x hx v hv, h u hu y hy⟩⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, fun u hu v hv => (h u hu v hv).1.trans (h u hu v hv).2⟩

/-- The upper value $\varphi(x) = \sup_{v \in Y}L(x,v)$ of a saddle problem. -/
noncomputable def saddleUpperValue (Y : Set (EuclideanSpace ℝ (Fin m)))
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨆ v ∈ Y, (L x v : EReal)

/-- The lower value $\psi(y) = \inf_{u \in X}L(u,y)$ of a saddle problem. -/
noncomputable def saddleLowerValue (X : Set (EuclideanSpace ℝ (Fin n)))
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ u ∈ X, (L u y : EReal)

/-- **Theorem 1.4.1**, inequality (1.4.4) of [facchinei2003finite].
The maximin value is at most the minimax value. -/
theorem theorem_1_4_1_weak_duality :
    (⨆ y ∈ Y, saddleLowerValue X L y) ≤ ⨅ x ∈ X, saddleUpperValue Y L x :=
  iSup₂_iInf₂_le_iInf₂_iSup₂ X Y fun x y => (L x y : EReal)

private theorem isSaddlePoint_iff_values {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ X) (hy : y ∈ Y) :
    IsSaddlePoint X Y L x y ↔
      saddleUpperValue Y L x = saddleLowerValue X L y ∧
        saddleLowerValue X L y = (L x y : EReal) := by
  have hcoe :
      IsSaddlePointOn X Y (fun a b => (L a b : EReal)) x y ↔ IsSaddlePointOn X Y L x y := by
    simp only [IsSaddlePointOn, EReal.coe_le_coe_iff]
  rw [IsSaddlePoint, ← hcoe, isSaddlePointOn_iff hx hy]
  simp only [hx, hy, true_and, saddleUpperValue, saddleLowerValue]
  exact ⟨fun ⟨hu, hl⟩ => ⟨hu.trans hl.symm, hl⟩, fun ⟨heq, hl⟩ => ⟨heq.trans hl, hl⟩⟩

/-- **Theorem 1.4.1** of [facchinei2003finite].
For a feasible pair, the saddle-point condition is equivalent to attainment of the minimax
and maximin problems without a gap. It is also equivalent to both partial values equalling
the saddle function at the pair. -/
theorem theorem_1_4_1 {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ X) (hy : y ∈ Y) :
    (IsSaddlePoint X Y L x y ↔
      IsMinOn (saddleUpperValue Y L) X x ∧ IsMaxOn (saddleLowerValue X L) Y y ∧
        (⨅ u ∈ X, saddleUpperValue Y L u) = ⨆ v ∈ Y, saddleLowerValue X L v) ∧
    (IsSaddlePoint X Y L x y ↔
      saddleUpperValue Y L x = saddleLowerValue X L y ∧
        saddleLowerValue X L y = (L x y : EReal)) := by
  have hgap_iff (hmin : IsMinOn (saddleUpperValue Y L) X x)
      (hmax : IsMaxOn (saddleLowerValue X L) Y y) :
      ((⨅ u ∈ X, saddleUpperValue Y L u) = ⨆ v ∈ Y, saddleLowerValue X L v) ↔
        saddleUpperValue Y L x = saddleLowerValue X L y := by
    rw [← iInf_subtype'', ← iSup_subtype'', hmin.iInf_eq hx, hmax.iSup_eq hy]
  refine ⟨?_, isSaddlePoint_iff_values hx hy⟩
  constructor
  · intro hs
    have ⟨heq, hl⟩ := (isSaddlePoint_iff_values hx hy).mp hs
    have hu := heq.trans hl
    have hmin : IsMinOn (saddleUpperValue Y L) X x := by
      rw [isMinOn_iff]
      intro u huX
      rw [hu]
      exact (EReal.coe_le_coe_iff.mpr (hs.2.2 u huX y hy)).trans
        (le_iSup₂_of_le y hy le_rfl)
    have hmax : IsMaxOn (saddleLowerValue X L) Y y := by
      rw [isMaxOn_iff]
      intro v hvY
      rw [hl]
      exact (iInf₂_le_of_le x hx le_rfl).trans
        (EReal.coe_le_coe_iff.mpr (hs.2.2 x hx v hvY))
    exact ⟨hmin, hmax, (hgap_iff hmin hmax).mpr heq⟩
  · rintro ⟨hmin, hmax, hgap⟩
    have heq := (hgap_iff hmin hmax).mp hgap
    refine (isSaddlePoint_iff_values hx hy).mpr
      ⟨heq, le_antisymm (iInf₂_le_of_le x hx le_rfl) ?_⟩
    rw [← heq]
    exact le_iSup₂_of_le y hy le_rfl

end Saddle

section Nash

variable {N : ℕ} {n : Fin N → ℕ}

local notation "Strategy" => (fun i : Fin N => EuclideanSpace ℝ (Fin (n i)))
local notation "Profile" => PiLp 2 Strategy

/-- A Nash equilibrium of the finite game in §1.4.2 of [facchinei2003finite] is a feasible
profile such that no player can lower their cost by changing only their own strategy. -/
abbrev IsNashEquilibrium (K : ∀ i, Set (Strategy i)) (cost : Fin N → Profile → ℝ)
    (x : Profile) : Prop :=
  NashGame.IsEquilibrium (fun _ => K) cost x

/-- **Proposition 1.4.2** of [facchinei2003finite].
If the strategy sets are closed and convex and each unilateral cost is convex and continuously
differentiable, the Nash equilibria are the VI solutions over the product of the strategy sets
for the map with each player's own-strategy gradient as its block. -/
theorem proposition_1_4_2 {K : ∀ i, Set (Strategy i)} {cost : Fin N → Profile → ℝ}
    {x : Profile} (_hclosed : ∀ i, IsClosed (K i)) (hconv : ∀ i z,
      ConvexOn ℝ (K i) (NashGame.unilateralCost cost i z))
    (hsmooth : ∀ i z, ContDiff ℝ 1 (NashGame.unilateralCost cost i z)) :
    IsNashEquilibrium K cost x ↔
      IsVariationalInequalitySolution (NashGame.partialGradient cost) 0 0 {y | ∀ i, y i ∈ K i} x :=
  NashGame.isEquilibrium_iff_isVariationalInequalitySolution (fun i => hconv i x)
    (fun i y _ => (hsmooth i x).differentiable one_ne_zero y)

end Nash

end FacchineiPang.Chapter01
