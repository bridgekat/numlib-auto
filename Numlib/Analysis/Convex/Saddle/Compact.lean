/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Sion

/-!
# Saddle points on compact convex sets

A separately continuous convex-concave function on the product of two nonempty compact
convex sets has a nonempty compact set of saddle points.

## Main results

* `compact_nonempty_setOf_isSaddlePointOn` gives nonemptiness and compactness of the saddle set.
-/

open Set

/-- Let $X$ and $Y$ be nonempty compact convex sets in real topological vector spaces and let
$L:X\times Y\to\mathbb R$ be separately continuous, convex in the first variable and concave
in the second. The set of saddle points in $X\times Y$ is nonempty and compact. Existence
follows from Sion's theorem, and the cross inequalities defining saddle points are closed
on the compact product. -/
theorem compact_nonempty_setOf_isSaddlePointOn
    {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {X : Set E} {Y : Set F} {L : E → F → ℝ}
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hXv : Convex ℝ X) (hYv : Convex ℝ Y)
    (hXc : IsCompact X) (hYc : IsCompact Y)
    (hLx : ∀ y ∈ Y, ContinuousOn (fun x => L x y) X)
    (hLy : ∀ x ∈ X, ContinuousOn (L x) Y)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x => L x y))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (L x)) :
    {p : E × F | p ∈ X ×ˢ Y ∧ IsSaddlePointOn X Y L p.1 p.2}.Nonempty ∧
      IsCompact {p : E × F | p ∈ X ×ˢ Y ∧ IsSaddlePointOn X Y L p.1 p.2} := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Sion.exists_isSaddlePointOn hXne hXv hXc
    (fun y hy => (hLx y hy).lowerSemicontinuousOn)
    (fun y hy => (hconv y hy).quasiconvexOn) hYv hYne hYc
    (fun x hx => (hLy x hx).upperSemicontinuousOn) (fun x hx => (hconc x hx).quasiconcaveOn)
  refine ⟨⟨(x, y), ⟨hx, hy⟩, hxy⟩, ?_⟩
  let D := X ×ˢ Y
  let S : Set D := {p | IsSaddlePointOn X Y L p.val.1 p.val.2}
  let a (p : D) : X := ⟨p.val.1, p.property.1⟩
  let b (p : D) : Y := ⟨p.val.2, p.property.2⟩
  have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous b := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hS :
      S = ⋂ u : X, ⋂ v : Y, {p : D | L p.val.1 v ≤ L u p.val.2} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq, S, IsSaddlePointOn, Subtype.forall]
  have hScl : IsClosed S := by
    rw [hS]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_le ?_ ?_
    · exact ((continuousOn_iff_continuous_domRestrict.mp (hLx v v.property))).comp ha
    · exact ((continuousOn_iff_continuous_domRestrict.mp (hLy u u.property))).comp hb
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp (hXc.prod hYc)
  have him : IsCompact (Subtype.val '' S) := hScl.isCompact.image continuous_subtype_val
  convert him using 1
  ext p
  constructor
  · rintro ⟨hp, hs⟩
    exact ⟨⟨p, hp⟩, hs, rfl⟩
  · rintro ⟨⟨p, hp⟩, hs, rfl⟩
    exact ⟨hp, hs⟩
