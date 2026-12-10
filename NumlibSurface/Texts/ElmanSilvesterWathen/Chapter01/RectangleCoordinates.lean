/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths

/-!
# Elman, Silvester and Wathen, Chapter 1: Coordinate geometry of rectangular cells

This module accompanies Chapter 1 of [elman2014finite]. The lower coordinate of an axis-aligned
rectangle.
-/

open EuclideanSpace Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

/-- The lower coordinate of an axis-aligned rectangle. -/
def PoissonRectangle.coordLower (T : PoissonRectangle) (k : Fin 2) : ℝ :=
  T.center k - (![T.width, T.height] : Fin 2 → ℝ) k / 2

/-- The upper coordinate of an axis-aligned rectangle. -/
def PoissonRectangle.coordUpper (T : PoissonRectangle) (k : Fin 2) : ℝ :=
  T.center k + (![T.width, T.height] : Fin 2 → ℝ) k / 2

/-- Positive widths put the two coordinate endpoints in strict order. -/
theorem PoissonRectangle.coordLower_lt_upper (T : PoissonRectangle) (k : Fin 2) :
    T.coordLower k < T.coordUpper k := by
  fin_cases k
  · change T.center 0 - T.width / 2 < T.center 0 + T.width / 2
    linarith only [T.width_pos]
  · change T.center 1 - T.height / 2 < T.center 1 + T.height / 2
    linarith only [T.height_pos]

/-- Membership in a rectangular cell is given by the two open coordinate intervals. -/
theorem PoissonRectangle.mem_cell_iff_coords (T : PoissonRectangle) (x : V) :
    x ∈ (T.cell : Set V) ↔ ∀ k : Fin 2, x k ∈ Ioo (T.coordLower k) (T.coordUpper k) := by
  rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
  constructor
  · intro h k
    fin_cases k
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.2.1, h.2.2.2⟩
  · intro h
    exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩

/-- Limits of points in a rectangle lie in the closed coordinate intervals. -/
theorem PoissonRectangle.coords_of_mem_closure (T : PoissonRectangle) (k : Fin 2)
    {x : V} (hx : x ∈ closure (T.cell : Set V)) :
    x k ∈ Icc (T.coordLower k) (T.coordUpper k) := by
  refine closure_minimal (t := (fun q : V => q k) ⁻¹' Icc (T.coordLower k) (T.coordUpper k))
    (fun y hy => Ioo_subset_Icc_self ((T.mem_cell_iff_coords y).mp hy k))
    (isClosed_Icc.preimage (EuclideanSpace.proj k).continuous) hx

/-- The coordinate intervals of at least one axis separate disjoint rectangles. -/
theorem PoissonRectangle.disjoint_coord_of_disjoint (T S : PoissonRectangle)
    (h : Disjoint (T.cell : Set V) (S.cell : Set V)) :
    ∃ k : Fin 2, Disjoint (Ioo (T.coordLower k) (T.coordUpper k))
      (Ioo (S.coordLower k) (S.coordUpper k)) := by
  by_contra! hn
  obtain ⟨x, hxT, hxS⟩ := Set.not_disjoint_iff.mp (hn 0)
  obtain ⟨y, hyT, hyS⟩ := Set.not_disjoint_iff.mp (hn 1)
  let p : V := WithLp.toLp 2 ![x, y]
  have hp (U : PoissonRectangle) (h₀ : x ∈ Ioo (U.coordLower 0) (U.coordUpper 0))
      (h₁ : y ∈ Ioo (U.coordLower 1) (U.coordUpper 1)) : p ∈ (U.cell : Set V) := by
    apply (U.mem_cell_iff_coords p).mpr
    intro k
    fin_cases k
    · exact h₀
    · exact h₁
  exact Set.disjoint_left.mp h (hp T hxT hyT) (hp S hxS hyS)

local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

/-- The normal coordinate is perpendicular to the physical tangent. -/
theorem poissonRectangleSideNormal_ne_tangent (e : Fin 4) :
    normalCoord e ≠ poissonRectangleSideTangent e := by
  have h : ∀ a : Fin 4, normalCoord a ≠ poissonRectangleSideTangent a := by decide
  exact h e

/-- Endpoints of a directed side are in increasing tangent coordinate order. -/
theorem poissonRectangle_side_tangent_coord_lt (T : PoissonRectangle) (e : Fin 4) :
    T.vertex (PoissonRectangle.edgeStart e) (poissonRectangleSideTangent e) <
      T.vertex (PoissonRectangle.edgeEnd e) (poissonRectangleSideTangent e) := by
  have h := congrArg (fun x : V => x (poissonRectangleSideTangent e))
    (poissonRectangle_side_chord_eq_tangent T e)
  simp only [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_eq_same,
    smul_eq_mul, mul_one] at h
  exact sub_pos.mp (h ▸ poissonRectangleSideLength_pos T e)

/-- Matching fine sides place an open tangential interval in the
overlap of the two containing rectangles. -/
theorem poissonRectangle_disjointCoord_of_shared_side (K T S : PoissonRectangle)
    (e : Fin 4) (h : Disjoint (T.cell : Set V) (S.cell : Set V))
    (h₁ : K.vertex (PoissonRectangle.edgeStart e) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V))
    (h₂ : K.vertex (PoissonRectangle.edgeEnd e) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V)) :
    Disjoint (Ioo (T.coordLower (normalCoord e)) (T.coordUpper (normalCoord e)))
      (Ioo (S.coordLower (normalCoord e)) (S.coordUpper (normalCoord e))) := by
  let a := poissonRectangleSideTangent e
  let p := K.vertex (PoissonRectangle.edgeStart e)
  let q := K.vertex (PoissonRectangle.edgeEnd e)
  have hpq : p a < q a := poissonRectangle_side_tangent_coord_lt K e
  obtain ⟨b, hb⟩ := T.disjoint_coord_of_disjoint S h
  have hne : b ≠ a := by
    intro hb'
    subst b
    have ht₁ := T.coords_of_mem_closure a h₁.1
    have ht₂ := T.coords_of_mem_closure a h₂.1
    have hs₁ := S.coords_of_mem_closure a h₁.2
    have hs₂ := S.coords_of_mem_closure a h₂.2
    change T.coordLower a ≤ p a ∧ p a ≤ T.coordUpper a at ht₁
    change T.coordLower a ≤ q a ∧ q a ≤ T.coordUpper a at ht₂
    change S.coordLower a ≤ p a ∧ p a ≤ S.coordUpper a at hs₁
    change S.coordLower a ≤ q a ∧ q a ≤ S.coordUpper a at hs₂
    have ht : (p a + q a) / 2 ∈ Ioo (T.coordLower a) (T.coordUpper a) :=
      ⟨by linarith, by linarith⟩
    have hs : (p a + q a) / 2 ∈ Ioo (S.coordLower a) (S.coordUpper a) :=
      ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hb ht hs
  have hb' : b = normalCoord e := by
    by_contra hne'
    have heq : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide
    exact poissonRectangleSideNormal_ne_tangent e ((heq b a (normalCoord e) hne hne').symm)
  exact hb' ▸ hb

/-- Along a separating axis of two rectangles that touch, the touching
endpoint is the upper coordinate of one and the lower coordinate of the other. -/
theorem poissonRectangle_touching_coord (T S : PoissonRectangle) (k : Fin 2)
    (hd : Disjoint (Ioo (T.coordLower k) (T.coordUpper k)) (Ioo (S.coordLower k) (S.coordUpper k)))
    {x : V} (hx : x ∈ closure (T.cell : Set V) ∩ closure (S.cell : Set V)) :
    (T.coordUpper k = x k ∧ S.coordLower k = x k) ∨
      (S.coordUpper k = x k ∧ T.coordLower k = x k) := by
  have hp := T.coords_of_mem_closure k hx.1
  have hq := S.coords_of_mem_closure k hx.2
  have ht := T.coordLower_lt_upper k
  have hs := S.coordLower_lt_upper k
  rw [Ioo_disjoint_Ioo, min_le_iff, le_max_iff, le_max_iff] at hd
  rcases hd with (h | h) | (h | h)
  · exact (ht.not_ge h).elim
  · exact Or.inl ⟨by linarith [hp.2, hq.1], by linarith [hp.2, hq.1]⟩
  · exact Or.inr ⟨by linarith [hp.1, hq.2], by linarith [hp.1, hq.2]⟩
  · exact (hs.not_ge h).elim

/-- A physical vertex coordinate is the reference corner scaled about the center. -/
theorem PoissonRectangle.vertex_apply (T : PoissonRectangle) (i : Fin 4) (k : Fin 2) :
    T.vertex i k = (![T.width / 2, T.height / 2] : Fin 2 → ℝ) k *
      q1Axis (quadrilateralVertexIndex i k) + T.center k := by
  change (T.linearPart (poissonReferenceTensorNode q1Axis (quadrilateralVertexIndex i)) +
    T.center) k = _
  rw [PiLp.add_apply, PoissonRectangle.linearPart_apply]
  rfl

/-- Both endpoints have the outward extreme coordinate of their side. -/
theorem poissonRectangle_side_endpoints_normal_coord (T : PoissonRectangle) (e : Fin 4) :
    let k := normalCoord e
    let c := if 0 < poissonRectangleSideNormalSign e then T.coordUpper k else T.coordLower k
    T.vertex (PoissonRectangle.edgeStart e) k = c ∧
      T.vertex (PoissonRectangle.edgeEnd e) k = c := by
  fin_cases e <;> norm_num [PoissonRectangle.vertex_apply, PoissonRectangle.edgeStart,
    PoissonRectangle.edgeEnd,
    quadrilateralVertexIndex, q1Axis, poissonRectangleSideNormalSign, PoissonRectangle.coordLower,
    PoissonRectangle.coordUpper] <;> ring

end
end ElmanSilvesterWathen.Chapter01
