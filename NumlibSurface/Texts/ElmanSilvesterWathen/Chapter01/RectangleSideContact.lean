/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleCoordinates

/-!
# Elman, Silvester and Wathen, Chapter 1: Orientation of sides between disjoint rectangles

This module accompanies Chapter 1 of [elman2014finite]. The tangential intervals of two containing
rectangles overlap whenever both endpoints of one fine side lie in both closures.
-/

open EuclideanSpace Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

/-- The tangential intervals of two containing rectangles overlap
whenever both endpoints of one fine side lie in both closures. -/
theorem poissonRectangle_tangentInterval_overlap (K T S : PoissonRectangle) (e : Fin 4)
    (h₁ : K.vertex (PoissonRectangle.edgeStart e) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V))
    (h₂ : K.vertex (PoissonRectangle.edgeEnd e) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V)) :
    let a := poissonRectangleSideTangent e
    (Ioo (T.coordLower a) (T.coordUpper a) ∩ Ioo (S.coordLower a) (S.coordUpper a)).Nonempty := by
  let a := poissonRectangleSideTangent e
  let p := K.vertex (PoissonRectangle.edgeStart e)
  let q := K.vertex (PoissonRectangle.edgeEnd e)
  have hpq : p a < q a := poissonRectangle_side_tangent_coord_lt K e
  have hpT : T.coordLower a ≤ p a := (T.coords_of_mem_closure a h₁.1).1
  have hqT : q a ≤ T.coordUpper a := (T.coords_of_mem_closure a h₂.1).2
  have hpS : S.coordLower a ≤ p a := (S.coords_of_mem_closure a h₁.2).1
  have hqS : q a ≤ S.coordUpper a := (S.coords_of_mem_closure a h₂.2).2
  exact ⟨(p a + q a) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Reversing a local side index preserves its normal axis and negates its sign. -/
theorem poissonRectangle_oppositeSide_normal (e : Fin 4) :
    normalCoord (e + 2) = normalCoord e ∧
      poissonRectangleSideNormalSign (e + 2) = -poissonRectangleSideNormalSign e := by
  fin_cases e <;> norm_num [poissonRectangleSideNormalSign]

/-- A fine side shared by disjoint containing rectangles has the same
outward normal orientation as the side of its own containing rectangle. -/
theorem poissonRectangle_touching_coord_of_fineSide (K T S : PoissonRectangle) (e : Fin 4)
    (hle : K.cell ≤ T.cell)
    (h : Disjoint (T.cell : Set V) (S.cell : Set V))
    (h₁ : K.vertex (PoissonRectangle.edgeStart e) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V))
    (h₂ : K.vertex (PoissonRectangle.edgeEnd e) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V)) :
    let k := normalCoord e
    if 0 < poissonRectangleSideNormalSign e then T.coordUpper k = S.coordLower k
    else T.coordLower k = S.coordUpper k := by
  let k := normalCoord e
  let a := poissonRectangleSideNormalSign e
  let p := K.vertex (PoissonRectangle.edgeStart e)
  let q := K.vertex (PoissonRectangle.edgeStart (e + 2))
  have hd := poissonRectangle_disjointCoord_of_shared_side K T S e h h₁ h₂
  have hc := poissonRectangle_touching_coord T S k hd h₁
  have hp : p k = if 0 < a then K.coordUpper k else K.coordLower k :=
    (poissonRectangle_side_endpoints_normal_coord K e).1
  have hq : q k = if 0 < -a then K.coordUpper k else K.coordLower k := by
    have hh := (poissonRectangle_side_endpoints_normal_coord K (e + 2)).1
    simp only [(poissonRectangle_oppositeSide_normal e).1,
      (poissonRectangle_oppositeSide_normal e).2] at hh
    exact hh
  have hqT : q k ∈ Icc (T.coordLower k) (T.coordUpper k) :=
    T.coords_of_mem_closure k (closure_mono hle (K.vertex_mem_closure_cell _))
  have hA : a ≠ 0 := by
    have hh (j : Fin 4) : poissonRectangleSideNormalSign j ≠ 0 := by
      fin_cases j <;> norm_num [poissonRectangleSideNormalSign]
    exact hh e
  change if 0 < a then T.coordUpper k = S.coordLower k else T.coordLower k = S.coordUpper k
  by_cases ha : 0 < a
  · have han : ¬ 0 < -a := by linarith
    rw [ite_eq_left ha] at hp ⊢
    rw [ite_eq_right han] at hq
    rcases hc with ⟨hT, hS⟩ | ⟨hS, hT⟩
    · exact hT.trans hS.symm
    · linarith only [hp, hq, hT, hqT.1, K.coordLower_lt_upper k]
  · have han : 0 < -a := by
      have ha' : a < 0 := lt_of_le_of_ne (le_of_not_gt ha) hA
      linarith
    rw [ite_eq_right ha] at hp ⊢
    rw [ite_eq_left han] at hq
    rcases hc with ⟨hT, hS⟩ | ⟨hS, hT⟩
    · linarith only [hp, hq, hT, hqT.2, K.coordLower_lt_upper k]
    · exact hT.trans hS.symm

/-- All fitted fine sides across the same two disjoint rectangular
macroelements meet with the same side index on the first macroelement. -/
theorem poissonRectangle_aligned_side_of_rectangular_contact
    (K L T S : PoissonRectangle) (e f : Fin 4)
    (hKT : K.cell ≤ T.cell) (hLT : L.cell ≤ T.cell)
    (h : Disjoint (T.cell : Set V) (S.cell : Set V))
    (he₁ : K.vertex (PoissonRectangle.edgeStart e) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V))
    (he₂ : K.vertex (PoissonRectangle.edgeEnd e) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V))
    (hf₁ : L.vertex (PoissonRectangle.edgeStart f) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V))
    (hf₂ : L.vertex (PoissonRectangle.edgeEnd f) ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V)) : e = f := by
  have he := poissonRectangle_touching_coord_of_fineSide K T S e hKT h he₁ he₂
  have hf := poissonRectangle_touching_coord_of_fineSide L T S f hLT h hf₁ hf₂
  have hd := poissonRectangle_disjointCoord_of_shared_side K T S e h he₁ he₂
  have hov := poissonRectangle_tangentInterval_overlap L T S f hf₁ hf₂
  have hn : normalCoord e = normalCoord f := by
    by_contra hn'
    have hh : ∀ a b : Fin 4, normalCoord a ≠ normalCoord b →
        normalCoord a = poissonRectangleSideTangent b := by decide
    rw [hh e f hn'] at hd
    obtain ⟨x, hx₁, hx₂⟩ := hov
    exact Set.disjoint_left.mp hd hx₁ hx₂
  rw [← hn] at hf
  have hS : 0 < poissonRectangleSideNormalSign e ↔ 0 < poissonRectangleSideNormalSign f := by
    have hnT := T.coordLower_lt_upper (normalCoord e)
    have hnS := S.coordLower_lt_upper (normalCoord e)
    constructor
    · intro hpos
      by_contra hneg
      rw [ite_eq_left hpos] at he
      rw [ite_eq_right hneg] at hf
      linarith only [he, hf, hnT, hnS]
    · intro hpos
      by_contra hneg
      rw [ite_eq_right hneg] at he
      rw [ite_eq_left hpos] at hf
      linarith only [he, hf, hnT, hnS]
  have hid (a b : Fin 4) : normalCoord a = normalCoord b →
      (0 < poissonRectangleSideNormalSign a ↔ 0 < poissonRectangleSideNormalSign b) → a = b := by
    fin_cases a <;> fin_cases b <;> norm_num [poissonRectangleSideNormalSign]
  exact hid e f hn hS

end
end ElmanSilvesterWathen.Chapter01
