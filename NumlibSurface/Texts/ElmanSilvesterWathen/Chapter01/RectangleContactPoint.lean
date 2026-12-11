/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideContact

/-!
# Elman, Silvester and Wathen, Chapter 1: Tangentially interior side endpoints

This module accompanies Chapter 1 of [elman2014finite]. If a fine side touches a rectangle at a
tangentially interior endpoint and both cells extend in the same normal direction, their open cells
intersect.
-/

open EuclideanSpace Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

/-- If a fine side touches a rectangle at a tangentially interior
endpoint and both cells extend in the same normal direction, their
open cells intersect. -/
theorem poissonRectangle_not_disjoint_of_side_endpoint
    (K T : PoissonRectangle) (e : Fin 4) (x : V)
    (hx : K.vertex (PoissonRectangle.edgeStart e) = x ∨ K.vertex (PoissonRectangle.edgeEnd e) = x)
    (hn : if 0 < poissonRectangleSideNormalSign e then T.coordUpper (normalCoord e) =
      x (normalCoord e)
      else T.coordLower (normalCoord e) = x (normalCoord e))
    (hopen : ∀ k ≠ normalCoord e, x k ∈ Ioo (T.coordLower k) (T.coordUpper k)) :
    ¬ Disjoint (K.cell : Set V) (T.cell : Set V) := by
  let n := normalCoord e
  let a := poissonRectangleSideNormalSign e
  have hxK : x ∈ closure (K.cell : Set V) := by
    rcases hx with h | h
    · exact h ▸ K.vertex_mem_closure_cell _
    · exact h ▸ K.vertex_mem_closure_cell _
  have hK : x n = if 0 < a then K.coordUpper n else K.coordLower n := by
    have h := poissonRectangle_side_endpoints_normal_coord K e
    rcases hx with he | he
    · exact (congrArg (fun p : V => p n) he).symm.trans h.1
    · exact (congrArg (fun p : V => p n) he).symm.trans h.2
  intro hd
  obtain ⟨k, hk⟩ := K.disjoint_coord_of_disjoint T hd
  rw [Ioo_disjoint_Ioo, min_le_iff, le_max_iff, le_max_iff] at hk
  have hKlt := K.coordLower_lt_upper k
  have hTlt := T.coordLower_lt_upper k
  have hbad₁ : ¬ K.coordUpper k ≤ T.coordLower k := by
    by_cases h : k = n
    · rw [h] at hKlt hTlt ⊢
      change (if 0 < a then T.coordUpper n = x n else T.coordLower n = x n) at hn
      by_cases ha : 0 < a
      · rw [ite_eq_left ha] at hn hK
        linarith
      · rw [ite_eq_right ha] at hn hK
        linarith
    · have hT := hopen k h
      have hK := K.coords_of_mem_closure k hxK
      exact (hT.1.trans_le hK.2).not_ge
  have hbad₂ : ¬ T.coordUpper k ≤ K.coordLower k := by
    by_cases h : k = n
    · rw [h] at hKlt hTlt ⊢
      change (if 0 < a then T.coordUpper n = x n else T.coordLower n = x n) at hn
      by_cases ha : 0 < a
      · rw [ite_eq_left ha] at hn hK
        linarith
      · rw [ite_eq_right ha] at hn hK
        linarith
    · have hT := hopen k h
      have hK := K.coords_of_mem_closure k hxK
      exact (hK.1.trans_lt hT.2).not_ge
  rcases hk with (h | h) | (h | h)
  · exact hKlt.not_ge h
  · exact hbad₁ h
  · exact hbad₂ h
  · exact hTlt.not_ge h

end
end ElmanSilvesterWathen.Chapter01
