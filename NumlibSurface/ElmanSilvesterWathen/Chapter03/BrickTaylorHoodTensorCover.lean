/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPlateCover

/-! # Covering a tensor box by sliding one-by-two-by-two plates -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 SimpleGraph TopologicalSpace

noncomputable section

variable {Ω : Opens (FlowSpace 3)} {I : Type*}

/-- The four cells of a plate use the two consecutive slots starting at
each of its long-axis positions. -/
def stokesBrickPlateCellSlot {n : ℕ} (p : Fin (n + 1)) (s : Fin 2) : Fin (n + 2) :=
  ⟨p.val + s.val, by omega⟩

/-- The three vertices on a long axis use three consecutive slots. -/
def stokesBrickPlateVertexSlot {n : ℕ} (p : Fin (n + 1)) (s : Fin 3) : Fin (n + 3) :=
  ⟨p.val + s.val, by omega⟩

private theorem exists_cellSlot {n : ℕ} (j : Fin (n + 2)) :
    ∃ p s, stokesBrickPlateCellSlot p s = j := by
  by_cases h : j.val < n + 1
  · exact ⟨⟨j.val, h⟩, 0, Fin.ext (Nat.add_zero _)⟩
  · refine ⟨⟨n, by omega⟩, 1, Fin.ext ?_⟩
    change n + 1 = j.val
    omega

set_option maxHeartbeats 1700000 in
-- The cover is obtained from componentwise adjacency of three finite paths.
/-- Physical plates indexed by the consecutive tensor slots give a connected
cover. The inputs specify the local physical plates and their common cell
and vertex numbering. Coverage and overlap connectivity follow from the
sliding indices on each axis. -/
def stokesBrickTaylorHoodTensorPlateCover
    (M : PoissonBrickMesh Ω I) (nx ny nz : ℕ)
    (cells : (Fin (nx + 2) × Fin (ny + 2) × Fin (nz + 2)) ≃ I)
    (vertex : Fin (nx + 3) × Fin (ny + 3) × Fin (nz + 3) →
      (M.nodalAssembly poissonQ1BrickFamily).nodes)
    (P : Fin (nx + 2) × Fin (ny + 1) × Fin (nz + 1) → StokesBrickTaylorHoodPlatePatch M)
    (hcell : ∀ q (c : Fin 2 × Fin 2), (P q).cell c =
      cells (q.1, stokesBrickPlateCellSlot q.2.1 c.1, stokesBrickPlateCellSlot q.2.2 c.2))
    (hv : ∀ q b i j, (P q).vertex b i j =
      vertex (stokesBrickPlateCellSlot q.1 b,
        stokesBrickPlateVertexSlot q.2.1 i, stokesBrickPlateVertexSlot q.2.2 j)) :
    StokesBrickTaylorHoodPlateCover M (Fin (nx + 2) × Fin (ny + 1) × Fin (nz + 1)) where
  plate := P
  covers e := by
    obtain ⟨⟨x, y, z⟩, rfl⟩ := cells.surjective e
    obtain ⟨j, b, rfl⟩ := exists_cellSlot y
    obtain ⟨k, c, rfl⟩ := exists_cellSlot z
    exact ⟨(x, j, k), (b, c), hcell _ _⟩
  connected p q := by
    let G := (pathGraph (nx + 2)).boxProd ((pathGraph (ny + 1)).boxProd (pathGraph (nz + 1)))
    have hG : G.Preconnected :=
      (preconnected_pathGraph _).boxProd ((preconnected_pathGraph _).boxProd
        (preconnected_pathGraph _))
    have hx (a b : Fin (nx + 2)) (y : Fin (ny + 1)) (z : Fin (nz + 1))
        (h : a.val + 1 = b.val) : (P (a, y, z)).Overlap M (P (b, y, z)) := by
      refine ⟨1, 0, 0, 0, 0, 0, ?_⟩
      rw [hv, hv]
      have he : stokesBrickPlateCellSlot a 1 = stokesBrickPlateCellSlot b 0 := Fin.ext h
      rw [he]
    have hy (x : Fin (nx + 2)) (a b : Fin (ny + 1)) (z : Fin (nz + 1))
        (h : a.val + 1 = b.val) : (P (x, a, z)).Overlap M (P (x, b, z)) := by
      refine ⟨0, 1, 0, 0, 0, 0, ?_⟩
      rw [hv, hv]
      have he : stokesBrickPlateVertexSlot a 1 = stokesBrickPlateVertexSlot b 0 := Fin.ext h
      rw [he]
    have hz (x : Fin (nx + 2)) (y : Fin (ny + 1)) (a b : Fin (nz + 1))
        (h : a.val + 1 = b.val) : (P (x, y, a)).Overlap M (P (x, y, b)) := by
      refine ⟨0, 0, 1, 0, 0, 0, ?_⟩
      rw [hv, hv]
      have he : stokesBrickPlateVertexSlot a 1 = stokesBrickPlateVertexSlot b 0 := Fin.ext h
      rw [he]
    have hs {a b} (h : (P a).Overlap M (P b)) : (P b).Overlap M (P a) := by
      obtain ⟨i, j, k, i', j', k', he⟩ := h
      exact ⟨i', j', k', i, j, k, he.symm⟩
    have hag : ∀ a b, G.Adj a b → (P a).Overlap M (P b) := by
      rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ hh
      change (_ ∧ (y, z) = (y', z')) ∨ (_ ∧ x = x') at hh
      rcases hh with ⟨hd, he⟩ | ⟨hd, rfl⟩
      · cases he
        rcases pathGraph_adj.1 hd with hh | hh
        · exact hx _ _ _ _ hh
        · exact hs (hx _ _ _ _ hh)
      · change (_ ∧ z = z') ∨ (_ ∧ y = y') at hd
        rcases hd with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
        · rcases pathGraph_adj.1 hd with hh | hh
          · exact hy _ _ _ _ hh
          · exact hs (hy _ _ _ _ hh)
        · rcases pathGraph_adj.1 hd with hh | hh
          · exact hz _ _ _ _ hh
          · exact hs (hz _ _ _ _ hh)
    induction (reachable_iff_reflTransGen p q).1 (hG p q) with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.tail (hag _ _ h)

end
end ElmanSilvesterWathen.Chapter03
