/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.CartesianPatchObstruction

/-!
# The seven-cell obstruction to a triangular macroelement partition

Section 3.3.3 of [elman2014finite], printed p. 151, asserts a decomposition
into stable patches of three to five triangles. Under the disjoint-partition
interpretation, the whole-edge dual graph would have a partition into
connected vertex sets of those sizes. The seven-cell graph below rules out
that necessary condition.
-/

namespace ElmanSilvesterWathen.Chapter03

private def sevenTriangleEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]

/-- The whole-edge dual with center `0` and arms `0–1–2`, `0–3–4`, and
`0–5–6`. -/
def stokesSevenTriangleDualGraph : SimpleGraph (Fin 7) where
  Adj i j := (i, j) ∈ sevenTriangleEdges ∨ (j, i) ∈ sevenTriangleEdges
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

private instance : DecidableRel stokesSevenTriangleDualGraph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ sevenTriangleEdges ∨ _ ∈ sevenTriangleEdges))

/-- Adjacency is precisely membership, in either orientation, in the list
of six center-to-arm or within-arm edges. -/
theorem stokesSevenTriangleDualGraph_adj_iff (i j : Fin 7) :
    stokesSevenTriangleDualGraph.Adj i j ↔
      (i, j) ∈ ([(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)] : List _) ∨
      (j, i) ∈ ([(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)] : List _) :=
  Iff.rfl

private def sevenTriangleArm : Fin 7 → Fin 4 := ![0, 1, 1, 2, 2, 3, 3]

private theorem sevenTriangleArm_eq_of_adj {i j : Fin 7} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : stokesSevenTriangleDualGraph.Adj i j) :
    sevenTriangleArm i = sevenTriangleArm j := by
  revert hi hj hij
  fin_cases i <;> fin_cases j <;> decide

private theorem sevenTriangleArm_card_le (a : Fin 4) :
    (Finset.univ.filter fun i => sevenTriangleArm i = a).card ≤ 2 := by
  fin_cases a <;> decide

private theorem sevenTriangle_center_mem {s : Finset (Fin 7)}
    (hconn : (stokesSevenTriangleDualGraph.induce (s : Set (Fin 7))).Connected)
    (hcard : 3 ≤ s.card) : (0 : Fin 7) ∈ s := by
  by_contra hcenter
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have harm {u v : ↥(s : Set (Fin 7))}
      (h : (stokesSevenTriangleDualGraph.induce (s : Set (Fin 7))).Reachable u v) :
      sevenTriangleArm u.val = sevenTriangleArm v.val := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | @tail u v _ huv ih =>
      exact ih.trans (sevenTriangleArm_eq_of_adj
        (fun hu => hcenter (hu ▸ u.property)) (fun hv => hcenter (hv ▸ v.property)) huv)
  have hs : s ⊆ Finset.univ.filter (fun j => sevenTriangleArm j = sevenTriangleArm i) :=
    fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (harm (hconn.preconnected ⟨i, hi⟩ ⟨j, hj⟩)).symm⟩
  have := (Finset.card_le_card hs).trans (sevenTriangleArm_card_le (sevenTriangleArm i))
  omega

private theorem sevenTriangleDualGraph_connected : stokesSevenTriangleDualGraph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := stokesSevenTriangleDualGraph)).mpr
  refine ⟨0, fun i => ?_⟩
  let G := stokesSevenTriangleDualGraph
  fin_cases i
  · exact SimpleGraph.Reachable.rfl
  · exact (show G.Adj 0 1 by decide).reachable
  · exact (show G.Adj 0 1 by decide).reachable.trans (show G.Adj 1 2 by decide).reachable
  · exact (show G.Adj 0 3 by decide).reachable
  · exact (show G.Adj 0 3 by decide).reachable.trans (show G.Adj 3 4 by decide).reachable
  · exact (show G.Adj 0 5 by decide).reachable
  · exact (show G.Adj 0 5 by decide).reachable.trans (show G.Adj 5 6 by decide).reachable

/-- The seven-cell dual graph is connected but admits no partition into
whole-edge connected patches of three, four, or five cells. The partition
predicate applies to any finite cell graph. -/
theorem stokesSevenTriangle_no_small_macroelementPartition :
    stokesSevenTriangleDualGraph.Connected ∧
      ¬∃ P, CartesianMacroelementPartition stokesSevenTriangleDualGraph {3, 4, 5} P := by
  refine ⟨sevenTriangleDualGraph_connected, ?_⟩
  rintro ⟨P, hcover, hpatch⟩
  have hcenter (s : Finset (Fin 7)) (hs : s ∈ P) : (0 : Fin 7) ∈ s := by
    obtain ⟨hsize, hconn⟩ := hpatch s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsize
    exact sevenTriangle_center_mem hconn (by omega)
  obtain ⟨s, ⟨hsP, _⟩, huniq⟩ := hcover 0
  have hall : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨t, ⟨htP, hit⟩, _⟩ := hcover i
    exact huniq t ⟨htP, hcenter t htP⟩ ▸ hit
  have hs := (hpatch s hsP).1
  rw [hall, Finset.card_univ, Fintype.card_fin] at hs
  exact (by decide : 7 ∉ ({3, 4, 5} : Finset ℕ)) hs

/-- The three overlapping three-cell patches, one for each arm and the center. -/
def stokesSevenTriangleArmPatch : Fin 3 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}]

/-- The arm patches cover all cells and all whole-edge adjacencies. Each
patch is connected and has three cells, and the center lies in all three. -/
theorem stokesSevenTriangleArmPatch_cover :
    (∀ i, ∃ a, i ∈ stokesSevenTriangleArmPatch a) ∧
    (∀ i j, stokesSevenTriangleDualGraph.Adj i j →
      ∃ a, i ∈ stokesSevenTriangleArmPatch a ∧ j ∈ stokesSevenTriangleArmPatch a) ∧
    (∀ a, (stokesSevenTriangleArmPatch a).card = 3 ∧ (0 : Fin 7) ∈
      stokesSevenTriangleArmPatch a ∧
      (stokesSevenTriangleDualGraph.induce
        (stokesSevenTriangleArmPatch a : Set (Fin 7))).Connected) := by
  refine ⟨by decide, by decide, fun a => ⟨?_, ?_, ?_⟩⟩
  · exact (by decide : ∀ a, (stokesSevenTriangleArmPatch a).card = 3) a
  · exact (by decide : ∀ a, (0 : Fin 7) ∈ stokesSevenTriangleArmPatch a) a
  · let G := stokesSevenTriangleDualGraph.induce (stokesSevenTriangleArmPatch a : Set (Fin 7))
    have h₀ : (0 : Fin 7) ∈ stokesSevenTriangleArmPatch a :=
      (by decide : ∀ a, (0 : Fin 7) ∈ stokesSevenTriangleArmPatch a) a
    apply (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
    refine ⟨⟨0, h₀⟩, fun ⟨i, hi⟩ => ?_⟩
    let middle : Fin 3 → Fin 7 := ![1, 3, 5]
    have hm : middle a ∈ stokesSevenTriangleArmPatch a :=
      (by decide : ∀ a, ![1, 3, 5] a ∈ stokesSevenTriangleArmPatch a) a
    have step : ∀ a i, i ∈ stokesSevenTriangleArmPatch a →
        i = 0 ∨ stokesSevenTriangleDualGraph.Adj 0 i ∨
          (stokesSevenTriangleDualGraph.Adj 0 (middle a) ∧
            stokesSevenTriangleDualGraph.Adj (middle a) i) := by decide
    rcases step a i hi with rfl | h | ⟨h₁, h₂⟩
    · exact SimpleGraph.Reachable.rfl
    · exact (show G.Adj ⟨0, h₀⟩ ⟨i, hi⟩ from h).reachable
    · exact (show G.Adj ⟨0, h₀⟩ ⟨middle a, hm⟩ from h₁).reachable.trans
        (show G.Adj ⟨middle a, hm⟩ ⟨i, hi⟩ from h₂).reachable

end ElmanSilvesterWathen.Chapter03
