/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Limits of rectangular macroelement partitioning

The decomposition claim following (3.55) in [elman2014finite] fails on
connected collections of unit Cartesian squares. The four-cell T has
no decomposition into pairs. The five-cell cross has no decomposition
into connected patches of size two or three.
-/

namespace ElmanSilvesterWathen.Chapter03

/-- Whole-side adjacency of unit squares with integer lower-left corners. -/
def cartesianUnitCellGraph {I : Type*} (corners : I → ℤ × ℤ) : SimpleGraph I where
  Adj i j := ((corners i).1 - (corners j).1).natAbs + ((corners i).2 - (corners j).2).natAbs = 1
  symm := ⟨fun i j h => by
    have h₁ : (corners j).1 - (corners i).1 = -((corners i).1 - (corners j).1) := by omega
    have h₂ : (corners j).2 - (corners i).2 = -((corners i).2 - (corners j).2) := by omega
    rwa [h₁, h₂, Int.natAbs_neg, Int.natAbs_neg]⟩
  loopless := ⟨fun i => by simp⟩

private instance {I : Type*} (corners : I → ℤ × ℤ) :
    DecidableRel (cartesianUnitCellGraph corners).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = (1 : ℕ)))

/-- A partition into whole-side connected cell sets of prescribed sizes. -/
def CartesianMacroelementPartition {I : Type*} (G : SimpleGraph I)
    (sizes : Finset ℕ) (P : Finset (Finset I)) : Prop :=
  (∀ i, ∃! s, s ∈ P ∧ i ∈ s) ∧
  ∀ s ∈ P, s.card ∈ sizes ∧ (G.induce (s : Set I)).Connected

private theorem no_macroelementPartition_of_hub {I : Type*} [Fintype I]
    (G : SimpleGraph I) (hub : I) (hadj : ∀ i j, G.Adj i j → i = hub ∨ j = hub)
    (sizes : Finset ℕ) (hsize : ∀ n ∈ sizes, 1 < n)
    (hcard : Fintype.card I ∉ sizes) :
    ¬∃ P, CartesianMacroelementPartition G sizes P := by
  classical
  rintro ⟨P, hcover, hpatch⟩
  have hhub (s : Finset I) (hs : s ∈ P) : hub ∈ s := by
    have hsCard := hsize s.card (hpatch s hs).1
    have hnon : Nontrivial ↥(s : Set I) := Fintype.one_lt_card_iff_nontrivial.mp
      (by simpa using hsCard)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    obtain ⟨j, hij⟩ :=
      (hpatch s hs).2.preconnected.exists_adj_of_nontrivial (⟨i, hi⟩ : ↥(s : Set I))
    change G.Adj i j.val at hij
    exact (hadj _ _ hij).elim (fun h => h ▸ hi) (fun h => h ▸ j.property)
  obtain ⟨s, ⟨hsP, hsh⟩, huniq⟩ := hcover hub
  have hall : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨t, ⟨htP, hit⟩, _⟩ := hcover i
    exact huniq t ⟨htP, hhub t htP⟩ ▸ hit
  have hs := (hpatch s hsP).1
  rw [hall, Finset.card_univ] at hs
  exact hcard hs

/-- The unit cells of a cross, starting with the central cell. -/
def cartesianCrossCells : Fin 5 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]

/-- Deleting the bottom arm gives the four-cell T. -/
def cartesianTCells (i : Fin 4) : ℤ × ℤ := cartesianCrossCells i.castSucc

/-- A connected even four-cell Cartesian grid can fail to admit a domino
macroelement partition. -/
theorem cartesianT_no_pair_macroelementPartition :
    (cartesianUnitCellGraph cartesianTCells).Connected ∧
      ¬∃ P, CartesianMacroelementPartition (cartesianUnitCellGraph cartesianTCells) {2} P := by
  let G := cartesianUnitCellGraph cartesianTCells
  constructor
  · apply (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
    refine ⟨0, fun i => ?_⟩
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · exact (show G.Adj 0 1 by decide).reachable
    · exact (show G.Adj 0 2 by decide).reachable
    · exact (show G.Adj 0 3 by decide).reachable
  · apply no_macroelementPartition_of_hub G 0
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · simp
    · decide

/-- A connected five-cell Cartesian grid can fail to admit any partition
into the two- and three-cell macroelements in the book. -/
theorem cartesianCross_no_small_macroelementPartition :
    (cartesianUnitCellGraph cartesianCrossCells).Connected ∧
      ¬∃ P,
        CartesianMacroelementPartition (cartesianUnitCellGraph cartesianCrossCells) {2, 3} P := by
  let G := cartesianUnitCellGraph cartesianCrossCells
  constructor
  · apply (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
    refine ⟨0, fun i => ?_⟩
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · exact (show G.Adj 0 1 by decide).reachable
    · exact (show G.Adj 0 2 by decide).reachable
    · exact (show G.Adj 0 3 by decide).reachable
    · exact (show G.Adj 0 4 by decide).reachable
  · apply no_macroelementPartition_of_hub G 0
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · simp
    · decide

end ElmanSilvesterWathen.Chapter03
