/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementFluxTransfer

/-!
# Elman, Silvester and Wathen, Chapter 3: Overlap of physical interface corrections

This module accompanies Chapter 3 of [elman2014finite]. An interface incidence identifies the owners
of its two fine cells.
-/

open MeasureTheory TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)
local notation "S" => stokesRectangleMacroelementPairSides

variable {Ω : Opens V} {I J : Type*} [Fintype I]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  (A : StokesRectangleMacroelementPartition (J := J) M R)

/-- An interface incidence identifies the owners of its two fine cells. -/
theorem mem_stokesRectangleMacroelementPairSides_iff (j k : J) (e : I × Fin 4) :
    e ∈ S A j k ↔ ∃ h : ¬ poissonRectangleIsBoundarySide M R e,
      A.owner e.1 = j ∧ A.owner (poissonRectanglePartner M R e h).1 = k := by
  classical
  simp only [stokesRectangleMacroelementPairSides, Finset.mem_filter, Finset.mem_univ, true_and]

variable [Fintype J] [LinearOrder J]

local notation "Pairs" => (stokesRectangleOrientedMacroelementPairs A)

/-- Every oriented fine side contributes to at most one aligned
macroelement pair, so a sum of nonnegative side energies is bounded
by the sum over all fine incidences. -/
theorem stokesRectangleOrientedMacroelementPairs_sum_le
    (w : I × Fin 4 → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ p : Pairs, ∑ e ∈ S A p.val.1 p.val.2, w e) ≤ ∑ e, w e := by
  classical
  let F (p : Pairs) := S A p.val.1 p.val.2
  have hd : (↑(Finset.univ : Finset Pairs) : Set Pairs).PairwiseDisjoint F := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro e he₁ he₂
    obtain ⟨h₁, hj₁, hk₁⟩ := (mem_stokesRectangleMacroelementPairSides_iff A _ _ e).mp he₁
    obtain ⟨h₂, hj₂, hk₂⟩ := (mem_stokesRectangleMacroelementPairSides_iff A _ _ e).mp he₂
    exact hpq (Subtype.ext (Prod.ext (hj₁.symm.trans hj₂) (hk₁.symm.trans hk₂)))
  change (∑ p : Pairs, ∑ e ∈ F p, w e) ≤ _
  rw [← Finset.sum_biUnion hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hw e)

omit [Fintype J] in
/-- A macroelement interface with a fixed side index meets each fine
cell on that side at most once. -/
theorem StokesRectangleInterfaceNode.card_pairSides_le {j k : J}
    (d : StokesRectangleInterfaceNode A j k) :
    (S A j k).card ≤ (stokesRectangleMacroelementCells A j).card := by
  let t (e : S A j k) : stokesRectangleMacroelementCells A j := ⟨e.val.1, by
    obtain ⟨_, h₁, _⟩ := (mem_stokesRectangleMacroelementPairSides_iff A j k e.val).mp e.property
    simp [stokesRectangleMacroelementCells, h₁]⟩
  have hinj : Function.Injective t := by
    intro e f h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val h
    · exact (d.same_side e.val e.property).trans (d.same_side f.val f.property).symm
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective t hinj

/-- The corrections supported on a fixed cell have their vertices
among the corners of that cell. -/
def stokesRectangleActiveInterfaceNodes (nodes : StokesRectangleMacroelementNodes A)
    (i : I) : Finset Pairs := by
  classical
  exact Finset.univ.filter fun p => ∃ a : Fin 4, (M.cells i).vertex a = (nodes p).vertex.val

/-- At each of four corners a bounded cell has at most one interface
correction in each of the two physical coordinate directions. -/
theorem stokesRectangleActiveInterfaceNodes_card_le
    (nodes : StokesRectangleMacroelementNodes A) (i : I) :
    (stokesRectangleActiveInterfaceNodes A nodes i).card ≤ 8 := by
  classical
  let C := stokesRectangleActiveInterfaceNodes A nodes i
  have node_corner (p : C) : ∃ a : Fin 4, (M.cells i).vertex a = (nodes p.val).vertex.val :=
    (Finset.mem_filter.mp p.property).2
  let b (p : C) : Fin 4 × Fin 2 :=
    (Classical.choose (node_corner p), normalCoord (nodes p.val).side)
  have hb : Function.Injective b := by
    intro p q he
    let dp := nodes p.val
    let dq := nodes q.val
    have hcorner : (b p).1 = (b q).1 := congrArg Prod.fst he
    have hnorm : normalCoord dp.side = normalCoord dq.side := congrArg Prod.snd he
    have hP : (M.cells i).vertex (b p).1 = dp.vertex.val := Classical.choose_spec (node_corner p)
    have hQ : (M.cells i).vertex (b q).1 = dq.vertex.val := Classical.choose_spec (node_corner q)
    rw [hcorner] at hP
    have hvertex : dq.vertex.val = dp.vertex.val := hQ.symm.trans hP
    obtain ⟨e, heF, heV⟩ := dq.incident
    have hside : e.2 = dq.side := dq.same_side e heF
    have heN : normalCoord e.2 = normalCoord dp.side :=
      (congrArg normalCoord hside).trans hnorm.symm
    have hq : q.val.val.1 < q.val.val.2 := (Finset.mem_filter.mp q.val.property).2.1
    have hV : (poissonRectangleSideEndpoints M e).1 = dp.vertex.val ∨
        (poissonRectangleSideEndpoints M e).2 = dp.vertex.val := by
      rw [← hvertex]
      exact heV
    obtain ⟨h₁, h₂⟩ := dp.isolated_normal q.val.val.1 q.val.val.2 hq e heF heN hV
    exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂)).symm
  have h := Fintype.card_le_of_injective b hb
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul] using h

end
end ElmanSilvesterWathen.Chapter03
