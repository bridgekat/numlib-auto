/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleContactPoint
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementCellContainment
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.MacroelementFluxOverlap

/-!
# Elman, Silvester and Wathen, Chapter 3: Interior interface nodes for conservative transfer

This module accompanies Chapter 3 of [elman2014finite]. The fine incidences across the same
rectangular macroelement interface have a common normal and orientation.
-/

open EuclideanSpace Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

variable {Ω : Opens V} {I J : Type*} [Fintype I] [Fintype J]
  {M : PoissonRectangleQ1Mesh Ω I} {R : PoissonRectangleSideRefinement M}
  {A : StokesRectangleMacroelementPartition (J := J) M R}
  (G : StokesRectangleMacroelementGeometry A)

omit [Fintype J] in
private theorem side_endpoints_mem_coarse_closures {j k : J} {e : I × Fin 4}
    (he : e ∈ stokesRectangleMacroelementPairSides A j k) :
    let T := G.coarse.cells j
    let S := G.coarse.cells k
    (M.cells e.1).cell ≤ T.cell ∧
      (poissonRectangleSideEndpoints M e).1 ∈ closure (T.cell : Set V) ∩ closure (S.cell : Set V) ∧
      (poissonRectangleSideEndpoints M e).2 ∈
      closure (T.cell : Set V) ∩ closure (S.cell : Set V) := by
  obtain ⟨hint, hleft, hright⟩ := (mem_stokesRectangleMacroelementPairSides_iff A j k e).mp he
  let q := poissonRectanglePartner M R e hint
  let T := G.coarse.cells j
  let S := G.coarse.cells k
  have hl : (M.cells e.1).cell ≤ T.cell := by
    simpa only [T, hleft] using G.fine_cell_le e.1
  have hr : (M.cells q.1).cell ≤ S.cell := by
    change A.owner q.1 = k at hright
    simpa only [S, hright] using G.fine_cell_le q.1
  have hh : poissonRectangleSideEndpoints M q = poissonRectangleSideEndpoints M e :=
    (poissonRectanglePartner_endpoints M R e hint).1
  have h₁ : (poissonRectangleSideEndpoints M q).1 ∈ closure (S.cell : Set V) :=
    closure_mono hr ((M.cells q.1).vertex_mem_closure_cell _)
  have h₂ : (poissonRectangleSideEndpoints M q).2 ∈ closure (S.cell : Set V) :=
    closure_mono hr ((M.cells q.1).vertex_mem_closure_cell _)
  rw [hh] at h₁ h₂
  exact ⟨hl, ⟨closure_mono hl ((M.cells e.1).vertex_mem_closure_cell _), h₁⟩,
    ⟨closure_mono hl ((M.cells e.1).vertex_mem_closure_cell _), h₂⟩⟩

omit [Fintype J] in
include G in
/-- The fine incidences across the same rectangular macroelement
interface have a common normal and orientation. -/
theorem stokesRectangleMacroelementPairSides_same_side {j k : J} (hjk : j ≠ k)
    {e f : I × Fin 4} (he : e ∈ stokesRectangleMacroelementPairSides A j k)
    (hf : f ∈ stokesRectangleMacroelementPairSides A j k) : e.2 = f.2 := by
  obtain ⟨heT, he₁, he₂⟩ := side_endpoints_mem_coarse_closures G he
  obtain ⟨hfT, hf₁, hf₂⟩ := side_endpoints_mem_coarse_closures G hf
  exact poissonRectangle_aligned_side_of_rectangular_contact
    (M.cells e.1) (M.cells f.1) (G.coarse.cells j) (G.coarse.cells k) e.2 f.2
    heT hfT (G.coarse.pairwise_disjoint hjk) he₁ he₂ hf₁ hf₂

variable [LinearOrder J]

set_option maxHeartbeats 3500000 in
-- The two local cell orientations and the two macroelement orders must be transported consistently.
/-- A fine velocity vertex in the relative interior of a shared
rectangular macroelement edge supplies the physical normal correction. -/
def stokesRectangleInterfaceNode_of_interior_vertex
    {j k : J} (hjk : j < k) (z : M.Vertex) (hz : z.val ∈ (Ω : Set V)) (e : I × Fin 4)
    (he : e ∈ stokesRectangleMacroelementPairSides A j k)
    (hV : (poissonRectangleSideEndpoints M e).1 = z.val ∨
      (poissonRectangleSideEndpoints M e).2 = z.val)
    (hopen : ∀ c ≠ normalCoord e.2,
      z.val c ∈ Ioo ((G.coarse.cells j).coordLower c) ((G.coarse.cells j).coordUpper c) ∧
      z.val c ∈ Ioo ((G.coarse.cells k).coordLower c) ((G.coarse.cells k).coordUpper c)) :
    StokesRectangleInterfaceNode A j k := by
  classical
  let T := G.coarse.cells j
  let S := G.coarse.cells k
  let n := normalCoord e.2
  let a := poissonRectangleSideNormalSign e.2
  have hfree : z.val ∉ M.essentialSides (poissonRectangleDirichletSides M R) := by
    intro hm
    have hD : PoissonRectangleEssentialBoundary M R (poissonRectangleDirichletSides M R) := by
      intro f hf
      simpa only [poissonRectangleDirichletSides, Finset.mem_filter, Finset.mem_univ, true_and]
        using hf
    have hB := poissonRectangleEssentialSides_subset_frontier M R
      (poissonRectangleDirichletSides M R) hD hm
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen) hB hz
  refine ⟨z, e.2, hfree, ⟨e, he, hV⟩,
    fun f hf => stokesRectangleMacroelementPairSides_same_side G (ne_of_lt hjk) hf he, ?_⟩
  have hcover := side_endpoints_mem_coarse_closures G he
  have hpair : z.val ∈ closure (T.cell : Set V) ∩ closure (S.cell : Set V) := by
    rcases hV with h | h
    · exact h ▸ hcover.2.1
    · exact h ▸ hcover.2.2
  have hT := T.coords_of_mem_closure n hpair.1
  have hS := S.coords_of_mem_closure n hpair.2
  have hcontact := poissonRectangle_touching_coord_of_fineSide (M.cells e.1) T S e.2
    hcover.1 (G.coarse.pairwise_disjoint (ne_of_lt hjk)) hcover.2.1 hcover.2.2
  change (if 0 < a then T.coordUpper n = S.coordLower n else T.coordLower n = S.coordUpper n)
    at hcontact
  have hnPos (ha : 0 < a) : T.coordUpper n = z.val n ∧ S.coordLower n = z.val n := by
    rw [ite_eq_left ha] at hcontact
    exact ⟨by linarith [hT.2, hS.1], by linarith [hT.2, hS.1]⟩
  have hnNeg (ha : ¬ 0 < a) : T.coordLower n = z.val n ∧ S.coordUpper n = z.val n := by
    rw [ite_eq_right ha] at hcontact
    exact ⟨by linarith [hT.1, hS.2], by linarith [hT.1, hS.2]⟩
  have belong (q : I × Fin 4) (hVq : (poissonRectangleSideEndpoints M q).1 = z.val ∨
      (poissonRectangleSideEndpoints M q).2 = z.val)
      (hnq : normalCoord q.2 = n) (l : J)
      (hN : if 0 < poissonRectangleSideNormalSign q.2 then (G.coarse.cells l).coordUpper n = z.val n
        else (G.coarse.cells l).coordLower n = z.val n)
      (hC : ∀ c ≠ n, z.val c ∈ Ioo ((G.coarse.cells l).coordLower c)
        ((G.coarse.cells l).coordUpper c)) : A.owner q.1 = l := by
    by_contra hne
    have hcoarse : Disjoint ((G.coarse.cells (A.owner q.1)).cell : Set V)
        ((G.coarse.cells l).cell : Set V) := G.coarse.pairwise_disjoint hne
    have hfine : ((M.cells q.1).cell : Set V) ⊆ (G.coarse.cells (A.owner q.1)).cell :=
      G.fine_cell_le q.1
    have hd := hcoarse.mono_left hfine
    apply poissonRectangle_not_disjoint_of_side_endpoint (M.cells q.1)
      (G.coarse.cells l) q.2 z.val hVq _ _ hd
    · rwa [hnq]
    · rwa [hnq]
  intro j' k' hjk' f hf hn hVf
  have hfN : normalCoord f.2 = n := hn
  obtain ⟨hfI, hleft, hright⟩ := (mem_stokesRectangleMacroelementPairSides_iff A j' k' f).mp hf
  let q := poissonRectanglePartner M R f hfI
  have hqV : (poissonRectangleSideEndpoints M q).1 = z.val ∨
      (poissonRectangleSideEndpoints M q).2 = z.val := by
    rw [(poissonRectanglePartner_endpoints M R f hfI).1]
    exact hVf
  have hqOpp : q.2 = f.2 + 2 := poissonRectangle_partner_side_eq_opposite M R f hfI
  have hqN : normalCoord q.2 = n := by
    rw [hqOpp, (poissonRectangle_oppositeSide_normal f.2).1, hfN]
  have hqSign : poissonRectangleSideNormalSign q.2 = -poissonRectangleSideNormalSign f.2 := by
    rw [hqOpp, (poissonRectangle_oppositeSide_normal f.2).2]
  have hnon (b : Fin 4) : poissonRectangleSideNormalSign b ≠ 0 := by
    fin_cases b <;> norm_num [poissonRectangleSideNormalSign]
  have hOwnerJ (u : I × Fin 4) (huV : (poissonRectangleSideEndpoints M u).1 = z.val ∨
      (poissonRectangleSideEndpoints M u).2 = z.val) (huN : normalCoord u.2 = n)
      (hpos : (0 < poissonRectangleSideNormalSign u.2) ↔ 0 < a) : A.owner u.1 = j := by
    apply belong u huV huN j _ (fun c hc => (hopen c hc).1)
    by_cases h : 0 < a
    · rw [ite_eq_left (hpos.mpr h)]
      exact (hnPos h).1
    · rw [ite_eq_right (mt hpos.mp h)]
      exact (hnNeg h).1
  have hOwnerK (u : I × Fin 4) (huV : (poissonRectangleSideEndpoints M u).1 = z.val ∨
      (poissonRectangleSideEndpoints M u).2 = z.val) (huN : normalCoord u.2 = n)
      (hpos : (0 < poissonRectangleSideNormalSign u.2) ↔ ¬ 0 < a) : A.owner u.1 = k := by
    apply belong u huV huN k _ (fun c hc => (hopen c hc).2)
    by_cases h : 0 < a
    · rw [ite_eq_right (fun hp => hpos.mp hp h)]
      exact (hnPos h).2
    · rw [ite_eq_left (hpos.mpr h)]
      exact (hnNeg h).2
  by_cases ht : (0 < poissonRectangleSideNormalSign f.2) ↔ 0 < a
  · have hqP : (0 < poissonRectangleSideNormalSign q.2) ↔ ¬ 0 < a := by
      rw [hqSign, ← ht]
      have h := hnon f.2
      constructor
      · intro hp
        linarith only [hp]
      · intro hp
        exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) h)
    exact ⟨hleft.symm.trans (hOwnerJ f hVf hfN ht), hright.symm.trans (hOwnerK q hqV hqN hqP)⟩
  · have hfP : (0 < poissonRectangleSideNormalSign f.2) ↔ ¬ 0 < a := by tauto
    have hqP : (0 < poissonRectangleSideNormalSign q.2) ↔ 0 < a := by
      rw [hqSign]
      have h := hnon f.2
      by_cases ha : 0 < a
      · have hn' := mt hfP.mp (not_not_intro ha)
        have hneg := lt_of_le_of_ne (le_of_not_gt hn') h
        have hh : 0 < -poissonRectangleSideNormalSign f.2 := by linarith
        exact iff_of_true hh ha
      · have hh := hfP.mpr ha
        exact iff_of_false (by linarith) ha
    have hj' := hleft.symm.trans (hOwnerK f hVf hfN hfP)
    have hk' := hright.symm.trans (hOwnerJ q hqV hqN hqP)
    exact (asymm hjk (show k < j by simpa only [hj', hk'] using hjk')).elim

/-- Each common macroelement edge has a fine vertex in its relative
interior and inside the domain. The fine side witnesses the common edge. -/
def StokesRectangleMacroelementConnectivity : Prop :=
  ∀ (j k : J), j < k → (stokesRectangleMacroelementPairSides A j k).Nonempty →
    ∃ p : M.Vertex × (I × Fin 4),
      p.1.val ∈ (Ω : Set V) ∧ p.2 ∈ stokesRectangleMacroelementPairSides A j k ∧
      ((poissonRectangleSideEndpoints M p.2).1 = p.1.val ∨
        (poissonRectangleSideEndpoints M p.2).2 = p.1.val) ∧
      ∀ a ≠ normalCoord p.2.2,
        p.1.val a ∈ Ioo ((G.coarse.cells j).coordLower a) ((G.coarse.cells j).coordUpper a) ∧
        p.1.val a ∈ Ioo ((G.coarse.cells k).coordLower a) ((G.coarse.cells k).coordUpper a)

/-- The geometric macroelement connectivity condition supplies all
the nodes needed by the conservative velocity transfer. -/
def stokesRectangleMacroelementNodes_of_connectivity
    (h : StokesRectangleMacroelementConnectivity G) : StokesRectangleMacroelementNodes A :=
  fun p => by
    have hp : p.val.1 < p.val.2 ∧
        (stokesRectangleMacroelementPairSides A p.val.1 p.val.2).Nonempty :=
      (Finset.mem_filter.mp p.property).2
    let a := (h p.val.1 p.val.2 hp.1 hp.2).choose
    have ha := (h p.val.1 p.val.2 hp.1 hp.2).choose_spec
    exact stokesRectangleInterfaceNode_of_interior_vertex G hp.1 a.1 ha.1 a.2
      ha.2.1 ha.2.2.1 ha.2.2.2

end
end ElmanSilvesterWathen.Chapter03
