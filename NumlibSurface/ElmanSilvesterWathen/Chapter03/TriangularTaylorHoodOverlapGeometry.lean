/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularTaylorHoodOverlapStability

/-!
# Overlapping chains on edge-connected triangulations

An edge-connected triangulation with at least three cells has a two-edge
chain through every cell. The oriented incidences give at most six
midpoint labels meeting any given cell. At most four cells can select a
given oriented incidence in either slot of their chain.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} (T : Triangulation D)

/-- The whole-edge dual of the triangulation. An edge joins exactly two
distinct cells sharing a full side. -/
def stokesTriangleDualGraph : SimpleGraph T.elems where
  Adj i j := ∃ a b : Fin 3, T.IsPartner i a j b
  symm := ⟨fun _ _ ⟨a, b, h⟩ => ⟨b, a, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => h.1 rfl⟩

private theorem exists_threeCellChain {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card ι) (i : ι) :
    ∃ c j k, G.Adj c j ∧ G.Adj c k ∧ j ≠ k ∧ (i = c ∨ i = j ∨ i = k) := by
  classical
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hij⟩ := hconn.preconnected.exists_adj_of_nontrivial i
  have hthird : ∃ k : ι, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have hs : (Finset.univ : Finset ι) ⊆ {i, j} := by
      intro k _
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hk : k = i
      · exact Or.inl hk
      · exact Or.inr (h k hk)
    have hc := (Finset.card_le_card hs).trans (Finset.card_le_two (a := i) (b := j))
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨k, hki, hkj⟩ := hthird
  have hcross : ∃ x y, (x = i ∨ x = j) ∧ y ≠ i ∧ y ≠ j ∧ G.Adj x y := by
    by_contra hh
    have hstep {x y : ι} (hx : x = i ∨ x = j) (hxy : G.Adj x y) : y = i ∨ y = j := by
      by_contra! hy
      exact hh ⟨x, y, hx, hy.1, hy.2, hxy⟩
    have hclosed {x y : ι} (h : Relation.ReflTransGen G.Adj x y) (hx : x = i ∨ x = j) :
        y = i ∨ y = j := by
      induction h with
      | refl => exact hx
      | tail _ he ih => exact hstep ih he
    exact (hclosed ((SimpleGraph.reachable_iff_reflTransGen i k).mp
      (hconn.preconnected i k)) (.inl rfl)).elim hki hkj
  obtain ⟨x, y, hx, hyi, hyj, hxy⟩ := hcross
  rcases hx with hi | hj
  · rw [hi] at hxy
    exact ⟨i, j, y, hij, hxy, hyj.symm, .inl rfl⟩
  · rw [hj] at hxy
    exact ⟨j, i, y, hij.symm, hxy, hyi.symm, .inr (.inl rfl)⟩

local notation "I[" T "]" => StokesTriangleInteriorIncidence T

private theorem exists_incidence_of_adj {i j : T.elems} (h : (stokesTriangleDualGraph T).Adj i j) :
    ∃ s : I[T], s.val.1 = i ∧ s.partner.val.1 = j := by
  obtain ⟨a, b, hab⟩ := h
  let s : I[T] := ⟨(i, a), hab.not_isBoundaryEdge⟩
  exact ⟨s, rfl, (T.partner_unique s.isPartner hab).1.symm⟩

private theorem exists_chainIncidences (hconn : (stokesTriangleDualGraph T).Connected)
    (hcard : 3 ≤ Fintype.card T.elems) (i : T.elems) :
    ∃ s t : I[T], s.val.1 = t.val.1 ∧ s.val.2 ≠ t.val.2 ∧
      (i = s.val.1 ∨ i = s.partner.val.1 ∨ i = t.partner.val.1) := by
  obtain ⟨c, j, k, hcj, hck, hne, hi⟩ := exists_threeCellChain _ hconn hcard i
  obtain ⟨s, hs, hs'⟩ := exists_incidence_of_adj T hcj
  obtain ⟨t, ht, ht'⟩ := exists_incidence_of_adj T hck
  refine ⟨s, t, hs.trans ht.symm, ?_, ?_⟩
  · intro h
    have he : s = t := Subtype.ext (Prod.ext (hs.trans ht.symm) h)
    exact hne (hs'.symm.trans ((congrArg (fun z : I[T] => z.partner.val.1) he).trans ht'))
  · rwa [hs, hs', ht']

private def chainIncidences (hconn : (stokesTriangleDualGraph T).Connected)
    (hcard : 3 ≤ Fintype.card T.elems) (i : T.elems) : I[T] × I[T] :=
  let hex := exists_chainIncidences T hconn hcard i
  ⟨hex.choose, hex.choose_spec.choose⟩

private theorem chainIncidences_spec
    (hconn : (stokesTriangleDualGraph T).Connected)
    (hcard : 3 ≤ Fintype.card T.elems) (i : T.elems) :
    let s := (chainIncidences T hconn hcard i).1
    let t := (chainIncidences T hconn hcard i).2
    s.val.1 = t.val.1 ∧ s.val.2 ≠ t.val.2 ∧
      (i = s.val.1 ∨ i = s.partner.val.1 ∨ i = t.partner.val.1) :=
  (exists_chainIncidences T hconn hcard i).choose_spec.choose_spec

/-- Select one chain through every cell, using all oriented interior side
incidences as available midpoint labels. -/
def StokesTriangleThreeCellCover.of_edgeConnected (hI : T.InteriorEdgesSubset)
    (hconn : (stokesTriangleDualGraph T).Connected)
    (hcard : 3 ≤ Fintype.card T.elems) : StokesTriangleThreeCellCover T (I[T]) where
  side s := s.toMidpointEdge hI
  firstEdge i := (chainIncidences T hconn hcard i).1
  secondEdge i := (chainIncidences T hconn hcard i).2
  centers i := (chainIncidences_spec T hconn hcard i).1
  sides i := by
    have hh : ∀ a b : Fin 3, a ≠ b →
        ({a, a + 1} : Finset (Fin 3)) ≠ {b, b + 1} := by decide
    exact hh _ _ (chainIncidences_spec T hconn hcard i).2.1
  covers i := (chainIncidences_spec T hconn hcard i).2.2

open Classical in
private def outgoingIncidences (i : T.elems) : Finset (I[T]) :=
  Finset.univ.filter fun s : I[T] => s.val.1 = i

private theorem outgoingIncidences_card_le (i : T.elems) :
    (outgoingIncidences T i).card ≤ 3 := by
  classical
  have hinj : (outgoingIncidences T i : Set (I[T])).InjOn
      (fun s : I[T] => s.val.2) := by
    intro s hs t ht h
    have hs' := (Finset.mem_filter.mp hs).2
    have ht' := (Finset.mem_filter.mp ht).2
    exact Subtype.ext (Prod.ext (hs'.trans ht'.symm) h)
  have h := Finset.card_le_card_of_injOn (fun s : I[T] => s.val.2)
    (fun _ _ => Finset.mem_univ _) hinj
  simpa only [Finset.card_univ, Fintype.card_fin] using h

open Classical in
/-- At most six oriented midpoint labels meet one triangular cell. -/
theorem StokesTriangleThreeCellCover.of_edgeConnected_incidentEdges_card_le
    (hI : T.InteriorEdgesSubset) (hconn : (stokesTriangleDualGraph T).Connected)
    (hcard : 3 ≤ Fintype.card T.elems) (i : T.elems) :
    ((StokesTriangleThreeCellCover.of_edgeConnected T hI hconn hcard).incidentEdges i).card ≤
      6 := by
  classical
  let A := outgoingIncidences T i
  let G := StokesTriangleThreeCellCover.of_edgeConnected T hI hconn hcard
  have hsub : G.incidentEdges i ⊆
      A ∪ A.image StokesTriangleInteriorIncidence.partner := by
    intro s hs
    have hh := (G.mem_incidentEdges i s).mp hs
    change i = s.val.1 ∨ i = s.partner.val.1 at hh
    rcases hh with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨s.partner, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩,
          StokesTriangleInteriorIncidence.partner_involutive s⟩)
  have hA : A.card ≤ 3 := outgoingIncidences_card_le T i
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hA (Finset.card_image_le.trans hA)))

open Classical in
private def closedDualNeighborhood (i : T.elems) : Finset T.elems :=
  insert i ((outgoingIncidences T i).image fun s : I[T] => s.partner.val.1)

private theorem closedDualNeighborhood_card_le (i : T.elems) :
    (closedDualNeighborhood T i).card ≤ 4 := by
  classical
  exact (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans (outgoingIncidences_card_le T i)))

private theorem cell_mem_chainNeighborhood
    (hconn : (stokesTriangleDualGraph T).Connected) (hcard : 3 ≤ Fintype.card T.elems)
    (i : T.elems) :
    let s := (chainIncidences T hconn hcard i).1
    let t := (chainIncidences T hconn hcard i).2
    i ∈ closedDualNeighborhood T s.val.1 ∧ i ∈ closedDualNeighborhood T t.val.1 := by
  classical
  intro s t
  have ⟨hc, _, hi⟩ := chainIncidences_spec T hconn hcard i
  have hm : i ∈ closedDualNeighborhood T s.val.1 := by
    apply Finset.mem_insert.mpr
    rcases hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, h.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩, h.symm⟩)
  exact ⟨hm, hc ▸ hm⟩

open Classical in
/-- An oriented incidence is selected in the first slot by at most four cells. -/
theorem StokesTriangleThreeCellCover.of_edgeConnected_firstEdge_card_le
    (hI : T.InteriorEdgesSubset) (hconn : (stokesTriangleDualGraph T).Connected)
    (hcard : 3 ≤ Fintype.card T.elems) (s : I[T]) :
    let G := StokesTriangleThreeCellCover.of_edgeConnected T hI hconn hcard
    (Finset.univ.filter fun i => G.firstEdge i = s).card ≤ 4 := by
  classical
  intro G
  refine (Finset.card_le_card (t := closedDualNeighborhood T s.val.1) ?_).trans
    (closedDualNeighborhood_card_le T s.val.1)
  intro i hi
  have he : (chainIncidences T hconn hcard i).1 = s := (Finset.mem_filter.mp hi).2
  have h := (cell_mem_chainNeighborhood T hconn hcard i).1
  rwa [he] at h

open Classical in
/-- An oriented incidence is selected in the second slot by at most four cells. -/
theorem StokesTriangleThreeCellCover.of_edgeConnected_secondEdge_card_le
    (hI : T.InteriorEdgesSubset) (hconn : (stokesTriangleDualGraph T).Connected)
    (hcard : 3 ≤ Fintype.card T.elems) (s : I[T]) :
    let G := StokesTriangleThreeCellCover.of_edgeConnected T hI hconn hcard
    (Finset.univ.filter fun i => G.secondEdge i = s).card ≤ 4 := by
  classical
  intro G
  refine (Finset.card_le_card (t := closedDualNeighborhood T s.val.1) ?_).trans
    (closedDualNeighborhood_card_le T s.val.1)
  intro i hi
  have he : (chainIncidences T hconn hcard i).2 = s := (Finset.mem_filter.mp hi).2
  have h := (cell_mem_chainNeighborhood T hconn hcard i).2
  rwa [he] at h

/-- **Sections 3.3.3 and 3.4.1** of [elman2014finite]. On a bounded
connected planar Lipschitz domain, the enclosed triangular Taylor–Hood
pair has a mesh-uniform pressure inf–sup bound for edge-connected
triangulations with at least three cells and a common positive lower
angle bound. The fluctuation control uses overlapping three-cell chains. -/
theorem stokesTriangleP2P1_uniformInfSup_of_edgeConnected
    [IsFiniteMeasure (volume.restrict (D : Set V))]
    (hD : IsLipschitzDomain (D : Set V)) (hb : Bornology.IsBounded (D : Set V))
    (hc : IsConnected (D : Set V)) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 3) :
    ∃ β > 0, ∀ (T : Triangulation D) (hfront : T.FrontierSubsetEdges),
      (stokesTriangleDualGraph T).Connected → 3 ≤ Fintype.card T.elems →
      (∀ i, θ ≤ poissonTriangleMinAngle (poissonTriangleSimplex T i)) →
      ∀ p : stokesTriangleP1MeanZero T, β * ‖p‖ ≤
        ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  classical
  obtain ⟨β, hβ, h⟩ :=
    stokesTriangleP2P1_uniformInfSup_of_threeCellCover hD hb hc hθ hθ' 6 4
  refine ⟨β, hβ, ?_⟩
  intro T hfront hconn hcard hangle p
  let hI := T.interiorEdgesSubset_of_regularOpen hD.interior_closure_eq
  exact h T hfront (StokesTriangleThreeCellCover.of_edgeConnected T hI hconn hcard) hangle
    (StokesTriangleThreeCellCover.of_edgeConnected_incidentEdges_card_le T hI hconn hcard)
    (StokesTriangleThreeCellCover.of_edgeConnected_firstEdge_card_le T hI hconn hcard)
    (StokesTriangleThreeCellCover.of_edgeConnected_secondEdge_card_le T hI hconn hcard) p

end

end ElmanSilvesterWathen.Chapter03
