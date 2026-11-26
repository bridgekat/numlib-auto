/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularPMinusOneInstability
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularRedMacroelement

/-!
# Persistence of a triangular boundary leaf under midpoint refinement

In the conforming red refinement of an enclosure, the triangular child
at an exterior tip still has two exterior sides. The same boundary-leaf
pressure obstruction therefore applies to the hybrid and unenriched
discontinuous affine pairs discussed in §3.3.3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {C F : Triangulation D}

namespace StokesTriangleBoundaryLeaf

/-- On a conforming mesh the special tip of a boundary leaf lies in no
other closed triangle. -/
theorem tip_not_mem_other_closedCell (L : StokesTriangleBoundaryLeaf C)
    (K : C.elems) (hK : K ≠ L.cell) : L.cell.val L.tip ∉ C.closedK K := by
  intro h
  rcases C.conforming' hK.symm (C.vertex_mem_closedK L.cell L.tip) h with
    ⟨a, b, ht, ha⟩ | ⟨a, b, a', b', hab, ha, hb, hseg⟩
  · exact L.tip_unique K hK b (ha.symm.trans ht.symm)
  · obtain ⟨t, ht₀, ht₁, he⟩ := mem_segment_iff'.mp hseg
    have hnot (a : Fin 3)
        (hx : L.cell.val L.tip ∈ openSegment ℝ (L.cell.val a) (L.cell.val (a + 1))) :
        False := by
      have hh := ne_vertex_of_mem_openSegment (C.li_rot L.cell a) hx (L.tip - a)
      rw [← C.vertex_eq_vecCons_rot L.cell a L.tip] at hh
      exact hh rfl
    rcases ht₀.eq_or_lt with h₀ | h₀
    · have ht : L.cell.val L.tip = L.cell.val a := by simpa [← h₀] using he
      exact L.tip_unique K hK a' (ha.symm.trans ht.symm)
    rcases ht₁.eq_or_lt with h₁ | h₁
    · have ht : L.cell.val L.tip = L.cell.val b := by simpa [h₁] using he
      exact L.tip_unique K hK b' (hb.symm.trans ht.symm)
    have hx : L.cell.val L.tip ∈ openSegment ℝ (L.cell.val a) (L.cell.val b) :=
      mem_openSegment_iff'.mpr ⟨t, h₀, h₁, he⟩
    have hends : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
    rcases hends a b hab with rfl | rfl
    · exact hnot _ hx
    · apply hnot b
      rw [openSegment_symm]
      exact hx

/-- A tip occurring in only one cell has its two incident sides on the frontier. -/
theorem tip_frontier_sides (L : StokesTriangleBoundaryLeaf C) :
    segment ℝ (L.cell.val L.tip) (L.cell.val (L.tip + 1)) ⊆ frontier (D : Set V) ∧
      segment ℝ (L.cell.val L.tip) (L.cell.val (L.tip + 2)) ⊆ frontier (D : Set V) := by
  constructor
  · apply C.segment_subset_frontier_of_isBoundaryEdge (T := L.cell) (a := L.tip)
    intro k hk j l h
    exact L.tip_unique k hk j h.1.symm
  · have htip : ∀ a : Fin 3, a + 2 + 1 = a := by decide
    have h : C.IsBoundaryEdge L.cell (L.tip + 2) := by
      intro k hk j l h
      exact L.tip_unique k hk l (by simpa only [htip] using h.2.symm)
    have he := C.segment_subset_frontier_of_isBoundaryEdge h
    rw [htip, segment_symm] at he
    exact he

end StokesTriangleBoundaryLeaf

namespace StokesTriangleRedRefinement

/-- The two sides incident to the refined corner lie on the same physical frontier. -/
theorem cornerChild_frontier_sides (R : StokesTriangleRedRefinement C F)
    (L : StokesTriangleBoundaryLeaf C) :
    let f := R.cells (L.cell, L.tip.succ)
    segment ℝ (f.val 0) (f.val 1) ⊆ frontier (D : Set V) ∧
      segment ℝ (f.val 0) (f.val 2) ⊆ frontier (D : Set V) := by
  let f := R.cells (L.cell, L.tip.succ)
  obtain ⟨h₁, h₂⟩ := L.tip_frontier_sides
  obtain ⟨h₀, ha, hb⟩ := R.cornerChild_vertices L.cell L.tip
  have hf₁ : segment ℝ (f.val 0) (f.val 1) ⊆ frontier (D : Set V) := by
    change segment ℝ ((R.cells (L.cell, L.tip.succ)).val 0)
      ((R.cells (L.cell, L.tip.succ)).val 1) ⊆ frontier (D : Set V)
    rw [h₀, ha]
    exact ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
      (midpoint_mem_segment _ _)).trans h₁
  have hf₂ : segment ℝ (f.val 0) (f.val 2) ⊆ frontier (D : Set V) := by
    change segment ℝ ((R.cells (L.cell, L.tip.succ)).val 0)
      ((R.cells (L.cell, L.tip.succ)).val 2) ⊆ frontier (D : Set V)
    rw [h₀, hb]
    exact ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
      (midpoint_mem_segment _ _)).trans h₂
  exact ⟨hf₁, hf₂⟩

/-- The fine triangle at the original tip is a boundary leaf. -/
def boundaryLeaf (R : StokesTriangleRedRefinement C F) (L : StokesTriangleBoundaryLeaf C) :
    StokesTriangleBoundaryLeaf F := by
  let f := R.cells (L.cell, L.tip.succ)
  have h₀ := (R.cornerChild_vertices L.cell L.tip).1
  obtain ⟨hf₁, hf₂⟩ := R.cornerChild_frontier_sides L
  refine StokesTriangleBoundaryLeaf.of_exterior_sides f (a := 1) (b := 2) (c := 0)
    (by decide) (by decide) (by decide) hf₁ hf₂ ?_
  intro k hk j he
  obtain ⟨⟨K, i⟩, rfl⟩ := R.cells.surjective k
  have he' : (R.cells (K, i)).val j = L.cell.val L.tip := he.trans h₀
  have hK : K = L.cell := by
    by_contra hn
    have hm := R.closedChild_subset K i (F.vertex_mem_closedK (R.cells (K, i)) j)
    exact L.tip_not_mem_other_closedCell K hn (he' ▸ hm)
  subst K
  have hi := ((R.child_vertex_eq_coarse_vertex_iff L.cell i j L.tip).mp he').1
  exact hk (hi ▸ rfl)

/-- Under the same geometric refinement, neither the hybrid nor the
unenriched discontinuous affine pressure has a positive inf–sup constant. -/
theorem boundaryLeaf_no_infSup [IsFiniteMeasure (volume.restrict (D : Set V))]
    (R : StokesTriangleRedRefinement C F) (L : StokesTriangleBoundaryLeaf C)
    (hfront : F.FrontierSubsetEdges) {β : ℝ} (hβ : 0 < β) :
    (¬ ∀ p : stokesTriangleHybridMeanZero F, β * ‖p‖ ≤
      ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity F hfront).subtypeL‖) ∧
      (¬ ∀ p : stokesTrianglePMinusOneMeanZero F, β * ‖p‖ ≤
        ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity F hfront).subtypeL‖) :=
  ⟨(R.boundaryLeaf L).no_infSup hfront hβ,
    (R.boundaryLeaf L).no_pMinusOne_infSup hfront hβ⟩

end StokesTriangleRedRefinement

/-- Successive conforming midpoint refinements preserve a boundary leaf with
two exterior tip sides. Every supplied mesh in the sequence therefore exhibits
the pressure obstruction for both unenriched pairs. -/
theorem stokesTriangleRedFamily_no_infSup [IsFiniteMeasure (volume.restrict (D : Set V))]
    (T : ℕ → Triangulation D) (R : ∀ n, StokesTriangleRedRefinement (T n) (T (n + 1)))
    (hfront : (T 0).FrontierSubsetEdges) (L : StokesTriangleBoundaryLeaf (T 0))
    (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    let hn := stokesTriangleRedFamily_frontierSubsetEdges T R hfront n
    (¬ ∀ p : stokesTriangleHybridMeanZero (T n), β * ‖p‖ ≤
      ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity (T n) hn).subtypeL‖) ∧
      (¬ ∀ p : stokesTrianglePMinusOneMeanZero (T n), β * ‖p‖ ≤
        ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity (T n) hn).subtypeL‖) := by
  intro hn
  have hleaf (k : ℕ) : Nonempty (StokesTriangleBoundaryLeaf (T k)) := by
    induction k with
    | zero => exact ⟨L⟩
    | succ k ih => exact ⟨(R k).boundaryLeaf (Classical.choice ih)⟩
  obtain ⟨K⟩ := hleaf n
  exact ⟨K.no_infSup hn hβ, K.no_pMinusOne_infSup hn hβ⟩

end

end ElmanSilvesterWathen.Chapter03
