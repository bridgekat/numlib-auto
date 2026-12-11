/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.PathConnected
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularQ2Q1UniformInfSup
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.StokesBogovskiiRightInverse
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleH2Continuity

/-!
# Elman, Silvester and Wathen, Chapter 3: Taylor–Hood stability on connected rectangular grids

This module accompanies Chapter 3 of [elman2014finite]. On a connected regular-open domain, every
rectangle of a fitted whole-side mesh with at least two cells has an interior side.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

local notation "V" => FlowSpace 2

private theorem rectangle_center_in_cell (T : PoissonRectangle) : T.center ∈ (T.cell : Set V) := by
  apply (T.mem_cell_iff_coords _).2
  intro k
  fin_cases k
  · change T.center 0 - T.width / 2 < T.center 0 ∧ T.center 0 < T.center 0 + T.width / 2
    constructor <;> linarith only [T.width_pos]
  · change T.center 1 - T.height / 2 < T.center 1 ∧ T.center 1 < T.center 1 + T.height / 2
    constructor <;> linarith only [T.height_pos]

/-- On a connected regular-open domain, every rectangle of a fitted
whole-side mesh with at least two cells has an interior side. -/
theorem stokesRectangle_exists_interiorSide_of_isPreconnected {Ω : Opens V}
    {I : Type*} [Finite I] [Nontrivial I] (M : PoissonRectangleQ1Mesh Ω I)
    (R : PoissonRectangleSideRefinement M)
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconn : IsPreconnected (Ω : Set V)) (i : I) :
    ∃ a : Fin 4, ¬ poissonRectangleIsBoundarySide M R (i, a) := by
  classical
  let _ := Fintype.ofFinite I
  by_contra! h
  let T := M.cells i
  have hfrontier : frontier (Ω : Set V) =
      M.essentialSides (poissonRectangleDirichletSides M R) := by
    rw [poissonRectangleDirichletSides_essential_eq_triangular,
      M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg]
    rfl
  have hb : frontier (T.cell : Set V) ⊆ frontier (Ω : Set V) := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (poissonRectangle_frontier_subset_edges T hx)
    have he : (i, a) ∈ poissonRectangleDirichletSides M R :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a⟩
    rw [hfrontier]
    exact mem_iUnion₂.mpr ⟨(i, a), he, ha⟩
  have hsubset : (Ω : Set V) ⊆ (T.cell : Set V) := by
    refine hconn.subset_of_closure_inter_subset T.cell.isOpen
      ⟨T.center, M.cell_le i (rectangle_center_in_cell T), rectangle_center_in_cell T⟩ ?_
    intro x hx
    by_contra hn
    have ht : x ∈ frontier (T.cell : Set V) := by
      rw [T.cell.isOpen.frontier_eq]
      exact ⟨hx.1, hn⟩
    have hf := hb ht
    rw [Ω.isOpen.frontier_eq] at hf
    exact hf.2 hx.2
  obtain ⟨j, hj⟩ := exists_ne i
  have hjc := rectangle_center_in_cell (M.cells j)
  have hic := hsubset (M.cell_le j hjc)
  exact (Set.disjoint_left.mp (M.pairwise_disjoint hj)) hjc hic

/-- The pressure inf–sup constant is uniform over all fitted whole-side,
aspect-bounded rectangular meshes with at least two cells on a fixed
connected domain satisfying the continuous divergence bound. -/
theorem stokesRectQ2Q1UniformInfSup_connected
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    (hconn : IsPreconnected (Ω : Set V)) {ρ L : ℝ} (hρ : 1 ≤ ρ) (hL : 0 ≤ L)
    (hdiv : ∀ q : stokesMeanZeroPressure Ω, ∃ v : stokesZeroBoundaryVelocity Ω,
      ‖v‖ ≤ L * ‖q‖ ∧ ‖q‖ ^ 2 ≤ stokesPressureForm Ω (q : StokesPressure Ω) v) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (p : stokesRectangleQ1MeanZero M),
      β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
        (stokesRectangleQ2VelocitySpace M).subtypeL‖ := by
  obtain ⟨β, hβ, h⟩ := stokesRectQ2Q1UniformInfSup Ω hbounded hreg hρ hL hdiv
  exact ⟨β, hβ, fun M R ha p =>
    h M R ha (stokesRectangle_exists_interiorSide_of_isPreconnected M R hreg hconn) p⟩

/-- For a bounded regular-open planar domain star-shaped with respect to a
ball, the planar divergence lift supplies the continuous prerequisite of the
connected Taylor–Hood estimate. -/
theorem stokesRectQ2Q1UniformInfSup_starShapedBall
    (Ω : Opens V) [IsFiniteMeasure (volume.restrict (Ω : Set V))]
    (hbounded : Bornology.IsBounded (Ω : Set V))
    (hreg : interior (closure (Ω : Set V)) = (Ω : Set V))
    {c : V} {r ρ : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ (Ω : Set V))
    (hstar : ∀ y ∈ Metric.ball c r, StarConvex ℝ y (Ω : Set V)) (hρ : 1 ≤ ρ) :
    ∃ β > 0, ∀ {I : Type*} [Fintype I] [Nontrivial I]
      (M : PoissonRectangleQ1Mesh Ω I) (_R : PoissonRectangleSideRefinement M)
      (_ha : ∀ i, (M.cells i).aspect ≤ ρ) (p : stokesRectangleQ1MeanZero M),
      β * ‖p‖ ≤ ‖(stokesPressureForm Ω (p : StokesPressure Ω)).comp
        (stokesRectangleQ2VelocitySpace M).subtypeL‖ := by
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  obtain ⟨L, hL, hlift⟩ :=
    exists_uniform_stokesDivergenceLift_starShapedBall hbounded hr hball hstar
  apply stokesRectQ2Q1UniformInfSup_connected Ω hbounded hreg
    ((hstar c hc).isPathConnected (hball hc)).isConnected.isPreconnected hρ hL.le
  intro q
  obtain ⟨v, hd, hv⟩ := hlift q
  refine ⟨v, hv, ?_⟩
  change ‖q‖ ^ 2 ≤ ⟪(q : StokesPressure Ω), stokesDivergence Ω v⟫_ℝ
  rw [hd]
  exact (real_inner_self_eq_norm_sq (q : StokesPressure Ω)).ge

end
end ElmanSilvesterWathen.Chapter03
