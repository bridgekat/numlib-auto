/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Extension.LipschitzStarShapedCover
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleCoordinates
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeResidual
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangularAveragingGradient

/-!
# Elman, Silvester and Wathen, Chapter 1: Vertex side chains for mixed Dirichlet averaging

The only disconnected nonempty occupancy of the four cyclic corner slots consists of two opposite
slots. Excluding it gives a short whole-side chain to any chosen incident cell, including the owner
of a selected Dirichlet side or the free averaging cell.

At a boundary vertex, local preconnectedness of the domain excludes occupancy by exactly two
opposite quadrants. A sufficiently small neighborhood meets only incident closed cells, and a
diagonal through the vertex separates the opposite quadrants in the open domain. This material
accompanies Chapter 1 of [elman2014finite].
-/

open EuclideanSpace Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

/-- A fitted rectangular mesh has no pinched vertices if any two occupied
opposite quadrants at a vertex have an occupied intervening quadrant. -/
def PoissonRectangleNoPinchedVertices {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) : Prop :=
  ∀ (z : M.Vertex) (a : Fin 4),
    (∃ i : I, (M.cells i).vertex a = z.val) →
    (∃ i : I, (M.cells i).vertex (a + 2) = z.val) →
    (∃ i : I, (M.cells i).vertex (a + 1) = z.val) ∨
      (∃ i : I, (M.cells i).vertex (a + 3) = z.val)

private theorem vertex_step_of_adjacent_cornerSlots {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (z : M.Vertex) {i j : I} {a b : Fin 4}
    (hi : (M.cells i).vertex a = z.val) (hj : (M.cells j).vertex b = z.val)
    (hab : b = a + 1 ∨ a = b + 1) :
    ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
      i = e.1 ∧ j = (poissonRectanglePartner M R e he).1 := by
  rcases hab with rfl | rfl
  · obtain ⟨e, he, hp⟩ :=
      poissonRectangle_partner_of_consecutive_cornerSlots M R a (hi.trans hj.symm)
    exact ⟨(i, e), he, rfl, hp.symm⟩
  · obtain ⟨e, he, hp⟩ :=
      poissonRectangle_partner_of_consecutive_cornerSlots M R b (hj.trans hi.symm)
    refine ⟨poissonRectanglePartner M R (j, e) he,
      poissonRectanglePartner_not_boundary M R (j, e) he, hp.symm, ?_⟩
    exact (congrArg Prod.fst (poissonRectanglePartner_partner M R (j, e) he)).symm

/-- Any two cells incident to a nonpinched fitted vertex can be joined
through at most two whole-side steps, with every cell incident to the vertex. -/
theorem poissonRectangle_vertex_sideChain_of_noPinch {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (hnoPinch : PoissonRectangleNoPinchedVertices M)
    (z : M.Vertex) (i j : I)
    (hi : ∃ a : Fin 4, (M.cells i).vertex a = z.val)
    (hj : ∃ a : Fin 4, (M.cells j).vertex a = z.val) :
    ∃ (cells : ℕ → I) (m : ℕ), m ≤ 2 ∧ cells 0 = i ∧ cells m = j ∧
      (∀ k, ∃ a : Fin 4, (M.cells (cells k)).vertex a = z.val) ∧
      ∀ k < m, ∃ e : I × Fin 4, ∃ he : ¬ poissonRectangleIsBoundarySide M R e,
        cells k = e.1 ∧ cells (k + 1) = (poissonRectanglePartner M R e he).1 := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hslots : ∀ a b : Fin 4, b = a ∨ (b = a + 1 ∨ a = b + 1) ∨ b = a + 2 := by
    decide
  rcases hslots a b with hab | hab | rfl
  · subst b
    have hij := poissonRectangle_same_cornerSlot_eq M a (ha.trans hb.symm)
    refine ⟨fun _ => i, 0, by decide, rfl, hij, fun _ => ⟨a, ha⟩, ?_⟩
    exact fun k hk => (Nat.not_lt_zero k hk).elim
  · let cells (k : ℕ) := if k = 0 then i else j
    refine ⟨cells, 1, by decide, rfl, rfl, ?_, ?_⟩
    · intro k
      by_cases hk : k = 0
      · exact ⟨a, by simpa only [cells, ite_eq_left hk] using ha⟩
      · exact ⟨b, by simpa only [cells, ite_eq_right hk] using hb⟩
    · intro k hk
      have hk₀ : k = 0 := by omega
      subst k
      exact vertex_step_of_adjacent_cornerSlots M R z ha hb hab
  · have hmiddle :
        ∃ (l : I) (c : Fin 4), (M.cells l).vertex c = z.val ∧
          (c = a + 1 ∨ a = c + 1) ∧ (a + 2 = c + 1 ∨ c = (a + 2) + 1) := by
      rcases hnoPinch z a ⟨i, ha⟩ ⟨j, hb⟩ with ⟨l, hl⟩ | ⟨l, hl⟩
      · exact ⟨l, a + 1, hl, Or.inl rfl,
          Or.inl ((show ∀ a : Fin 4, a + 2 = (a + 1) + 1 by decide) a)⟩
      · exact ⟨l, a + 3, hl,
          Or.inr ((show ∀ a : Fin 4, a = (a + 3) + 1 by decide) a),
          Or.inr ((show ∀ a : Fin 4, a + 3 = (a + 2) + 1 by decide) a)⟩
    obtain ⟨l, c, hl, hac, hcb⟩ := hmiddle
    let cells (k : ℕ) := if k = 0 then i else if k = 1 then l else j
    refine ⟨cells, 2, by decide, rfl, rfl, ?_, ?_⟩
    · intro k
      by_cases hk : k = 0
      · exact ⟨a, by simpa only [cells, ite_eq_left hk] using ha⟩
      by_cases hk' : k = 1
      · exact ⟨c, by simpa only [cells, ite_eq_right hk, ite_eq_left hk'] using hl⟩
      · exact ⟨a + 2, by simpa only [cells, ite_eq_right hk, ite_eq_right hk'] using hb⟩
    · intro k hk
      interval_cases k
      · exact vertex_step_of_adjacent_cornerSlots M R z ha hl hac
      · exact vertex_step_of_adjacent_cornerSlots M R z hl hb hcb

/-- On a fitted mesh with no pinched vertices, any selection of exterior
Dirichlet sides supplies the geometry for incident-cell averaging.
The essential case targets a cell owning a selected side through the vertex. -/
theorem poissonRectangleAveragingSideChain_mixedDirichlet {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (R : PoissonRectangleSideRefinement M)
    (hnoPinch : PoissonRectangleNoPinchedVertices M)
    (sides : Finset (I × Fin 4)) (i : I) (a : Fin 4) :
    PoissonRectangleAveragingSideChain M R sides i a := by
  let z : M.Vertex := ⟨(M.cells i).vertex a, ⟨(i, a), rfl⟩⟩
  have hchain := poissonRectangle_vertex_sideChain_of_noPinch M R hnoPinch z i
  by_cases hz : z.val ∈ M.essentialSides sides
  · obtain ⟨e, he, hzSide⟩ := Set.mem_iUnion₂.mp hz
    have heVertex := poissonRectangle_corner_of_vertex_mem_closure M z.property e.1
      ((M.cells e.1).edge_subset_closure_cell e.2 hzSide)
    obtain ⟨cells, m, hm, hstart, hend, hnodes, hpath⟩ := hchain e.1 ⟨a, rfl⟩ heVertex
    exact ⟨cells, m, by omega, hstart, fun k _ => hnodes k, hpath,
      Or.inl ⟨hz, e.2, by simpa only [hend] using he⟩⟩
  · obtain ⟨cells, m, hm, hstart, hend, hnodes, hpath⟩ :=
      hchain (poissonRectangleAveragingCell M z) ⟨a, rfl⟩
        (poissonRectangleAveragingCell_hasVertex M z)
    exact ⟨cells, m, by omega, hstart, fun k _ => hnodes k, hpath, Or.inr ⟨hz, hend⟩⟩

private theorem vertex_coord_eq_endpoint (T : PoissonRectangle) (a : Fin 4) (k : Fin 2) :
    T.vertex a k =
      if quadrilateralVertexIndex a k = 0 then T.coordLower k else T.coordUpper k := by
  have bottom := poissonRectangle_side_endpoints_normal_coord T 0
  have right := poissonRectangle_side_endpoints_normal_coord T 1
  have top := poissonRectangle_side_endpoints_normal_coord T 2
  have left := poissonRectangle_side_endpoints_normal_coord T 3
  norm_num [poissonRectangleSideNormalSign, PoissonRectangle.edgeStart,
    PoissonRectangle.edgeEnd] at bottom right top left
  fin_cases a <;> fin_cases k <;>
    norm_num [quadrilateralVertexIndex] <;>
    first | exact bottom.1 | exact bottom.2 | exact right.1 | exact right.2 |
      exact top.1 | exact top.2 | exact left.1 | exact left.2

private def inwardOffset (z : V) (a : Fin 4) (k : Fin 2) (x : V) : ℝ :=
  if quadrilateralVertexIndex a k = 0 then x k - z k else z k - x k

private def cornerProjection (z : V) (a : Fin 4) (x : V) : ℝ :=
  inwardOffset z a 0 x + inwardOffset z a 1 x

private theorem cornerProjection_continuous (z : V) (a : Fin 4) :
    Continuous (cornerProjection z a) := by
  have h (k : Fin 2) : Continuous (inwardOffset z a k) := by
    change Continuous (fun x : V =>
      if quadrilateralVertexIndex a k = 0 then x k - z k else z k - x k)
    by_cases hk : quadrilateralVertexIndex a k = 0
    · simp only [ite_eq_left hk]
      exact (EuclideanSpace.proj k).continuous.sub continuous_const
    · simp only [ite_eq_right hk]
      exact continuous_const.sub (EuclideanSpace.proj k).continuous
  exact (h 0).add (h 1)

private theorem cornerProjection_opposite (z : V) (a : Fin 4) (x : V) :
    cornerProjection z (a + 2) x = -cornerProjection z a x := by
  have hslot : ∀ (b : Fin 4) (k : Fin 2),
      (quadrilateralVertexIndex (b + 2) k = 0) = (quadrilateralVertexIndex b k ≠ 0) := by
    decide
  have h (k : Fin 2) : inwardOffset z (a + 2) k x = -inwardOffset z a k x := by
    simp only [inwardOffset, hslot]
    by_cases hk : quadrilateralVertexIndex a k = 0 <;> simp [hk]
  simp only [cornerProjection, h, neg_add_rev, add_comm]

/-- The diagonal projection pointing into a corner slot is positive on the
closed rectangle away from that corner. -/
private theorem cornerProjection_pos_of_mem_closure (T : PoissonRectangle) (a : Fin 4)
    {x : V} (hx : x ∈ closure (T.cell : Set V)) (hne : x ≠ T.vertex a) :
    0 < cornerProjection (T.vertex a) a x := by
  have hnonneg (k : Fin 2) : 0 ≤ inwardOffset (T.vertex a) a k x := by
    have h := T.coords_of_mem_closure k hx
    rw [inwardOffset, vertex_coord_eq_endpoint]
    split_ifs
    · exact sub_nonneg.mpr h.1
    · exact sub_nonneg.mpr h.2
  by_contra! h
  change inwardOffset (T.vertex a) a 0 x + inwardOffset (T.vertex a) a 1 x ≤ 0 at h
  have hzero (k : Fin 2) : inwardOffset (T.vertex a) a k x = 0 := by
    fin_cases k
    · change inwardOffset (T.vertex a) a 0 x = 0
      linarith only [h, hnonneg 0, hnonneg 1]
    · change inwardOffset (T.vertex a) a 1 x = 0
      linarith only [h, hnonneg 0, hnonneg 1]
  apply hne
  ext k
  have hk := hzero k
  unfold inwardOffset at hk
  split at hk
  · exact sub_eq_zero.mp hk
  · exact (sub_eq_zero.mp hk).symm

/-- A sufficiently small ball about a mesh vertex can only meet closures
of cells incident to the vertex. -/
private theorem exists_ball_near_vertex {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (z : M.Vertex) :
    ∃ r > 0, ∀ x ∈ Metric.ball z.val r, x ∈ closure (Ω : Set V) →
      ∃ (i : I) (a : Fin 4), (M.cells i).vertex a = z.val ∧
        x ∈ closure ((M.cells i).cell : Set V) := by
  classical
  let S := {i : I // z.val ∉ closure ((M.cells i).cell : Set V)}
  let A : Set V := ⋃ i : S, closure ((M.cells i.val).cell : Set V)
  have hA : IsClosed A := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hzA : z.val ∈ Aᶜ := by
    rintro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact i.property hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hA.isOpen_compl z.val hzA
  refine ⟨r, hr, fun x hx hxΩ => ?_⟩
  obtain ⟨K, hK⟩ := Set.mem_iUnion.mp (M.triangulation.closure_eq_iUnion_closedK ▸ hxΩ)
  let i := M.owner K
  have hi := M.triangle_in_cell K hK
  have hzi : z.val ∈ closure ((M.cells i).cell : Set V) := by
    by_contra hn
    exact hball hx (Set.mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩)
  obtain ⟨a, ha⟩ := poissonRectangle_corner_of_vertex_mem_closure M z.property i hzi
  exact ⟨i, a, ha, hi⟩

/-- A finite fitted rectangle mesh has no pinched vertices if each boundary
vertex has arbitrarily small open neighborhoods whose intersection with
the domain is preconnected. -/
theorem poissonRectangle_noPinchedVertices_of_locally_preconnected
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (hlocal : ∀ z : M.Vertex, z.val ∈ frontier (Ω : Set V) →
      ∀ r > 0, ∃ U : Set V, IsOpen U ∧ z.val ∈ U ∧ U ⊆ Metric.ball z.val r ∧
        IsPreconnected ((Ω : Set V) ∩ U)) :
    PoissonRectangleNoPinchedVertices M := by
  classical
  let : Finite I := Finite.of_surjective M.owner (by
    intro i
    obtain ⟨t, ht, _⟩ := M.cell_covered i ((M.cells i).vertex 0)
      ((M.cells i).vertex_mem_closure_cell 0)
    exact ⟨t, ht⟩)
  intro z a hi hj
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  by_contra hmissing
  have hmissing₁ : ¬ ∃ k : I, (M.cells k).vertex (a + 1) = z.val :=
    fun h => hmissing (Or.inl h)
  have hmissing₃ : ¬ ∃ k : I, (M.cells k).vertex (a + 3) = z.val :=
    fun h => hmissing (Or.inr h)
  have hzΩ : z.val ∉ (Ω : Set V) := by
    let _ := Fintype.ofFinite I
    intro hz
    exact hmissing₁ (poissonRectangle_exists_cell_at_interior_corner M z hz (a + 1))
  have hzi : z.val ∈ closure ((M.cells i).cell : Set V) :=
    hi ▸ (M.cells i).vertex_mem_closure_cell a
  have hzj : z.val ∈ closure ((M.cells j).cell : Set V) :=
    hj ▸ (M.cells j).vertex_mem_closure_cell (a + 2)
  have hz : z.val ∈ frontier (Ω : Set V) := by
    rw [Ω.isOpen.frontier_eq]
    exact ⟨closure_mono (M.cell_le i) hzi, hzΩ⟩
  obtain ⟨r, hr, hfitted⟩ := exists_ball_near_vertex M z
  obtain ⟨U, hU, hzU, hUBall, hconnected⟩ := hlocal z hz r hr
  let f := cornerProjection z.val a
  let pos : Set V := {x | 0 < f x}
  let neg : Set V := {x | f x < 0}
  have hf : Continuous f := cornerProjection_continuous z.val a
  have hdisjoint : Disjoint pos neg := by
    refine Set.disjoint_left.mpr (fun x hx hy => ?_)
    change 0 < f x at hx
    change f x < 0 at hy
    exact (not_lt_of_gt hx) hy
  have hpos (k : I) {x : V} (hk : (M.cells k).vertex a = z.val)
      (hx : x ∈ closure ((M.cells k).cell : Set V)) (hne : x ≠ z.val) : x ∈ pos := by
    have hne' : x ≠ (M.cells k).vertex a := hk.symm ▸ hne
    simpa only [pos, mem_ofPred_eq, f, hk] using
      cornerProjection_pos_of_mem_closure (M.cells k) a hx hne'
  have hneg (k : I) {x : V} (hk : (M.cells k).vertex (a + 2) = z.val)
      (hx : x ∈ closure ((M.cells k).cell : Set V)) (hne : x ≠ z.val) : x ∈ neg := by
    have hne' : x ≠ (M.cells k).vertex (a + 2) := hk.symm ▸ hne
    have hp := cornerProjection_pos_of_mem_closure (M.cells k) (a + 2) hx hne'
    rw [hk, cornerProjection_opposite] at hp
    exact neg_pos.mp hp
  have hcover : (Ω : Set V) ∩ U ⊆ pos ∪ neg := by
    intro x hx
    have hne : x ≠ z.val := fun he => hzΩ (he ▸ hx.1)
    obtain ⟨k, b, hb, hcell⟩ := hfitted x (hUBall hx.2) (subset_closure hx.1)
    have hslots : ∀ a b : Fin 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 := by
      decide
    rcases hslots a b with hab | rfl | rfl | rfl
    · subst b
      exact Or.inl (hpos k hb hcell hne)
    · exact (hmissing₁ ⟨k, hb⟩).elim
    · exact Or.inr (hneg k hb hcell hne)
    · exact (hmissing₃ ⟨k, hb⟩).elim
  obtain ⟨x, hxU, hxi⟩ := mem_closure_iff.mp hzi U hU hzU
  obtain ⟨y, hyU, hyj⟩ := mem_closure_iff.mp hzj U hU hzU
  have hxΩ := M.cell_le i hxi
  have hyΩ := M.cell_le j hyj
  have hxPos := hpos i hi (subset_closure hxi) (fun he => hzΩ (he ▸ hxΩ))
  have hyNeg := hneg j hj (subset_closure hyj) (fun he => hzΩ (he ▸ hyΩ))
  rcases hconnected.subset_or_subset (isOpen_lt continuous_const hf)
      (isOpen_lt hf continuous_const) hdisjoint hcover with hs | hs
  · exact Set.disjoint_left.mp hdisjoint (hs ⟨hyΩ, hyU⟩) hyNeg
  · exact Set.disjoint_left.mp hdisjoint hxPos (hs ⟨hxΩ, hxU⟩)

/-- The local criterion applies to convex fitted domains using open balls. -/
theorem poissonRectangle_noPinchedVertices_of_convex {Ω : Opens V} {I : Type*}
    (M : PoissonRectangleQ1Mesh Ω I) (hΩ : Convex ℝ (Ω : Set V)) :
    PoissonRectangleNoPinchedVertices M := by
  apply poissonRectangle_noPinchedVertices_of_locally_preconnected M
  intro z _ r hr
  exact ⟨Metric.ball z.val r, Metric.isOpen_ball, Metric.mem_ball_self hr, Subset.rfl,
    (hΩ.inter (convex_ball z.val r)).isPreconnected⟩

/-- Boundary graph neighborhoods exclude pinched vertices on a whole-side
fitted rectangular mesh of a planar Lipschitz domain. -/
theorem poissonRectangle_noPinchedVertices_of_isLipschitzDomain
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (hΩ : IsLipschitzDomain (d := 1) (Ω : Set V)) : PoissonRectangleNoPinchedVertices M := by
  apply poissonRectangle_noPinchedVertices_of_locally_preconnected M
  intro z hz r hr
  obtain ⟨δ, hδ, hgraph⟩ := hΩ.isBoundaryOfClass z.val hz
  obtain ⟨U, hU, hzU, hUr, c, ρ, hρ, hball, hstar⟩ :=
    hgraph.exists_starShaped_neighborhood_subset_ball Ω.isOpen hz hδ hr
  have hc : c ∈ Metric.ball c ρ := Metric.mem_ball_self hρ
  exact ⟨U, hU, hzU, hUr, ((hstar c hc).isPathConnected (hball hc)).isConnected.isPreconnected⟩

end

end ElmanSilvesterWathen.Chapter01
