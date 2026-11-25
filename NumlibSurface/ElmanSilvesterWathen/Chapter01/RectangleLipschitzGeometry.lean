/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PoissonRectangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBoundaryBasics
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangleBoundaryWedges

/-!
# Lipschitz boundary geometry of fitted rectangular meshes

Near a point of a finite mesh, only the incident closed cells remain.
Each incident cell is locally given by its active coordinate inequalities.
At a nonvertex boundary point only one cell can be incident.
At a vertex the occupied corner slots determine a quadrant, a half-plane,
or the union of three quadrants when the mesh has no pinch.
-/

open EuclideanSpace Set TopologicalSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "W" => EuclideanSpace ℝ (Fin 1)
local notation "LipGraphs" => (Set.ofPred (fun g : W → ℝ => ∃ K, LipschitzWith K g))

private abbrev closedCells {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I) : Set V :=
  ⋃ i, closure ((M.cells i).cell : Set V)

private def activeFaces (T : PoissonRectangle) (z : V) : Set V :=
  {x | ∀ k : Fin 2, (T.coordLower k = z k → z k ≤ x k) ∧
      (T.coordUpper k = z k → x k ≤ z k)}

private theorem exists_activeFaces_neighborhood (T : PoissonRectangle) (z : V) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U,
      x ∈ closure (T.cell : Set V) ↔ z ∈ closure (T.cell : Set V) ∧ x ∈ activeFaces T z := by
  classical
  by_cases hz : z ∈ closure (T.cell : Set V)
  · let L (k : Fin 2) : Set V :=
      if T.coordLower k < z k then {x | T.coordLower k < x k} else univ
    let H (k : Fin 2) : Set V :=
      if z k < T.coordUpper k then {x | x k < T.coordUpper k} else univ
    let U := ⋂ k, L k ∩ H k
    have ho (k : Fin 2) : IsOpen (L k ∩ H k) := by
      apply IsOpen.inter
      · unfold L
        split
        · exact isOpen_lt continuous_const (EuclideanSpace.proj k).continuous
        · exact isOpen_univ
      · unfold H
        split
        · exact isOpen_lt (EuclideanSpace.proj k).continuous continuous_const
        · exact isOpen_univ
    refine ⟨U, isOpen_iInter_of_finite ho, ?_, ?_⟩
    · apply mem_iInter.mpr
      intro k
      constructor
      · by_cases h : T.coordLower k < z k <;> simp [L, h]
      · by_cases h : z k < T.coordUpper k <;> simp [H, h]
    · intro x hx
      rw [T.mem_closure_cell_iff_coords]
      constructor
      · intro h
        exact ⟨hz, fun k => ⟨fun hl => hl ▸ (h k).1, fun hu => hu ▸ (h k).2⟩⟩
      · rintro ⟨_, h⟩ k
        have hzK := T.coords_of_mem_closure k hz
        have hxK := mem_iInter.mp hx k
        constructor
        · rcases hzK.1.eq_or_lt with hl | hl
          · exact hl ▸ (h k).1 hl
          · have hL : T.coordLower k < x k := by simpa [L, hl] using hxK.1
            exact hL.le
        · rcases hzK.2.eq_or_lt with hu | hu
          · exact hu.symm ▸ (h k).2 hu.symm
          · have hH : x k < T.coordUpper k := by simpa [H, hu] using hxK.2
            exact hH.le
  · refine ⟨(closure (T.cell : Set V))ᶜ, isClosed_closure.isOpen_compl, hz, ?_⟩
    intro x hx
    exact iff_of_false hx (fun h => hz h.1)

private theorem exists_closedCells_local_model {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (z : V) :
    ∃ r > 0, ∀ x ∈ Metric.ball z r, x ∈ closedCells M ↔
      ∃ i, z ∈ closure ((M.cells i).cell : Set V) ∧ x ∈ activeFaces (M.cells i) z := by
  classical
  choose U hU hzU hm using fun i : I => exists_activeFaces_neighborhood (M.cells i) z
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_iInter_of_finite hU)
    z (mem_iInter.mpr hzU)
  refine ⟨r, hr, fun x hx => ?_⟩
  rw [mem_iUnion]
  exact exists_congr fun i => hm i x (mem_iInter.mp (hball hx) i)

private theorem vertex_coord_endpoint (T : PoissonRectangle) (a : Fin 4) (k : Fin 2) :
    T.vertex a k =
      if quadrilateralVertexIndex a k = 0 then T.coordLower k else T.coordUpper k := by
  fin_cases a <;> fin_cases k <;>
    norm_num [PoissonRectangle.vertex_apply, quadrilateralVertexIndex, q1Axis,
      PoissonRectangle.coordLower, PoissonRectangle.coordUpper] <;> ring

private theorem exists_vertex_of_two_tight_axes (T : PoissonRectangle) (z : V)
    (h : ∀ k, T.coordLower k = z k ∨ T.coordUpper k = z k) :
    ∃ a, T.vertex a = z := by
  classical
  let labels : Fin 2 → Fin 2 := fun k => if T.coordLower k = z k then 0 else 1
  have hsurj : Function.Surjective quadrilateralVertexIndex := by decide
  obtain ⟨a, ha⟩ := hsurj labels
  refine ⟨a, ?_⟩
  ext k
  rw [vertex_coord_endpoint, congrFun ha k]
  by_cases hl : T.coordLower k = z k
  · simp [labels, hl]
  · have hu := (h k).resolve_left hl
    simpa [labels, hl] using hu

private theorem exists_tight_axis_of_boundary (T : PoissonRectangle) {z : V}
    (hz : z ∈ closure (T.cell : Set V)) (hn : z ∉ (T.cell : Set V)) :
    ∃ k, T.coordLower k = z k ∨ T.coordUpper k = z k := by
  by_contra! h
  apply hn
  apply (T.mem_cell_iff_coords z).mpr
  intro k
  have hc := T.coords_of_mem_closure k hz
  exact ⟨lt_of_le_of_ne hc.1 (h k).1, lt_of_le_of_ne hc.2 (h k).2.symm⟩

private theorem activeFaces_mem_iff_at_axis (T : PoissonRectangle) (z x : V) (k : Fin 2)
    (hvertex : ∀ a, T.vertex a ≠ z) (hk : T.coordLower k = z k ∨ T.coordUpper k = z k) :
    x ∈ activeFaces T z ↔ (T.coordLower k = z k → z k ≤ x k) ∧
      (T.coordUpper k = z k → x k ≤ z k) := by
  constructor
  · exact fun h => h k
  · intro h j
    by_cases hj : j = k
    · exact hj ▸ h
    · have hn : ¬ (T.coordLower j = z j ∨ T.coordUpper j = z j) := by
        intro ht
        have htall (l : Fin 2) : T.coordLower l = z l ∨ T.coordUpper l = z l := by
          have hn' : ∀ i j : Fin 2, i ≠ j → ∀ l, l = i ∨ l = j := by decide
          rcases hn' j k hj l with rfl | rfl
          · exact ht
          · exact hk
        obtain ⟨a, ha⟩ := exists_vertex_of_two_tight_axes T z htall
        exact hvertex a ha
      exact ⟨fun hL => (hn (Or.inl hL)).elim, fun hH => (hn (Or.inr hH)).elim⟩

private theorem activeFaces_at_lower (T : PoissonRectangle) (z x : V) (k : Fin 2)
    (hvertex : ∀ a, T.vertex a ≠ z) (hk : T.coordLower k = z k) :
    x ∈ activeFaces T z ↔ z k ≤ x k := by
  have hn : T.coordUpper k ≠ z k :=
    fun h => (T.coordLower_lt_upper k).ne (hk.trans h.symm)
  rw [activeFaces_mem_iff_at_axis T z x k hvertex (Or.inl hk)]
  simp [hk, hn]

private theorem activeFaces_at_upper (T : PoissonRectangle) (z x : V) (k : Fin 2)
    (hvertex : ∀ a, T.vertex a ≠ z) (hk : T.coordUpper k = z k) :
    x ∈ activeFaces T z ↔ x k ≤ z k := by
  have hn : T.coordLower k ≠ z k :=
    fun h => (T.coordLower_lt_upper k).ne (h.trans hk.symm)
  rw [activeFaces_mem_iff_at_axis T z x k hvertex (Or.inr hk)]
  simp [hk, hn]

private theorem activeFaces_cover_of_two_incident_nonvertex
    {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I) {z : V}
    (hz : z ∉ M.vertexSet) {i j : I} (hij : i ≠ j)
    (hi : z ∈ closure ((M.cells i).cell : Set V))
    (hj : z ∈ closure ((M.cells j).cell : Set V)) (x : V) :
    x ∈ activeFaces (M.cells i) z ∨ x ∈ activeFaces (M.cells j) z := by
  have hv (m : I) (a : Fin 4) : (M.cells m).vertex a ≠ z :=
    fun h => hz ⟨(m, a), h⟩
  obtain ⟨k, hsep⟩ :=
    (M.cells i).disjoint_coord_of_disjoint (M.cells j) (M.pairwise_disjoint hij)
  rcases poissonRectangle_touching_coord _ _ k hsep ⟨hi, hj⟩ with
    ⟨hiH, hjL⟩ | ⟨hjH, hiL⟩
  · rw [activeFaces_at_upper _ z x k (hv i) hiH, activeFaces_at_lower _ z x k (hv j) hjL]
    exact le_total _ _
  · rw [activeFaces_at_lower _ z x k (hv i) hiL, activeFaces_at_upper _ z x k (hv j) hjH]
    exact le_total _ _

private theorem rectangleBoundaryGraphAt_nonvertex {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I)
    (hfit : interior (closedCells M) = (Ω : Set V)) {z : V}
    (hz : z ∈ frontier (Ω : Set V)) (hnv : z ∉ M.vertexSet) :
    ∃ r > 0, IsBoundaryGraphAt (d := 1) LipGraphs (Ω : Set V) z r := by
  rw [Ω.isOpen.frontier_eq, mem_sdiff,
    M.toPoissonRectanglePartition.closure_eq_iUnion_closedCells] at hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz.1
  obtain ⟨r, hr, hlocal⟩ := exists_closedCells_local_model M z
  have huniq (j : I) (hj : z ∈ closure ((M.cells j).cell : Set V)) : j = i := by
    by_contra hij
    have hball : Metric.ball z r ⊆ closedCells M := by
      intro x hx
      apply (hlocal x hx).mpr
      rcases activeFaces_cover_of_two_incident_nonvertex M hnv
        (fun h => hij h.symm) hi hj x with h | h
      · exact ⟨i, hi, h⟩
      · exact ⟨j, hj, h⟩
    exact hz.2 (hfit ▸ mem_interior.mpr
      ⟨Metric.ball z r, hball, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  have hshape (x : V) (hx : x ∈ Metric.ball z r) :
      x ∈ closedCells M ↔ x ∈ activeFaces (M.cells i) z := by
    rw [hlocal x hx]
    constructor
    · rintro ⟨j, hj, hxj⟩
      rwa [huniq j hj] at hxj
    · exact fun h => ⟨i, hi, h⟩
  have hv (a : Fin 4) : (M.cells i).vertex a ≠ z := fun he => hnv ⟨(i, a), he⟩
  obtain ⟨k, hk | hk⟩ := exists_tight_axis_of_boundary (M.cells i) hi
    (fun h => hz.2 (M.cell_le i h))
  · refine ⟨r, hr, ?_⟩
    rw [← hfit]
    apply rectangleBoundaryGraphAt_of_halfPlane k 1 (Or.inl rfl)
    intro x hx
    rw [hshape x hx, activeFaces_at_lower _ z x k hv hk, one_mul, sub_nonneg]
  · refine ⟨r, hr, ?_⟩
    rw [← hfit]
    apply rectangleBoundaryGraphAt_of_halfPlane k (-1) (Or.inr rfl)
    intro x hx
    rw [hshape x hx, activeFaces_at_upper _ z x k hv hk, neg_one_mul, neg_nonneg, sub_nonpos]

private def cornerSign (a : Fin 4) (k : Fin 2) : ℝ :=
  if quadrilateralVertexIndex a k = 0 then 1 else -1

private theorem cornerSign_cases (a : Fin 4) (k : Fin 2) :
    cornerSign a k = 1 ∨ cornerSign a k = -1 := by
  unfold cornerSign
  split <;> simp

private def cornerSector (z : V) (a : Fin 4) (x : V) : Prop :=
  ∀ k : Fin 2, 0 ≤ cornerSign a k * (x k - z k)

private theorem activeFaces_at_vertex (T : PoissonRectangle) (z x : V) (a : Fin 4)
    (ha : T.vertex a = z) : x ∈ activeFaces T z ↔ cornerSector z a x := by
  change (∀ k, _) ↔ ∀ k, _
  apply forall_congr'
  intro k
  have hv := vertex_coord_endpoint T a k
  rw [ha] at hv
  by_cases hk : quadrilateralVertexIndex a k = 0
  · rw [ite_eq_left hk] at hv
    have hu : T.coordUpper k ≠ z k := fun h => (T.coordLower_lt_upper k).ne (hv.symm.trans h.symm)
    simp [cornerSign, hk, ← hv, hu, sub_nonneg]
  · rw [ite_eq_right hk] at hv
    have hl : T.coordLower k ≠ z k := fun h => (T.coordLower_lt_upper k).ne (h.trans hv)
    simp [cornerSign, hk, ← hv, hl]

private def occupied {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
    (z : M.Vertex) (a : Fin 4) : Prop :=
  ∃ i, (M.cells i).vertex a = z.val

private theorem exists_closedCells_vertex_model {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (z : M.Vertex) :
    ∃ r > 0, ∀ x ∈ Metric.ball z.val r, x ∈ closedCells M ↔
      ∃ a, occupied M z a ∧ cornerSector z.val a x := by
  obtain ⟨r, hr, hlocal⟩ := exists_closedCells_local_model M z.val
  refine ⟨r, hr, fun x hx => ?_⟩
  rw [hlocal x hx]
  constructor
  · rintro ⟨i, hi, hA⟩
    obtain ⟨a, ha⟩ := poissonRectangle_corner_of_vertex_mem_closure M z.property i hi
    exact ⟨a, ⟨i, ha⟩, (activeFaces_at_vertex _ _ _ _ ha).mp hA⟩
  · rintro ⟨a, ⟨i, hi⟩, hA⟩
    exact ⟨i, hi ▸ (M.cells i).vertex_mem_closure_cell a,
      (activeFaces_at_vertex _ _ _ _ hi).mpr hA⟩

private theorem occupied_corner_cases :
    ∀ s : Finset (Fin 4), (∃ a, a ∈ s) →
      (∀ a : Fin 4, a ∈ s → a + 2 ∈ s → a + 1 ∈ s ∨ a + 3 ∈ s) →
      (∃ a : Fin 4, ∀ b, b ∈ s ↔ b = a) ∨
      (∃ a : Fin 4, ∀ b, b ∈ s ↔ b = a ∨ b = a + 1) ∨
      (∃ a : Fin 4, ∀ b, b ∈ s ↔ b ≠ a) ∨
      (∀ a, a ∈ s) := by
  decide

private theorem exists_slot_iff (P : Fin 4 → Prop) :
    (∃ a, P a) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr ha))
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

private theorem cornerSector_adjacent (z : V) (a : Fin 4) :
    ∃ (k : Fin 2) (s : ℝ), (s = 1 ∨ s = -1) ∧
      ∀ x, cornerSector z a x ∨ cornerSector z (a + 1) x ↔ 0 ≤ s * (x k - z k) := by
  fin_cases a
  · refine ⟨1, 1, Or.inl rfl, ?_⟩
    intro x
    have hx := le_total (z 0) (x 0)
    norm_num [cornerSector, cornerSign, Fin.forall_fin_two, quadrilateralVertexIndex,
      sub_nonneg, sub_nonpos]
    tauto
  · refine ⟨0, -1, Or.inr rfl, ?_⟩
    intro x
    have hy := le_total (z 1) (x 1)
    norm_num [cornerSector, cornerSign, Fin.forall_fin_two, quadrilateralVertexIndex,
      sub_nonneg, sub_nonpos]
    tauto
  · refine ⟨1, -1, Or.inr rfl, ?_⟩
    intro x
    have hx := le_total (z 0) (x 0)
    norm_num [cornerSector, cornerSign, Fin.forall_fin_two, quadrilateralVertexIndex,
      sub_nonneg, sub_nonpos]
    tauto
  · refine ⟨0, 1, Or.inl rfl, ?_⟩
    intro x
    have hy := le_total (z 1) (x 1)
    norm_num [cornerSector, cornerSign, Fin.forall_fin_two, quadrilateralVertexIndex,
      sub_nonneg, sub_nonpos]
    tauto

private theorem cornerSector_three (z x : V) (a : Fin 4) :
    (∃ b, b ≠ a ∧ cornerSector z b x) ↔
      0 ≤ -cornerSign a 0 * (x 0 - z 0) ∨ 0 ≤ -cornerSign a 1 * (x 1 - z 1) := by
  have hx := le_total (z 0) (x 0)
  have hy := le_total (z 1) (x 1)
  rw [exists_slot_iff]
  fin_cases a <;>
    norm_num [cornerSector, cornerSign, Fin.forall_fin_two, quadrilateralVertexIndex,
      sub_nonneg, sub_nonpos] <;> tauto

private theorem cornerSector_covers (z x : V) : ∃ a, cornerSector z a x := by
  rcases le_total (z 0) (x 0) with hx | hx <;> rcases le_total (z 1) (x 1) with hy | hy
  · refine ⟨0, ?_⟩
    simpa [cornerSector, cornerSign, Fin.forall_fin_two, quadrilateralVertexIndex,
      sub_nonneg, sub_nonpos] using And.intro hx hy
  · refine ⟨3, ?_⟩
    simpa [cornerSector, cornerSign, Fin.forall_fin_two, quadrilateralVertexIndex,
      sub_nonneg, sub_nonpos] using And.intro hx hy
  · refine ⟨1, ?_⟩
    simpa [cornerSector, cornerSign, Fin.forall_fin_two, quadrilateralVertexIndex,
      sub_nonneg, sub_nonpos] using And.intro hx hy
  · refine ⟨2, ?_⟩
    simpa [cornerSector, cornerSign, Fin.forall_fin_two, quadrilateralVertexIndex,
      sub_nonneg, sub_nonpos] using And.intro hx hy

private theorem rectangleBoundaryGraphAt_vertex {Ω : Opens V} {I : Type*} [Finite I]
    (M : PoissonRectangleQ1Mesh Ω I) (hfit : interior (closedCells M) = (Ω : Set V))
    (hno : PoissonRectangleNoPinchedVertices M)
    (z : M.Vertex) (hz : z.val ∈ frontier (Ω : Set V)) :
    ∃ r > 0, IsBoundaryGraphAt (d := 1) LipGraphs (Ω : Set V) z.val r := by
  classical
  let s : Finset (Fin 4) := Finset.univ.filter (occupied M z)
  have hs (a : Fin 4) : a ∈ s ↔ occupied M z a := by simp [s]
  have hne : ∃ a, a ∈ s := by
    obtain ⟨⟨i, a⟩, ha⟩ := z.property
    exact ⟨a, (hs a).mpr ⟨i, ha⟩⟩
  have hconn (a : Fin 4) (h₀ : a ∈ s) (h₂ : a + 2 ∈ s) : a + 1 ∈ s ∨ a + 3 ∈ s := by
    simpa only [hs, occupied] using hno z a ((hs a).mp h₀) ((hs (a + 2)).mp h₂)
  obtain ⟨r, hr, hlocal⟩ := exists_closedCells_vertex_model M z
  have hshape (x : V) (hx : x ∈ Metric.ball z.val r) :
      x ∈ closedCells M ↔ ∃ a, a ∈ s ∧ cornerSector z.val a x := by
    simpa only [hs] using hlocal x hx
  rcases occupied_corner_cases s hne hconn with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ | hall
  · refine ⟨r, hr, ?_⟩
    rw [← hfit]
    apply rectangleBoundaryGraphAt_of_quadrant (cornerSign a) (cornerSign_cases a)
    intro x hx
    rw [hshape x hx]
    simp [ha, cornerSector, Fin.forall_fin_two]
  · obtain ⟨k, sign, hsign, hhalf⟩ := cornerSector_adjacent z.val a
    refine ⟨r, hr, ?_⟩
    rw [← hfit]
    apply rectangleBoundaryGraphAt_of_halfPlane k sign hsign
    intro x hx
    rw [hshape x hx, ← hhalf x]
    simp only [ha]
    constructor
    · rintro ⟨b, rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨a + 1, Or.inr rfl, h⟩
  · have hsign (k : Fin 2) : -cornerSign a k = 1 ∨ -cornerSign a k = -1 := by
      rcases cornerSign_cases a k with h | h <;> simp [h]
    refine ⟨r, hr, ?_⟩
    rw [← hfit]
    apply rectangleBoundaryGraphAt_of_three_quadrants (fun k => -cornerSign a k) hsign
    intro x hx
    rw [hshape x hx]
    simp only [ha, cornerSector_three]
  · have hball : Metric.ball z.val r ⊆ closedCells M := by
      intro x hx
      obtain ⟨a, ha⟩ := cornerSector_covers z.val x
      exact (hshape x hx).mpr ⟨a, hall a, ha⟩
    have hzIn : z.val ∈ interior (closedCells M) :=
      mem_interior.mpr ⟨Metric.ball z.val r, hball, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    rw [Ω.isOpen.frontier_eq, mem_sdiff] at hz
    exact (hz.2 (hfit ▸ hzIn)).elim

/-- A finite face-to-face rectangular mesh fitted to the interior of its
closed-cell union has a Lipschitz domain if the occupied corner slots
have no pinches. This uses the actual affine-isometric boundary charts. -/
theorem poissonRectangle_isLipschitzDomain_of_noPinchedVertices
    {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonRectangleQ1Mesh Ω I)
    (hfit : interior (⋃ i, closure ((M.cells i).cell : Set V)) = (Ω : Set V))
    (hno : PoissonRectangleNoPinchedVertices M) :
    IsLipschitzDomain (d := 1) (Ω : Set V) := by
  refine ⟨Ω.isOpen, fun z hz => ?_⟩
  by_cases hv : z ∈ M.vertexSet
  · exact rectangleBoundaryGraphAt_vertex M hfit hno ⟨z, hv⟩ hz
  · exact rectangleBoundaryGraphAt_nonvertex M hfit hz hv


/-- The open cell of a physical rectangle is a Lipschitz domain. -/
theorem PoissonRectangle.isLipschitzDomain_cell (T : PoissonRectangle) :
    IsLipschitzDomain (d := 1) (T.cell : Set V) := by
  let P : PoissonRectanglePartition T.cell Unit :=
    { cells := fun _ => T
      cell_le := fun _ => le_rfl
      pairwise_disjoint := fun _ _ hij => (hij (Subsingleton.elim _ _)).elim
      ae_union := Filter.EventuallyEq.of_eq (by simp) }
  have hface : P.FaceToFace := fun _ _ hij => (hij (Subsingleton.elim _ _)).elim
  let M := P.diagonalMesh hface
  have hfit : interior (closedCells M) = (T.cell : Set V) := by
    change interior (⋃ _ : Unit, closure (T.cell : Set V)) = (T.cell : Set V)
    rw [iUnion_const, T.regularOpen_cell]
  refine poissonRectangle_isLipschitzDomain_of_noPinchedVertices M hfit ?_
  intro z a ha hb
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  change T.vertex a = z.val at ha
  change T.vertex (a + 2) = z.val at hb
  have hne : ∀ b : Fin 4, b ≠ b + 2 := by decide
  exact (hne a (poissonRectangle_corner_injective T (ha.trans hb.symm))).elim

end
end ElmanSilvesterWathen.Chapter01
