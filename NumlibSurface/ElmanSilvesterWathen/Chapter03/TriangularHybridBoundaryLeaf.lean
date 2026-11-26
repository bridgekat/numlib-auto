/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularHybridPressure

/-!
# A boundary triangle obstruction for the hybrid triangular pressure

Two exterior sides and a corner belonging to a single triangle suffice for a
nonzero hybrid pressure annihilator. The physical pressure before centering is
the continuous affine corner hat minus one quarter of the cell indicator.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Approximation.SimplexLagrange Chapter01 EuclideanSpace MeasureTheory
open Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V} {T : Triangulation D}

/-- The opposite affine node belongs only to the leaf triangle. The quadratic
nodes of that triangle other than the opposite-side midpoint are exterior. -/
structure StokesTriangleBoundaryLeaf (T : Triangulation D) where
  cell : T.elems
  start : Fin 3
  finish : Fin 3
  tip : Fin 3
  ne : start ≠ finish
  tip_ne_start : tip ≠ start
  tip_ne_finish : tip ≠ finish
  tip_unique : ∀ i : T.elems, i ≠ cell → ∀ j : Fin 3, i.val j ≠ cell.val tip
  node_frontier : ∀ j, j ≠ triangleP2MidpointIndex start finish ne →
    trianglePhysicalNode T (conformingTriangleP2 T).node cell j ∈ frontier (D : Set V)

private theorem quadraticNode_mem_edge (j : Fin (Fintype.card (P2Index 2))) :
    ∃ s t : Fin 3, s ≠ t ∧ quadraticTriangleNode j ∈
      segment ℝ (referenceTriangleVertex s) (referenceTriangleVertex t) := by
  have hP1 (a : Fin 3) : WithLp.toLp 2 (p1Node a) = referenceTriangleVertex a := by
    ext k
    fin_cases a <;> fin_cases k <;> simp [p1Node, point, referenceTriangleVertex]
  have h (k : P2Index 2) :
      ∃ s t : Fin 3, s ≠ t ∧ WithLp.toLp 2 (p2Node k) ∈
        segment ℝ (referenceTriangleVertex s) (referenceTriangleVertex t) := by
    rcases k with a | e
    · refine ⟨a, a + 1, (by decide : ∀ a : Fin 3, a ≠ a + 1) a, ?_⟩
      change WithLp.toLp 2 (p1Node a) ∈ _
      rw [hP1]
      exact left_mem_segment ℝ _ _
    · obtain ⟨s, t, hst, he⟩ := Finset.card_eq_two.mp e.card
      refine ⟨s, t, hst, ?_⟩
      rw [p2Node_edge_eq_midpoint e hst he, WithLp.toLp_smul, WithLp.toLp_add, hP1, hP1]
      simpa only [midpoint_eq_smul_add, invOf_eq_inv, one_div] using
        midpoint_mem_segment (𝕜 := ℝ) (referenceTriangleVertex s) (referenceTriangleVertex t)
  unfold quadraticTriangleNode
  exact h _

private theorem quadraticIndex_cases (j : Fin (Fintype.card (P2Index 2))) :
    (∃ a, j = triangleP2VertexIndex a) ∨
      ∃ (a b : Fin 3) (hab : a ≠ b), j = triangleP2MidpointIndex a b hab := by
  obtain ⟨s, t, hst, hj⟩ := quadraticNode_mem_edge j
  rcases (quadraticTriangleNode_mem_edge_iff s t hst j).mp hj with h | h | h
  · exact Or.inl ⟨s, h⟩
  · exact Or.inl ⟨t, h⟩
  · exact Or.inr ⟨s, t, hst, h⟩

/-- The two exterior sides meeting at the tip account for every quadratic
node except the midpoint of the opposite side. -/
theorem stokesTriangleP2Node_mem_frontier_of_exterior_sides (i : T.elems)
    {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hca' : segment ℝ (i.val c) (i.val a) ⊆ frontier (D : Set V))
    (hcb' : segment ℝ (i.val c) (i.val b) ⊆ frontier (D : Set V))
    (j : Fin (Fintype.card (P2Index 2))) (hj : j ≠ triangleP2MidpointIndex a b hab) :
    trianglePhysicalNode T (conformingTriangleP2 T).node i j ∈ frontier (D : Set V) := by
  have hv : ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b → ∀ s, s = a ∨ s = b ∨ s = c := by
    decide
  have he : ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b → ∀ s t, s ≠ t →
      ((s = c ∧ (t = a ∨ t = b)) ∨ (t = c ∧ (s = a ∨ s = b))) ∨
        ((s = a ∧ t = b) ∨ (s = b ∧ t = a)) := by
    decide
  rcases quadraticIndex_cases j with ⟨s, rfl⟩ | ⟨s, t, hst, rfl⟩
  · rw [triangleP2PhysicalNode_vertex]
    rcases hv a b c hab hca hcb s with rfl | rfl | rfl
    · exact hca' (right_mem_segment ℝ _ _)
    · exact hcb' (right_mem_segment ℝ _ _)
    · exact hca' (left_mem_segment ℝ _ _)
  · rcases he a b c hab hca hcb s t hst with ((⟨rfl, rfl | rfl⟩) | (⟨rfl, rfl | rfl⟩)) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [triangleP2PhysicalNode_midpoint]
      exact hca' (midpoint_mem_segment (𝕜 := ℝ) _ _)
    · rw [triangleP2PhysicalNode_midpoint]
      exact hcb' (midpoint_mem_segment (𝕜 := ℝ) _ _)
    · rw [triangleP2PhysicalNode_midpoint, midpoint_comm]
      exact hca' (midpoint_mem_segment (𝕜 := ℝ) _ _)
    · rw [triangleP2PhysicalNode_midpoint, midpoint_comm]
      exact hcb' (midpoint_mem_segment (𝕜 := ℝ) _ _)
    · exact (hj rfl).elim
    · exfalso
      apply hj
      apply triangleGlobalNode_injective (conformingTriangleP2 T) i
      apply Subtype.ext
      change trianglePhysicalNode T (conformingTriangleP2 T).node i _ =
        trianglePhysicalNode T (conformingTriangleP2 T).node i _
      rw [triangleP2PhysicalNode_midpoint, triangleP2PhysicalNode_midpoint, midpoint_comm]

/-- Two exterior sides and a corner belonging to no other triangle give a
boundary leaf in the fitted hybrid pair. -/
def StokesTriangleBoundaryLeaf.of_exterior_sides (i : T.elems)
    {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hca' : segment ℝ (i.val c) (i.val a) ⊆ frontier (D : Set V))
    (hcb' : segment ℝ (i.val c) (i.val b) ⊆ frontier (D : Set V))
    (hcorner : ∀ k : T.elems, k ≠ i → ∀ j : Fin 3, k.val j ≠ i.val c) :
    StokesTriangleBoundaryLeaf T :=
  ⟨i, a, b, c, hab, hca, hcb, hcorner,
    stokesTriangleP2Node_mem_frontier_of_exterior_sides i hab hca hcb hca' hcb'⟩

namespace StokesTriangleBoundaryLeaf

variable (L : StokesTriangleBoundaryLeaf T)

/-- The unique tip cannot belong to an interior edge. Hence a boundary
leaf excludes the center-to-vertex interior-edge cover used for stability. -/
theorem no_macroelementCover (L : StokesTriangleBoundaryLeaf T) (A E : Type*) :
    IsEmpty (StokesTriangleMacroelementCover T A E) := by
  have hcell (i : T.elems) (j : Fin 3) (h : i.val j = L.cell.val L.tip) : i = L.cell := by
    by_contra hi
    exact L.tip_unique i hi j h
  have htip (e : StokesTriangleInteriorEdge T) :
      e.left.val e.leftStart ≠ L.cell.val L.tip ∧
        e.left.val e.leftEnd ≠ L.cell.val L.tip := by
    constructor
    · intro h
      exact e.ne_cells ((hcell e.left e.leftStart h).trans
        (hcell e.right e.rightStart (e.start_eq.trans h)).symm)
    · intro h
      exact e.ne_cells ((hcell e.left e.leftEnd h).trans
        (hcell e.right e.rightEnd (e.end_eq.trans h)).symm)
  refine ⟨fun G => ?_⟩
  have hcenter : G.center (G.owner L.cell) = L.cell.val L.tip := by
    by_contra h
    exact (htip (G.side (G.row (L.cell, L.tip)))).2
      (G.endpoints L.cell L.tip (Ne.symm h)).2
  have hstart : L.cell.val L.start ≠ G.center (G.owner L.cell) := by
    rw [hcenter]
    exact fun h => L.tip_ne_start ((T.vertex_injective L.cell) h).symm
  exact (htip (G.side (G.row (L.cell, L.start)))).1
    ((G.endpoints L.cell L.start hstart).1.trans hcenter)

private def cornerHat : T.polySpace 2 1 :=
  globalNodalBasis (conformingTriangleP1 T)
    (triangleGlobalNode T (conformingTriangleP1 T).node L.cell L.tip)

private theorem cornerHat_ae_leaf :
    fn (L.cornerHat : SobolevEuclidean 2 1 2 D) =ᵐ[volume.restrict (T.K L.cell)]
      stokesTriangleLocalBarycentric T L.cell L.tip := by
  refine ((T.fn_ae_eq_polySpaceRep 2 L.cornerHat).filter_mono
    (ae_mono (Measure.restrict_mono (T.K_subset L.cell) le_rfl))).trans ?_
  filter_upwards [ae_restrict_mem (T.isOpen_K L.cell).measurableSet] with x hx
  exact globalNodalBasis_on_incident_cell (conformingTriangleP1 T) L.cell L.tip
    (T.K_subset_closedK L.cell hx)

private theorem cornerHat_ae_off_leaf (i : T.elems) (hi : i ≠ L.cell) :
    fn (L.cornerHat : SobolevEuclidean 2 1 2 D) =ᵐ[volume.restrict (T.K i)] 0 := by
  apply globalNodalBasis_ae_eq_zero_on_cell
  rintro ⟨j, hj⟩
  apply L.tip_unique i hi j
  have he := congrArg Subtype.val hj
  change T.linearPart i (referenceTriangleVertex j) + i.val 0 =
    T.linearPart L.cell (referenceTriangleVertex L.tip) + L.cell.val 0 at he
  rwa [T.affine_referenceTriangleVertex, T.affine_referenceTriangleVertex] at he

/-- The physical affine corner hat minus a quarter of the leaf-cell indicator. -/
def pressure : StokesPressure D :=
  weakDeriv (L.cornerHat : SobolevEuclidean 2 1 2 D) 0 -
    (1 / 4 : ℝ) • stokesTriangleMacroExpansion T id (fun i => if i = L.cell then 1 else 0)

/-- Before centering, the pressure is the shifted affine hat on the leaf
triangle and zero in all other open triangles. -/
theorem pressure_ae (i : T.elems) :
    (L.pressure : V → ℝ) =ᵐ[volume.restrict (T.K i)]
      if i = L.cell then (fun x => stokesTriangleLocalBarycentric T L.cell L.tip x - 1 / 4)
      else 0 := by
  let p : StokesPressure D := weakDeriv (L.cornerHat : SobolevEuclidean 2 1 2 D) 0
  let q := stokesTriangleMacroExpansion T id (fun i => if i = L.cell then 1 else 0)
  have hq := stokesTriangleMacroExpansion_ae T id (fun i => if i = L.cell then 1 else 0) i
  have hm := ae_mono (Measure.restrict_mono (T.K_subset i) (le_rfl : volume ≤ volume))
  have hs := (Lp.coeFn_sub p ((1 / 4 : ℝ) • q)).filter_mono hm
  have ht := (Lp.coeFn_smul (1 / 4 : ℝ) q).filter_mono hm
  by_cases hi : i = L.cell
  · subst i
    filter_upwards [hs, ht, hq, L.cornerHat_ae_leaf] with x hx hsx hqx hp
    rw [ite_eq_left rfl]
    change (p - (1 / 4 : ℝ) • q : StokesPressure D) x = _
    change p x = _ at hp
    change q x = _ at hqx
    rw [hx, Pi.sub_apply, hsx, Pi.smul_apply, smul_eq_mul, hqx, hp]
    simp
  · filter_upwards [hs, ht, hq, L.cornerHat_ae_off_leaf i hi] with x hx hsx hqx hp
    rw [ite_eq_right hi]
    change (p - (1 / 4 : ℝ) • q : StokesPressure D) x = _
    change p x = _ at hp
    change q x = _ at hqx
    rw [hx, Pi.sub_apply, hsx, Pi.smul_apply, smul_eq_mul, hqx, hp]
    simp [hi]

set_option maxHeartbeats 1800000 in
-- Use the actual free nodal expansion on the leaf triangle.
/-- On the leaf, each homogeneous quadratic velocity component is a multiple
of the opposite-side midpoint shape. -/
theorem velocity_ae_midpoint (hfront : T.FrontierSubsetEdges)
    (v : stokesTriangleP2Velocity T hfront) :
    ∃ d : V, ∀ a : Fin 2, fn (v.val a) =ᵐ[volume.restrict (T.K L.cell)]
      fun x => d a * stokesTriangleMidpointShape T L.cell L.start L.finish x := by
  let E := stokesTriangleP2Assembly T hfront
  let j₀ := triangleP2MidpointIndex L.start L.finish L.ne
  have h (a : Fin 2) : ∃ d : ℝ, fn (v.val a) =ᵐ[volume.restrict (T.K L.cell)]
      fun x => d * stokesTriangleMidpointShape T L.cell L.start L.finish x := by
    have hv : WithLp.ofLp v.val ∈ Submodule.pi univ
        (fun _ : Fin 2 => (E.space (by decide)).map
          (SobolevEuclideanZero 2 1 2 D).subtype) := v.property
    obtain ⟨w, hw, hwv⟩ := (Submodule.mem_pi.mp hv) a (Set.mem_univ a)
    obtain ⟨data, rfl⟩ := hw
    refine ⟨E.freeData data (E.node L.cell j₀), ?_⟩
    change (E.freeExpansion (by decide) data).val = v.val a at hwv
    rw [← hwv]
    refine ((E.freeExpansion_ae_eq (by decide) data).filter_mono
      (ae_mono (Measure.restrict_mono (T.K_subset L.cell) le_rfl))).trans ?_
    filter_upwards [ae_restrict_mem (T.isOpen_K L.cell).measurableSet] with x hx
    rw [E.interpolate_eqOn _ _ (subset_closure hx), nodalInterp_apply, Finset.sum_eq_single j₀]
    · change quadraticTriangleShape j₀ _ • E.freeData data (E.node L.cell j₀) = _
      rw [quadraticTriangleShape_midpoint, smul_eq_mul, mul_comm]
      rfl
    · intro j _ hj
      have he : E.node L.cell j ∉ E.freeNodes := fun hx' => hx'.2 (L.node_frontier j hj)
      rw [E.freeData_eqOn_zero data he, Pi.zero_apply, smul_zero]
    · simp
  choose d hd using h
  exact ⟨WithLp.toLp 2 d, hd⟩

/-- The physical corner pressure has zero pairing with every homogeneous
quadratic velocity. Only its own triangle contributes to the pairing. -/
theorem pressure_pairing_zero (hfront : T.FrontierSubsetEdges)
    (v : stokesTriangleP2Velocity T hfront) :
    stokesPressureForm D L.pressure v.val = 0 := by
  classical
  obtain ⟨d, hd⟩ := L.velocity_ae_midpoint hfront v
  let f := stokesTriangleMidpointShape T L.cell L.start L.finish
  have hs : ContDiff ℝ 1 f :=
    (contDiff_const (c := (4 : ℝ))).mul
      ((stokesTriangleLocalBarycentric_contDiff T L.cell L.start).mul
        (stokesTriangleLocalBarycentric_contDiff T L.cell L.finish))
  have hv := stokesTriangleDivergence_ae_on_cell_of_components T L.cell v.val f d hs hd
  change inner ℝ L.pressure (stokesDivergence D v.val) = 0
  rw [L2.inner_eq_integral_mul, (StokesElementPartition.ofTriangulation T).integral_mul_eq_sum]
  rw [Finset.sum_eq_single L.cell]
  · have hp := L.pressure_ae L.cell
    rw [ite_eq_left rfl] at hp
    refine (integral_congr_ae (hp.mul hv)).trans ?_
    exact stokesTriangleMidpoint_oppositeQuarter_integral T L.cell L.tip_ne_start L.tip_ne_finish d
  · intro i _ hi
    have hp := L.pressure_ae i
    rw [ite_eq_right hi] at hp
    change (∫ x in T.K i, L.pressure x * stokesDivergence D v.val x) = 0
    rw [integral_congr_ae (hp.mono fun x hx => by rw [hx, Pi.zero_apply, zero_mul])]
    simp
  · simp

variable [IsFiniteMeasure (volume.restrict (D : Set V))]

/-- Subtract the global mean of the physical corner pressure. -/
def meanZeroPressure : stokesTriangleHybridMeanZero T := by
  let Q := stokesTriangleP1Pressure T ⊔ stokesTriangleMacroPressure T id
  have hp₁ : weakDeriv (L.cornerHat : SobolevEuclidean 2 1 2 D) 0 ∈
      stokesTriangleP1Pressure T := ⟨L.cornerHat.val, L.cornerHat.property, rfl⟩
  have hp₀ : stokesTriangleMacroExpansion T id (fun i => if i = L.cell then 1 else 0) ∈
      stokesTriangleMacroPressure T id := ⟨_, rfl⟩
  have hp : L.pressure ∈ Q := Q.sub_mem (Submodule.mem_sup_left hp₁)
    (Q.smul_mem _ (Submodule.mem_sup_right hp₀))
  have hone : stokesConstantPressure D ∈ Q :=
    Submodule.mem_sup_right (stokesConstantPressure_mem_triangleMacroPressure T id)
  refine ⟨stokesPressureMeanZeroProjection D L.pressure, ?_,
    stokesPressureMeanZeroProjection_mem D L.pressure⟩
  rw [stokesPressureMeanZeroProjection_eq_sub_average]
  exact Q.sub_mem hp (Q.smul_mem _ hone)

/-- The gauge projection preserves nonconstant variation on the leaf triangle. -/
theorem meanZeroPressure_ne_zero : L.meanZeroPressure ≠ 0 := by
  intro hz
  let c := (∫ x in (D : Set V), L.pressure x) / (volume (D : Set V)).toReal
  have hzero : stokesPressureMeanZeroProjection D L.pressure = 0 := congrArg Subtype.val hz
  rw [stokesPressureMeanZeroProjection_eq_sub_average, sub_eq_zero] at hzero
  change L.pressure = c • stokesConstantPressure D at hzero
  have hc : (stokesConstantPressure D : V → ℝ) =ᵐ[volume.restrict (D : Set V)] fun _ => 1 :=
    (memLp_const (μ := volume.restrict (D : Set V)) (p := 2) (1 : ℝ)).coeFn_toLp
  have hc' : (L.pressure : V → ℝ) =ᵐ[volume.restrict (D : Set V)] fun _ => c := by
    rw [hzero]
    filter_upwards [Lp.coeFn_smul c (stokesConstantPressure D), hc] with x hx h
    rw [hx, Pi.smul_apply, h, smul_eq_mul, mul_one]
  have hp := L.pressure_ae L.cell
  rw [ite_eq_left rfl] at hp
  have he := ((stokesTriangleLocalBarycentric_contDiff T L.cell L.tip).continuous.sub
    continuous_const).continuousOn.eqOn_closure_of_ae_eq (T.isOpen_K L.cell) continuousOn_const
    (hp.symm.trans (hc'.filter_mono (ae_mono (Measure.restrict_mono (T.K_subset L.cell) le_rfl))))
  rw [T.closure_K] at he
  have ht := he (T.vertex_mem_closedK L.cell L.tip)
  have ha := he (T.vertex_mem_closedK L.cell L.start)
  simp only [Pi.sub_apply, stokesTriangleLocalBarycentric_vertex, ite_true] at ht
  simp only [Pi.sub_apply, stokesTriangleLocalBarycentric_vertex,
    ite_eq_right L.tip_ne_start] at ha
  linarith only [ht, ha]

/-- **Section 3.3.3**, Figure 3.19 of [elman2014finite]. A boundary leaf
supplies a nonzero physical mean-zero pressure in the annihilator of the
enclosed quadratic velocity space. -/
theorem meanZeroPressure_pairing_zero (hfront : T.FrontierSubsetEdges)
    (v : stokesTriangleP2Velocity T hfront) :
    stokesPressureForm D L.meanZeroPressure.val v.val = 0 := by
  have hflux : (∫ x in (D : Set V), stokesDivergence D v.val x) = 0 :=
    (mem_stokesMeanZeroPressure D _).mp
      (stokesDivergence_mem_meanZero_of_zeroBoundary
        ⟨v.val, stokesTriangleP2Velocity_le_zeroBoundary T hfront v.property⟩)
  exact (stokesPressureForm_meanZeroProjection_eq D L.pressure hflux).trans
    (L.pressure_pairing_zero hfront v)

/-- No positive full-Sobolev inf–sup constant is possible on a mesh with
a boundary leaf. -/
theorem no_infSup (L : StokesTriangleBoundaryLeaf T) (hfront : T.FrontierSubsetEdges)
    {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ p : stokesTriangleHybridMeanZero T, β * ‖p‖ ≤
      ‖(stokesPressureForm D p.val).comp (stokesTriangleP2Velocity T hfront).subtypeL‖ := by
  intro h
  have hz : (stokesPressureForm D L.meanZeroPressure.val).comp
      (stokesTriangleP2Velocity T hfront).subtypeL = 0 := by
    ext v
    exact L.meanZeroPressure_pairing_zero hfront v
  have hp := h L.meanZeroPressure
  rw [hz, norm_zero] at hp
  exact (not_le.mpr (mul_pos hβ (norm_pos_iff.mpr L.meanZeroPressure_ne_zero))) hp

end StokesTriangleBoundaryLeaf

end
end ElmanSilvesterWathen.Chapter03
