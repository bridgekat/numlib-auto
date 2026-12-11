/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleMixedVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideTraceBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleSideContact

/-!
# Elman, Silvester and Wathen, Chapter 1: Continuous H² representatives on fitted rectangular meshes

Physical Sobolev traces identify the continuous cell representatives along each shared side.
Whole-side chains also identify their values at a vertex. The glued representative supplies the
nodal data for the physical estimate of Theorem 1.19. This material accompanies Chapter 1 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set V)
local notation "Basis2" => OrthonormalBasis.toBasis (basisFun (Fin 2) ℝ)

local notation "normalCoord" => (![1, 0, 1, 0] : Fin 4 → Fin 2)

private theorem rectangle_edge_endpoints_tangent (T : PoissonRectangle) (a : Fin 4) :
    let k := poissonRectangleSideTangent a
    (T.vertex (PoissonRectangle.edgeStart a) k = T.coordLower k) ∧
      (T.vertex (PoissonRectangle.edgeEnd a) k = T.coordUpper k) := by
  fin_cases a <;>
    norm_num [PoissonRectangle.vertex_apply, poissonRectangleSideTangent,
      PoissonRectangle.coordLower, PoissonRectangle.coordUpper,
      PoissonRectangle.edgeStart, PoissonRectangle.edgeEnd,
      q1Axis, quadrilateralVertexIndex] <;> constructor <;> ring

private theorem rectangle_mem_side_of_normal_eq (T : PoissonRectangle) (a : Fin 4)
    {x : V} (hx : x ∈ closure (T.cell : Set V))
    (hxn : x (normalCoord a) = if 0 < poissonRectangleSideNormalSign a
      then T.coordUpper (normalCoord a) else T.coordLower (normalCoord a)) :
    x ∈ T.edge a := by
  let k := poissonRectangleSideTangent a
  let n := normalCoord a
  let P := T.vertex (PoissonRectangle.edgeStart a)
  let Q := T.vertex (PoissonRectangle.edgeEnd a)
  have hpq : P k < Q k := poissonRectangle_side_tangent_coord_lt T a
  have htang := rectangle_edge_endpoints_tangent T a
  have hnorm := poissonRectangle_side_endpoints_normal_coord T a
  have hIcc : x k ∈ Icc (P k) (Q k) := by
    rw [htang.1, htang.2]
    exact T.coords_of_mem_closure k hx
  let t := (x k - P k) / (Q k - P k)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hIcc.1) (sub_nonneg.mpr hpq.le),
      (div_le_one (sub_pos.mpr hpq)).mpr (by linarith only [hIcc.2])⟩
  change x ∈ segment ℝ P Q
  rw [segment_eq_image_lineMap]
  refine ⟨t, ht, ?_⟩
  rw [AffineMap.lineMap_apply_module']
  ext j
  have hj : j = n ∨ j = k := by fin_cases a <;> fin_cases j <;> decide
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rcases hj with rfl | rfl
  · change t * (Q n - P n) + P n = x n
    rw [show Q n = P n from hnorm.2.trans hnorm.1.symm, sub_self, mul_zero, zero_add]
    exact hnorm.1.trans hxn.symm
  · change t * (Q k - P k) + P k = x k
    rw [show t * (Q k - P k) = x k - P k from div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.ne')]
    ring

/-- A point in the closed cell with the outward extreme coordinate of a
side belongs to that closed side. -/
theorem poissonRectangle_mem_side_of_normal_eq (T : PoissonRectangle) (a : Fin 4)
    {x : V} (hx : x ∈ closure (T.cell : Set V))
    (hxn : x (normalCoord a) = if 0 < poissonRectangleSideNormalSign a
      then T.coordUpper (normalCoord a) else T.coordLower (normalCoord a)) :
    x ∈ T.edge a :=
  rectangle_mem_side_of_normal_eq T a hx hxn

/-- The boundary of a physical rectangle is covered by its four closed sides. -/
theorem poissonRectangle_frontier_subset_edges (T : PoissonRectangle) :
    frontier (T.cell : Set V) ⊆ ⋃ a, T.edge a := by
  intro x hx
  rw [T.cell.isOpen.frontier_eq] at hx
  have hclosed (k : Fin 2) := T.coords_of_mem_closure k hx.1
  have hend : ∃ k : Fin 2, x k = T.coordLower k ∨ x k = T.coordUpper k := by
    by_contra! h
    exact hx.2 ((T.mem_cell_iff_coords x).2 fun k =>
      ⟨lt_of_le_of_ne (hclosed k).1 (h k).1.symm, lt_of_le_of_ne (hclosed k).2 (h k).2⟩)
  obtain ⟨k, hk⟩ := hend
  fin_cases k
  · rcases hk with hk | hk
    · exact mem_iUnion.mpr ⟨3, rectangle_mem_side_of_normal_eq T 3 hx.1 (by
        norm_num [poissonRectangleSideNormalSign] at hk ⊢
        exact hk)⟩
    · exact mem_iUnion.mpr ⟨1, rectangle_mem_side_of_normal_eq T 1 hx.1 (by
        norm_num [poissonRectangleSideNormalSign] at hk ⊢
        exact hk)⟩
  · rcases hk with hk | hk
    · exact mem_iUnion.mpr ⟨0, rectangle_mem_side_of_normal_eq T 0 hx.1 (by
        norm_num [poissonRectangleSideNormalSign] at hk ⊢
        exact hk)⟩
    · exact mem_iUnion.mpr ⟨2, rectangle_mem_side_of_normal_eq T 2 hx.1 (by
        norm_num [poissonRectangleSideNormalSign] at hk ⊢
        exact hk)⟩

/-- Disjoint open rectangles sharing both endpoints of a side meet only
on that side. -/
theorem poissonRectangle_closedCells_inter_subset_sharedSide (T S : PoissonRectangle) (a : Fin 4)
    (h : Disjoint (T.cell : Set V) (S.cell : Set V))
    (hP : T.vertex (PoissonRectangle.edgeStart a) ∈ closure (S.cell : Set V))
    (hQ : T.vertex (PoissonRectangle.edgeEnd a) ∈ closure (S.cell : Set V)) :
    closure (T.cell : Set V) ∩ closure (S.cell : Set V) ⊆ T.edge a := by
  intro x hx
  let k := normalCoord a
  have ht := poissonRectangle_touching_coord_of_fineSide T T S a le_rfl h
    ⟨T.vertex_mem_closure_cell _, hP⟩ ⟨T.vertex_mem_closure_cell _, hQ⟩
  have hTx := T.coords_of_mem_closure k hx.1
  have hSx := S.coords_of_mem_closure k hx.2
  apply rectangle_mem_side_of_normal_eq T a hx.1
  change x k = if 0 < poissonRectangleSideNormalSign a then T.coordUpper k else T.coordLower k
  change (if 0 < poissonRectangleSideNormalSign a then T.coordUpper k = S.coordLower k
    else T.coordLower k = S.coordUpper k) at ht
  split_ifs at ht ⊢
  · exact le_antisymm hTx.2 (ht.symm ▸ hSx.1)
  · exact le_antisymm (ht.symm ▸ hSx.2) hTx.1

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
  (R : PoissonRectangleSideRefinement M)

/-- A cell representative continuous on the closed rectangle represents the
physical trace on each side of that cell. -/
theorem poissonRectangleSideTrace_ae_eq_of_cellRepresentative
    (e : I × Fin 4) (u : H[Ω]) {v : V → ℝ}
    (hv : fn u =ᵐ[μ[(M.cells e.1).cell]] v)
    (hc : ContinuousOn v (closure ((M.cells e.1).cell : Set V))) :
    poissonRectangleSideTrace M R e u =ᵐ[poissonRectangleSideMeasure M e] v := by
  let s := (R.side e).val
  let t := s.1
  have hK : M.triangulation.Kopens t ≤ (M.cells e.1).cell := by
    rw [← R.owner_side e]
    exact poissonRectangleTriangle_le_owner M _
  have hsub : closure (M.triangulation.K t) ⊆ closure ((M.cells e.1).cell : Set V) :=
    closure_mono hK
  have hva : fn (restrictL ℝ Basis2 1 2 volume (M.triangulation.Kopens_le t) u)
      =ᵐ[μ[M.triangulation.Kopens t]] v :=
    (fn_restrictL (M.triangulation.Kopens_le t) u).trans
      (ae_restrict_of_ae_restrict_of_subset hK hv)
  have hs := (M.triangulation.elemTraceFamily t).traceL_ae_eq 2 ENNReal.ofNat_ne_top _ _ hva
    (hc.mono hsub)
  rw [← poissonRectangleSideMeasure_eq_triangleEdge M R e]
  exact hs.filter_mono (ae_mono (edgeMeasure_le_triangleBoundaryMeasure t.val s.2))

/-- The continuous representatives of the same weak function agree
pointwise on an interior whole side, including its endpoints. -/
theorem poissonRectangle_eqOn_side_of_cellRepresentatives
    (hI : M.triangulation.InteriorEdgesSubset) (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) (u : H[Ω]) (v : I → V → ℝ)
    (hv : ∀ i, fn u =ᵐ[μ[(M.cells i).cell]] v i)
    (hc : ∀ i, ContinuousOn (v i) (closure ((M.cells i).cell : Set V))) :
    EqOn (v e.1) (v (poissonRectanglePartner M R e he).1) ((M.cells e.1).edge e.2) := by
  let e' := poissonRectanglePartner M R e he
  let P := (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2)
  let Q := (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2)
  have hPQ : P ≠ Q := by
    refine fun h => ?_
    have hh := poissonRectangle_corner_injective (M.cells e.1) h
    exact (show ∀ a : Fin 4, PoissonRectangle.edgeStart a ≠ PoissonRectangle.edgeEnd a by decide)
      e.2 hh
  have hends := (poissonRectanglePartner_endpoints M R e he).1
  have hμ : poissonRectangleSideMeasure M e' = poissonRectangleSideMeasure M e := by
    change edgeMeasure (poissonRectangleSideEndpoints M e').1
        (poissonRectangleSideEndpoints M e').2 =
      edgeMeasure (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
    rw [hends]
  have hs : (M.cells e'.1).edge e'.2 = (M.cells e.1).edge e.2 := by
    change segment ℝ (poissonRectangleSideEndpoints M e').1
        (poissonRectangleSideEndpoints M e').2 =
      segment ℝ (poissonRectangleSideEndpoints M e).1 (poissonRectangleSideEndpoints M e).2
    rw [hends]
  have htr := poissonRectangleSideTrace_ae_eq_of_cellRepresentative M R e u (hv e.1) (hc e.1)
  have htr' := poissonRectangleSideTrace_ae_eq_of_cellRepresentative M R e' u (hv e'.1) (hc e'.1)
  rw [hμ] at htr'
  have htrace := poissonRectangleSideTrace_partner_ae_eq M R hI e he u
  apply EuclideanSpace.eqOn_segment_of_ae_eq hPQ
    ((hc e.1).mono ((M.cells e.1).edge_subset_closure_cell e.2))
  · have hs' : (M.cells e.1).edge e.2 ⊆ closure ((M.cells e'.1).cell : Set V) := by
      rw [← hs]
      exact (M.cells e'.1).edge_subset_closure_cell e'.2
    exact (hc e'.1).mono hs'
  · exact htr.symm.trans (htrace.trans htr')

private theorem rectangle_cells_inter_subset_partnerSide (e : I × Fin 4)
    (he : ¬ poissonRectangleIsBoundarySide M R e) :
    closure ((M.cells e.1).cell : Set V) ∩
      closure ((M.cells (poissonRectanglePartner M R e he).1).cell : Set V) ⊆
        (M.cells e.1).edge e.2 := by
  let e' := poissonRectanglePartner M R e he
  obtain ⟨hends, hne⟩ := poissonRectanglePartner_endpoints M R e he
  have hP := congrArg Prod.fst hends
  have hQ := congrArg Prod.snd hends
  apply poissonRectangle_closedCells_inter_subset_sharedSide (M.cells e.1) (M.cells e'.1) e.2
    (M.pairwise_disjoint hne.symm)
  · change (M.cells e'.1).vertex (PoissonRectangle.edgeStart e'.2) =
      (M.cells e.1).vertex (PoissonRectangle.edgeStart e.2) at hP
    rw [← hP]
    exact (M.cells e'.1).vertex_mem_closure_cell _
  · change (M.cells e'.1).vertex (PoissonRectangle.edgeEnd e'.2) =
      (M.cells e.1).vertex (PoissonRectangle.edgeEnd e.2) at hQ
    rw [← hQ]
    exact (M.cells e'.1).vertex_mem_closure_cell _

include R in
/-- On a non-pinched fitted mesh, cellwise continuous representatives of
one Sobolev function agree on every closed-cell intersection. -/
theorem poissonRectangle_eqOn_inter_of_cellRepresentatives
    (hI : M.triangulation.InteriorEdgesSubset) (hno : PoissonRectangleNoPinchedVertices M)
    (u : H[Ω]) (v : I → V → ℝ)
    (hv : ∀ i, fn u =ᵐ[μ[(M.cells i).cell]] v i)
    (hc : ∀ i, ContinuousOn (v i) (closure ((M.cells i).cell : Set V)))
    (i j : I) :
    EqOn (v i) (v j) (closure ((M.cells i).cell : Set V) ∩ closure ((M.cells j).cell : Set V)) := by
  intro x hx
  by_cases hij : i = j
  · subst j
    rfl
  have hside (e : I × Fin 4) (he : ¬ poissonRectangleIsBoundarySide M R e)
      (hx₀ : x ∈ closure ((M.cells e.1).cell : Set V))
      (hx₁ : x ∈ closure ((M.cells (poissonRectanglePartner M R e he).1).cell : Set V)) :
      v e.1 x = v (poissonRectanglePartner M R e he).1 x :=
    poissonRectangle_eqOn_side_of_cellRepresentatives M R hI e he u v hv hc
      (rectangle_cells_inter_subset_partnerSide M R e he ⟨hx₀, hx₁⟩)
  rcases M.meet i j hij x hx.1 hx.2 with ⟨a, b, hi, hj⟩ | ⟨a, b, hP, hQ, hs⟩
  · let z : M.Vertex := ⟨x, ⟨(i, a), hi.symm⟩⟩
    obtain ⟨cells, m, _, hstart, hend, hnodes, hpath⟩ :=
      poissonRectangle_vertex_sideChain_of_noPinch M R hno z i j ⟨a, hi.symm⟩ ⟨b, hj.symm⟩
    have hclose (k : ℕ) : x ∈ closure ((M.cells (cells k)).cell : Set V) := by
      obtain ⟨c, hₓ⟩ := hnodes k
      change (M.cells (cells k)).vertex c = x at hₓ
      rw [← hₓ]
      exact (M.cells (cells k)).vertex_mem_closure_cell c
    have hchain (k : ℕ) : k ≤ m → v (cells 0) x = v (cells k) x := by
      induction k with
      | zero => exact fun _ => rfl
      | succ k hprev =>
          intro hk
          obtain ⟨e, he, hp, hq⟩ := hpath k hk
          refine (hprev (Nat.le_of_lt hk)).trans ?_
          rw [hp, hq]
          exact hside e he (hp ▸ hclose k) (hq ▸ hclose (k + 1))
    have ha := hchain m le_rfl
    rwa [hstart, hend] at ha
  · have hEnds : poissonRectangleSideEndpoints M (i, a) = poissonRectangleSideEndpoints M (j, b) :=
      Prod.ext hP hQ
    rcases poissonRectangleSide_eq_or_partner_of_endpoints M R (i, a) (j, b) hEnds with h | ⟨he, h⟩
    · exact (hij (congrArg Prod.fst h).symm).elim
    · have hp : (poissonRectanglePartner M R (i, a) he).1 = j := (congrArg Prod.fst h).symm
      rw [← hp]
      exact hside (i, a) he hx.1 (hp.symm ▸ hx.2)

include R in
/-- The local rectangle embeddings give a representative of any physical
$H^2$ function continuous on the closure of a non-pinched fitted domain. -/
theorem poissonRectangle_H2_exists_continuous_representative_of_noPinch
    (hI : M.triangulation.InteriorEdgesSubset)
    (hno : PoissonRectangleNoPinchedVertices M) (u : SobolevEuclidean 2 2 2 Ω) :
    ∃ v : V → ℝ, fn u =ᵐ[μ[Ω]] v ∧ ContinuousOn v (closure (Ω : Set V)) := by
  classical
  let A (i : I) := restrictL ℝ Basis2 2 2 volume (M.cell_le i) u
  choose v hv hc using fun i =>
    poissonRectangle_H2_exists_continuous_representative (M.cells i) (A i)
  have hr (i : I) : fn u =ᵐ[μ[(M.cells i).cell]] v i :=
    (fn_restrictL (M.cell_le i) u).symm.trans (hv i)
  let W (t : M.triangulation.elems) := v (M.owner t)
  have hW : M.triangulation.Compatible W := by
    intro t s x ht hs
    exact poissonRectangle_eqOn_inter_of_cellRepresentatives M R hI hno (poissonH2ToH1 u) v
      hr hc (M.owner t) (M.owner s) ⟨M.triangle_in_cell t ht, M.triangle_in_cell s hs⟩
  let g := M.triangulation.glue W
  refine ⟨g, ?_, M.triangulation.continuousOn_glue hW
    (fun t => (hc (M.owner t)).mono (M.triangle_in_cell t))⟩
  rw [← Measure.restrict_congr_set M.triangulation.ae_eq_iUnion_K]
  apply (ae_restrict_iUnion_iff _ _).2
  intro t
  have ht := poissonRectangleTriangle_le_owner M t
  have ha : fn u =ᵐ[volume.restrict (M.triangulation.K t)] W t :=
    ae_restrict_of_ae_restrict_of_subset ht (hr (M.owner t))
  refine ha.trans ((ae_restrict_mem (M.triangulation.isOpen_K t).measurableSet).mono ?_)
  intro x hx
  exact (M.triangulation.glue_eq_of_mem_closedK hW t (by
    rw [← M.triangulation.closure_K]
    exact subset_closure hx)).symm

/-- **Theorem 1.19** of [elman2014finite] on a non-pinched fitted mesh.
Continuity follows from the physical $H^2$ restrictions and their
shared traces. The discrete lift interpolates the selected boundary data. -/
theorem theorem_1_19_rectangular_of_noPinch :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Opens V} {I : Type*} [Fintype I] [Nonempty I]
      (M : PoissonRectangleQ1Mesh D I) (_R : PoissonRectangleSideRefinement M)
      (hI : M.triangulation.InteriorEdgesSubset)
      (sides : Finset (I × Fin 4)), M.AreBoundarySides sides →
      PoissonRectangleNoPinchedVertices M →
      ∀ (u : SobolevEuclidean 2 2 2 D) (g : V → ℝ),
      ContinuousOn g (M.essentialSides sides) →
      ∀ β : ℝ, 0 ≤ β → (∀ i, (M.cells i).aspect ≤ β) →
      ∀ {σN : Measure V} (traceN : SobolevEuclidean 2 1 2 D →L[ℝ] Lp ℝ 2 σN)
        {gD : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict (M.essentialSides sides))}
        {gN : Lp ℝ 2 σN} {f : Lp ℝ 2 (volume.restrict (D : Set V))}
        {uh : SobolevEuclidean 2 1 2 D},
      (gD : V → ℝ) =ᵐ[M.triangulation.boundaryMeasure.restrict (M.essentialSides sides)] g →
      isWeakPoissonSolution D
        (poissonBoundaryTrace (M.triangulation.traceFamily hI) (M.essentialSides sides))
        traceN gD gN f (poissonH2ToH1 u) →
      isPoissonGalerkinSolution (M.q1TestSpace (M.triangulation.traceFamily hI) sides)
        (M.q1EssentialLift g) (poissonLoad traceN f gN) uh →
      gradNorm (poissonH2ToH1 u - uh) ≤ C * β * M.meshSize * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨C, hC, hrate⟩ := theorem_1_19_of_admissible_interpolant
  refine ⟨C, hC, fun {D I} _ _ M R hI sides hs hgeom u g hcg β hβ ha
    {σN} traceN {gD gN f uh} hdata hweak hdisc => ?_⟩
  obtain ⟨v, hv, hcv⟩ := poissonRectangle_H2_exists_continuous_representative_of_noPinch
    M R hI hgeom u
  let tr := M.triangulation.traceFamily hI
  have hsize : 0 ≤ M.meshSize := by
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ((M.cells i).width_pos.le.trans (le_max_left _ _)).trans (M.size_le_meshSize i)
  have htrace : poissonBoundaryTrace tr (M.essentialSides sides) (poissonH2ToH1 u) = gD :=
    (mem_poissonEssentialTraceSpaces D).mp hweak.1
  have hagree := M.agreeOnSideVertices_of_trace hI sides hs (poissonH2ToH1 u) hv hcv hcg
    (htrace.symm ▸ hdata)
  exact hrate M.toPoissonRectanglePartition u v hv hcv (M.q1Interp v)
    (M.fn_q1Interp_on_cell v) β M.meshSize hβ hsize ha M.size_le_meshSize inf_le_right
    (M.q1Interp_mem_trial tr sides hagree) hweak hdisc

end
end ElmanSilvesterWathen.Chapter01
