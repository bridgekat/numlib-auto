/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Boundary.LipschitzRegularOpen
import Numlib.Analysis.Sobolev.Boundary.TriangleVertexPaths
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section05

/-!
# Continuous Sobolev representatives on fitted triangular domains

The continuous representatives of the restrictions to closed triangles agree
on shared edges by the Sobolev trace theorem. The connected vertex stars of
a planar Lipschitz domain extend this agreement to every closed-cell
intersection. A homogeneous trace then gives pointwise zero boundary data.
-/

namespace ElmanSilvesterWathen.Chapter01

open EuclideanSpace MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "μ[" D "]" => volume.restrict (D : Set V)
local notation "H[" k "," D "]" => SobolevEuclidean 2 k 2 D

variable {D : Opens V} (M : Triangulation D)

private theorem exists_partner_of_sharedSegment {T S : M.elems} {a b c d : Fin 3} {x : V}
    (hTS : T ≠ S) (hab : a ≠ b) (hac : T.val a = S.val c) (hbd : T.val b = S.val d)
    (hx : x ∈ segment ℝ (T.val a) (T.val b)) :
    ∃ i j : Fin 3, M.IsPartner T i S j ∧ x ∈ segment ℝ (T.val i) (T.val (i + 1)) := by
  have hcd : c ≠ d := fun h => hab (M.vertex_injective T (hac.trans (h ▸ hbd.symm)))
  have cyclic : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  rcases cyclic a b hab with h | h
  · subst b
    rcases cyclic c d hcd with h | h
    · subst d
      exact ⟨a, c, ⟨hTS.symm, Or.inl ⟨hac, hbd⟩⟩, hx⟩
    · subst c
      exact ⟨a, d, ⟨hTS.symm, Or.inr ⟨hac, hbd⟩⟩, hx⟩
  · subst a
    rw [segment_symm] at hx
    rcases cyclic c d hcd with h | h
    · subst d
      exact ⟨b, c, ⟨hTS.symm, Or.inr ⟨hbd, hac⟩⟩, hx⟩
    · subst c
      exact ⟨b, d, ⟨hTS.symm, Or.inl ⟨hbd, hac⟩⟩, hx⟩

private theorem compatible_of_cellRepresentatives (hI : M.InteriorEdgesSubset)
    (hstars : M.ConnectedVertexStars) (u : H[1,D]) (v : M.elems → V → ℝ)
    (hv : ∀ T, fn u =ᵐ[volume.restrict (M.K T)] v T)
    (hc : ∀ T, ContinuousOn (v T) (M.closedK T)) :
    M.Compatible v := by
  intro T S x hxT hxS
  by_cases hTS : T = S
  · subst S
    rfl
  have hside {K L : M.elems} {i j : Fin 3} (h : M.IsPartner K i L j)
      (hx : x ∈ segment ℝ (K.val i) (K.val (i + 1))) : v K x = v L x :=
    M.eqOn_partner_of_memSobolev_of_continuousOn hI ENNReal.ofNat_ne_top u hc hv h hx
  rcases M.conforming' hTS hxT hxS with ⟨i, j, hi, hij⟩ | ⟨a, b, c, d, hab, hac, hbd, hx⟩
  · let K : M.VertexStar x := ⟨T, ⟨i, hi.symm⟩⟩
    let L : M.VertexStar x := ⟨S, ⟨j, hij.symm.trans hi.symm⟩⟩
    have hstep {A B : M.VertexStar x} (h : (M.vertexStarGraph x).Adj A B) :
        v A.val x = v B.val x := by
      obtain ⟨i, j, hp, hx | hx⟩ := (M.vertexStarGraph_adj_iff).1 h
      · exact hside hp (hx ▸ left_mem_segment ℝ _ _)
      · exact hside hp (hx ▸ right_mem_segment ℝ _ _)
    have hwalk {A B : M.VertexStar x} (w : (M.vertexStarGraph x).Walk A B) :
        v A.val x = v B.val x := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hstep h).trans ih
    obtain ⟨w⟩ := hstars x K L
    exact hwalk w
  · obtain ⟨i, j, hp, hx⟩ := exists_partner_of_sharedSegment M hTS hab hac hbd hx
    exact hside hp hx

include M in
/-- A weak $H^2$ function on a fitted planar Lipschitz domain has a continuous
representative on the closure. The representative is obtained by gluing the
continuous restrictions to the closed triangles. -/
theorem poissonTriangle_H2_exists_continuous_representative
    (hD : IsLipschitzDomain (D : Set V)) (u : H[2,D]) :
    ∃ v : V → ℝ, fn u =ᵐ[μ[D]] v ∧ ContinuousOn v (closure (D : Set V)) := by
  classical
  let w (T : M.elems) := poissonH2Restrict (M.Kopens_le T) u
  have hExt (T : M.elems) : IsSobolevExtensionDomainAll 2 (M.Kopens T) :=
    isSobolevExtensionDomainAll_of_image_referenceTriangle (M.linearPart T) (T.val 0)
      (M.image_referenceTriangle T)
  choose v hv hc using fun T =>
    exists_poissonH2_continuous_representative (hExt T) (M.isBounded.subset (M.K_subset T)) (w T)
  have hr (T : M.elems) : fn u =ᵐ[volume.restrict (M.K T)] v T :=
    (fn_restrictL (M.Kopens_le T) u).symm.trans (hv T)
  have hc' (T : M.elems) : ContinuousOn (v T) (M.closedK T) := by
    rw [← M.closure_K]
    exact hc T
  have hcomp := compatible_of_cellRepresentatives M
    (M.interiorEdgesSubset_of_regularOpen hD.interior_closure_eq)
    (M.connectedVertexStars_of_isLipschitzDomain hD) (poissonH2ToH1 u) v hr hc'
  refine ⟨M.glue v, ?_, M.continuousOn_glue hcomp hc'⟩
  rw [← Measure.restrict_congr_set M.ae_eq_iUnion_K]
  apply (ae_restrict_iUnion_iff _ _).2
  intro T
  refine (hr T).trans ((ae_restrict_mem (M.isOpen_K T).measurableSet).mono fun x hx => ?_)
  exact (M.glue_eq_of_mem_closedK hcomp T (M.K_subset_closedK T hx)).symm

include M in
/-- A continuous representative of an $H^1_0$ function vanishes pointwise
on the entire fitted frontier, including the boundary vertices. -/
theorem poissonTriangle_eqOn_frontier_of_mem_zero
    (hreg : interior (closure (D : Set V)) = (D : Set V))
    (u : H[1,D]) (hu : u ∈ SobolevEuclideanZero 2 1 2 D) {v : V → ℝ}
    (hv : fn u =ᵐ[μ[D]] v) (hc : ContinuousOn v (closure (D : Set V))) :
    EqOn v 0 (frontier (D : Set V)) := by
  classical
  let tr := M.traceFamily (M.interiorEdgesSubset_of_regularOpen hreg)
  have ht := tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u v hv hc
  rw [tr.traceL_eq_zero_of_mem_zero ENNReal.ofNat_ne_top hu] at ht
  have hz : v =ᵐ[M.boundaryMeasure] (0 : V → ℝ) :=
    ht.symm.trans (Lp.coeFn_zero ℝ 2 M.boundaryMeasure)
  intro x hx
  rw [M.frontier_eq_iUnion_boundaryEdges_of_regularOpen hreg] at hx
  obtain ⟨⟨T, a⟩, hT⟩ := mem_iUnion.mp hx
  obtain ⟨he, hx⟩ := mem_iUnion.mp hT
  have hb := M.mem_boundaryEdges.mp he
  exact eqOn_segment_of_ae_eq (M.vertex_ne_vertex_add_one T a)
    (hc.mono (M.segment_subset_closure T a (a + 1))) continuousOn_const
    (hz.filter_mono (ae_mono (M.edgeMeasure_le_boundaryMeasure hb))) hx

end
end ElmanSilvesterWathen.Chapter01
