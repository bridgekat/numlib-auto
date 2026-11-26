/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularJumpStabilization
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TriangularBisectedEdgeFlux

/-!
# Red triangular subdivision supplies physical jump macroelements

A conforming fine triangulation given by the four midpoint children of
each coarse triangle has quarter-cell areas. Its internal edges are
exactly the three center-to-outer edges.
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace Function MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2

variable {D : Opens V}

private def redNode (A B C : V) : Fin 6 → V :=
  ![A, B, C, midpoint ℝ A B, midpoint ℝ B C, midpoint ℝ C A]

private def redChildNode : Fin 4 → Fin 3 → Fin 6 :=
  ![![5, 3, 4], ![0, 3, 5], ![1, 4, 3], ![2, 5, 4]]

/-- The ordered midpoint children of a coarse triangle. The center has index
zero and the child at coarse vertex $j$ has index $j+1$. -/
def stokesTriangleRedChildVertices (C : Triangulation D) (K : C.elems)
    (i : Fin 4) (a : Fin 3) : V :=
  redNode (K.val 0) (K.val 1) (K.val 2) (redChildNode i a)

/-- A fine conforming triangulation presented by the prescribed midpoint
children of each coarse triangle. -/
structure StokesTriangleRedRefinement (C F : Triangulation D) where
  cells : C.elems × Fin 4 ≃ F.elems
  vertices : ∀ K i a, (cells (K, i)).val a = stokesTriangleRedChildVertices C K i a

namespace StokesTriangleRedRefinement

variable {C F : Triangulation D} (R : StokesTriangleRedRefinement C F)

private def referenceNumerator : Fin 6 → ℕ × ℕ :=
  ![(0, 0), (2, 0), (0, 2), (1, 0), (1, 1), (0, 1)]

private theorem reference_redNode (i : Fin 6) :
    redNode (referenceTriangleVertex 0) (referenceTriangleVertex 1)
      (referenceTriangleVertex 2) i =
      WithLp.toLp 2 ![((referenceNumerator i).1 : ℝ) / 2,
        ((referenceNumerator i).2 : ℝ) / 2] := by
  ext a
  fin_cases i <;> fin_cases a <;>
    norm_num [redNode, referenceNumerator, referenceTriangleVertex, midpoint_eq_smul_add,
      invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply]

private theorem reference_redNode_injective : Function.Injective
    (redNode (referenceTriangleVertex 0) (referenceTriangleVertex 1)
      (referenceTriangleVertex 2)) := by
  intro i j h
  rw [reference_redNode, reference_redNode] at h
  have hx := congrArg (fun x : V => x 0) h
  have hy := congrArg (fun x : V => x 1) h
  change ((referenceNumerator i).1 : ℝ) / 2 = ((referenceNumerator j).1 : ℝ) / 2 at hx
  change ((referenceNumerator i).2 : ℝ) / 2 = ((referenceNumerator j).2 : ℝ) / 2 at hy
  apply (by decide : ∀ i j, referenceNumerator i = referenceNumerator j → i = j) i j
  apply Prod.ext
  · exact_mod_cast (by linarith only [hx] :
      ((referenceNumerator i).1 : ℝ) = ((referenceNumerator j).1 : ℝ))
  · exact_mod_cast (by linarith only [hy] :
      ((referenceNumerator i).2 : ℝ) = ((referenceNumerator j).2 : ℝ))

private theorem redNode_eq_affine (K : C.elems) (i : Fin 6) :
    C.linearPart K (redNode (referenceTriangleVertex 0) (referenceTriangleVertex 1)
        (referenceTriangleVertex 2) i) + K.val 0 =
      redNode (K.val 0) (K.val 1) (K.val 2) i := by
  have hmid (a b : Fin 3) :
      C.linearPart K (midpoint ℝ (referenceTriangleVertex a) (referenceTriangleVertex b)) +
        K.val 0 = midpoint ℝ (K.val a) (K.val b) := by
    rw [← C.affine_referenceTriangleVertex K a, ← C.affine_referenceTriangleVertex K b]
    simp only [midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add]
    module
  fin_cases i
  · exact C.affine_referenceTriangleVertex K 0
  · exact C.affine_referenceTriangleVertex K 1
  · exact C.affine_referenceTriangleVertex K 2
  · exact hmid 0 1
  · exact hmid 1 2
  · exact hmid 2 0

private theorem redNode_injective (K : C.elems) :
    Function.Injective (redNode (K.val 0) (K.val 1) (K.val 2)) := by
  intro i j h
  rw [← redNode_eq_affine K i, ← redNode_eq_affine K j] at h
  exact reference_redNode_injective ((C.linearPart K).injective (add_right_cancel h))

private theorem redChild_det (A B C : V) (i : Fin 4) :
    (triangleJacobian (redNode A B C (redChildNode i 0))
        (redNode A B C (redChildNode i 1)) (redNode A B C (redChildNode i 2))).det =
      (triangleJacobian A B C).det / 4 := by
  fin_cases i <;>
    simp [redChildNode, redNode, triangleJacobian, Matrix.det_fin_two, midpoint_eq_smul_add,
      invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply] <;> ring

/-- Each of the four midpoint children has one quarter of the coarse area. -/
theorem cellArea_eq_quarter (K : C.elems) (i : Fin 4) :
    volume.real (F.K (R.cells (K, i))) = volume.real (C.K K) / 4 := by
  have h : stokesTriangleTwiceArea F (R.cells (K, i)) =
      stokesTriangleTwiceArea C K / 4 := by
    unfold stokesTriangleTwiceArea
    simp only [R.vertices, stokesTriangleRedChildVertices]
    rw [redChild_det, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  rw [stokesTriangleTwiceArea_eq_measure, stokesTriangleTwiceArea_eq_measure] at h
  linarith only [h]

private theorem center_outer_partner (K : C.elems) (j : Fin 3) :
    F.IsPartner (R.cells (K, 0)) j (R.cells (K, j.succ)) 1 := by
  refine ⟨fun h => Fin.succ_ne_zero j (congrArg Prod.snd (R.cells.injective h)), Or.inr ?_⟩
  fin_cases j <;> constructor <;> simp [R.vertices, stokesTriangleRedChildVertices, redChildNode]

private def internal (K : C.elems) (j : Fin 3) : StokesTriangleInteriorIncidence F :=
  ⟨(R.cells (K, 0), j), (R.center_outer_partner K j).not_isBoundaryEdge⟩

private theorem sameOwner_internal (K : C.elems) (s : StokesTriangleInteriorIncidence F)
    (hleft : (R.cells.symm s.val.1).1 = K) (hright : (R.cells.symm s.partner.val.1).1 = K) :
    ∃ j, s = R.internal K j ∨ s = (R.internal K j).partner := by
  let i := (R.cells.symm s.val.1).2
  let j := (R.cells.symm s.partner.val.1).2
  have hi : s.val.1 = R.cells (K, i) := by
    rw [← hleft]
    exact (R.cells.apply_symm_apply s.val.1).symm
  have hj : s.partner.val.1 = R.cells (K, j) := by
    rw [← hright]
    exact (R.cells.apply_symm_apply s.partner.val.1).symm
  have hij : i ≠ j := by
    intro he
    exact s.isPartner.1 (hj.trans (by rw [← he, ← hi]))
  have hcase : ∀ i j : Fin 4, i ≠ j → ∀ a b : Fin 3,
      ((redChildNode i a = redChildNode j b ∧
        redChildNode i (a + 1) = redChildNode j (b + 1)) ∨
        (redChildNode i a = redChildNode j (b + 1) ∧
          redChildNode i (a + 1) = redChildNode j b)) → i = 0 ∨ j = 0 := by
    decide
  have he := s.isPartner.2
  rw [hi, hj] at he
  simp only [R.vertices, stokesTriangleRedChildVertices, (redNode_injective K).eq_iff] at he
  rcases hcase i j hij s.val.2 s.partner.val.2 he with h | h
  · refine ⟨s.val.2, Or.inl (Subtype.ext (Prod.ext (hi.trans ?_) rfl))⟩
    change R.cells (K, i) = R.cells (K, 0)
    rw [h]
  · have he : s.partner = R.internal K s.partner.val.2 := by
      refine Subtype.ext (Prod.ext (hj.trans ?_) rfl)
      change R.cells (K, j) = R.cells (K, 0)
      rw [h]
    exact ⟨s.partner.val.2, Or.inr
      ((StokesTriangleInteriorIncidence.partner_involutive s).symm.trans
        (congrArg StokesTriangleInteriorIncidence.partner he))⟩

/-- A conforming red refinement supplies the four-cell macroelement partition
for the physical triangular pressure jump form. -/
def macroelements : StokesTriangleFourCellMacroelementPartition F C.elems where
  cells := R.cells
  equalArea K i := (R.cellArea_eq_quarter K i).trans (R.cellArea_eq_quarter K 0).symm
  internal := R.internal
  center_cell _ _ := rfl
  outer_cell K j := (F.partner_unique (R.center_outer_partner K j) (R.internal K j).isPartner).1
  internal_complete := R.sameOwner_internal

/-- Every coarse side is bisected by two whole edges of the prescribed
fine triangulation. -/
def bisectedSide (K : C.elems) (a : Fin 3) :
    StokesTriangleBisectedSide F (K.val a) (K.val (a + 1)) where
  left := R.cells (K, a.succ)
  right := R.cells (K, (a + 1).succ)
  leftStart := 0
  leftEnd := 1
  rightStart := 2
  rightEnd := 0
  left_start_eq := by
    fin_cases a <;> simp [R.vertices, stokesTriangleRedChildVertices, redChildNode, redNode]
  left_end_eq := by
    fin_cases a <;> simp [R.vertices, stokesTriangleRedChildVertices, redChildNode, redNode]
  right_start_eq := by
    fin_cases a <;> simp [R.vertices, stokesTriangleRedChildVertices, redChildNode, redNode]
  right_end_eq := by
    fin_cases a <;> simp [R.vertices, stokesTriangleRedChildVertices, redChildNode, redNode]

private theorem closedChild_subset (K : C.elems) (i : Fin 4) :
    F.closedK (R.cells (K, i)) ⊆ C.closedK K := by
  let child := R.cells (K, i)
  have hc : Convex ℝ (C.closedK K) := convex_closedTriangle _ _ _
  have hn (j : Fin 6) : redNode (K.val 0) (K.val 1) (K.val 2) j ∈ C.closedK K := by
    fin_cases j
    · exact C.vertex_mem_closedK K 0
    · exact C.vertex_mem_closedK K 1
    · exact C.vertex_mem_closedK K 2
    · exact C.segment_subset_closedK K 0 1 (midpoint_mem_segment _ _)
    · exact C.segment_subset_closedK K 1 2 (midpoint_mem_segment _ _)
    · exact C.segment_subset_closedK K 2 0 (midpoint_mem_segment _ _)
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ closedReferenceTriangle at hx
  rw [triangleAffine_eq_barycentric]
  refine hc.sum_mem (fun j _ => ?_) (sum_baryCoord x) (fun j _ => ?_)
  · fin_cases j
    · change 0 ≤ 1 - x 0 - x 1
      linarith only [hx.2.2]
    · exact hx.1
    · exact hx.2.1
  · have hh : ![child.val 0, child.val 1, child.val 2] j = child.val j := by
      fin_cases j <;> rfl
    rw [hh]
    exact (R.vertices K i j).symm ▸ hn (redChildNode i j)

/-- The four child restrictions partition the coarse physical volume. -/
theorem restrict_coarse_eq_sum (K : C.elems) :
    volume.restrict (C.K K) = ∑ i : Fin 4, volume.restrict (F.K (R.cells (K, i))) := by
  let S : Set V := ⋃ i : Fin 4, F.K (R.cells (K, i))
  have hsub : S ⊆ C.closedK K :=
    iUnion_subset fun i => (F.K_subset_closedK _).trans (R.closedChild_subset K i)
  have hmeas (i : Fin 4) : MeasurableSet (F.K (R.cells (K, i))) :=
    (F.isOpen_K _).measurableSet
  have hdis : Pairwise (Disjoint on fun i : Fin 4 => F.K (R.cells (K, i))) := by
    intro i j hij
    exact F.pairwise_disjoint_K (fun he => hij (congrArg Prod.snd (R.cells.injective he)))
  have hfin : volume (C.closedK K) ≠ ⊤ := (C.isCompact_closedK K).measure_lt_top.ne
  have hSfin : volume S ≠ ⊤ :=
    ((measure_mono hsub).trans_lt (C.isCompact_closedK K).measure_lt_top).ne
  have hKfin : volume (C.K K) ≠ ⊤ := (C.isBounded_K K).measure_lt_top.ne
  have hK : volume.real (C.K K) = volume.real (C.closedK K) :=
    poissonTriangleCell_volume_real C K
  have hS : volume.real S = volume.real (C.K K) := by
    change (volume (⋃ i : Fin 4, F.K (R.cells (K, i)))).toReal = _
    rw [measure_iUnion hdis hmeas, tsum_fintype, ENNReal.toReal_sum
      (fun i _ => (F.isBounded_K (R.cells (K, i))).measure_lt_top.ne)]
    change (∑ i : Fin 4, volume.real (F.K (R.cells (K, i)))) = _
    simp [R.cellArea_eq_quarter]
    ring
  have h₁ := (ENNReal.toReal_eq_toReal_iff' hSfin hfin).mp (hS.trans hK)
  have h₂ := (ENNReal.toReal_eq_toReal_iff' hKfin hfin).mp hK
  have hSC : S =ᵐ[volume] C.closedK K :=
    ae_eq_of_subset_of_measure_ge hsub h₁.ge (MeasurableSet.iUnion hmeas).nullMeasurableSet hfin
  have hKC : C.K K =ᵐ[volume] C.closedK K :=
    ae_eq_of_subset_of_measure_ge (C.K_subset_closedK K) h₂.ge
      (C.isOpen_K K).measurableSet.nullMeasurableSet hfin
  rw [Measure.restrict_congr_set (hKC.trans hSC.symm)]
  change volume.restrict (⋃ i : Fin 4, F.K (R.cells (K, i))) = _
  rw [Measure.restrict_iUnion_ae (fun i j h => (hdis h).aedisjoint)
    (fun i => (hmeas i).nullMeasurableSet), Measure.sum_fintype]

/-- A pressure constant on each group of four children agrees in volume
with the same cellwise constant pressure on the coarse mesh. -/
theorem macroExpansion_eq_coarse (c : C.elems → ℝ) :
    stokesTriangleMacroExpansion F R.macroelements.owner c =
      stokesTriangleMacroExpansion C id c := by
  apply Lp.ext
  let f : V → ℝ := stokesTriangleMacroExpansion F R.macroelements.owner c
  let g : V → ℝ := stokesTriangleMacroExpansion C id c
  change f =ᵐ[volume.restrict (D : Set V)] g
  rw [(stokesTriangleAffinePartition F).volume_restrict_eq_sum, ← Measure.sum_fintype]
  apply Measure.ae_sum_iff.mpr
  intro i
  obtain ⟨⟨K, j⟩, rfl⟩ := R.cells.surjective i
  have hμ : volume.restrict (F.K (R.cells (K, j))) ≤ volume.restrict (C.K K) := by
    rw [R.restrict_coarse_eq_sum]
    exact Finset.single_le_sum (f := fun i => volume.restrict (F.K (R.cells (K, i))))
      (fun _ _ => Measure.zero_le _) (Finset.mem_univ j)
  have hf := stokesTriangleMacroExpansion_ae F R.macroelements.owner c (R.cells (K, j))
  have howner := R.macroelements.owner_cell K j
  change R.macroelements.owner (R.cells (K, j)) = K at howner
  rw [howner] at hf
  exact hf.trans (((stokesTriangleMacroExpansion_ae C id c K).filter_mono (ae_mono hμ)).symm)

end StokesTriangleRedRefinement

end
end ElmanSilvesterWathen.Chapter03
