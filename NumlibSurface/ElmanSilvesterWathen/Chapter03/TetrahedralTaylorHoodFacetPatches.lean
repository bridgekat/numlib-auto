/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.TetrahedralTaylorHoodPressureControl

/-!
# Geometry of one-ring facet patches for tetrahedral Taylor–Hood

The patch consists of the target cell and the cells sharing a whole
interior facet with it. The canonical facet indexing gives at most five
cells per patch and at most five occurrences of any cell. The common
physical area and shape bound give neighboring volume comparability.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation.SimplexLagrange Chapter01 EuclideanSpace MeasureTheory Set TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 3
variable {Ω : Opens V} {I : Type*} (M : PoissonTetrahedralMesh Ω I)
local notation "G" => stokesTetrahedronInteriorFacetGraph M
local notation "Vₖ(" i ")" => volume.real (M.partition.cell i : Set V)
local notation "h(" i ")" => stokesTetrahedronChartScale M i
local notation "inv(" i ")" => ‖ContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearEquiv.symm (M.linear i))‖
local notation "S(" i ", " a ")" => stokesTetrahedronFaceArea M i a
local notation "openF(" i ", " a ")" => stokesTetrahedronOpenFace M i a

private theorem openFacet_nonempty (i : I) (a : Fin 4) : (openF(i, a)).Nonempty := by
  by_contra hn
  have he := not_nonempty_iff_eq_empty.1 hn
  have hμ := stokesTetrahedronFaceMeasure_compl_openFace M i a
  rw [he, compl_empty] at hμ
  have hh := stokesTetrahedronFaceArea_pos M i a
  simp [stokesTetrahedronFaceArea, Measure.real, hμ] at hh

private theorem canonical_facet_incident [Finite I] (F : StokesTetrahedronInteriorFace M) :
    ∃ e : StokesTetrahedronInteriorFacetSet M,
      ((stokesTetrahedronInteriorFacetFamily M).face e).Incident F.left ∧
      ((stokesTetrahedronInteriorFacetFamily M).face e).Incident F.right := by
  classical
  obtain ⟨x, hx⟩ := openFacet_nonempty M F.left F.leftOpposite
  have hmeet : (openF(F.left, F.leftOpposite) ∩ (Ω : Set V)).Nonempty :=
    ⟨x, hx, F.interior hx⟩
  let A := stokesTetrahedronInteriorFacetFamily M
  obtain ⟨e, he, hs⟩ :=
    stokesTetrahedronInteriorFacetFamily_coversInterior (M := M) F.left F.leftOpposite hmeet
  let J := A.face e
  change J.Incident F.left at he
  change J.cellFacet F.left = F.leftOpposite at hs
  have hslot : openF(F.left, J.cellFacet F.left) = openF(J.left, J.leftOpposite) := by
    rcases he with hl | hr
    · rw [hl]
      simp [StokesTetrahedronInteriorFace.cellFacet]
    · rw [hr]
      simpa only [StokesTetrahedronInteriorFace.cellFacet, J.distinct.symm, ite_false] using
        J.openFace_eq.symm
  have hxJ : x ∈ openF(J.left, J.leftOpposite) := hslot ▸ (hs.symm ▸ hx)
  have hxR : x ∈ closure (M.partition.cell F.right : Set V) :=
    stokesTetrahedronOpenFace_subset_closure M F.right F.rightOpposite (F.openFace_eq ▸ hx)
  refine ⟨e, he, ?_⟩
  by_contra hn
  have hne : F.right ≠ J.left ∧ F.right ≠ J.right := not_or.mp hn
  exact Set.disjoint_left.1 (J.only_incident F.right hne.1 hne.2) hxJ hxR

private theorem cellVolume_le_of_common_area {i j : I} {a b : Fin 4}
    {σ : ℝ} (hσ : 0 < σ) (hshape : h(j) * inv(j) ≤ σ) (hchart : h(i) ≤ 6 * σ * h(j))
    (harea : S(i, a) = S(j, b)) :
    Vₖ(i) ≤ 18 * σ ^ 2 * Vₖ(j) := by
  let x := h(i)
  let y := h(j)
  let z := inv(j)
  let W := Vₖ(j)
  have hx : 0 ≤ x := (stokesTetrahedronChartScale_pos M i).le
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hz : 0 ≤ z := norm_nonneg _
  calc
    _ ≤ S(i, a) * x / 3 := stokesTetrahedronCell_volume_le_faceArea_mul_chartNorm M i a
    _ = W * ‖stokesTetrahedronPhysicalBarycentricDerivative M j b‖ * x := by
      rw [harea, stokesTetrahedronFaceArea_eq_cellVolume_mul_derivative]
      change 3 * W * ‖stokesTetrahedronPhysicalBarycentricDerivative M j b‖ * x / 3 = _
      ring
    _ ≤ W * (3 * z) * (6 * σ * y) := by
      gcongr
      exact stokesTetrahedronBarycentricDerivative_norm_le M j b
    _ = 18 * σ * (y * z) * W := by ring
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hshape (show 0 ≤ 18 * σ by positivity)) hW
      exact he.trans_eq (by ring)

/-- Across an actual whole interior facet the cell-volume ratio is bounded
in either direction by eighteen times the square of the shape bound. -/
theorem stokesTetrahedronInteriorFace_volume_comparable (F : StokesTetrahedronInteriorFace M)
    {σ : ℝ} (hσ : 0 < σ) (hshape : ∀ i, h(i) * inv(i) ≤ σ) :
    Vₖ(F.left) ≤ 18 * σ ^ 2 * Vₖ(F.right) ∧ Vₖ(F.right) ≤ 18 * σ ^ 2 * Vₖ(F.left) := by
  have ha : S(F.right, F.rightOpposite) = S(F.left, F.leftOpposite) :=
    congrArg (fun μ : Measure V => μ.real univ) F.faceMeasure_eq
  obtain ⟨hl, hr⟩ := StokesTetrahedronInteriorFace.chartScale_comparable M F hσ hshape
  exact ⟨cellVolume_le_of_common_area M hσ (hshape F.right) hl ha.symm,
    cellVolume_le_of_common_area M hσ (hshape F.left) hr ha⟩

variable [Fintype I]

/-- The closed one-ring in the whole-interior-facet adjacency graph. -/
def stokesTetrahedronFacetPatch (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j => j = i ∨ (G).Adj i j

local notation "P(" i ")" => stokesTetrahedronFacetPatch M i

/-- Patch members are the central cell and its whole-facet neighbors. -/
theorem mem_stokesTetrahedronFacetPatch {i j : I} : j ∈ P(i) ↔ j = i ∨ (G).Adj i j := by
  classical
  simp [stokesTetrahedronFacetPatch]

/-- Patch membership is symmetric. -/
theorem stokesTetrahedronFacetPatch_mem_comm {i j : I} : j ∈ P(i) ↔ i ∈ P(j) := by
  rw [mem_stokesTetrahedronFacetPatch, mem_stokesTetrahedronFacetPatch, eq_comm,
    SimpleGraph.adj_comm (G)]

set_option maxHeartbeats 900000 in
-- The canonical physical facet is matched to each possible face certificate.
/-- A one-ring facet patch has at most five physical tetrahedra. -/
theorem stokesTetrahedronFacetPatch_card_le (i : I) : (P(i)).card ≤ 5 := by
  classical
  let A := stokesTetrahedronInteriorFacetFamily M
  let other (e : StokesTetrahedronInteriorFacetSet M) :=
    if (A.face e).left = i then (A.face e).right else (A.face e).left
  have hsub : P(i) ⊆ insert i ((A.incident i).image other) := by
    intro j hj
    rcases (mem_stokesTetrahedronFacetPatch M).1 hj with heq | hadj
    · exact Finset.mem_insert.2 (Or.inl heq)
    · have hn : i ≠ j := hadj.ne
      obtain ⟨F, h⟩ := hadj
      obtain ⟨e, hL, hR⟩ := canonical_facet_incident M F
      have hi : (A.face e).Incident i ∧ (A.face e).Incident j := by
        rcases h with h | h
        · exact ⟨h.1 ▸ hL, h.2 ▸ hR⟩
        · exact ⟨h.2 ▸ hR, h.1 ▸ hL⟩
      have he : other e = j := by
        rcases hi.1 with hl | hr
        · have hjr := hi.2.resolve_left (fun hh => hn (hl.trans hh.symm))
          exact (ite_eq_left hl.symm).trans hjr.symm
        · have hjl := hi.2.resolve_right (fun hh => hn (hr.trans hh.symm))
          have hf : (A.face e).left ≠ i := fun hh => (A.face e).distinct (hh.trans hr)
          exact (ite_eq_right hf).trans hjl.symm
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨e, (A.mem_incident_iff i e).2 hi.1, he⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  exact Nat.add_le_add_right (Finset.card_image_le.trans (A.incident_card_le i)) 1

/-- Each cell occurs in at most five patches, giving the overlap bound
on sums of arbitrary nonnegative physical cell weights. -/
theorem stokesTetrahedronFacetPatch_sum_le (a : I → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (∑ i, ∑ j ∈ P(i), a j) ≤ 5 * ∑ j, a j := by
  classical
  have hs (i : I) : (∑ j ∈ P(i), a j) = ∑ j : I, if j ∈ P(i) then a j else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  simp_rw [hs]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have he : (∑ i : I, if j ∈ P(i) then a j else 0) =
      ∑ i : I, if i ∈ P(j) then a j else 0 := by
    exact Finset.sum_congr rfl fun i _ => if_congr (stokesTetrahedronFacetPatch_mem_comm M) rfl rfl
  rw [he, ← Finset.sum_filter]
  have hf : (Finset.univ.filter (fun i => i ∈ P(j))) = P(j) := by ext i; simp
  rw [hf, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast stokesTetrahedronFacetPatch_card_le M j) (ha j)

/-- Shape regularity bounds the central cell volume by a fixed multiple
of every cell volume in its facet patch. -/
theorem stokesTetrahedronFacetPatch_volume_le {σ : ℝ} (hσ : 0 < σ)
    (hshape : ∀ i, h(i) * inv(i) ≤ σ) {i j : I} (hj : j ∈ P(i)) :
    Vₖ(i) ≤ max 1 (18 * σ ^ 2) * Vₖ(j) := by
  have hnon : 0 ≤ Vₖ(j) := ENNReal.toReal_nonneg
  rcases (mem_stokesTetrahedronFacetPatch M).1 hj with rfl | ⟨F, h | h⟩
  · exact le_mul_of_one_le_left hnon (le_max_left _ _)
  · have hvol := (stokesTetrahedronInteriorFace_volume_comparable M F hσ hshape).1
    rw [h.1, h.2] at hvol
    exact hvol.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnon)
  · have hvol := (stokesTetrahedronInteriorFace_volume_comparable M F hσ hshape).2
    rw [h.1, h.2] at hvol
    exact hvol.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnon)

end
end ElmanSilvesterWathen.Chapter03
