/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section04
import Numlib.FiniteElement.AffineNodalAssembly
import Mathlib.Order.Disjointed

/-! # Physical nodal scatter assembly for Poisson

A finite affine-sided mesh supplies the volume cells. A disjoint
partition of their frontiers supplies the Neumann pieces for the
restricted boundary measure. The weak volume and trace support
conditions then follow from the local values of the nodal basis.
-/

namespace ElmanSilvesterWathen.Chapter01

open Filter Function Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Matrix

noncomputable section

variable {d : ℕ} {Ω : Opens (FlowSpace d)} {I S J : Type*} [Fintype J]
  {P : AffineCellPartition Ω I S}

private theorem frontier_subset_iUnion_cellFrontier (P : AffineCellPartition Ω I S) :
    frontier (Ω : Set (FlowSpace d)) ⊆ ⋃ i, frontier (P.cell i : Set (FlowSpace d)) := by
  intro x hx
  have hcl := frontier_subset_closure hx
  rw [P.closure_eq, mem_iUnion] at hcl
  obtain ⟨i, hi⟩ := hcl
  refine mem_iUnion.2 ⟨i, hi, ?_⟩
  rw [(P.cell i).isOpen.interior_eq]
  exact fun h => hx.2 (Ω.isOpen.interior_eq.symm ▸ P.cell_le i h)

variable [Fintype I] [Finite S]

/-- The Poisson assembly partition induced by a finite affine-sided mesh.
Overlaps of cell frontiers are assigned to a single incident cell in the
boundary partition. -/
def poissonElementPartitionOfNodalMesh (P : AffineCellPartition Ω I S)
    (B : BoundaryData Ω) (Γ : Set (FlowSpace d)) :
    PoissonElementPartition Ω (B.σ.restrict Γ) I := by
  let e := Fintype.equivFin I
  let s (j : Fin (Fintype.card I)) := frontier (P.cell (e.symm j) : Set (FlowSpace d))
  let N (i : I) := disjointed s (e i)
  have hN : ⋃ i, N i = ⋃ i, frontier (P.cell i : Set (FlowSpace d)) := by
    change (⋃ i, disjointed s (e i)) = _
    rw [e.surjective.iUnion_comp, iUnion_disjointed]
    exact e.symm.surjective.iUnion_comp (fun i => frontier (P.cell i : Set (FlowSpace d)))
  refine
    { cell := P.cell
      cell_le := P.cell_le
      volume_cover := P.iUnion_cell_ae_eq
      volume_disjoint := P.cell_disjoint.aedisjoint
      neumann := N
      neumann_subset_frontier := ?_
      neumann_measurable := ?_
      neumann_cover := ?_
      neumann_disjoint := ?_ }
  · intro i
    simpa only [N, s, Equiv.symm_apply_apply] using disjointed_subset s (e i)
  · intro i
    rw [show N i = disjointed s (e i) from rfl, disjointed_eq_inter_compl]
    exact isClosed_frontier.measurableSet.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        isClosed_frontier.measurableSet.compl)
  · rw [hN, eventuallyEqSet_univ]
    exact ((B.ae_mem_frontier).filter_mono (ae_mono Measure.restrict_le_self)).mono
      fun _ hx => frontier_subset_iUnion_cellFrontier P hx
  · intro i j hij
    exact (disjoint_disjointed s (e.injective.ne hij)).aedisjoint

variable (E : AffineNodalAssembly P J)

/-- The weak Sobolev representative of a full physical nodal basis function. -/
def poissonNodalSobolevBasis (hd : 2 ≤ d) (z : E.nodes) : SobolevEuclidean d 1 2 Ω :=
  ((E.memSobolev_of_mem_physicalSpace hd (E.physicalBasis z).property 2).memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)).exists_sobolevMultiIndex.choose

/-- The weak basis is represented by its continuous physical nodal function. -/
theorem poissonNodalSobolevBasis_ae_eq (hd : 2 ≤ d) (z : E.nodes) :
    fn (poissonNodalSobolevBasis E hd z) =ᵐ[volume.restrict (Ω : Set (FlowSpace d))]
      (E.physicalBasis z).val :=
  ((E.memSobolev_of_mem_physicalSpace hd (E.physicalBasis z).property 2).memSobolevMultiIndex
    (b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)).exists_sobolevMultiIndex.choose_spec

/-- **Section 1.4.3** of [elman2014finite]. The full weak nodal basis restricts
to the corresponding local shape on incident cells. On a cell omitting the
node, both the volume function and the trace on its assigned Neumann piece
vanish. Essential degrees of freedom can be eliminated after assembly. -/
theorem poissonNodalAssemblySupport (hd : 2 ≤ d) {B : BoundaryData Ω} (T : B.TraceFamily)
    (Γ : Set (FlowSpace d)) :
    let M := poissonElementPartitionOfNodalMesh P B Γ
    let φ := poissonNodalSobolevBasis E hd
    (∀ i, Function.Injective (E.nodeIndex i)) ∧
    (∀ i j, fn (φ (E.nodeIndex i j)) =ᵐ[volume.restrict (M.cell i : Set (FlowSpace d))]
        E.shape i j ∧
      (poissonBoundaryTrace T Γ (φ (E.nodeIndex i j)) : FlowSpace d → ℝ) =ᵐ[
        (B.σ.restrict Γ).restrict (M.neumann i)] E.shape i j) ∧
    (∀ i z, z ∉ range (E.nodeIndex i) →
      fn (φ z) =ᵐ[volume.restrict (M.cell i : Set (FlowSpace d))] 0 ∧
      (poissonBoundaryTrace T Γ (φ z) : FlowSpace d → ℝ) =ᵐ[
        (B.σ.restrict Γ).restrict (M.neumann i)] 0) := by
  intro M φ
  have hvol (i : I) (z : E.nodes) :
      fn (φ z) =ᵐ[volume.restrict (M.cell i : Set (FlowSpace d))] (E.physicalBasis z).val :=
    (poissonNodalSobolevBasis_ae_eq E hd z).filter_mono
      (ae_mono (Measure.restrict_mono (M.cell_le i) le_rfl))
  have htrace (i : I) (z : E.nodes) :
      (poissonBoundaryTrace T Γ (φ z) : FlowSpace d → ℝ) =ᵐ[
        (B.σ.restrict Γ).restrict (M.neumann i)] (E.physicalBasis z).val := by
    have h := (poissonBoundaryTrace_ae_eq T Γ (φ z)).trans
      ((T.traceL_ae_eq 2 ENNReal.ofNat_ne_top (φ z) (E.physicalBasis z).val
        (poissonNodalSobolevBasis_ae_eq E hd z)
        (E.continuousOn_mem_physicalSpace (E.physicalBasis z).property)).filter_mono
          (ae_mono Measure.restrict_le_self))
    exact h.filter_mono (ae_mono Measure.restrict_le_self)
  refine ⟨E.nodeIndex_injective, ?_, ?_⟩
  · intro i j
    have hshape := E.physicalBasis_eqOn_shape i j
    refine ⟨(hvol i (E.nodeIndex i j)).trans ?_, (htrace i (E.nodeIndex i j)).trans ?_⟩
    · filter_upwards [ae_restrict_mem (M.cell i).isOpen.measurableSet] with x hx
      exact hshape (subset_closure hx)
    · filter_upwards [ae_restrict_mem (M.neumann_measurable i)] with x hx
      exact hshape (frontier_subset_closure (M.neumann_subset_frontier i hx))
  · intro i z hz
    have hzero := E.physicalBasis_eqOn_zero i z hz
    refine ⟨(hvol i z).trans ?_, ?_⟩
    · filter_upwards [ae_restrict_mem (M.cell i).isOpen.measurableSet] with x hx
      exact hzero (subset_closure hx)
    · refine (htrace i z).trans ?_
      filter_upwards [ae_restrict_mem (M.neumann_measurable i)] with x hx
      exact hzero (frontier_subset_closure (M.neumann_subset_frontier i hx))


/-- **Section 1.4.3** of [elman2014finite]. The actual weak nodal stiffness
and load are assembled by scattering the two local blocks. The connectivity
is obtained from the physical mesh points. -/
theorem assemblePoissonNodalGalerkin [DecidableEq E.nodes]
    (hd : 2 ≤ d) {B : BoundaryData Ω} (T : B.TraceFamily) (Γ : Set (FlowSpace d))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace d)))) (g : Lp ℝ 2 (B.σ.restrict Γ)) :
    let M := poissonElementPartitionOfNodalMesh P B Γ
    let φ := poissonNodalSobolevBasis E hd
    let localData := poissonElementData M φ E.nodeIndex (poissonBoundaryTrace T Γ) f g
    (Elliptic.dirichletForm Ω).gramMatrix φ =
      (∑ i, (connectivity (E.nodeIndex i) : Matrix E.nodes J ℝ) * (localData i).1 *
        (connectivity (E.nodeIndex i) : Matrix E.nodes J ℝ)ᵀ) ∧
    (fun z => poissonLoad (poissonBoundaryTrace T Γ) f g (φ z)) =
      ∑ i, (connectivity (E.nodeIndex i) : Matrix E.nodes J ℝ) *ᵥ (localData i).2 := by
  intro M φ localData
  obtain ⟨hinj, _, hsupport⟩ := poissonNodalAssemblySupport E hd T Γ
  exact assemblePoissonGalerkin M φ E.nodeIndex hinj (poissonBoundaryTrace T Γ) f g
    (fun i z hz => (hsupport i z hz).1) (fun i z hz => (hsupport i z hz).2)

end
end ElmanSilvesterWathen.Chapter01
