/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.RectangularGeometricApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter02.DyadicSquareGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarStiffness

/-! # Geometric refinement and the free nodal basis on fitted rectangular Q₁ meshes -/

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω

variable {Ω : Opens V} {I J : Type*}
attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

/-- Each fine closed rectangle is contained in a coarse closed rectangle, and
both meshes impose the same homogeneous weak boundary condition. -/
structure PoissonQ1MeshData.Refines (F : PoissonQ1MeshData Ω I)
    (C : PoissonQ1MeshData Ω J) : Prop where
  /-- Geometric containment for the physical closed cells. -/
  cell_subset : ∀ i, ∃ j, closure ((F.mesh.cells i).cell : Set V) ⊆
    closure ((C.mesh.cells j).cell : Set V)
  /-- The common homogeneous trace kernel. -/
  trace_ker_eq : C.traceD.ker = F.traceD.ker

/-- Fine interpolation reproduces the continuous coarse Q₁ function on the
closed physical domain. -/
theorem poissonQ1_refinement_glued_eqOn {F : PoissonQ1MeshData Ω I}
    {C : PoissonQ1MeshData Ω J} (h : F.Refines C) (g : V → ℝ) :
    EqOn (F.mesh.glued (C.mesh.glued g)) (C.mesh.glued g) (closure (Ω : Set V)) := by
  intro x hx
  rw [F.mesh.triangulation.closure_eq_iUnion_closedK] at hx
  obtain ⟨t, ht⟩ := mem_iUnion.mp hx
  let i := F.mesh.owner t
  obtain ⟨j, hij⟩ := h.cell_subset i
  have hi := F.mesh.triangle_in_cell t ht
  rw [F.mesh.glued_on_cell (C.mesh.glued g) i hi, C.mesh.glued_on_cell g j (hij hi)]
  calc
    _ = (F.mesh.cells i).interpolate ((C.mesh.cells j).interpolate g) x := by
      have he : (F.mesh.cells i).interpolate (C.mesh.glued g) =
          (F.mesh.cells i).interpolate ((C.mesh.cells j).interpolate g) :=
        (F.mesh.cells i).interpolate_congr_vertices fun k =>
          C.mesh.glued_on_cell g j (hij ((F.mesh.cells i).vertex_mem_closure_cell k))
      rw [he]
    _ = _ := congrFun (poissonRectangle_interpolate_interpolate
      (F.mesh.cells i) (C.mesh.cells j) g) x

/-- Geometric refinement gives the actual inclusion of homogeneous weak Q₁ spaces. -/
theorem poissonQ1_refinement_inclusion {F : PoissonQ1MeshData Ω I}
    {C : PoissonQ1MeshData Ω J} (h : F.Refines C) : C.free ≤ F.free := by
  intro u hu
  obtain ⟨g, hg⟩ := hu.1
  change C.mesh.q1Interp g = u at hg
  have he : F.mesh.q1Interp (C.mesh.glued g) = C.mesh.q1Interp g := by
    apply SobolevMultiIndex.ext_of_fn_ae_eq
    have hglued : F.mesh.glued (C.mesh.glued g) =ᵐ[volume.restrict (Ω : Set V)] C.mesh.glued g :=
      (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx =>
        poissonQ1_refinement_glued_eqOn h g (subset_closure hx)
    exact (F.mesh.fn_q1Interp _).trans (hglued.trans (C.mesh.fn_q1Interp g).symm)
  exact ⟨⟨C.mesh.glued g, he.trans hg⟩, h.trace_ker_eq ▸ hu.2⟩

namespace PoissonQ1MeshData

variable (D : PoissonQ1MeshData Ω I)

/-- The physical vertices off the selected essential sides. -/
def FreeNode := {i : D.mesh.Vertex // i.val ∉ D.mesh.essentialSides D.essentialSides}

noncomputable instance [Finite I] : Fintype D.FreeNode := by
  unfold FreeNode
  exact Fintype.ofFinite _

noncomputable instance : DecidableEq D.FreeNode := Classical.decEq _

/-- The physical map from free indices to the full nodal ordering. -/
def freeEmbedding : D.FreeNode ↪ D.mesh.Vertex := ⟨Subtype.val, Subtype.val_injective⟩

private theorem vertex_mem_closure (i : D.mesh.Vertex) : i.val ∈ closure (Ω : Set V) := by
  obtain ⟨⟨e, j⟩, hij⟩ := i.property
  exact hij ▸ closure_mono (D.mesh.cell_le e) ((D.mesh.cells e).vertex_mem_closure_cell j)

private theorem nodalCoords_eq_of_rep (u : D.mesh.q1Space) {f : V → ℝ}
    (hf : fn (u : H[Ω]) =ᵐ[volume.restrict (Ω : Set V)] f)
    (hc : ContinuousOn f (closure (Ω : Set V))) (i : D.mesh.Vertex) :
    D.mesh.q1NodalInterpolation.symm u i = f i.val := by
  obtain ⟨g, hgc, hgu, hnode⟩ :=
    D.mesh.q1NodalInterpolation_hasRepresentative (D.mesh.q1NodalInterpolation.symm u)
  rw [LinearEquiv.apply_symm_apply] at hgu
  have he := hgc.eqOn_closure_of_ae_eq Ω.isOpen hc (hgu.symm.trans hf)
  exact (hnode i).symm.trans (he (D.vertex_mem_closure i))

private theorem fullNodalCoords_zero (u : D.free) (i : D.mesh.Vertex)
    (hi : i.val ∈ D.mesh.essentialSides D.essentialSides) :
    D.mesh.q1NodalInterpolation.symm ⟨u.val, u.property.1⟩ i = 0 := by
  let a := D.mesh.q1NodalInterpolation.symm ⟨u.val, u.property.1⟩
  obtain ⟨g, hgc, hgu, hnode⟩ := D.mesh.q1NodalInterpolation_hasRepresentative a
  have ha : D.mesh.q1NodalInterpolation a = ⟨u.val, u.property.1⟩ :=
    D.mesh.q1NodalInterpolation.apply_symm_apply _
  rw [ha] at hgu
  have ht : D.traceD u.val = 0 := u.property.2
  have hz := D.mesh.eqOn_essentialSides_of_trace D.interiorEdges D.essentialSides
    D.boundarySides u.val hgu hgc continuousOn_const
      (ht.symm ▸ Lp.coeFn_zero ℝ 2 _)
  exact (hnode i).symm.trans (hz hi)

private theorem nodalInterpolation_mem_free (a : D.mesh.Vertex → ℝ)
    (ha : ∀ i : D.mesh.Vertex, i.val ∈ D.mesh.essentialSides D.essentialSides → a i = 0) :
    (D.mesh.q1NodalInterpolation a).val ∈ D.free := by
  let u := D.mesh.q1NodalInterpolation a
  obtain ⟨g, hg⟩ := u.property
  change D.mesh.q1Interp g = u.val at hg
  have hn (i : D.mesh.Vertex) : g i.val = a i := by
    have h := D.nodalCoords_eq_of_rep u
      (hg ▸ D.mesh.fn_q1Interp g) (D.mesh.continuousOn_glued g) i
    have he : D.mesh.glued g i.val = g i.val := by
      obtain ⟨⟨e, j⟩, hj⟩ := i.property
      exact hj ▸ D.mesh.glued_vertex g e j
    rw [he] at h
    exact h.symm.trans (D.mesh.q1NodalInterpolation.symm_apply_apply _ ▸ rfl)
  have hside : D.mesh.AgreeOnSideVertices D.essentialSides g 0 := by
    intro e he
    let a₀ := poissonQ1MassNode D.mesh e.1 (PoissonRectangle.edgeStart e.2)
    let a₁ := poissonQ1MassNode D.mesh e.1 (PoissonRectangle.edgeEnd e.2)
    exact ⟨(hn a₀).trans (ha a₀ (mem_iUnion₂.mpr ⟨e, he, left_mem_segment ℝ _ _⟩)),
      (hn a₁).trans (ha a₁ (mem_iUnion₂.mpr ⟨e, he, right_mem_segment ℝ _ _⟩))⟩
  refine ⟨u.property, ?_⟩
  change D.traceD u.val = 0
  rw [← hg]
  exact (D.mesh.q1Interp_trace_eq_of_agree _ _ hside).trans (by
    change D.traceD (D.mesh.q1InterpLinear 0) = 0
    rw [map_zero, map_zero])

/-- Physical free nodal coordinates determine every homogeneous Q₁ function. -/
def freeNodalCoords : D.free ≃ₗ[ℝ] D.FreeNode → ℝ := by
  classical
  let L := LinearMap.pi fun i : D.FreeNode =>
    (LinearMap.proj i.val).comp (D.mesh.q1NodalInterpolation.symm.toLinearMap.comp
      (Submodule.inclusion (inf_le_left : D.free ≤ D.mesh.q1Space)))
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro u v huv
    have h : (⟨u.val, u.property.1⟩ : D.mesh.q1Space) = ⟨v.val, v.property.1⟩ := by
      apply D.mesh.q1NodalInterpolation.symm.injective
      funext i
      by_cases hi : i.val ∈ D.mesh.essentialSides D.essentialSides
      · exact (D.fullNodalCoords_zero u i hi).trans (D.fullNodalCoords_zero v i hi).symm
      · exact congrFun huv ⟨i, hi⟩
    exact Subtype.ext (congrArg (fun w : D.mesh.q1Space => w.val) h)
  · intro a
    let b : D.mesh.Vertex → ℝ := fun i =>
      if hi : i.val ∉ D.mesh.essentialSides D.essentialSides then a ⟨i, hi⟩ else 0
    let u := D.mesh.q1NodalInterpolation b
    have hu : u.val ∈ D.free :=
      D.nodalInterpolation_mem_free b (fun i hi => by simp [b, hi])
    refine ⟨⟨u.val, hu⟩, funext fun i => ?_⟩
    change D.mesh.q1NodalInterpolation.symm u i.val = a i
    rw [D.mesh.q1NodalInterpolation.symm_apply_apply]
    simp only [b, dite_eq_left i.property]
    exact congrArg a (Subtype.ext rfl)

theorem freeNodalCoords_apply (u : D.free) (i : D.FreeNode) :
    D.freeNodalCoords u i = D.mesh.q1NodalInterpolation.symm ⟨u.val, u.property.1⟩ i.val := rfl

/-- The physical basis indexed by all and exactly the free vertices. -/
def freeNodalBasis [Fintype I] : Module.Basis D.FreeNode ℝ D.free := by
  classical
  exact Module.Basis.ofEquivFun D.freeNodalCoords

theorem freeNodalBasis_val [Fintype I] (i : D.FreeNode) :
    (D.freeNodalBasis i).val = (poissonQ1MassBasis D.mesh i.val).val := by
  classical
  let w := poissonQ1MassBasis D.mesh i.val
  have hw : w.val ∈ D.free :=
    ⟨w.property, poissonQ1NodalBasis_mem_traceKer _ D.mesh _ _ i.property⟩
  let v : D.free := ⟨w.val, hw⟩
  change (D.freeNodalBasis i).val = v.val
  congr 1
  apply D.freeNodalCoords.injective
  funext j
  rw [freeNodalBasis, Module.Basis.coe_ofEquivFun, D.freeNodalCoords.apply_symm_apply,
    D.freeNodalCoords_apply]
  change (Pi.single i 1 : D.FreeNode → ℝ) j = D.mesh.q1NodalInterpolation.symm w j.val
  rw [show w = D.mesh.q1NodalInterpolation (Pi.single i.val 1) by
    dsimp only [w]
    rw [poissonQ1MassBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]]
  rw [LinearEquiv.symm_apply_apply]
  have he : j.val = i.val ↔ j = i := ⟨Subtype.ext, congrArg Subtype.val⟩
  simp only [Pi.single_apply, he]

/-- The assembled Dirichlet stiffness on the actual weak nodal space. -/
def stiffness [Fintype I] : Matrix D.FreeNode D.FreeNode ℝ :=
  poissonStiffness D.freeNodalBasis

theorem stiffness_eq_submatrix [Fintype I] :
    D.stiffness = (poissonStiffness (poissonQ1MassBasis D.mesh)).submatrix
      D.freeEmbedding D.freeEmbedding := by
  ext i j
  simp only [stiffness, poissonStiffness, SesqForm.gramMatrix_apply, Matrix.submatrix_apply,
    freeEmbedding, D.freeNodalBasis_val]
  rfl

theorem mass_eq_submatrix [Fintype I] :
    poissonMassMatrix D.freeNodalBasis = (poissonMassMatrix (poissonQ1MassBasis D.mesh)).submatrix
      D.freeEmbedding D.freeEmbedding := by
  ext i j
  simp only [poissonMassMatrix, SesqForm.gramMatrix_apply, Matrix.submatrix_apply,
    freeEmbedding, D.freeNodalBasis_val]
  rfl

/-- Continuous representative of a homogeneous Q₁ element. -/
def freeRep (u : D.free) : V → ℝ :=
  D.mesh.glued (Classical.choose u.property.1)

theorem freeRep_continuousOn (u : D.free) :
    ContinuousOn (D.freeRep u) (closure (Ω : Set V)) := D.mesh.continuousOn_glued _

theorem fn_ae_eq_freeRep (u : D.free) :
    fn u.val =ᵐ[volume.restrict (Ω : Set V)] D.freeRep u := by
  have h : D.mesh.q1Interp (Classical.choose u.property.1) = u.val :=
    Classical.choose_spec u.property.1
  rw [← h]
  exact D.mesh.fn_q1Interp _

end PoissonQ1MeshData

variable [Fintype I] [Fintype J]
  {F : PoissonQ1MeshData Ω I} {C : PoissonQ1MeshData Ω J}

/-- Prolongation between the physical free nodal bases. -/
def poissonQ1Prolongation (h : F.Refines C) : Matrix F.FreeNode C.FreeNode ℝ :=
  poissonBasisProlongation C.freeNodalBasis F.freeNodalBasis
    (Submodule.inclusion (poissonQ1_refinement_inclusion h))

set_option maxHeartbeats 1800000 in
-- Identify the fine coefficient with the value of the continuous coarse representative.
/-- The physical entry of the prolongation is the value of a coarse hat at a fine free node. -/
theorem poissonQ1Prolongation_apply (h : F.Refines C) (i : F.FreeNode) (j : C.FreeNode) :
    poissonQ1Prolongation h i j = C.freeRep (C.freeNodalBasis j) i.val.val := by
  let v := C.freeNodalBasis j
  let u := Submodule.inclusion (poissonQ1_refinement_inclusion h) v
  change F.freeNodalBasis.repr u i = C.freeRep v i.val.val
  classical
  rw [PoissonQ1MeshData.freeNodalBasis, Module.Basis.ofEquivFun_repr_apply,
    F.freeNodalCoords_apply]
  exact F.nodalCoords_eq_of_rep _ (C.fn_ae_eq_freeRep v) (C.freeRep_continuousOn v) i.val

set_option maxHeartbeats 1500000 in
-- Match the physical basis indices across the coarse stiffness product.
/-- Physical coarse stiffness equals the Galerkin product with the nodal transfer. -/
theorem poissonQ1CoarseMatrix_assembly (h : F.Refines C) :
    poissonCoarseMatrix F.stiffness (poissonQ1Prolongation h) = C.stiffness :=
  poissonCoarseMatrix_assembly F.freeNodalBasis C.freeNodalBasis
    (poissonQ1_refinement_inclusion h)

end
end ElmanSilvesterWathen.Chapter02
