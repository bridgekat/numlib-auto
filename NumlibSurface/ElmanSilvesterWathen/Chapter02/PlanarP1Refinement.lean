/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Triangular.TriangleRefinement
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section05

/-!
# Elman, Silvester and Wathen, Chapter 2: Physical prolongation on nested planar P₁ meshes

A closed-cell refinement preserves the coarse affine pieces. With a common homogeneous trace, the
coarse Sobolev space embeds in the fine space. The matrix of that inclusion evaluates the coarse
nodal functions at the fine free nodes, and its transpose restricts the load. This material
accompanies Chapter 2 of [elman2014finite].
-/

open MeasureTheory MvPolynomial Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal Matrix

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 2)

namespace ElmanSilvesterWathen.Chapter02

open Chapter01 Approximation

variable {Ω : Opens V}

private noncomputable def PoissonP1MeshData.freePoly (D : PoissonP1MeshData Ω) (u : D.free) :
    D.mesh.polySpace 2 1 :=
  ((D.mesh.polySpace 2 1).equivSubtypeMap (triangleFreeNodalSpace (conformingTriangleP1 D.mesh)
    (poissonP1EssentialEdges D.mesh D.essentialEdges))).symm u |>.val

private theorem PoissonP1MeshData.freePoly_val (D : PoissonP1MeshData Ω) (u : D.free) :
    (D.freePoly u).val = u.val := rfl

/-- The continuous representative of a free finite element, evaluated on the closed domain. -/
noncomputable def PoissonP1MeshData.freeRep (D : PoissonP1MeshData Ω) (u : D.free) :
    FlowSpace 2 → ℝ :=
  D.mesh.polySpaceRep 2 (D.freePoly u)

private theorem poissonP1Node_mem_closure (D : PoissonP1MeshData Ω)
    (i : TriangleGlobalNode D.mesh (conformingTriangleP1 D.mesh).node) :
    i.val ∈ closure (Ω : Set (FlowSpace 2)) := by
  obtain ⟨⟨T, j⟩, hj⟩ := i.property
  exact hj ▸ D.mesh.closedK_subset_closure T
    (D.mesh.node_mem_closedK _ (conformingTriangleP1 D.mesh).node_mem T j)

/-- A refinement puts each fine closed triangle inside a coarse closed triangle
and preserves the homogeneous Dirichlet condition. -/
structure PoissonP1MeshData.Refines (F C : PoissonP1MeshData Ω) : Prop where
  /-- The closed-cell subdivision condition. -/
  cell_subset : ∀ i : F.mesh.elems, ∃ j : C.mesh.elems, F.mesh.closedK i ⊆ C.mesh.closedK j
  /-- The two meshes impose the same homogeneous Sobolev trace condition. -/
  trace_ker_eq : C.traceD.ker = F.traceD.ker

/-- **Equation (2.42)** of [elman2014finite] for planar conforming $P_1$ meshes.
Geometric refinement and a common homogeneous trace give the natural inclusion
of the coarse free space into the fine free space. -/
theorem poissonP1_refinement_inclusion {F C : PoissonP1MeshData Ω}
    (h : F.Refines C) : C.free ≤ F.free := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hu
  let v := C.mesh.polySpaceRep 2 w
  have hc := C.mesh.continuousOn_polySpaceRep 2 w
  have hp := (C.mesh.isPiecewisePoly_polySpaceRep 2 w).of_refinement h.cell_subset
  have ha := C.mesh.fn_ae_eq_polySpaceRep 2 w
  let wF : F.mesh.polySpace 2 1 := ⟨w.val, (F.mesh.mem_polySpace_iff 2).2 ⟨v, hc, hp, ha⟩⟩
  have hker : w.val ∈ C.traceD.ker :=
    poissonP1FreeNodalSpace_le_traceKer C.mesh C.interiorEdges C.essentialEdges hu
  rw [h.trace_ker_eq] at hker
  have hz := poissonP1EssentialEdges_eq_zero_of_trace F.mesh F.interiorEdges F.essentialEdges
    F.boundaryEdges w.val ha hc hker
  refine Submodule.mem_map.2 ⟨wF, ?_, rfl⟩
  intro a hDirichlet
  rw [globalSimplicialNodalSpaces_apply]
  exact (F.mesh.polySpaceRep_eqOn 2 wF hc ha (poissonP1Node_mem_closure F a)).trans
    (hz hDirichlet)

/-- The continuous coarse and fine representatives of an included coarse element
agree at every point of the closed domain. -/
theorem PoissonP1MeshData.freeRep_inclusion {F C : PoissonP1MeshData Ω}
    (h : C.free ≤ F.free) (u : C.free) :
    Set.EqOn (F.freeRep (Submodule.inclusion h u)) (C.freeRep u)
      (closure (Ω : Set (FlowSpace 2))) := by
  have ha := C.mesh.fn_ae_eq_polySpaceRep 2 (C.freePoly u)
  rw [C.freePoly_val] at ha
  unfold PoissonP1MeshData.freeRep
  apply F.mesh.polySpaceRep_eqOn 2 (F.freePoly (Submodule.inclusion h u))
    (C.mesh.continuousOn_polySpaceRep 2 (C.freePoly u))
  rw [F.freePoly_val]
  exact ha

/-- The distinct physical vertices outside the designated Dirichlet edges. -/
def PoissonP1MeshData.FreeNode (D : PoissonP1MeshData Ω) :=
  {i : TriangleGlobalNode D.mesh (conformingTriangleP1 D.mesh).node //
    i.val ∉ poissonP1EssentialEdges D.mesh D.essentialEdges}

noncomputable instance (D : PoissonP1MeshData Ω) : Fintype D.FreeNode := by
  unfold PoissonP1MeshData.FreeNode
  exact Fintype.ofFinite _

noncomputable instance (D : PoissonP1MeshData Ω) : DecidableEq D.FreeNode :=
  Classical.decEq _

/-- Nodal values at the free vertices determine a unique homogeneous $P_1$ element. -/
noncomputable def PoissonP1MeshData.freeNodalCoords (D : PoissonP1MeshData Ω) :
    D.free ≃ₗ[ℝ] D.FreeNode → ℝ := by
  classical
  let E := conformingTriangleP1 D.mesh
  let Γ := poissonP1EssentialEdges D.mesh D.essentialEdges
  let S := triangleFreeNodalSpace E Γ
  let e := (D.mesh.polySpace 2 1).equivSubtypeMap S
  let coord := globalSimplicialNodalSpaces E
  let evalFree : S →ₗ[ℝ] (D.FreeNode → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp (coord.toLinearMap.comp S.subtype)
  refine e.symm.trans (LinearEquiv.ofBijective evalFree ⟨?_, ?_⟩)
  · intro u v huv
    apply Subtype.ext
    apply coord.injective
    funext i
    by_cases hi : i.val ∈ Γ
    · exact (u.property i hi).trans (v.property i hi).symm
    · exact congrFun huv ⟨i, hi⟩
  · intro a
    let b : TriangleGlobalNode D.mesh E.node → ℝ :=
      fun i => if hi : i.val ∉ Γ then a ⟨i, hi⟩ else 0
    have hzero : coord.symm b ∈ S := by
      intro i hi
      change coord (coord.symm b) i = 0
      rw [coord.apply_symm_apply]
      simp [b, hi]
    refine ⟨⟨coord.symm b, hzero⟩, ?_⟩
    funext i
    change coord (coord.symm b) i.val = a i
    rw [coord.apply_symm_apply]
    exact dite_eq_left i.property

/-- The free nodal coordinate of a function is its representative polynomial value at the
corresponding free node. -/
@[simp] theorem PoissonP1MeshData.freeNodalCoords_apply (D : PoissonP1MeshData Ω)
    (u : D.free) (i : D.FreeNode) :
    D.freeNodalCoords u i = D.freeRep u i.val.val := by
  rfl

/-- The physical $P_1$ basis indexed by the free vertices. -/
noncomputable def PoissonP1MeshData.freeNodalBasis (D : PoissonP1MeshData Ω) :
    Module.Basis D.FreeNode ℝ D.free :=
  Module.Basis.ofEquivFun D.freeNodalCoords

/-- The coefficients in the free nodal basis are the values at the free vertices. -/
@[simp] theorem PoissonP1MeshData.freeNodalBasis_repr (D : PoissonP1MeshData Ω)
    (u : D.free) (i : D.FreeNode) :
    D.freeNodalBasis.repr u i = D.freeRep u i.val.val := by
  change D.freeNodalBasis.equivFun u i = _
  rw [PoissonP1MeshData.freeNodalBasis, Module.Basis.equivFun_ofEquivFun, D.freeNodalCoords_apply]

/-- A free nodal basis function is the corresponding global triangular hat
as a physical Sobolev element. -/
theorem PoissonP1MeshData.freeNodalBasis_val (D : PoissonP1MeshData Ω) (i : D.FreeNode) :
    (D.freeNodalBasis i).val = (globalNodalBasis (conformingTriangleP1 D.mesh) i.val).val := by
  classical
  let E := conformingTriangleP1 D.mesh
  let w := globalNodalBasis E i.val
  have hw : w ∈ triangleFreeNodalSpace E (poissonP1EssentialEdges D.mesh D.essentialEdges) := by
    intro j hj
    have hji : j ≠ i.val := fun h => i.property (h ▸ hj)
    rw [globalSimplicialNodalSpaces_apply, globalNodalBasis_eval, ite_eq_right hji]
  let z : D.free := ⟨w.val, Submodule.mem_map.mpr ⟨w, hw, rfl⟩⟩
  have hp : D.freePoly z = w := Subtype.ext rfl
  suffices D.freeNodalBasis i = z from congrArg Subtype.val this
  apply D.freeNodalCoords.injective
  rw [PoissonP1MeshData.freeNodalBasis, Module.Basis.coe_ofEquivFun,
    LinearEquiv.apply_symm_apply]
  funext j
  rw [D.freeNodalCoords_apply]
  change (Pi.single i (1 : ℝ) : D.FreeNode → ℝ) j = D.mesh.polySpaceRep 2 (D.freePoly z) j.val.val
  rw [hp, globalNodalBasis_eval, Pi.single_apply]
  by_cases h : j = i
  · subst j
    simp
  · have hval : j.val ≠ i.val := fun he => h (Subtype.ext he)
    simp [h, hval]

/-- The coarse-to-fine matrix in the physical free nodal bases. -/
noncomputable def poissonP1Prolongation {F C : PoissonP1MeshData Ω} (h : F.Refines C) :
    Matrix F.FreeNode C.FreeNode ℝ := by
  classical
  exact poissonBasisProlongation C.freeNodalBasis F.freeNodalBasis
    (Submodule.inclusion (poissonP1_refinement_inclusion h))

/-- **Equation (2.43)** of [elman2014finite]. Each prolongation entry is the
coarse basis function evaluated at the corresponding fine free vertex. -/
theorem poissonP1Prolongation_apply {F C : PoissonP1MeshData Ω} (h : F.Refines C)
    (i : F.FreeNode) (j : C.FreeNode) :
    poissonP1Prolongation h i j = C.freeRep (C.freeNodalBasis j) i.val.val := by
  classical
  rw [poissonP1Prolongation, poissonBasisProlongation, LinearMap.toMatrix_apply,
    F.freeNodalBasis_repr]
  exact PoissonP1MeshData.freeRep_inclusion (poissonP1_refinement_inclusion h)
    (C.freeNodalBasis j) (poissonP1Node_mem_closure F i.val)

/-- **Equation (2.43)** of [elman2014finite]. The fine nodal expansion of each
coarse hat represents the same physical Sobolev element. -/
theorem poissonP1Prolongation_expand {F C : PoissonP1MeshData Ω} (h : F.Refines C)
    (j : C.FreeNode) :
    (∑ i, poissonP1Prolongation h i j • (F.freeNodalBasis i).val) = (C.freeNodalBasis j).val := by
  classical
  change (∑ i, poissonP1Prolongation h i j • F.free.subtype (F.freeNodalBasis i)) = _
  let u := Submodule.inclusion (poissonP1_refinement_inclusion h) (C.freeNodalBasis j)
  simp only [poissonP1Prolongation, poissonBasisProlongation, LinearMap.toMatrix_apply, ← map_smul]
  rw [← map_sum]
  exact congrArg F.free.subtype (F.freeNodalBasis.sum_repr u)

/-- **Equation (2.44)** of [elman2014finite]. Restriction by the transpose
transfers the assembled volume and Neumann load from the fine to the coarse basis. -/
theorem poissonP1Prolongation_transpose_load {F C : PoissonP1MeshData Ω} (h : F.Refines C)
    {σN : Measure (FlowSpace 2)} (traceN : SobolevEuclidean 2 1 2 Ω →L[ℝ] Lp ℝ 2 σN)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace 2)))) (gN : Lp ℝ 2 σN) :
    (poissonP1Prolongation h)ᵀ *ᵥ (fun i => poissonLoad traceN f gN (F.freeNodalBasis i).val) =
      fun j => poissonLoad traceN f gN (C.freeNodalBasis j).val := by
  classical
  exact poissonBasisProlongation_transpose_load C.freeNodalBasis F.freeNodalBasis
    (Submodule.inclusion (poissonP1_refinement_inclusion h))
    ((poissonLoad traceN f gN).toLinearMap.comp F.free.subtype)

end ElmanSilvesterWathen.Chapter02
end
