/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.SpatialStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section05

/-! # Physical tetrahedral P₁ inclusion and nodal prolongation -/

namespace ElmanSilvesterWathen.Chapter02

open Approximation Chapter01 PoissonTetrahedralMesh Matrix MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped Matrix

noncomputable section

local notation "V" => FlowSpace 3
local notation "N[" M "]" => PoissonTetrahedralMesh.freeNodes M SimplexLagrange.p1Node

variable {Ω : Opens V} {IF IC : Type*}

/-- Every closed fine tetrahedron lies in a closed coarse tetrahedron.
Both meshes carry full homogeneous Dirichlet conditions on the same domain. -/
def TetrahedralP1Refines (F : PoissonTetrahedralMesh Ω IF)
    (C : PoissonTetrahedralMesh Ω IC) : Prop :=
  ∀ i, ∃ j, closure (F.partition.cell i : Set V) ⊆ closure (C.partition.cell j : Set V)

variable {F : PoissonTetrahedralMesh Ω IF} {C : PoissonTetrahedralMesh Ω IC}

private theorem tetrahedronVertex_mem_closure (T : V ≃L[ℝ] V) (c : V) (i : Fin 4) :
    poissonTetrahedronVertex T c i ∈ closure (poissonAffineTetrahedron T c : Set V) := by
  apply (mem_poissonAffineTetrahedron_closure T c _).2
  rw [poissonTetrahedronVertex, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  exact poissonTetrahedronReferencePoint_mem_closure (SimplexLagrange.p1Node_mem i)

/-- Fine interpolation reproduces a coarse physical affine finite element
function at each point of the closed domain. -/
theorem tetrahedralP1Interpolate_refine (h : TetrahedralP1Refines F C) (g : V → ℝ) :
    EqOn (F.p1Interpolate (C.p1Interpolate g)) (C.p1Interpolate g) (closure (Ω : Set V)) := by
  intro x hx
  rw [F.closure_eq] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hxi : x ∈ closure (F.partition.cell i : Set V) := hi
  obtain ⟨j, hij⟩ := h i
  rw [F.p1Interpolate_eqOn _ i hxi, C.p1Interpolate_eqOn _ j (hij hxi)]
  let u := poissonTetrahedronP1Interpolate (C.linear j) (C.origin j) g
  have hv (a : Fin 4) :
      C.p1Interpolate g (poissonTetrahedronVertex (F.linear i) (F.origin i) a) =
        u (poissonTetrahedronVertex (F.linear i) (F.origin i) a) :=
    C.p1Interpolate_eqOn _ j (hij (tetrahedronVertex_mem_closure _ _ _))
  calc
    _ = poissonTetrahedronP1Interpolate (F.linear i) (F.origin i) u x := by
      simp only [poissonTetrahedronP1Interpolate, poissonTetrahedronNodalInterpolate,
        nodalInterp_apply]
      exact Finset.sum_congr rfl fun a _ => congrArg (_ • ·) (hv a)
    _ = u x := congrFun (poissonTetrahedronP1Interpolate_interpolate
      (F.linear i) (C.linear j) (F.origin i) (C.origin j) g) x

variable [Finite IF] [Finite IC]

/-- Sampling at fine vertices and expanding in the fine homogeneous space
preserves the actual coarse weak P₁ function. -/
theorem tetrahedralP1FreeExpansion_refine (h : TetrahedralP1Refines F C) (a : N[C] → ℝ) :
    let g := C.p1Interpolate (tetraNodalDataL N[C] a)
    F.p1FreeExpansion (fun x : N[F] => g x.val) = C.p1FreeExpansion a := by
  intro g
  let b : N[F] → ℝ := fun x => g x.val
  have hg : EqOn g 0 (frontier (Ω : Set V)) :=
    C.p1Interpolate_eqOn_frontier _ (fun x hx =>
      tetraNodalDataL_eqOn_zero disjoint_compl_right a (fun hS => hS.2 hx))
  have hb : EqOn (tetraNodalDataL N[F] b) g (F.nodes SimplexLagrange.p1Node) := by
    intro x hx
    by_cases hf : x ∈ N[F]
    · exact tetraNodalDataL_at _ b ⟨x, hf⟩
    · have hbdy : x ∈ frontier (Ω : Set V) := by
        by_contra hn
        exact hf ⟨hx, hn⟩
      exact (tetraNodalDataL_eqOn_zero disjoint_compl_right b hf).trans (hg hbdy).symm
  have he : F.p1Interpolate (tetraNodalDataL N[F] b) = F.p1Interpolate g := by
    apply congrArg F.partition.glue
    funext i x
    simp only [poissonTetrahedronP1Interpolate, poissonTetrahedronNodalInterpolate,
      nodalInterp_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hb ⟨(i, j), rfl⟩]
  have hae : F.p1Interpolate g =ᵐ[volume.restrict (Ω : Set V)] g :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx =>
      tetrahedralP1Interpolate_refine h _ (subset_closure hx)
  apply Subtype.ext
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  have hF := F.p1FreeExpansion_ae_eq b
  rw [he] at hF
  exact hF.trans (hae.trans (C.p1FreeExpansion_ae_eq a).symm)

/-- The homogeneous tetrahedral P₁ space viewed inside the ambient weak energy space. -/
abbrev tetrahedralP1EnergySpace (M : PoissonTetrahedralMesh Ω IF) :=
  M.p1NodalSpace.map (SobolevEuclideanZero 3 1 2 Ω).subtype

/-- The physical free nodal basis in the ambient weak energy space. -/
abbrev tetrahedralP1EnergyBasis (M : PoissonTetrahedralMesh Ω IF) :=
  poissonHomogeneousBasis M.p1NodalBasis

/-- The ambient coarse weak space is included in the fine weak space. -/
theorem tetrahedralP1EnergySpace_le (h : TetrahedralP1Refines F C) :
    tetrahedralP1EnergySpace C ≤ tetrahedralP1EnergySpace F := by
  rintro u hu
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
  obtain ⟨a, rfl⟩ := hv
  exact Submodule.mem_map.mpr
    ⟨_, ⟨_, rfl⟩, congrArg Subtype.val (tetrahedralP1FreeExpansion_refine h a)⟩

/-- Nodal coordinates of the ambient free basis are values of its continuous
representative at the physical free vertices. -/
theorem tetrahedralP1EnergyBasis_repr_of_rep (u : tetrahedralP1EnergySpace F) {g : V → ℝ}
    (hg : fn u.val =ᵐ[volume.restrict (Ω : Set V)] g)
    (hc : ContinuousOn g (closure (Ω : Set V))) (i : N[F]) :
    (tetrahedralP1EnergyBasis F).repr u i = g i.val := by
  classical
  let : Fintype N[F] := (F.finite_freeNodes SimplexLagrange.p1Node).fintype
  let B := tetrahedralP1EnergyBasis F
  let a : N[F] → ℝ := fun j => B.repr u j
  have hu : (∑ j, a j • (B j : SobolevEuclidean 3 1 2 Ω)) = u.val := by
    exact_mod_cast congrArg Subtype.val (B.sum_repr u)
  have he := poissonHomogeneousBasis_sum F.p1NodalBasis F.p1FreeExpansion F.p1NodalBasis_apply a
  have hval : (F.p1FreeExpansion a).val = u.val := he.symm.trans hu
  have hf := F.p1FreeExpansion_ae_eq a
  rw [hval] at hf
  have hfc := F.p1Interpolate_continuousOn (tetraNodalDataL N[F] a)
  have hfg := hfc.eqOn_closure_of_ae_eq Ω.isOpen hc (hf.symm.trans hg)
  have hi := F.nodes_subset_closure SimplexLagrange.p1Node_mem i.property.1
  calc
    _ = F.p1Interpolate (tetraNodalDataL N[F] a) i.val :=
      ((F.p1Interpolate_node_value _ i.property.1).trans (tetraNodalDataL_at _ a i)).symm
    _ = _ := hfg hi

variable [Fintype N[F]] [Fintype N[C]] [DecidableEq N[C]]

/-- The actual Galerkin prolongation on the free tetrahedral nodal indices. -/
def tetrahedralP1Prolongation (h : TetrahedralP1Refines F C) : Matrix N[F] N[C] ℝ :=
  poissonBasisProlongation (tetrahedralP1EnergyBasis C) (tetrahedralP1EnergyBasis F)
    (Submodule.inclusion (tetrahedralP1EnergySpace_le h))

/-- The coarse nodal hat is sampled at the fine physical free vertex. -/
theorem tetrahedralP1Prolongation_apply (h : TetrahedralP1Refines F C) (i : N[F]) (j : N[C]) :
    tetrahedralP1Prolongation h i j = C.p1NodalHat j i.val := by
  let v := tetrahedralP1EnergyBasis C j
  let w := Submodule.inclusion (tetrahedralP1EnergySpace_le h) v
  rw [tetrahedralP1Prolongation, poissonBasisProlongation, LinearMap.toMatrix_apply]
  change (tetrahedralP1EnergyBasis F).repr w i = C.p1NodalHat j i.val
  have ha : fn w.val =ᵐ[volume.restrict (Ω : Set V)] C.p1NodalHat j := C.p1NodalBasis_ae_eq j
  exact tetrahedralP1EnergyBasis_repr_of_rep w ha (C.p1NodalHat_continuousOn j) i

/-- The physical coarse stiffness is the Galerkin product with nodal prolongation. -/
theorem tetrahedralP1Stiffness_galerkin (h : TetrahedralP1Refines F C) :
    poissonCoarseMatrix F.p1Stiffness (tetrahedralP1Prolongation h) = C.p1Stiffness :=
  poissonCoarseMatrix_assembly (tetrahedralP1EnergyBasis F) (tetrahedralP1EnergyBasis C)
    (tetrahedralP1EnergySpace_le h)

set_option maxHeartbeats 1500000 in
-- Match the physical mass assemblies to their ambient basis expansions.
/-- The same prolongation is exact for the consistent physical mass. -/
theorem tetrahedralP1Mass_galerkin (h : TetrahedralP1Refines F C) :
    poissonCoarseMatrix F.p1MassMatrix (tetrahedralP1Prolongation h) = C.p1MassMatrix := by
  let B := tetrahedralP1EnergyBasis F
  let D := tetrahedralP1EnergyBasis C
  let P := tetrahedralP1Prolongation h
  change poissonCoarseMatrix (poissonMassMatrix B) P = poissonMassMatrix D
  have hPair (a b : N[C] → ℝ) :
      b ⬝ᵥ (poissonCoarseMatrix (poissonMassMatrix B) P *ᵥ a) =
        b ⬝ᵥ (poissonMassMatrix D *ᵥ a) := calc
    _ = (P *ᵥ b) ⬝ᵥ (poissonMassMatrix B *ᵥ (P *ᵥ a)) := by
      rw [poissonCoarseMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
        dotProduct_comm]
    _ = _ := by
      rw [poissonMassMatrix_bilinear B, poissonMassMatrix_bilinear D]
      have hExpand (E : Module.Basis N[F] ℝ (tetrahedralP1EnergySpace F)) (r : N[F] → ℝ) :
          poissonBasisExpansion E r = ∑ i, r i • (E i).val := by
        change (E.equivFun.symm r).val = _
        rw [Module.Basis.equivFun_symm_apply]
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [← hExpand B, ← hExpand B]
      have hExpandD (r : N[C] → ℝ) :
          poissonBasisExpansion D r = ∑ i, r i • (D i).val := by
        change (D.equivFun.symm r).val = _
        rw [Module.Basis.equivFun_symm_apply]
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [← hExpandD, ← hExpandD]
      exact congrArg₂ (fun x y => inner ℝ (poissonVolumeValue x) (poissonVolumeValue y))
        (poissonBasisProlongation_expand B D (tetrahedralP1EnergySpace_le h) a)
        (poissonBasisProlongation_expand B D (tetrahedralP1EnergySpace_le h) b)
  apply Matrix.ext
  intro i j
  have he := hPair (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
  simp only [mulVec_single_one, single_dotProduct, one_mul] at he
  exact he

end
end ElmanSilvesterWathen.Chapter02
