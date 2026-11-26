/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter02.DyadicSquareGeometry
import NumlibSurface.ElmanSilvesterWathen.Chapter02.RectangularGeometricApproximation
import NumlibSurface.ElmanSilvesterWathen.Chapter07.MultigridFEReconstruction

/-! # Physical free-nodal transfer on fitted rectangular Q₁ refinements -/

open Matrix MeasureTheory Set SobolevMultiIndex TopologicalSpace

namespace ElmanSilvesterWathen.Chapter07

open Chapter01 Chapter02

noncomputable section

local notation "V" => FlowSpace 2
local notation "H₁[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "H₂[" Ω "]" => SobolevEuclidean 2 2 2 Ω

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype

variable {Ω : Opens V} {E I : Type*}

/-- Fitted rectangular refinement with a common physical essential trace space.
The inclusion of free finite element spaces follows from cell containment. -/
structure FittedQ1Refines (F : PoissonQ1MeshData Ω E) (C : PoissonQ1MeshData Ω I) : Prop where
  cell_subset : ∀ e, ∃ i, closure ((F.mesh.cells e).cell : Set V) ⊆
    closure ((C.mesh.cells i).cell : Set V)
  trace_ker_eq : C.traceD.ker = F.traceD.ker

/-- A coarse physical bilinear interpolant is unchanged when interpolated
on the conforming fine subdivision. -/
theorem FittedQ1Refines.interpolate_eq {F : PoissonQ1MeshData Ω E} {C : PoissonQ1MeshData Ω I}
    (h : FittedQ1Refines F C) (g : V → ℝ) :
    F.mesh.q1Interp (C.mesh.glued g) = C.mesh.q1Interp g := by
  apply SobolevMultiIndex.ext_of_fn_ae_eq
  refine (F.mesh.fn_q1Interp _).trans (Filter.EventuallyEq.trans ?_ (C.mesh.fn_q1Interp g).symm)
  refine (ae_restrict_mem Ω.isOpen.measurableSet).mono ?_
  intro x hx
  have hx' := subset_closure hx
  rw [F.mesh.triangulation.closure_eq_iUnion_closedK, Set.mem_iUnion] at hx'
  obtain ⟨t, ht⟩ := hx'
  let e := F.mesh.owner t
  obtain ⟨i, hi⟩ := h.cell_subset e
  let R := F.mesh.cells e
  let S := C.mesh.cells i
  have hxR : x ∈ closure (R.cell : Set V) := F.mesh.triangle_in_cell t ht
  rw [F.mesh.glued_on_cell (C.mesh.glued g) e hxR, C.mesh.glued_on_cell g i (hi hxR)]
  change R.interpolate (C.mesh.glued g) x = S.interpolate g x
  calc
    _ = R.interpolate (S.interpolate g) x := by
      simp only [rectangle_interp_sum R]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun y => rectangleQ1Shape R j x * y)
        (C.mesh.glued_on_cell g i (hi (R.vertex_mem_closure_cell j)))
    _ = _ := congrFun (poissonRectangle_interpolate_interpolate R S g) x

/-- Natural inclusion of the conforming homogeneous rectangular spaces. -/
theorem FittedQ1Refines.free_le {F : PoissonQ1MeshData Ω E} {C : PoissonQ1MeshData Ω I}
    (h : FittedQ1Refines F C) : C.free ≤ F.free := by
  intro u hu
  refine ⟨?_, h.trace_ker_eq ▸ hu.2⟩
  obtain ⟨g, hg⟩ := hu.1
  change C.mesh.q1Interp g = u at hg
  rw [← hg, ← h.interpolate_eq]
  exact F.mesh.q1Interp_mem _

/-- The free nodal index set consists of globally identified vertices outside
the whole sides selected for the essential boundary condition. -/
def fittedQ1FreeNode (D : PoissonQ1MeshData Ω E) :=
  { i : D.mesh.Vertex // i.val ∉ D.mesh.essentialSides D.essentialSides }

instance (D : PoissonQ1MeshData Ω E) : DecidableEq (fittedQ1FreeNode D) :=
  Classical.decEq _

noncomputable instance [Fintype E] (D : PoissonQ1MeshData Ω E) :
    Fintype (fittedQ1FreeNode D) := by
  classical
  unfold fittedQ1FreeNode
  infer_instance

/-- The inclusion of the free nodal index set in the full vertex set. -/
def fittedQ1FreeEmbedding (D : PoissonQ1MeshData Ω E) : fittedQ1FreeNode D ↪ D.mesh.Vertex :=
  ⟨Subtype.val, Subtype.val_injective⟩

private theorem fittedQ1Free_span [Fintype E] (D : PoissonQ1MeshData Ω E) :
    Submodule.span ℝ (Set.range fun i : fittedQ1FreeNode D =>
      (poissonQ1MassBasis D.mesh (fittedQ1FreeEmbedding D i) : H₁[Ω])) = D.free := by
  classical
  let b := poissonQ1MassBasis D.mesh
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨(b i.val).property, poissonQ1NodalBasis_mem_traceKer
      (D.mesh.triangulation.traceFamily D.interiorEdges) D.mesh D.essentialSides i.val i.property⟩
  · intro u hu
    let w : D.mesh.q1Space := ⟨u, hu.1⟩
    let a := b.equivFun w
    have hw : D.mesh.q1NodalInterpolation a = w := by
      simp only [a, b, poissonQ1MassBasis, Module.Basis.equivFun_ofEquivFun,
        LinearEquiv.apply_symm_apply]
    obtain ⟨v, hv, hrep, hnode⟩ := D.mesh.q1NodalInterpolation_hasRepresentative a
    rw [hw] at hrep
    have ht : D.traceD u = 0 := hu.2
    have hz := D.mesh.eqOn_essentialSides_of_trace D.interiorEdges D.essentialSides
      D.boundarySides u (show fn u =ᵐ[_] v from hrep) hv
      (continuousOn_const (c := (0 : ℝ))) (ht.symm ▸ Lp.coeFn_zero ℝ 2 _)
    have hsum := congrArg (fun z : D.mesh.q1Space => z.val) (b.sum_repr w)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    change (∑ i, (b.repr w i) • (b i : H₁[Ω])) = u at hsum
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val ∈ D.mesh.essentialSides D.essentialSides
    · have ha : b.repr w i = 0 := (hnode i).symm.trans (hz hi)
      rw [ha, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

/-- The full trace-zero space has the actual free global rectangular hats
as a basis. -/
def fittedQ1FreeBasis [Fintype E] (D : PoissonQ1MeshData Ω E) :
    Module.Basis (fittedQ1FreeNode D) ℝ D.free :=
  (poissonFreeNodalBasis (poissonQ1MassBasis D.mesh) (fittedQ1FreeEmbedding D)).map
    (LinearEquiv.ofEq _ _ (fittedQ1Free_span D))

/-- The physical function represented by a free basis vector is the global
hat at its identified vertex. -/
theorem fittedQ1FreeBasis_val [Fintype E] (D : PoissonQ1MeshData Ω E) (i : fittedQ1FreeNode D) :
    (fittedQ1FreeBasis D i : H₁[Ω]) =
      (poissonQ1MassBasis D.mesh (fittedQ1FreeEmbedding D i) : H₁[Ω]) := by
  rw [fittedQ1FreeBasis, Module.Basis.map_apply]
  rw [LinearEquiv.coe_ofEq_apply]
  exact Module.Basis.coe_span_apply _ i

variable [Fintype E] [Fintype I]

/-- The natural prolongation matrix in the actual coarse and fine free-node
coordinates. -/
def fittedQ1Prolongation {F : PoissonQ1MeshData Ω E} {C : PoissonQ1MeshData Ω I}
    (h : FittedQ1Refines F C) : Matrix (fittedQ1FreeNode F) (fittedQ1FreeNode C) ℝ :=
  poissonBasisProlongation (fittedQ1FreeBasis C) (fittedQ1FreeBasis F)
    (Submodule.inclusion h.free_le)

/-- The transpose of physical prolongation restricts any assembled weak load,
including loads assembled with level-dependent bilinear forms. -/
theorem fittedQ1Prolongation_transpose_load {F : PoissonQ1MeshData Ω E}
    {C : PoissonQ1MeshData Ω I} (h : FittedQ1Refines F C) (ℓ : H₁[Ω] →ₗ[ℝ] ℝ) :
    (fittedQ1Prolongation h)ᵀ *ᵥ (fun i => ℓ (fittedQ1FreeBasis F i).val) =
      fun j => ℓ (fittedQ1FreeBasis C j).val :=
  poissonBasisProlongation_transpose_load (fittedQ1FreeBasis C) (fittedQ1FreeBasis F)
    (Submodule.inclusion h.free_le) (ℓ.comp F.free.subtype)

/-- Every homogeneous H² function has its physical nodal Q₁ interpolant in
the free space, with the mesh-uniform Hessian-to-gradient approximation bound. -/
theorem fittedQ1HomogeneousInterpolation :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Opens V} {E : Type*} [Fintype E] [Nonempty E]
      (D : PoissonQ1MeshData Ω E) (_hExt : IsSobolevExtensionDomainAll 2 Ω)
      {β h : ℝ}, 0 ≤ β → 0 ≤ h → (∀ e, (D.mesh.cells e).aspect ≤ β) →
      D.mesh.meshSize ≤ h →
      ∀ u : H₂[Ω], poissonH2ToH1 u ∈ D.traceD.ker →
      ∃ ih ∈ D.free,
        gradNorm (poissonH2ToH1 u - ih) ≤ K * β * h * Real.sqrt (poissonHessianSq u) := by
  obtain ⟨K, hK, hinterp⟩ := poissonQ1Interpolation_gradNorm_le
  refine ⟨K, hK, fun {Ω E} _ _ D hExt {β h} hβ hh haspect hsize u hu => ?_⟩
  obtain ⟨v, hv, hc⟩ :=
    exists_poissonH2_continuous_representative hExt D.mesh.triangulation.isBounded u
  have ht : D.traceD (poissonH2ToH1 u) = 0 := hu
  have hagree := D.mesh.agreeOnSideVertices_of_trace D.interiorEdges D.essentialSides
    D.boundarySides
    (poissonH2ToH1 u) hv hc (continuousOn_const (c := (0 : ℝ))) (ht.symm ▸ Lp.coeFn_zero ℝ 2 _)
  refine ⟨D.mesh.q1Interp v, ?_, ?_⟩
  · have hzero : D.mesh.q1EssentialLift 0 = 0 := D.mesh.q1InterpLinear.map_zero
    have hm := D.mesh.q1Interp_mem_trial (D.mesh.triangulation.traceFamily D.interiorEdges)
      D.essentialSides hagree
    change D.mesh.q1Interp v - D.mesh.q1EssentialLift 0 ∈ D.free at hm
    simpa only [hzero, sub_zero] using hm
  · exact hinterp D.mesh.toPoissonRectanglePartition u v hv hc _
      (D.mesh.fn_q1Interp_on_cell v) β h hβ hh haspect
      (fun e => (D.mesh.size_le_meshSize e).trans hsize)

end

end ElmanSilvesterWathen.Chapter07
