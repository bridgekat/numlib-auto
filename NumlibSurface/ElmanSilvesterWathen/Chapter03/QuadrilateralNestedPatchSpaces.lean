/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralMacroelementPatchAssembly

/-! # Restriction and zero extension on matched fitted quadrilateral patches -/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 Chapter08 ContinuousLinearMap Filter MeasureTheory Set
  SobolevMultiIndex TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" D "]" => SobolevEuclidean 2 1 2 D
local notation "H₀[" D "]" => SobolevEuclideanZero 2 1 2 D
local notation "m[" D "]" => (volume.restrict (D : Set V))

/-- A patch is a fitted quadrilateral mesh whose physical cells are matched to
ambient fine cells with the same ordered charts. -/
structure StokesQuadrilateralPatchEmbedding {Ω U : Opens V} {I J : Type*}
    (M : PoissonConvexQuadrilateralMesh Ω I) (P : PoissonConvexQuadrilateralMesh U J) where
  domain_le : U ≤ Ω
  fine : J ↪ I
  vertex_eq : ∀ j, M.vertex (fine j) = P.vertex j

variable {Ω U : Opens V} {I J : Type*} [Finite I] [Finite J]
  {M : PoissonConvexQuadrilateralMesh Ω I} {P : PoissonConvexQuadrilateralMesh U J}
  (E : StokesQuadrilateralPatchEmbedding M P)

private theorem coords_congr {v w : Fin 4 → V}
    (hv : IsCyclicStrictConvexQuadrilateral v) (hw : IsCyclicStrictConvexQuadrilateral w)
    (h : v = w) : quadrilateralReferenceCoords hv = quadrilateralReferenceCoords hw := by
  subst w
  rfl

private theorem global_cell_eq (j : J) :
    M.partition.cell (E.fine j) = P.partition.cell j := by
  change quadrilateralOpenCell (M.vertex (E.fine j)) = quadrilateralOpenCell (P.vertex j)
  rw [E.vertex_eq]

private theorem off_cell_disjoint (i : I) (hi : i ∉ range E.fine) :
    Disjoint (M.partition.cell i : Set V) (U : Set V) := by
  refine Set.disjoint_left.mpr fun x hx hU => ?_
  have hc : x ∈ closure (U : Set V) := subset_closure hU
  rw [P.partition.closure_eq] at hc
  obtain ⟨j, hj⟩ := mem_iUnion.mp hc
  have hne : i ≠ E.fine j := fun he => hi ⟨j, he.symm⟩
  have hd := (M.partition.cell_disjoint hne).closure_right (M.partition.cell i).isOpen
  rw [global_cell_eq E j] at hd
  exact Set.disjoint_left.mp hd hx hj

private theorem volume_eq_sum {D : Opens V} {K : Type*} [Finite K]
    (Q : PoissonConvexQuadrilateralMesh D K) :
    m[D] = Measure.sum (fun k => m[Q.partition.cell k]) := by
  rw [← Measure.restrict_congr_set Q.partition.iUnion_cell_ae_eq]
  exact Measure.restrict_iUnion Q.partition.cell_disjoint
    (fun k => (Q.partition.cell k).isOpen.measurableSet)

/-- The patch volume integral is the exact sum of the corresponding physical
ambient cell integrals. -/
theorem StokesQuadrilateralPatchEmbedding.integral_eq_sum_fine {f : V → ℝ}
    (hf : Integrable f m[Ω]) :
    letI := Fintype.ofFinite J
    ∫ x in (U : Set V), f x = ∑ j : J, ∫ x in (M.partition.cell (E.fine j) : Set V), f x := by
  classical
  let := Fintype.ofFinite J
  rw [volume_eq_sum P, integral_sum_measure, tsum_fintype]
  · simp_rw [global_cell_eq E]
  · rw [← volume_eq_sum P]
    exact hf.mono_measure (Measure.restrict_mono E.domain_le le_rfl)

/-- Exact fine-cell conservation of weak divergence implies conservation on
the fitted macroelement, using the same physical velocity fields. -/
theorem StokesQuadrilateralPatchEmbedding.integratedDivergence_eq
    [IsFiniteMeasure m[Ω]] (v w : StokesVelocity Ω)
    (h : ∀ j : J, (∫ x in (M.partition.cell (E.fine j) : Set V), stokesDivergence Ω v x) =
      ∫ x in (M.partition.cell (E.fine j) : Set V), stokesDivergence Ω w x) :
    (∫ x in (U : Set V), stokesDivergence Ω v x) =
      ∫ x in (U : Set V), stokesDivergence Ω w x := by
  rw [E.integral_eq_sum_fine ((Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)),
    E.integral_eq_sum_fine ((Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
  exact Finset.sum_congr rfl fun j _ => h j

include E in
private theorem interpolate_match {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (hrev : ∀ b, G.axis b.rev = -G.axis b) (j : J) (u w : V → ℝ)
    (hdata : ∀ r, u (P.node G j r) = w (P.node G j r)) :
    EqOn ((M.assembly G hrev).interpolate u) ((P.assembly G hrev).interpolate w)
      (quadrilateralCell (P.vertex j)) := by
  intro x hx
  have hM : x ∈ quadrilateralCell (M.vertex (E.fine j)) := by
    rw [E.vertex_eq]; exact hx
  rw [M.referenceInterpolate_on_cell G hrev (E.fine j) u hM,
    P.referenceInterpolate_on_cell G hrev j w hx]
  simp only [Function.comp_apply, PoissonConvexQuadrilateralMesh.referenceInterpolate,
    poissonReferenceTensor, nodalInterp_apply,
    coords_congr (M.strictConvex (E.fine j)) (P.strictConvex j) (E.vertex_eq j), E.vertex_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ • u (P.node G j r) = _ • w (P.node G j r)
  rw [hdata r]

include E in
/-- Matched physical cells restrict the global tensor interpolant to the patch
interpolant with the same nodal data. -/
theorem StokesQuadrilateralPatchEmbedding.interpolate_ae_restrict {k : ℕ}
    (G : PoissonRectangleNodalGrid k) (hrev : ∀ b, G.axis b.rev = -G.axis b)
    (u : V → ℝ) :
    (M.assembly G hrev).interpolate u =ᵐ[m[U]] (P.assembly G hrev).interpolate u := by
  rw [volume_eq_sum P]
  refine Measure.ae_sum_iff.mpr fun j => ?_
  filter_upwards [ae_restrict_mem (P.partition.cell j).isOpen.measurableSet] with x hx
  exact interpolate_match E G hrev j u u (fun _ => rfl) (interior_subset hx)

include E in
private theorem interpolate_indicator {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (hrev : ∀ b, G.axis b.rev = -G.axis b) (u : V → ℝ)
    (hu : EqOn u 0 (frontier (U : Set V))) :
    (M.assembly G hrev).interpolate ((U : Set V).indicator u) =ᵐ[m[Ω]]
      (U : Set V).indicator ((P.assembly G hrev).interpolate u) := by
  rw [volume_eq_sum M]
  refine Measure.ae_sum_iff.mpr fun i => ?_
  filter_upwards [ae_restrict_mem (M.partition.cell i).isOpen.measurableSet] with x hx
  by_cases hi : i ∈ range E.fine
  · obtain ⟨j, rfl⟩ := hi
    have hcell : x ∈ (P.partition.cell j : Set V) := by
      rwa [← global_cell_eq E j]
    rw [indicator_of_mem (P.partition.cell_le j hcell)]
    apply interpolate_match E G hrev j _ _ ?_ (interior_subset hcell)
    intro r
    by_cases hr : P.node G j r ∈ (U : Set V)
    · exact indicator_of_mem hr _
    · have hf : P.node G j r ∈ frontier (U : Set V) := by
        rw [frontier, U.isOpen.interior_eq]
        exact ⟨closure_mono (P.partition.cell_le j) ((P.assembly G hrev).node_mem j r), hr⟩
      rw [indicator_of_notMem hr, hu hf]
      rfl
  · have hd := off_cell_disjoint E i hi
    rw [indicator_of_notMem (fun h => Set.disjoint_left.mp hd hx h)]
    rw [(M.assembly G hrev).interpolate_eqOn _ i (subset_closure hx), nodalInterp_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hn : M.node G i r ∉ (U : Set V) := fun h =>
      Set.disjoint_left.mp (hd.closure_left U.isOpen) ((M.assembly G hrev).node_mem i r) h
    change _ • (U : Set V).indicator u (M.node G i r) = 0
    rw [indicator_of_notMem hn, smul_zero]

/-- On matched fitted tensor cells, zero extension of the local homogeneous
finite-element function belongs to the assembled ambient homogeneous space. -/
theorem StokesQuadrilateralPatchEmbedding.extendZeroWithin_mem {k : ℕ}
    (G : PoissonRectangleNodalGrid k) (hrev : ∀ b, G.axis b.rev = -G.axis b)
    (u : H₀[U]) (hu : u ∈ (P.assembly G hrev).space (by decide)) :
    SobolevEuclideanZero.extendZeroWithin ENNReal.ofNat_ne_top E.domain_le u ∈
      (M.assembly G hrev).space (by decide) := by
  obtain ⟨a, rfl⟩ := hu
  let g := (P.assembly G hrev).freeData a
  let w : V → ℝ := (U : Set V).indicator g
  have hw : EqOn w 0 (frontier (Ω : Set V)) := by
    intro x hx
    have hn : x ∉ (U : Set V) := fun h =>
      Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen) hx (E.domain_le h)
    exact indicator_of_notMem hn _
  have hg : EqOn g 0 (frontier (U : Set V)) := by
    intro x hx
    exact (P.assembly G hrev).freeData_eqOn_zero a (fun hm => hm.2 hx)
  obtain ⟨v, hv⟩ := (M.assembly G hrev).interpolate_exists_mem_space (by decide) w hw
  have he := (P.assembly G hrev).freeExpansion_ae_eq (by decide) a
  have he' : (U : Set V).indicator
      (fn ((P.assembly G hrev).freeExpansion (by decide) a).val) =ᵐ[m[Ω]]
        (U : Set V).indicator ((P.assembly G hrev).interpolate g) := by
    apply (ae_eq_restrict_iff_indicator_ae_eq U.isOpen.measurableSet).mp
    rwa [Measure.restrict_restrict_of_subset E.domain_le]
  have hz := (SobolevEuclideanZero.fn_extendZeroWithin ENNReal.ofNat_ne_top E.domain_le
    ((P.assembly G hrev).freeExpansion (by decide) a)).trans
      (he'.trans ((interpolate_indicator E G hrev g hg).symm.trans hv.symm))
  have hEq : SobolevEuclideanZero.extendZeroWithin ENNReal.ofNat_ne_top E.domain_le
      ((P.assembly G hrev).freeExpansion (by decide) a) = v.val :=
    Subtype.ext (ext_of_fn_ae_eq hz)
  exact hEq.symm ▸ v.property

open PoissonRectangleNodalGrid

/-- The actual physical volume pressure of the mapped quadrilateral Q₁ interpolant. -/
def stokesQuadrilateralPressureOfData (M : PoissonConvexQuadrilateralMesh Ω I) :
    (V → ℝ) →ₗ[ℝ] StokesPressure Ω :=
  (fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 Ω volume).toLinearMap.comp
    (M.q1Assembly.sobolevInterpolate (by decide) 2)

/-- The conforming mapped Q₁ pressure range in the physical volume space. -/
def stokesQuadrilateralQ1PressureSpace (M : PoissonConvexQuadrilateralMesh Ω I) :
    Submodule ℝ (StokesPressure Ω) := LinearMap.range (stokesQuadrilateralPressureOfData M)

/-- Physical Q₁ pressure restricts to the actual Q₁ pressure space of every
matched fitted subpatch. -/
theorem StokesQuadrilateralPatchEmbedding.restrict_pressure_mem (p : StokesPressure Ω)
    (hp : p ∈ stokesQuadrilateralQ1PressureSpace M) :
    Lp.monoMeasureL (Measure.restrict_mono E.domain_le le_rfl) p ∈
      stokesQuadrilateralQ1PressureSpace P := by
  obtain ⟨f, rfl⟩ := hp
  refine ⟨f, ?_⟩
  apply Lp.ext
  refine (P.q1Assembly.fn_sobolevInterpolate (by decide) 2 f).trans ?_
  refine (E.interpolate_ae_restrict (evenlySpaced (k := 1) (by decide))
    (evenlySpaced_axis_rev (by decide)) f).symm.trans ?_
  exact ((M.q1Assembly.fn_sobolevInterpolate (by decide) 2 f).filter_mono
    (ae_mono (Measure.restrict_mono E.domain_le le_rfl))).symm.trans
    (Lp.coeFn_monoMeasureL (Measure.restrict_mono E.domain_le le_rfl)
      (stokesQuadrilateralPressureOfData M f)).symm

/-- The physical enclosed quadrilateral velocity space is assembled from the
free Q₂ nodal expansions in each component. -/
def stokesQuadrilateralQ2VelocitySpace (M : PoissonConvexQuadrilateralMesh Ω I) :
    Submodule ℝ (StokesVelocity Ω) where
  carrier := {v | ∀ a, v a ∈ (M.q2Assembly.space (by decide)).map (H₀[Ω]).subtype}
  zero_mem' a := (Submodule.map _ _).zero_mem
  add_mem' hu hv a := (Submodule.map _ _).add_mem (hu a) (hv a)
  smul_mem' c v hv a := (Submodule.map _ _).smul_mem c (hv a)

/-- The actual patch Q₂ homogeneous velocities extend into the actual ambient
Q₂ velocity space when the fitted charts match. -/
theorem StokesQuadrilateralPatchEmbedding.stokesZeroExtension_mem
    (v : stokesZeroBoundaryVelocity U) (hv : v.val ∈ stokesQuadrilateralQ2VelocitySpace P) :
    (stokesZeroExtension E.domain_le v : StokesVelocity Ω) ∈
      stokesQuadrilateralQ2VelocitySpace M := by
  intro a
  let u : H₀[U] := ⟨v.val a, v.property a⟩
  have hu : u ∈ P.q2Assembly.space (by decide) := by
    obtain ⟨w, hw, hx⟩ := hv a
    exact (show w = u from Subtype.ext hx) ▸ hw
  have hz := E.extendZeroWithin_mem (evenlySpaced (k := 2) (by decide))
    (evenlySpaced_axis_rev (by decide)) u hu
  exact ⟨_, hz, rfl⟩


section Basis

variable {ι κ : Type*}
  {labels : J → (Fin 2 → Fin 2) → ι}
  {adjacent : J → κ → (Fin 2 → Fin 3) → Prop}
  (B : StokesQuadrilateralMacroelementBasis labels adjacent P)

/-- A complete labeling of the patch's Q₁ vertices includes the entire
physical Q₁ pressure range. -/
theorem stokesQuadrilateralQ1PressureSpace_le_basis :
    stokesQuadrilateralQ1PressureSpace P ≤ B.pressureSpace := by
  intro p hp
  obtain ⟨f, rfl⟩ := hp
  let A := P.q1Assembly
  let : Fintype A.nodes := Fintype.ofFinite _
  let e := Pi.basisFun ℝ A.nodes
  let u : A.nodes → ℝ := fun z => f z
  let L := (stokesQuadrilateralPressureOfData P).comp A.nodeData
  have he : stokesQuadrilateralPressureOfData P f = L u := by
    change _ = stokesQuadrilateralPressureOfData P (A.nodeData u)
    exact congrArg (fun z : H[U] =>
      fnL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 U volume z)
      (A.sobolevInterpolate_eq_of_node_eq (by decide) 2
        (fun x hx => (A.nodeData_at u ⟨x, hx⟩).symm))
  rw [he, ← e.sum_equivFun u, map_sum]
  refine Submodule.sum_mem _ fun z _ => ?_
  rw [map_smul]
  apply Submodule.smul_mem
  have hz : L (e z) = stokesQuadrilateralQ1NodalPressure P z := rfl
  rw [hz, ← B.pressureNode.apply_symm_apply z, ← B.pressureBasis_eq]
  exact (B.pressureBasis (B.pressureNode.symm z)).property

private theorem q2Hat_mem_free (z : P.q2Assembly.nodes)
    (hz : (z : V) ∈ (U : Set V)) :
    stokesQuadrilateralQ2NodalVelocity P z ∈
      (P.q2Assembly.space (by decide)).map (H₀[U]).subtype := by
  classical
  let A := P.q2Assembly
  have hn : (z : V) ∉ frontier (U : Set V) := fun hf =>
    Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr U.isOpen) hf hz
  let zf : A.freeNodes := ⟨z, z.property, hn⟩
  refine ⟨(A.basis (by decide) zf).val, (A.basis (by decide) zf).property, ?_⟩
  symm
  change A.sobolevInterpolate (by decide) 2 (A.nodeData (Pi.basisFun ℝ A.nodes z)) =
    (A.basis (by decide) zf).val.val
  rw [A.basis_apply, ← A.sobolevInterpolate_freeData]
  apply A.sobolevInterpolate_eq_of_node_eq
  intro x hx
  let xn : A.nodes := ⟨x, hx⟩
  rw [show x = (xn : V) from rfl, A.nodeData_at, Pi.basisFun_apply]
  by_cases hf : x ∈ A.freeNodes
  · let xf : A.freeNodes := ⟨x, hf⟩
    have he : xn = z ↔ xf = zf := by simp only [Subtype.ext_iff]; rfl
    rw [show (xn : V) = (xf : V) from rfl, A.freeData_at]
    by_cases hh : xn = z
    · rw [hh, he.mp hh, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hh, Pi.single_eq_of_ne (mt he.mpr hh)]
  · have hne : xn ≠ z := by
      intro hh
      have he : x = (zf : V) := congrArg (fun w : A.nodes => (w : V)) hh
      exact hf (he.symm ▸ zf.property)
    rw [A.freeData_eqOn_zero _ hf, Pi.single_eq_of_ne hne]
    rfl

/-- Actual selected velocity hats at interior nodes lie in the assembled
homogeneous Q₂ space of the patch. -/
theorem stokesQuadrilateralVelocityBasis_le_Q2 [Finite κ]
    (hinside : ∀ k, (B.velocityNode k : V) ∈ (U : Set V)) :
    B.velocitySpace ≤ stokesQuadrilateralQ2VelocitySpace P := by
  let : Fintype κ := Fintype.ofFinite _
  intro v hv
  let u : B.velocitySpace := ⟨v, hv⟩
  have hs := congrArg (fun w : B.velocitySpace => (w : StokesVelocity U))
    (B.velocityBasis.sum_equivFun u)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
  have hu : (u : StokesVelocity U) = v := rfl
  rw [← hu, ← hs]
  refine Submodule.sum_mem _ fun ⟨i, k⟩ _ => ?_
  refine Submodule.smul_mem _ _ ?_
  rw [B.velocityBasis_eq]
  intro a
  by_cases ha : a = i
  · subst a
    rw [PiLp.single_eq_same]
    exact q2Hat_mem_free (B.velocityNode k) (hinside k)
  · rw [PiLp.single_eq_of_ne 2 ha]
    exact Submodule.zero_mem _

end Basis

end
end ElmanSilvesterWathen.Chapter03
