/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.PlanarPolynomialStiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter10.RectangularQ2VelocityMass
import NumlibSurface.ElmanSilvesterWathen.Chapter11.CavityPCDSpectrum
import NumlibSurface.ElmanSilvesterWathen.Chapter11.RectangularTraceValues

/-!
# Physical conforming nodal velocity coefficients in the rectangular cavity

The homogeneous Q₂ velocity carrier has one Cartesian shape per interior
physical node and velocity component. In these coordinates the physical
velocity mass and its diagonal satisfy common bounds. On shape-regular
quasi-uniform families the velocity stiffness has a mesh-scaled bound in
both mass metrics.

## Deviations from the source

* **Sections 9.2.3 and 11.3** (reading). The nodal diagonal comparison is
  for homogeneous cavity velocities, using the exact physical cell masses.
-/

open Matrix MeasureTheory Module Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter11

open Chapter01 Chapter03 Chapter04 Chapter08 Chapter10

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "V" => FlowSpace 2
local notation "G₂" => PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
local macro "energy" ppSpace A:term:max ppSpace x:term:max : term =>
  `($x ⬝ᵥ ($A *ᵥ $x))

section Nodal

variable {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
local notation "G" => rectangularCavity L H
local notation "volG" => volume.restrict (G : Set V)

include hL hH in
private theorem cavityNodal_regularOpen : interior (closure (G : Set V)) = (G : Set V) := by
  have hc : Convex ℝ (G : Set V) :=
    ((convex_Ioo 0 L).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo 0 H).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hi := (rectangularCavity L H).isOpen.interior_eq
  have hn : (G : Set V).Nonempty := by
    refine ⟨planeVector (L / 2) (H / 2), ?_⟩
    change planeVector _ _ 0 ∈ Ioo 0 L ∧ planeVector _ _ 1 ∈ Ioo 0 H
    simp only [planeVector_zero_coord, planeVector_one_coord, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact (hc.interior_closure_eq_interior_of_nonempty_interior (hi.symm ▸ hn)).trans hi

include hL hH in
/-- The exterior sides of a whole-side fitted cavity mesh cover the closed
wall segments, including the corners. -/
theorem cavityQ2_dirichletSides_eq_frontier {I : Type*} [Fintype I]
    (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I) (R : PoissonRectangleSideRefinement M) :
    M.essentialSides (poissonRectangleDirichletSides M R) = frontier (G : Set V) := by
  rw [poissonRectangleDirichletSides_essential_eq_triangular,
    M.triangulation.frontier_eq_iUnion_boundaryEdges_of_regularOpen (cavityNodal_regularOpen hL hH)]
  rfl

include hL hH in
private theorem cavityNodal_eqOn_frontier_of_mem_zero {u : SobolevEuclidean 2 1 2 G}
    {f : V → ℝ} (hf : ContinuousOn f (closure (G : Set V))) (hu : fn u =ᵐ[volG] f)
    (hz : u ∈ SobolevEuclideanZero 2 1 2 G) :
    EqOn f 0 (frontier (G : Set V)) := by
  let fc : C(closure (G : Set V), ℝ) :=
    ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isClosed_closure fc
  have he : EqOn g f (closure (G : Set V)) := fun x hx =>
    congrArg (fun q : C(closure (G : Set V), ℝ) => q ⟨x, hx⟩) hg
  have hu' : fn u =ᵐ[volG] g := hu.trans <|
    (ae_restrict_mem ((G).isOpen.measurableSet)).mono fun _ hx => (he (subset_closure hx)).symm
  let tr := rectangularCavity_traceFamily hL hH
  have ht := tr.traceL_eq_zero_of_mem_zero (p := 2) ENNReal.ofNat_ne_top hz
  have hae : g =ᵐ[rectangularCavityArclength L H] 0 :=
    (tr.traceL_ae_eq 2 ENNReal.ofNat_ne_top u g hu' g.continuous.continuousOn).symm.trans
      ((Lp.eq_zero_iff_ae_eq_zero).mp ht)
  exact ((he.mono frontier_subset_closure).symm).trans
    (rectangularCavity_eqOn_frontier_of_ae_eq_zero hL hH g.continuous hae)

variable {I : Type*} [Finite I] (M : PoissonRectangleQ1Mesh (rectangularCavity L H) I)
  (R : PoissonRectangleSideRefinement M)

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

/-- The free Q₂ nodes are exactly the assembled physical nodes off the
cavity boundary. -/
abbrev CavityQ2FreeNode := {i : M.TensorNode G₂ // i.val ∉ frontier (G : Set V)}

omit [Finite I] in
/-- Every retained node lies in the open cavity. Boundary nodes are
the only assembled nodes excluded from the free numbering. -/
theorem cavityQ2FreeNode_mem_cavity (i : CavityQ2FreeNode M) : i.val.val ∈ (G : Set V) := by
  obtain ⟨⟨e, j⟩, hj⟩ := i.val.property
  have hcl : i.val.val ∈ closure (G : Set V) := hj ▸
    closure_mono (M.cell_le e) ((M.cells e).tensorNode_mem_closure_cell G₂ j)
  by_contra hi
  exact i.property ⟨hcl, fun hx => hi (interior_subset hx)⟩

/-- The finite index set of free physical velocity nodes. -/
@[instance_reducible]
def cavityQ2FreeNodeFintype : Fintype (CavityQ2FreeNode M) := by
  classical
  exact Fintype.ofFinite _

/-- The decidable equality used in the assembled free nodal matrices. -/
@[instance_reducible]
def cavityQ2FreeNodeDecidableEq : DecidableEq (CavityQ2FreeNode M) := Classical.decEq _

attribute [local instance] cavityQ2FreeNodeFintype cavityQ2FreeNodeDecidableEq

/-- The free scalar nodal numbering includes into the global tensor numbering. -/
def cavityQ2FreeNodes : CavityQ2FreeNode M ↪ M.TensorNode G₂ :=
  ⟨Subtype.val, Subtype.val_injective⟩

include hL hH R in
private theorem cavityQ2Interpolation_mem_zero_iff (a : M.TensorNode G₂ → ℝ) :
    (M.tensorNodalInterpolation G₂ a).val ∈ SobolevEuclideanZero 2 1 2 G ↔
      ∀ i : M.TensorNode G₂, i.val ∈ frontier (G : Set V) → a i = 0 := by
  constructor
  · intro hz
    obtain ⟨f, hc, hrep, he⟩ := M.tensorNodalInterpolation_hasRepresentative G₂ a
    have hb := cavityNodal_eqOn_frontier_of_mem_zero hL hH hc hrep hz
    intro i hi
    exact (he i).symm.trans (hb hi)
  · intro ha
    let := Fintype.ofFinite I
    let f : V → ℝ := M.tensorNodalData G₂ a
    have hz : EqOn f 0 (frontier (G : Set V)) := by
      intro x hx
      by_cases hnode : x ∈ M.tensorNodeSet G₂
      · exact (M.tensorNodalData_apply G₂ a ⟨x, hnode⟩).trans (ha ⟨x, hnode⟩ hx)
      · simp [f, PoissonRectangleQ1Mesh.tensorNodalData, hnode]
    have h := stokesRectangleQ2VelocityInterpolant_mem_zeroBoundary M R
      ((cavityQ2_dirichletSides_eq_frontier hL hH M R).symm.le) (fun _ => f) (fun _ => hz)
    exact (h 0).2

include hL hH R in
private theorem cavityQ2FreeScalar_mem_iff (u : SobolevEuclidean 2 1 2 G) :
    u ∈ rectangularQ2FreeScalarSpace M (cavityQ2FreeNodes M) ↔
      u ∈ M.tensorSpace G₂ ∧ u ∈ SobolevEuclideanZero 2 1 2 G := by
  classical
  let X := M.tensorSpace G₂
  let Y := rectangularQ2FreeScalarSpace M (cavityQ2FreeNodes M)
  let φ := M.tensorNodalBasis G₂
  have hCoords : φ.equivFun.symm = M.tensorNodalInterpolation G₂ := by
    change (M.tensorNodalBasis G₂).equivFun.symm = _
    rw [PoissonRectangleQ1Mesh.tensorNodalBasis, Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  constructor
  · have hSpan : Y ≤ X ⊓ SobolevEuclideanZero 2 1 2 G := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨(φ i.val).property, ?_⟩
      change (φ i.val).val ∈ SobolevEuclideanZero 2 1 2 G
      have hb : φ i.val = M.tensorNodalInterpolation G₂ (Pi.single i.val 1) := by
        change M.tensorNodalBasis G₂ i.val = _
        rw [PoissonRectangleQ1Mesh.tensorNodalBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
      rw [hb, cavityQ2Interpolation_mem_zero_iff hL hH M R]
      intro j hj
      apply Pi.single_eq_of_ne
      intro h
      exact i.property (by rwa [← h])
    exact fun h => hSpan h
  · rintro ⟨hu, hzero⟩
    let w : X := ⟨u, hu⟩
    let a := φ.equivFun w
    have hinterp : M.tensorNodalInterpolation G₂ a = w := by
      rw [← hCoords, LinearEquiv.symm_apply_apply]
    have ha := (cavityQ2Interpolation_mem_zero_iff hL hH M R a).mp
      (hinterp.symm ▸ hzero)
    have hsum : (∑ i, a i • (φ i : SobolevEuclidean 2 1 2 G)) = u := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg X.subtype (φ.sum_equivFun w)
    change u ∈ Y
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val ∈ frontier (G : Set V)
    · rw [ha i hi, zero_smul]
      exact Y.zero_mem
    · exact Y.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

include hL hH R in
/-- The two component spans of the retained scalar nodal shapes are the
entire homogeneous Q₂ cavity velocity space. -/
theorem cavityQ2ComponentSpace_eq_velocity :
    unsteadyComponentVelocitySpace G (rectangularQ2FreeScalarSpace M (cavityQ2FreeNodes M)) =
      stokesRectangleQ2VelocitySpace M := by
  ext u
  change (∀ j, u j ∈ rectangularQ2FreeScalarSpace M (cavityQ2FreeNodes M)) ↔
    (∀ j, u j ∈ M.tensorSpace G₂ ∧ u j ∈ SobolevEuclideanZero 2 1 2 G)
  simp only [cavityQ2FreeScalar_mem_iff hL hH M R]

/-- The homogeneous cavity coordinates consist of one physical interior
nodal shape in each velocity direction. -/
def cavityQ2NodalVelocityBasis :
    Basis (CavityQ2FreeNode M × Fin 2) ℝ (stokesRectangleQ2VelocitySpace M) :=
  (unsteadyComponentVelocityBasis G
    (rectangularQ2FreeScalarBasis M (cavityQ2FreeNodes M))).map
      (LinearEquiv.ofEq _ _ (cavityQ2ComponentSpace_eq_velocity hL hH M R))

/-- The basis value has the actual scalar nodal shape in just its selected component. -/
theorem cavityQ2NodalVelocityBasis_apply (i : CavityQ2FreeNode M) (a : Fin 2) :
    (cavityQ2NodalVelocityBasis hL hH M R (i, a) : StokesVelocity G) =
      PiLp.single 2 a (M.tensorNodalBasis G₂ i.val : SobolevEuclidean 2 1 2 G) := by
  change (unsteadyComponentVelocityBasis G
    (rectangularQ2FreeScalarBasis M (cavityQ2FreeNodes M)) (i, a) : StokesVelocity G) = _
  rw [unsteadyComponentVelocityBasis_apply, rectangularQ2FreeScalarBasis_apply]
  rfl

/-- The physical velocity mass in the actual nodal coordinates lies between
one quarter and twenty-five sixteenths of its diagonal, on every fitted cavity mesh. -/
theorem cavityQ2NodalVelocityMass_diagonalBounds :
    MassDiagonalBounds (1 / 4) (25 / 16)
      (unsteadyVelocityMass G (cavityQ2NodalVelocityBasis hL hH M R)) :=
  rectangularQ2VelocityMass_diagonalBounds M (cavityQ2FreeNodes M)

/-- The physical nodal mass consists of two copies of the principal
scalar mass on the free nodes. -/
theorem cavityQ2NodalVelocityMass_eq_blockDiagonal :
    unsteadyVelocityMass G (cavityQ2NodalVelocityBasis hL hH M R) =
      blockDiagonal (fun _ : Fin 2 =>
        (poissonMassMatrix (M.tensorNodalBasis G₂)).submatrix
          (cavityQ2FreeNodes M) (cavityQ2FreeNodes M)) :=
  rectangularQ2VelocityMass_eq_blockDiagonal M (cavityQ2FreeNodes M)

include hL hH in
/-- The longest physical cell edge is bounded by the longest cavity wall. -/
theorem cavityQ2_meshSize_le {J : Type*} [Fintype J] [Nonempty J]
    (N : PoissonRectangleQ1Mesh (rectangularCavity L H) J) :
    N.meshSize ≤ max L H := by
  unfold PoissonRectangleQ1Mesh.meshSize
  rw [Finset.sup'_le_iff]
  intro e _
  let K := N.cells e
  let a : V := WithLp.toLp 2 K.coordLower
  let b : V := WithLp.toLp 2 K.coordUpper
  have ha : a ∈ closure (K.cell : Set V) :=
    (K.mem_closure_cell_iff_coords a).mpr fun i => ⟨le_rfl, (K.coordLower_lt_upper i).le⟩
  have hb : b ∈ closure (K.cell : Set V) :=
    (K.mem_closure_cell_iff_coords b).mpr fun i => ⟨(K.coordLower_lt_upper i).le, le_rfl⟩
  have haG := closure_mono (N.cell_le e) ha
  have hbG := closure_mono (N.cell_le e) hb
  rw [closure_rectangularCavity hL hH] at haG hbG
  change a 0 ∈ Icc 0 L ∧ a 1 ∈ Icc 0 H at haG
  change b 0 ∈ Icc 0 L ∧ b 1 ∈ Icc 0 H at hbG
  have hlo₀ := haG.1.1
  have hlo₁ := haG.2.1
  have hhi₀ := hbG.1.2
  have hhi₁ := hbG.2.2
  have hw : K.width ≤ L := by
    change 0 ≤ K.center 0 - K.width / 2 at hlo₀
    change K.center 0 + K.width / 2 ≤ L at hhi₀
    linarith
  have hh : K.height ≤ H := by
    change 0 ≤ K.center 1 - K.height / 2 at hlo₁
    change K.center 1 + K.height / 2 ≤ H at hhi₁
    linarith
  exact max_le_max hw hh

set_option maxHeartbeats 1800000 in
-- Identify the physical vector energy using its two scalar components.
/-- On shape-regular quasi-uniform cavity meshes the physical stiffness is
bounded by $(C/h)^2$ times the velocity mass and by $(25/16)(C/h)^2$
times its diagonal in the actual nodal coefficients. The same $C$ works
over the entire family. -/
theorem cavityQ2NodalVelocity_inverse_family
    {J : Type*} {K : J → Type*} [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)]
    (N : ∀ j, PoissonRectangleQ1Mesh (rectangularCavity L H) (K j))
    (S : ∀ j, PoissonRectangleSideRefinement (N j))
    (hshape : definition_1_18 (fun j => (N j).cells)) {δ : ℝ} (hδ : 0 < δ)
    (hquasi : ∀ j i, δ * (N j).meshSize ≤ ((N j).cells i).size) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j (x : CavityQ2FreeNode (N j) × Fin 2 → ℝ),
      let φ := cavityQ2NodalVelocityBasis hL hH (N j) (S j)
      let A := mixedStokesStiffness G φ
      let Q := unsteadyVelocityMass G φ
      let a := (C / (N j).meshSize) ^ 2
      energy A x ≤ a * energy Q x ∧
        energy A x ≤ ((25 / 16) * a) * energy (diagonal Q.diag) x := by
  obtain ⟨C, hC, hinv⟩ := poissonQk_inverse_family G₂ N hshape hδ hquasi
  refine ⟨C, hC, fun j x => ?_⟩
  intro φ A Q a
  let u := φ.equivFun.symm x
  have hA : energy A x = stokesVelocityForm G u u :=
    boussinesq_basis_form_pair φ (stokesVelocityForm G) x x
  have hbound : energy A x ≤ a * energy Q x := by
    rw [hA, stokesVelocityForm_apply, unsteadyVelocityMass_quadratic, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Elliptic.dirichletForm_self_eq_gradNorm_sq]
    exact hinv j ⟨(u : StokesVelocity G) i, (u.property i).1⟩
  have hQ := (cavityQ2NodalVelocityMass_diagonalBounds hL hH (N j) (S j) x).2
  refine ⟨hbound, hbound.trans ?_⟩
  calc
    a * energy Q x ≤ a * ((25 / 16) * energy (diagonal Q.diag) x) :=
      mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
    _ = _ := by ring

end Nodal

end

end ElmanSilvesterWathen.Chapter11
