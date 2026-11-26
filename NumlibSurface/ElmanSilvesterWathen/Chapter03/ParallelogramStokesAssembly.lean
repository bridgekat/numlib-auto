/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.FiniteElement.AffineNodalSobolev
import NumlibSurface.ElmanSilvesterWathen.Chapter01.ParallelogramError
import NumlibSurface.ElmanSilvesterWathen.Chapter01.QuadrilateralNodalAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesMappedBases

/-!
# Conforming Stokes assembly on fitted parallelogram meshes

The conforming mapped nodal functions give the physical pressure and velocity
carriers. The weak partial derivatives restrict to derivatives through the
inverse affine chart. This gives the exact tensor Gauss element matrices and
their scatter sums in (3.41)–(3.42) and (3.155) of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Matrix MeasureTheory MvPolynomial
  Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" Ω "]" => SobolevEuclidean 2 1 2 Ω
local notation "q₁" => quadrilateralTensorPolynomial q1Axis
local notation "q₂" => quadrilateralTensorPolynomial q2Axis

section Nodal

variable {Ω : Opens V} {I S J : Type*} [Finite I] [Finite S] [Fintype J]
  {P : AffineCellPartition Ω I S} (E : AffineNodalAssembly P J)

private def quadNodalSobolev (z : E.nodes) : H[Ω] :=
  E.sobolevInterpolate (by decide) 2 (E.nodeData (Pi.basisFun ℝ E.nodes z))

private theorem quadNodalSobolev_ae (z : E.nodes) :
    fn (quadNodalSobolev E z) =ᵐ[volume.restrict (Ω : Set V)] (E.physicalBasis z).val :=
  E.fn_sobolevInterpolate (by decide) 2 _

private theorem quadNodalSobolev_off_cell (i : I) (z : E.nodes)
    (hz : z ∉ range (E.nodeIndex i)) :
    fn (quadNodalSobolev E z) =ᵐ[volume.restrict (P.cell i : Set V)] 0 := by
  have hle : volume.restrict (P.cell i : Set V) ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (P.cell_le i) le_rfl
  refine Filter.EventuallyEq.trans (ae_mono hle (quadNodalSobolev_ae E z)) ?_
  exact (ae_restrict_mem (P.cell i).isOpen.measurableSet).mono fun x hx =>
    E.physicalBasis_eqOn_zero i z hz (subset_closure hx)

end Nodal

variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "K[" e "]" => (M.partition.cell e : Set V)
local notation "μ[" e "]" => volume.restrict K[e]
local notation "Vtx" => M.vertex

/-- The fitted parallelogram volume partition used to assemble Stokes terms. -/
def stokesParallelogramPartition : StokesElementPartition Ω I where
  cell := M.partition.cell
  cell_le := M.partition.cell_le
  cover := M.partition.iUnion_cell_ae_eq
  disjoint := M.partition.cell_disjoint.aedisjoint

/-- The physical volume pressure associated to a conforming mapped $Q_1$ node. -/
def stokesParallelogramQ1NodalPressure (z : M.q1Assembly.nodes) : StokesPressure Ω :=
  weakDeriv (quadNodalSobolev M.q1Assembly z) 0

/-- The physical scalar Sobolev function for each conforming mapped $Q_2$ velocity node. -/
def stokesParallelogramQ2NodalVelocity (z : M.q2Assembly.nodes) : H[Ω] :=
  quadNodalSobolev M.q2Assembly z

omit [Finite I] in
private theorem chartJacobian_ne_zero (e : I) :
    (quadrilateralJacobian (Vtx e) 0).det ≠ 0 :=
  quadrilateralJacobian_det_ne_zero_of_convex_vertices (M.strictConvex e) 0
    (fun _ => by norm_num)

omit [Finite I] in
private theorem chartAffineCoords (e : I) (hpar : Vtx e 0 + Vtx e 2 = Vtx e 1 + Vtx e 3)
    (x : V) :
    quadrilateralAffineReferenceCoords (Vtx e) x =
      (parallelogramLinearPart (M.strictConvex e)).symm
        (x - quadrilateralElementMap (Vtx e) 0) := by
  let L := parallelogramLinearPart (M.strictConvex e)
  let c := quadrilateralElementMap (Vtx e) 0
  let y := L.symm (x - c)
  have hx : quadrilateralElementMap (Vtx e) y = x := by
    rw [← parallelogramLinearPart_add_center (M.strictConvex e) hpar]
    simp [y, L, c]
  change quadrilateralAffineReferenceCoords (Vtx e) x = y
  rw [← hx]
  exact quadrilateralAffineReferenceCoords_leftInverse (Vtx e) hpar (chartJacobian_ne_zero M e) y

omit [Finite I] in
private theorem chartGeomCoords_eq_affine (e : I)
    (hpar : Vtx e 0 + Vtx e 2 = Vtx e 1 + Vtx e 3) :
    EqOn (quadrilateralReferenceCoords (M.strictConvex e))
      (quadrilateralAffineReferenceCoords (Vtx e)) (quadrilateralCell (Vtx e)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (quadrilateralReferenceCoords_leftInvOn (M.strictConvex e) hx).trans
    (quadrilateralAffineReferenceCoords_leftInverse (Vtx e) hpar
      (chartJacobian_ne_zero M e) x).symm

omit [Finite I] in
private theorem shape_eq_affine {k : ℕ} (G : PoissonRectangleNodalGrid k) (e : I)
    (hpar : Vtx e 0 + Vtx e 2 = Vtx e 1 + Vtx e 3) (j : Fin 2 → Fin (k + 1)) :
    EqOn (M.shape G e j)
      (quadrilateralAffineMappedPolynomial (Vtx e) (quadrilateralTensorPolynomial G.axis j))
      (quadrilateralCell (Vtx e)) := by
  intro x hx
  rw [M.shape_apply_of_mem_cell G e j hx, chartGeomCoords_eq_affine M e hpar hx,
    quadrilateralAffineMappedPolynomial, Function.comp_apply, evalBasis_basisFun,
    eval_quadrilateralTensorPolynomial]

private theorem nodalSobolev_on_cell {k : ℕ} (G : PoissonRectangleNodalGrid k)
    (hrev : ∀ i, G.axis i.rev = -G.axis i) (e : I)
    (hpar : Vtx e 0 + Vtx e 2 = Vtx e 1 + Vtx e 3) (j : Fin 2 → Fin (k + 1)) :
    fn (quadNodalSobolev (M.assembly G hrev) ((M.assembly G hrev).nodeIndex e j)) =ᵐ[μ[e]]
      quadrilateralAffineMappedPolynomial (Vtx e) (quadrilateralTensorPolynomial G.axis j) := by
  let E := M.assembly G hrev
  have hle : μ[e] ≤ volume.restrict (Ω : Set V) :=
    Measure.restrict_mono (M.partition.cell_le e) le_rfl
  refine Filter.EventuallyEq.trans (ae_mono hle (quadNodalSobolev_ae E (E.nodeIndex e j))) ?_
  refine (ae_restrict_mem (M.partition.cell e).isOpen.measurableSet).mono fun x hx => ?_
  have he : x ∈ closure K[e] := subset_closure hx
  have hc : x ∈ quadrilateralCell (Vtx e) := closure_quadrilateralOpenCell (M.strictConvex e) ▸ he
  exact (E.physicalBasis_eqOn_shape e j he).trans (shape_eq_affine M G e hpar j hc)

variable (hpar : ∀ e : I, M.vertex e 0 + M.vertex e 2 = M.vertex e 1 + M.vertex e 3)

local notation "PNode" => M.q1Assembly.nodeIndex
local notation "VNode" => M.q2Assembly.nodeIndex
local notation "ψ" => stokesParallelogramQ1NodalPressure M
local notation "φ" => stokesParallelogramQ2NodalVelocity M
local notation "S" => stokesParallelogramPartition M
local notation "Q₁[" e "," i "]" => quadrilateralAffineMappedPolynomial (Vtx e) (q₁ i)
local notation "Q₂[" e "," j "]" => quadrilateralAffineMappedPolynomial (Vtx e) (q₂ j)

include hpar in
/-- On an incident cell a global conforming pressure hat is the affine
pullback of the corresponding bilinear reference shape. -/
theorem stokesParallelogramQ1NodalPressure_onCell (e : I) (i : Fin 2 → Fin 2) :
    (ψ (PNode e i) : V → ℝ) =ᵐ[μ[e]] Q₁[e,i] := by
  let G := PoissonRectangleNodalGrid.evenlySpaced (k := 1) (by decide)
  let E := M.assembly G (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide))
  change fn (quadNodalSobolev E (E.nodeIndex e i)) =ᵐ[μ[e]] Q₁[e,i]
  simpa only [G, PoissonRectangleNodalGrid.evenlySpaced_one_axis] using
    nodalSobolev_on_cell M G (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide))
      e (hpar e) i

include hpar in
/-- On an incident cell a global conforming velocity hat is the affine
pullback of the corresponding biquadratic reference shape. -/
theorem stokesParallelogramQ2NodalVelocity_onCell (e : I) (j : Fin 2 → Fin 3) :
    fn (φ (VNode e j)) =ᵐ[μ[e]] Q₂[e,j] := by
  let G := PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)
  let E := M.assembly G (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide))
  change fn (quadNodalSobolev E (E.nodeIndex e j)) =ᵐ[μ[e]] Q₂[e,j]
  simpa only [G, PoissonRectangleNodalGrid.evenlySpaced_two_axis] using
    nodalSobolev_on_cell M G (PoissonRectangleNodalGrid.evenlySpaced_axis_rev (by decide))
      e (hpar e) j

include hpar in
/-- The physical weak velocity derivative is the affine-mapped polynomial
derivative on each incident cell. -/
theorem stokesParallelogramQ2NodalVelocity_weakDeriv_onCell
    (e : I) (a : Fin 2) (j : Fin 2 → Fin 3) :
    (weakDeriv (φ (VNode e j)) (MultiIndexLE.single a) : V → ℝ) =ᵐ[μ[e]]
      fun x => fderiv ℝ Q₂[e,j] x (EuclideanSpace.single a 1) := by
  apply (stokesParallelogramPartition M).weakDeriv_eq_fderiv e
  · have h : Q₂[e,j] = fun x =>
        TensorLagrange.shape q2Axis j
          (fun i => (parallelogramLinearPart (M.strictConvex e)).symm
            (x - quadrilateralElementMap (Vtx e) 0) i) := by
      funext x
      rw [quadrilateralAffineMappedPolynomial, Function.comp_apply, evalBasis_basisFun,
        eval_quadrilateralTensorPolynomial, chartAffineCoords M e (hpar e)]
    rw [h]
    exact ((referenceTensorShape_contDiff q2Axis j 1).comp
      ((parallelogramLinearPart (M.strictConvex e)).symm.contDiff.comp
        (contDiff_id.sub contDiff_const))).contDiffOn
  · exact stokesParallelogramQ2NodalVelocity_onCell M hpar e j

omit hpar in
private theorem pressure_off_cell (e : I) (i : M.q1Assembly.nodes)
    (hi : i ∉ range (PNode e)) : (ψ i : V → ℝ) =ᵐ[μ[e]] 0 :=
  quadNodalSobolev_off_cell M.q1Assembly e i hi

omit hpar in
private theorem velocity_off_cell (e : I) (j : M.q2Assembly.nodes)
    (hj : j ∉ range (VNode e)) : fn (φ j) =ᵐ[μ[e]] 0 :=
  quadNodalSobolev_off_cell M.q2Assembly e j hj

omit hpar in
private theorem parallelogram_cell_ae_eq (e : I) :
    K[e] =ᵐ[volume] quadrilateralCell (Vtx e) := by
  have hc : Convex ℝ K[e] := by
    change Convex ℝ (interior (quadrilateralCell (Vtx e)))
    rw [quadrilateralCell_eq_convexHull (M.strictConvex e)]
    exact (convex_convexHull ℝ _).interior
  change (quadrilateralOpenCell (Vtx e) : Set V) =ᵐ[volume] quadrilateralCell (Vtx e)
  rw [← closure_quadrilateralOpenCell (M.strictConvex e), ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr subset_closure], ?_⟩
  rw [← (quadrilateralOpenCell (Vtx e)).isOpen.frontier_eq]
  exact hc.addHaar_frontier volume

section Quadrature

variable {m : ℕ} {w z : Fin m → ℝ}

local notation "μL" => OrthogonalPolynomial.legendreMeasure
local notation "J" v => quadrilateralJacobian v 0

/-- Tensor Gauss pressure mass for the $Q_1$ reference tensor indices of a
physical parallelogram. -/
def stokesParallelogramQ1MassGauss (v : Fin 4 → V) (w z : Fin m → ℝ) :
    Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
  Matrix.of fun i j =>
    |(J v).det| * quadrilateralGaussRule w z (fun x => eval x (q₁ i) * eval x (q₁ j))

/-- Signed tensor Gauss divergence of a physical $Q_2$ velocity component
paired with the $Q_1$ pressure shape. -/
def stokesParallelogramQ2Q1DivergenceGauss (v : Fin 4 → V) (a : Fin 2) (w z : Fin m → ℝ) :
    Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 3) ℝ :=
  Matrix.of fun i j => -(|(J v).det| * quadrilateralGaussRule w z
    (fun x => eval x (q₁ i) * eval x (triangleGradientPolynomial (J v)⁻¹ (q₂ j) a)))

include hpar in
/-- The local physical pressure mass is exactly integrated by a tensor rule
of degree at least two in each reference direction. -/
theorem stokesParallelogramElementPressureMass_gauss (e : I)
    (hQ : Quadrature.IsExactOnMeasure μL w z 2) :
    stokesElementPressureMass S ψ PNode e = stokesParallelogramQ1MassGauss (Vtx e) w z := by
  ext i j
  change (∫ x in K[e], ψ (PNode e i) x * ψ (PNode e j) x) = _
  calc
    _ = ∫ x in K[e], Q₁[e,i] x * Q₁[e,j] x :=
      integral_congr_ae ((stokesParallelogramQ1NodalPressure_onCell M hpar e i).mul
        (stokesParallelogramQ1NodalPressure_onCell M hpar e j))
    _ = ∫ x in quadrilateralCell (Vtx e), Q₁[e,i] x * Q₁[e,j] x :=
      setIntegral_congr_set (parallelogram_cell_ae_eq M e)
    _ = _ := stokesAffineQ1PressureMass_quadrature (Vtx e) (hpar e)
      (chartJacobian_ne_zero M e) i j hQ

include hpar in
/-- The signed local physical divergence block is exactly integrated by a
tensor rule of degree at least three in each reference direction. -/
theorem stokesParallelogramElementComponentDivergence_gauss (e : I) (a : Fin 2)
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) :
    stokesElementComponentDivergence S a ψ φ PNode VNode e =
      stokesParallelogramQ2Q1DivergenceGauss (Vtx e) a w z := by
  ext i j
  change -(∫ x in K[e],
    ψ (PNode e i) x * weakDeriv (φ (VNode e j)) (MultiIndexLE.single a) x) = _
  calc
    _ = -(∫ x in K[e], Q₁[e,i] x * fderiv ℝ Q₂[e,j] x (EuclideanSpace.single a 1)) :=
      congrArg Neg.neg (integral_congr_ae
        ((stokesParallelogramQ1NodalPressure_onCell M hpar e i).mul
          (stokesParallelogramQ2NodalVelocity_weakDeriv_onCell M hpar e a j)))
    _ = -(∫ x in quadrilateralCell (Vtx e),
        Q₁[e,i] x * fderiv ℝ Q₂[e,j] x (EuclideanSpace.single a 1)) :=
      congrArg Neg.neg (setIntegral_congr_set (parallelogram_cell_ae_eq M e))
    _ = _ := stokesAffineQ2Q1ComponentDivergence_quadrature (Vtx e) (hpar e)
      (chartJacobian_ne_zero M e) a i j hQ

variable [Fintype I]

noncomputable local instance : Fintype M.q1Assembly.nodes := Fintype.ofFinite _
noncomputable local instance : Fintype M.q2Assembly.nodes := Fintype.ofFinite _

open scoped Classical in
include hpar in
/-- The physical pressure mass of the global conforming $Q_1$ basis is the
scatter sum of the exact affine tensor Gauss element matrices. -/
theorem stokesAffineQuadrilateralMappedPressureMassAssembly
    (hQ : Quadrature.IsExactOnMeasure μL w z 2) :
    stokesPressureMass ψ = ∑ e, connectivity (PNode e) *
      stokesParallelogramQ1MassGauss (Vtx e) w z * (connectivity (PNode e))ᵀ := by
  rw [assembleStokesPressureMass S ψ PNode
    M.q1Assembly.nodeIndex_injective (pressure_off_cell M)]
  simp_rw [stokesParallelogramElementPressureMass_gauss M hpar _ hQ]

open scoped Classical in
include hpar in
/-- **Equations (3.41)–(3.42)** of [elman2014finite]. On a fitted mesh of
parallelograms, each global signed velocity component block is the scatter
sum of the exact affine tensor Gauss element blocks. -/
theorem stokesAffineQuadrilateralMappedBasisAssembly (a : Fin 2)
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) :
    stokesComponentDivergence a ψ φ = ∑ e, connectivity (PNode e) *
      stokesParallelogramQ2Q1DivergenceGauss (Vtx e) a w z * (connectivity (VNode e))ᵀ := by
  rw [assembleStokesComponentDivergence S a ψ φ PNode VNode
    M.q1Assembly.nodeIndex_injective M.q2Assembly.nodeIndex_injective
    (pressure_off_cell M) (velocity_off_cell M)]
  simp_rw [stokesParallelogramElementComponentDivergence_gauss M hpar _ a hQ]

open scoped Classical in
include hpar in
/-- Selecting the free velocity nodes takes the corresponding columns of the
assembled signed divergence matrix. -/
theorem stokesAffineQuadrilateralMappedBasisAssembly_freeColumns {Free : Type*}
    (free : Free ↪ M.q2Assembly.nodes) (a : Fin 2)
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) :
    stokesComponentDivergence a ψ (fun j => φ (free j)) =
      (∑ e, connectivity (PNode e) * stokesParallelogramQ2Q1DivergenceGauss (Vtx e) a w z *
        (connectivity (VNode e))ᵀ).submatrix id free := by
  rw [← stokesAffineQuadrilateralMappedBasisAssembly M hpar a hQ]
  rfl

end Quadrature


end
end ElmanSilvesterWathen.Chapter03
