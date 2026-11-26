/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.QuadrilateralStokesBases
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BilinearStokesQuadrature

/-! # Conforming Stokes assembly on fitted bilinear quadrilateral meshes

On any finite fitted mesh of strictly convex quadrilaterals the conforming
mapped $Q_1$ pressure mass and both signed $Q_2$–$Q_1$ velocity component
divergence blocks scatter exactly from degree-three tensor Gauss element
matrices. The assembled matrices allow arbitrary prescribed velocity nodes.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Matrix MeasureTheory MvPolynomial
  Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "μL" => OrthogonalPolynomial.legendreMeasure
local notation "q₁" => quadrilateralTensorPolynomial q1Axis
local notation "q₂" => quadrilateralTensorPolynomial q2Axis
local notation "J[" v "," x "]" => quadrilateralJacobian v (WithLp.toLp 2 x)

variable {m : ℕ} {w z : Fin m → ℝ}

/-- Tensor Gauss pressure mass on a physical bilinear quadrilateral. -/
def stokesBilinearQ1MassGauss (v : Fin 4 → V) (w z : Fin m → ℝ) :
    Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ :=
  Matrix.of fun i j => quadrilateralGaussRule w z
    (fun x => |J[v,x].det| * (eval x (q₁ i) * eval x (q₁ j)))

/-- Signed tensor Gauss divergence of the physical biquadratic velocity
component paired with the bilinear pressure shape. -/
def stokesBilinearQ2Q1DivergenceGauss (v : Fin 4 → V) (a : Fin 2) (w z : Fin m → ℝ) :
    Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 3) ℝ :=
  Matrix.of fun i j => -quadrilateralGaussRule w z
    (fun x => |J[v,x].det| * (eval x (q₁ i) *
      eval x (triangleGradientPolynomial J[v,x]⁻¹ (q₂ j) a)))

variable {Ω : Opens V} {I : Type*} [Finite I] (M : PoissonConvexQuadrilateralMesh Ω I)

local notation "S" => stokesQuadrilateralPartition M
local notation "PNode" => M.q1Assembly.nodeIndex
local notation "VNode" => M.q2Assembly.nodeIndex
local notation "ψ" => stokesQuadrilateralQ1NodalPressure M
local notation "φ" => stokesQuadrilateralQ2NodalVelocity M
local notation "K[" e "]" => (M.partition.cell e : Set V)
local notation "Q₁[" e "," i "]" => quadrilateralMappedPolynomial (M.strictConvex e) (q₁ i)
local notation "Q₂[" e "," j "]" => quadrilateralMappedPolynomial (M.strictConvex e) (q₂ j)

/-- The physical pressure mass on a fitted convex cell is integrated by a
degree-three tensor Gauss rule with nodes in the reference square. -/
theorem stokesBilinearElementPressureMass_gauss (e : I)
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1) :
    stokesElementPressureMass S ψ PNode e = stokesBilinearQ1MassGauss (M.vertex e) w z := by
  ext i j
  change (∫ x in K[e], ψ (PNode e i) x * ψ (PNode e j) x) = _
  calc
    _ = ∫ x in K[e], Q₁[e,i] x * Q₁[e,j] x :=
      integral_congr_ae ((stokesQuadrilateralQ1NodalPressure_onCell M e i).mul
        (stokesQuadrilateralQ1NodalPressure_onCell M e j))
    _ = ∫ x in quadrilateralCell (M.vertex e), Q₁[e,i] x * Q₁[e,j] x := by
      change (∫ x in (quadrilateralOpenCell (M.vertex e) : Set V),
        Q₁[e,i] x * Q₁[e,j] x) = _
      rw [volume_restrict_quadrilateralOpenCell (M.strictConvex e)]
    _ = _ := stokesBilinearQ1PressureMass_quadrature (M.strictConvex e) i j hQ hz

/-- The physical local signed component divergence on a fitted convex cell
is integrated by a degree-three tensor Gauss rule with nodes in the reference square. -/
theorem stokesBilinearElementComponentDivergence_gauss (e : I) (a : Fin 2)
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1) :
    stokesElementComponentDivergence S a ψ φ PNode VNode e =
      stokesBilinearQ2Q1DivergenceGauss (M.vertex e) a w z := by
  ext i j
  let u := restrictL ℝ (basisFun (Fin 2) ℝ).toBasis 1 2 volume (M.cell_le e) (φ (VNode e j))
  have hu : fn u =ᵐ[volume.restrict K[e]] Q₂[e,j] :=
    (fn_restrictL (M.cell_le e) _).trans (stokesQuadrilateralQ2NodalVelocity_onCell M e j)
  have hd := (weakDeriv_restrictL (M.cell_le e) (φ (VNode e j)) (MultiIndexLE.single a)).symm
  change -(∫ x in K[e], ψ (PNode e i) x * weakDeriv (φ (VNode e j)) (MultiIndexLE.single a) x) = _
  calc
    _ = -(∫ x in K[e], Q₁[e,i] x * weakDeriv u (MultiIndexLE.single a) x) :=
      congrArg Neg.neg (integral_congr_ae
        ((stokesQuadrilateralQ1NodalPressure_onCell M e i).mul hd))
    _ = _ := stokesBilinearQ2Q1ComponentDivergence_quadrature (M.strictConvex e) a i j u hu hQ hz

variable [Fintype I]

noncomputable local instance stokesBilinearQ1NodesFintype : Fintype M.q1Assembly.nodes :=
  Fintype.ofFinite _
noncomputable local instance stokesBilinearQ2NodesFintype : Fintype M.q2Assembly.nodes :=
  Fintype.ofFinite _

open scoped Classical in
/-- The physical pressure mass of the global conforming mapped $Q_1$ basis
is the scatter sum of the exact bilinear tensor Gauss element matrices. -/
theorem stokesBilinearQuadrilateralMappedPressureMassAssembly
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1) :
    stokesPressureMass ψ = ∑ e, connectivity (PNode e) *
      stokesBilinearQ1MassGauss (M.vertex e) w z * (connectivity (PNode e))ᵀ := by
  rw [assembleStokesPressureMass S ψ PNode M.q1Assembly.nodeIndex_injective
    (stokesQuadrilateralQ1NodalPressure_offCell M)]
  simp_rw [stokesBilinearElementPressureMass_gauss M _ hQ hz]

open scoped Classical in
/-- **Equations (3.41)–(3.42)** of [elman2014finite]. On a fitted mesh of
strictly convex bilinear quadrilaterals each global signed velocity component
block is the scatter sum of the exact tensor Gauss element blocks. -/
theorem stokesBilinearQuadrilateralMappedBasisAssembly (a : Fin 2)
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1) :
    stokesComponentDivergence a ψ φ = ∑ e, connectivity (PNode e) *
      stokesBilinearQ2Q1DivergenceGauss (M.vertex e) a w z * (connectivity (VNode e))ᵀ := by
  rw [assembleStokesComponentDivergence S a ψ φ PNode VNode
    M.q1Assembly.nodeIndex_injective M.q2Assembly.nodeIndex_injective
    (stokesQuadrilateralQ1NodalPressure_offCell M) (stokesQuadrilateralQ2NodalVelocity_offCell M)]
  simp_rw [stokesBilinearElementComponentDivergence_gauss M _ a hQ hz]

open scoped Classical in
/-- Selecting the free velocity nodes takes the corresponding columns of the
assembled signed divergence matrix on a fitted bilinear quadrilateral mesh. -/
theorem stokesBilinearQuadrilateralMappedBasisAssembly_freeColumns {Free : Type*}
    (free : Free ↪ M.q2Assembly.nodes) (a : Fin 2)
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) (hz : ∀ l, z l ∈ Icc (-1 : ℝ) 1) :
    stokesComponentDivergence a ψ (fun j => φ (free j)) =
      (∑ e, connectivity (PNode e) * stokesBilinearQ2Q1DivergenceGauss (M.vertex e) a w z *
        (connectivity (VNode e))ᵀ).submatrix id free := by
  rw [← stokesBilinearQuadrilateralMappedBasisAssembly M a hQ hz]
  rfl

end

end ElmanSilvesterWathen.Chapter03
