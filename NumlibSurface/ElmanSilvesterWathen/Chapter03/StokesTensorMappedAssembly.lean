/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section06
import NumlibSurface.ElmanSilvesterWathen.Chapter03.StokesMappedBases

/-!
# Tensor quadrature assembly for fitted rectangular Taylor–Hood elements

On a fitted axis-aligned rectangular mesh the conforming nodal basis restricts to the mapped
tensor Lagrange basis on each incident element. The physical weak velocity
partials are then integrated against the pressure hats by tensor Gauss quadrature.
The signed component blocks in (3.41)–(3.42) of [elman2014finite] and the pressure
mass in (3.155) are obtained by scattering these local matrices. Prescribed
velocity nodes can be eliminated by taking the corresponding column submatrix.

## Not formalized

Fitted nonrectangular parallelogram assembly needs a global conforming basis with
physical affine cell restrictions.
-/

namespace ElmanSilvesterWathen.Chapter03

open Approximation Chapter01 EuclideanSpace Filter Matrix MeasureTheory MvPolynomial
  Set SobolevMultiIndex TopologicalSpace

noncomputable section

local notation "V" => FlowSpace 2
local notation "q₁" => quadrilateralTensorPolynomial q1Axis
local notation "q₂" => quadrilateralTensorPolynomial q2Axis
local notation "J₂" => (Fin 2 → Fin 3)

private theorem rectangleElementMap (R : PoissonRectangle) (x : V) :
    quadrilateralElementMap R.vertex x = R.linearPart x + R.center := by
  have hs (k : Fin 4) : quadrilateralShape k (WithLp.ofLp x) =
      ![(x 0 - 1) * (x 1 - 1) / 4, -(x 0 + 1) * (x 1 - 1) / 4,
        (x 0 + 1) * (x 1 + 1) / 4, -(x 0 - 1) * (x 1 + 1) / 4] k := by
    have h : (WithLp.ofLp x : Fin 2 → ℝ) = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [h, equation_1_26]
    rfl
  ext i
  change quadrilateralMap R.vertex (WithLp.ofLp x) i = _
  rw [quadrilateralMap, Fin.sum_univ_four]
  fin_cases i <;> norm_num [hs, PoissonRectangle.vertex, PoissonRectangle.refVertex,
    PoissonRectangle.linearPart_apply, poissonReferenceTensorNode, quadrilateralVertexIndex,
    q1Axis, TensorLagrange.node, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem rectangleParallelogram (R : PoissonRectangle) :
    R.vertex 0 + R.vertex 2 = R.vertex 1 + R.vertex 3 := by
  ext i
  fin_cases i <;> norm_num [PoissonRectangle.vertex, PoissonRectangle.refVertex,
    PoissonRectangle.linearPart_apply, poissonReferenceTensorNode, quadrilateralVertexIndex,
    q1Axis, TensorLagrange.node, PiLp.add_apply]
  all_goals ring

private theorem rectangleJacobian_ne_zero (R : PoissonRectangle) :
    (quadrilateralJacobian R.vertex 0).det ≠ 0 := by
  have hj := quadrilateralElementJacobian R.vertex 0
  rw [funext (rectangleElementMap R)] at hj
  have hd := hj.unique (R.linearPart.toContinuousLinearMap.hasFDerivAt.add_const R.center)
  have he := congrArg (fun f : V →L[ℝ] V => LinearMap.det f.toLinearMap) hd
  change LinearMap.det (quadrilateralJacobian R.vertex 0)ᵀ.toEuclideanLin =
    LinearMap.det (R.linearPart : V →ₗ[ℝ] V) at he
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    Matrix.det_transpose, rectangle_linearPart_det] at he
  rw [he]
  exact ne_of_gt (mul_pos (half_pos R.width_pos) (half_pos R.height_pos))

private theorem rectangleAffineCoords (R : PoissonRectangle) (y : V) :
    quadrilateralAffineReferenceCoords R.vertex y = R.linearPart.symm (y - R.center) := by
  have h := quadrilateralAffineReferenceCoords_leftInverse R.vertex
    (rectangleParallelogram R) (rectangleJacobian_ne_zero R) (R.linearPart.symm (y - R.center))
  rwa [rectangleElementMap, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel] at h

private theorem rectangleMappedTensorShape {k : ℕ} (R : PoissonRectangle)
    (axis : Fin (k + 1) → ℝ) (i : Fin 2 → Fin (k + 1)) (x : V) :
    quadrilateralAffineMappedPolynomial R.vertex (quadrilateralTensorPolynomial axis i) x =
      TensorLagrange.shape axis i (fun a => R.linearPart.symm (x - R.center) a) := by
  rw [quadrilateralAffineMappedPolynomial, Function.comp_apply, rectangleAffineCoords,
    evalBasis_basisFun, eval_quadrilateralTensorPolynomial]

private theorem referenceCell_eq_closure :
    quadrilateralReferenceCell = closure (poissonReferenceSquare : Set V) := by
  have hs : (poissonReferenceSquare : Set V) = squareDomain := by
    ext x
    rw [poissonReferenceSquare, EuclideanSpace.mem_rect]
    change (_ ∧ _ ∧ _ ∧ _) ↔ (x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1)
    simp only [mem_Ioo]
    tauto
  rw [hs]
  ext x
  rw [mem_closure_squareDomain_iff]
  change (∀ i : Fin 2, x i ∈ Icc (-1 : ℝ) 1) ↔ _
  simp [Fin.forall_fin_two]

private theorem rectangleCell_ae_eq (R : PoissonRectangle) :
    (R.cell : Set V) =ᵐ[volume] quadrilateralCell R.vertex := by
  let F := R.linearPart.toHomeomorph.trans (Homeomorph.addRight R.center)
  have he : quadrilateralCell R.vertex = closure (R.cell : Set V) := by
    rw [quadrilateralCell, funext (rectangleElementMap R), referenceCell_eq_closure]
    change F '' closure (poissonReferenceSquare : Set V) = _
    rw [F.image_closure]
    exact congrArg closure R.image_ref
  have hc : Convex ℝ (R.cell : Set V) := by
    let l : Fin 2 → ℝ := ![R.center 0 - R.width / 2, R.center 1 - R.height / 2]
    let u : Fin 2 → ℝ := ![R.center 0 + R.width / 2, R.center 1 + R.height / 2]
    let A := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
    have hs : (R.cell : Set V) = A ⁻¹' (univ.pi fun i => Ioo (l i) (u i)) := by
      ext x
      rw [PoissonRectangle.cell, EuclideanSpace.mem_rect, mem_preimage, mem_univ_pi,
        Fin.forall_fin_two]
      change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
      tauto
    rw [hs]
    exact (convex_pi fun i _ => convex_Ioo (l i) (u i)).linear_preimage A
  rw [he, ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr subset_closure], ?_⟩
  rw [← R.cell.isOpen.frontier_eq]
  exact hc.addHaar_frontier volume

section Nodal

variable {Ω : Opens V} {E : Type*} [Fintype E] (M : PoissonRectangleQ1Mesh Ω E)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype

private abbrev rectangleQ2Grid : PoissonRectangleNodalGrid 2 :=
  PoissonRectangleNodalGrid.evenlySpaced (by decide)

local notation "G₂" => rectangleQ2Grid
local notation "R" e => M.cells e
local notation "H" => SobolevEuclidean 2 1 2 Ω

/-- The rectangular mesh's open cells give the volume partition for Stokes assembly. -/
def stokesRectanglePartition : StokesElementPartition Ω E where
  cell e := (R e).cell
  cell_le := M.cell_le
  cover := M.ae_union
  disjoint := M.pairwise_disjoint.aedisjoint

/-- The volume representative of the conforming rectangular Q₁ corner basis. -/
def stokesRectangleQ1NodalPressure (i : M.Vertex) : StokesPressure Ω :=
  weakDeriv (poissonQ1MassBasis M i : H) 0

/-- The scalar Q₂ shape of the conforming rectangular Cartesian nodal basis.
A velocity component uses a copy of this scalar family. -/
def stokesRectangleQ2NodalVelocity (j : M.TensorNode G₂) : H :=
  M.tensorNodalBasis G₂ j

/-- A local Q₂ node mapped to its common physical node in the mesh. -/
def stokesRectangleQ2Node (e : E) (j : J₂) : M.TensorNode G₂ :=
  ⟨(R e).tensorNode G₂ j, ⟨(e, j), rfl⟩⟩

local notation "PNode" => poissonQ1MassNode M
local notation "VNode" => stokesRectangleQ2Node M
local notation "ψ" => stokesRectangleQ1NodalPressure M
local notation "φ" => stokesRectangleQ2NodalVelocity M
local notation "μ[" e "]" => volume.restrict (PoissonRectangle.cell (R e) : Set V)
local notation "Q₁[" e "," i "]" => quadrilateralAffineMappedPolynomial
  (PoissonRectangle.vertex (R e)) (q₁ (quadrilateralVertexIndex i))
local notation "Q₂[" e "," j "]" =>
  quadrilateralAffineMappedPolynomial (PoissonRectangle.vertex (R e)) (q₂ j)

omit [Fintype E] in
private theorem rectanglePressureNode_injective (e : E) : Function.Injective (PNode e) := by
  intro i j h
  have hv : (R e).vertex i = (R e).vertex j := congrArg Subtype.val h
  have hn := (R e).linearPart.injective (add_right_cancel hv)
  apply (show Function.Injective quadrilateralVertexIndex from by decide)
  funext a
  exact q1Axis_injective (congrArg (fun x : V => x a) hn)

omit [Fintype E] in
private theorem rectangleVelocityNode_injective (e : E) : Function.Injective (VNode e) := by
  intro i j h
  have hv : (R e).tensorNode G₂ i = (R e).tensorNode G₂ j := congrArg Subtype.val h
  have hn := (R e).linearPart.injective (add_right_cancel hv)
  funext a
  have he := congrArg (fun x : V => x a) hn
  rw [PoissonRectangleNodalGrid.evenlySpaced_two_axis] at he
  exact q2Axis_injective he

private theorem pressure_ae_eq_cell (e : E) (i : M.Vertex) :
    (ψ i : V → ℝ) =ᵐ[μ[e]]
      fun x => ∑ k : Fin 4, Q₁[e, k] x * (Pi.single i 1 : M.Vertex → ℝ) (PNode e k) := by
  classical
  rw [stokesRectangleQ1NodalPressure, weakDeriv_zero]
  refine (poissonQ1NodalBasis_ae_eq_cell M e i).trans (.of_forall fun x => ?_)
  simp only [rectangleMappedTensorShape, rectangleQ1Shape, quadrilateralShape]

private theorem velocity_ae_eq_cell (e : E) (j : M.TensorNode G₂) :
    fn (φ j) =ᵐ[μ[e]] fun x =>
      ∑ k : J₂, Q₂[e, k] x * (Pi.single j 1 : M.TensorNode G₂ → ℝ) (VNode e k) := by
  classical
  rw [stokesRectangleQ2NodalVelocity, PoissonRectangleQ1Mesh.tensorNodalBasis,
    Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  refine (M.fn_tensorInterp_on_cell G₂ (M.tensorNodalData G₂ (Pi.single j 1)) e).trans
    (.of_forall fun x => ?_)
  rw [PoissonRectangle.tensorInterpolate, Function.comp_apply, poissonReferenceTensor,
    nodalInterp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hv := M.tensorNodalData_apply G₂ (Pi.single j 1) (VNode e k)
  change M.tensorNodalData G₂ (Pi.single j 1) ((R e).tensorNode G₂ k) =
    (Pi.single j 1 : M.TensorNode G₂ → ℝ) (VNode e k) at hv
  change TensorLagrange.shape (PoissonRectangleNodalGrid.axis G₂) k
      (fun a => (R e).linearPart.symm (x - (R e).center) a) *
      M.tensorNodalData G₂ (Pi.single j 1) ((R e).tensorNode G₂ k) =
    Q₂[e, k] x * (Pi.single j 1 : M.TensorNode G₂ → ℝ) (VNode e k)
  rw [hv, rectangleMappedTensorShape, PoissonRectangleNodalGrid.evenlySpaced_two_axis]

/-- An incident conforming Q₁ pressure hat agrees almost everywhere on the open
rectangle with its affine-mapped reference tensor polynomial. -/
theorem stokesRectangleQ1NodalPressure_onCell (e : E) (i : Fin 4) :
    (ψ (PNode e i) : V → ℝ) =ᵐ[μ[e]] Q₁[e, i] := by
  classical
  refine (pressure_ae_eq_cell M e _).trans (.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne (fun h => hk (rectanglePressureNode_injective M e h))]
  · simp

/-- An incident conforming Q₂ velocity shape agrees almost everywhere with its
affine-mapped reference tensor polynomial on the open rectangle. -/
theorem stokesRectangleQ2NodalVelocity_onCell (e : E) (j : J₂) :
    fn (φ (VNode e j)) =ᵐ[μ[e]] Q₂[e, j] := by
  classical
  refine (velocity_ae_eq_cell M e _).trans (.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne (fun h => hk (rectangleVelocityNode_injective M e h))]
  · simp

private theorem pressure_offCell (e : E) (i : M.Vertex) (hi : i ∉ range (PNode e)) :
    (ψ i : V → ℝ) =ᵐ[μ[e]] 0 := by
  classical
  refine (pressure_ae_eq_cell M e i).trans (.of_forall fun x => ?_)
  exact Finset.sum_eq_zero fun k _ => by
    simp [Pi.single_eq_of_ne (show PNode e k ≠ i from fun h => hi ⟨k, h⟩)]

private theorem velocity_offCell (e : E) (j : M.TensorNode G₂) (hj : j ∉ range (VNode e)) :
    fn (φ j) =ᵐ[μ[e]] 0 := by
  classical
  refine (velocity_ae_eq_cell M e j).trans (.of_forall fun x => ?_)
  exact Finset.sum_eq_zero fun k _ => by
    simp [Pi.single_eq_of_ne (show VNode e k ≠ j from fun h => hj ⟨k, h⟩)]

/-- The weak derivative of the conforming velocity shape restricts to the indicated
physical partial derivative of its mapped Q₂ polynomial. -/
theorem stokesRectangleQ2NodalVelocity_weakDeriv_onCell (e : E) (a : Fin 2) (j : J₂) :
    (weakDeriv (φ (VNode e j)) (MultiIndexLE.single a) : V → ℝ) =ᵐ[μ[e]]
      fun x => fderiv ℝ (Q₂[e, j]) x (EuclideanSpace.single a 1) := by
  apply (stokesRectanglePartition M).weakDeriv_eq_fderiv e
  · have h : ContDiff ℝ 1 (Q₂[e, j]) := by
      rw [funext (rectangleMappedTensorShape (R e) q2Axis j)]
      exact (referenceTensorShape_contDiff q2Axis j 1).comp
        ((R e).linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))
    exact h.contDiffOn
  · exact stokesRectangleQ2NodalVelocity_onCell M e j

end Nodal

section Quadrature

variable {m : ℕ} {w z : Fin m → ℝ}
local notation "μL" => OrthogonalPolynomial.legendreMeasure
local notation "p" i => q₁ (quadrilateralVertexIndex i)
local notation "J" t => quadrilateralJacobian (PoissonRectangle.vertex t) 0

/-- The tensor Gauss matrix for the four local rectangular Q₁ pressure hats. -/
def stokesRectangleQ1MassGauss (T : PoissonRectangle) (w z : Fin m → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => |(J T).det| *
    quadrilateralGaussRule w z (fun x => eval x (p i) * eval x (p j))

/-- The signed tensor Gauss matrix for one physical velocity component on a fitted
rectangle. The inverse Jacobian converts the reference velocity partials. -/
def stokesRectangleQ2Q1DivergenceGauss (T : PoissonRectangle) (a : Fin 2)
    (w z : Fin m → ℝ) : Matrix (Fin 4) J₂ ℝ :=
  Matrix.of fun i j => -(|(J T).det| * quadrilateralGaussRule w z
    (fun x => eval x (p i) * eval x (triangleGradientPolynomial (J T)⁻¹ (q₂ j) a)))

variable {Ω : Opens V} {E : Type*} [Fintype E] (M : PoissonRectangleQ1Mesh Ω E)

attribute [local instance] PoissonRectangleQ1Mesh.vertexFintype
  PoissonRectangleQ1Mesh.tensorNodeFintype

local notation "R[" e "]" => M.cells e
local notation "Q₁[" e "," i "]" =>
  quadrilateralAffineMappedPolynomial (PoissonRectangle.vertex (R[e])) (p i)
local notation "Q₂[" e "," j "]" =>
  quadrilateralAffineMappedPolynomial (PoissonRectangle.vertex (R[e])) (q₂ j)
local notation "PNode" => poissonQ1MassNode M
local notation "VNode" => stokesRectangleQ2Node M
local notation "ψ" => stokesRectangleQ1NodalPressure M
local notation "φ" => stokesRectangleQ2NodalVelocity M
local notation "S" => stokesRectanglePartition M

/-- The physical local pressure mass of the conforming Q₁ basis is given by
tensor quadrature exact through degree two on each reference axis. -/
theorem stokesRectangleElementPressureMass_gauss (e : E)
    (hQ : Quadrature.IsExactOnMeasure μL w z 2) :
    stokesElementPressureMass S ψ PNode e = stokesRectangleQ1MassGauss (R[e]) w z := by
  ext i j
  change (∫ x in ((R[e]).cell : Set V), ψ (PNode e i) x * ψ (PNode e j) x) = _
  calc
    _ = ∫ x in ((R[e]).cell : Set V), Q₁[e, i] x * Q₁[e, j] x :=
      integral_congr_ae ((stokesRectangleQ1NodalPressure_onCell M e i).mul
        (stokesRectangleQ1NodalPressure_onCell M e j))
    _ = ∫ x in quadrilateralCell (R[e]).vertex, Q₁[e, i] x * Q₁[e, j] x :=
      setIntegral_congr_set (rectangleCell_ae_eq (R[e]))
    _ = _ := stokesAffineQ1PressureMass_quadrature (R[e]).vertex
      (rectangleParallelogram (R[e])) (rectangleJacobian_ne_zero (R[e])) _ _ hQ

/-- Tensor quadrature exact through degree three per axis gives each local
negative pressure–weak-derivative pairing in (3.41)–(3.42). -/
theorem stokesRectangleElementComponentDivergence_gauss (e : E) (a : Fin 2)
    (hQ : Quadrature.IsExactOnMeasure μL w z 3) :
    stokesElementComponentDivergence S a ψ φ PNode VNode e =
      stokesRectangleQ2Q1DivergenceGauss (R[e]) a w z := by
  ext i j
  change -(∫ x in ((R[e]).cell : Set V),
    ψ (PNode e i) x * weakDeriv (φ (VNode e j)) (MultiIndexLE.single a) x) = _
  calc
    _ = -(∫ x in ((R[e]).cell : Set V), Q₁[e, i] x *
        fderiv ℝ (Q₂[e, j]) x (EuclideanSpace.single a 1)) :=
      congrArg Neg.neg (integral_congr_ae ((stokesRectangleQ1NodalPressure_onCell M e i).mul
        (stokesRectangleQ2NodalVelocity_weakDeriv_onCell M e a j)))
    _ = -(∫ x in quadrilateralCell (R[e]).vertex, Q₁[e, i] x *
        fderiv ℝ (Q₂[e, j]) x (EuclideanSpace.single a 1)) :=
      congrArg Neg.neg (setIntegral_congr_set (rectangleCell_ae_eq (R[e])))
    _ = _ := stokesAffineQ2Q1ComponentDivergence_quadrature (R[e]).vertex
      (rectangleParallelogram (R[e])) (rectangleJacobian_ne_zero (R[e])) a _ j hQ

open scoped Classical in
/-- The global pressure Gram matrix (3.155) in the conforming nodal Q₁ basis
is the scatter sum of the exact rectangular tensor Gauss mass matrices. -/
theorem stokesTensorMappedPressureMassAssembly (hQ : Quadrature.IsExactOnMeasure μL w z 2) :
    stokesPressureMass ψ = ∑ e, connectivity (PNode e) *
      stokesRectangleQ1MassGauss (R[e]) w z * (connectivity (PNode e))ᵀ := by
  rw [assembleStokesPressureMass S ψ PNode
    (rectanglePressureNode_injective M) (pressure_offCell M)]
  simp_rw [stokesRectangleElementPressureMass_gauss M _ hQ]

open scoped Classical in
/-- **Equations (3.41)–(3.42)** of [elman2014finite]. For either coordinate
the global divergence block in the fitted conforming nodal bases is the scatter
sum of the signed tensor Gauss element blocks. -/
theorem stokesTensorMappedBasisAssembly (a : Fin 2) (hQ : Quadrature.IsExactOnMeasure μL w z 3) :
    stokesComponentDivergence a ψ φ = ∑ e, connectivity (PNode e) *
      stokesRectangleQ2Q1DivergenceGauss (R[e]) a w z * (connectivity (VNode e))ᵀ := by
  rw [assembleStokesComponentDivergence S a ψ φ PNode VNode
    (rectanglePressureNode_injective M) (rectangleVelocityNode_injective M)
    (pressure_offCell M) (velocity_offCell M)]
  simp_rw [stokesRectangleElementComponentDivergence_gauss M _ a hQ]

open scoped Classical in
/-- Retaining the free velocity nodes gives the corresponding columns of the assembled
component divergence matrix. This applies to any subset of the physical Q₂ nodes. -/
theorem stokesTensorMappedBasisAssembly_freeColumns {I : Type*}
    (free : I ↪ M.TensorNode (PoissonRectangleNodalGrid.evenlySpaced (k := 2) (by decide)))
    (a : Fin 2) (hQ : Quadrature.IsExactOnMeasure μL w z 3) :
    stokesComponentDivergence a ψ (fun j => φ (free j)) =
      (∑ e, connectivity (PNode e) * stokesRectangleQ2Q1DivergenceGauss (R[e]) a w z *
        (connectivity (VNode e))ᵀ).submatrix id free := by
  rw [← stokesTensorMappedBasisAssembly M a hQ]
  rfl

end Quadrature

end

end ElmanSilvesterWathen.Chapter03
