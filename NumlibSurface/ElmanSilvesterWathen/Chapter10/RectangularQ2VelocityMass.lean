/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularTensorAssembly
import NumlibSurface.ElmanSilvesterWathen.Chapter02.RectangularQ2Stiffness
import NumlibSurface.ElmanSilvesterWathen.Chapter03.RectangularMixedTaylorHood
import NumlibSurface.ElmanSilvesterWathen.Chapter03.PoiseuilleSquareTrace
import NumlibSurface.ElmanSilvesterWathen.Chapter04.RectangularQ2PressureMass
import NumlibSurface.ElmanSilvesterWathen.Chapter10.Section03

/-!
# Elman, Silvester and Wathen, Section 10.3: The rectangular velocity mass diagonal

In the discussion after (10.41) of [elman2014finite], the diagonal of the velocity mass
is used in the small-time-step pressure preconditioner. For fitted rectangular biquadratics
the consistent scalar mass is the scatter sum of the exact physical cell masses. The
comparison with its diagonal has constants $1/4$ and $25/16$ independent of the mesh.
These constants also hold for the component velocity basis on selected physical nodes
and for the actual mixed Poiseuille test basis. The same nodal restriction and
scatter also identify the physical gradient Gram matrix.

## Main results

* Equation (10.40), `ElmanSilvesterWathen.Chapter10.rectangularQ2Mass_assembly` identifies
  the scalar nodal mass with the physical cell assembly.
* The discussion after (10.41),
  `ElmanSilvesterWathen.Chapter10.poiseuilleQ2VelocityMass_diagonalBounds`
  compares the actual Poiseuille velocity mass with its diagonal.
-/

namespace ElmanSilvesterWathen.Chapter10

open Approximation Chapter01 Chapter03 Chapter04 Matrix MeasureTheory Set SobolevMultiIndex
  TopologicalSpace
open scoped ENNReal Matrix Kronecker

noncomputable section

local notation "V" => FlowSpace 2
private abbrev q2Grid : PoissonRectangleNodalGrid 2 :=
  PoissonRectangleNodalGrid.evenlySpaced (by decide)

local notation "G₂" => q2Grid
local notation "CellNode" => RectangularQ2Pressure.CellNode

attribute [local instance] PoissonRectangleQ1Mesh.tensorNodeFintype

/-- The affine box with the rectangle’s center and its two positive half side lengths. -/
def rectangularQ2Box (R : PoissonRectangle) : AffineQ1Box 2 := ⟨R.linearPart, R.center⟩

private def cellTensorIndex : CellNode ≃ (Fin 2 → Fin 3) := (finTwoArrowEquiv _).symm

private theorem cellTensorIndex_apply (j : CellNode) : cellTensorIndex j = ![j.1, j.2] := by
  funext a
  fin_cases a <;> rfl

private theorem rectangularQ2Box_cell (R : PoissonRectangle) :
    (rectangularQ2Box R).cell = closure (R.cell : Set V) := by
  have hRef : AffineQ1Box.reference 2 = closure (poissonReferenceSquare : Set V) := by
    have hSquare : (poissonReferenceSquare : Set V) = squareDomain := by
      ext x
      rw [poissonReferenceSquare, EuclideanSpace.mem_rect]
      change (_ ∧ _ ∧ _ ∧ _) ↔ (x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1)
      simp only [mem_Ioo]
      tauto
    rw [hSquare]
    ext x
    rw [mem_closure_squareDomain_iff]
    change (∀ i ∈ (univ : Set (Fin 2)), x i ∈ Icc (-1 : ℝ) 1) ↔ _
    simp [Fin.forall_fin_two]
  let F := R.linearPart.toHomeomorph.trans (Homeomorph.addRight R.center)
  change F '' AffineQ1Box.reference 2 = _
  rw [hRef, F.image_closure]
  exact congrArg closure R.image_ref

private theorem rectangle_ae_eq_box (R : PoissonRectangle) :
    (R.cell : Set V) =ᵐ[volume] (rectangularQ2Box R).cell := by
  let a := R.center 0 - R.width / 2
  let b := R.center 0 + R.width / 2
  let c := R.center 1 - R.height / 2
  let d := R.center 1 + R.height / 2
  let e := EuclideanSpace.planeMeasurableEquiv
  have hOpen : (R.cell : Set V) = e ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
    ext x
    rw [PoissonRectangle.cell, EuclideanSpace.mem_rect]
    change (_ ∧ _ ∧ _ ∧ _) ↔ (x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d)
    simp only [mem_Ioo, a, b, c, d]
    tauto
  have hab : a ≠ b := by dsimp [a, b]; linarith [R.width_pos]
  have hcd : c ≠ d := by dsimp [c, d]; linarith [R.height_pos]
  rw [rectangularQ2Box_cell, hOpen]
  change e ⁻¹' (Ioo a b ×ˢ Ioo c d) =ᵐ[volume]
    closure (e ⁻¹' (Ioo a b ×ˢ Ioo c d))
  let F : V ≃ₜ ℝ × ℝ := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow
  have hClosure : closure (e ⁻¹' (Ioo a b ×ˢ Ioo c d)) =
      e ⁻¹' (Icc a b ×ˢ Icc c d) := by
    change closure (F ⁻¹' _) = F ⁻¹' _
    rw [← Homeomorph.preimage_closure, closure_prod_eq, closure_Ioo hab, closure_Ioo hcd]
  rw [hClosure]
  exact EuclideanSpace.measurePreserving_planeMeasurableEquiv.quasiMeasurePreserving.ae_eq_comp
    (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)

private theorem tensorNode_eq_physicalNode (R : PoissonRectangle) (j : CellNode) :
    R.tensorNode G₂ (cellTensorIndex j) =
      RectangularQ2Pressure.physicalNode (rectangularQ2Box R) j := by
  simp only [PoissonRectangle.tensorNode, PoissonRectangleNodalGrid.evenlySpaced_two_axis,
    cellTensorIndex_apply]
  rfl

private theorem tensorInterpolate_eq_sum (R : PoissonRectangle) (u : V → ℝ) (x : V) :
    R.tensorInterpolate (G₂).axis u x =
      ∑ j : CellNode, RectangularQ2Pressure.shape (rectangularQ2Box R) j x *
        u (R.tensorNode G₂ (cellTensorIndex j)) := by
  rw [PoissonRectangle.tensorInterpolate, Function.comp_apply, poissonReferenceTensor,
    nodalInterp_apply, ← cellTensorIndex.sum_comp]
  simp only [PoissonRectangleNodalGrid.evenlySpaced_two_axis, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [cellTensorIndex_apply, PoissonRectangle.tensorNode,
    PoissonRectangleNodalGrid.evenlySpaced_two_axis]
  rfl

variable {Ω : Opens V} {E : Type*} (M : PoissonRectangleQ1Mesh Ω E)

/-- The global physical node associated with a cell’s endpoint or midpoint pair. -/
def rectangularQ2Node (e : E) (j : CellNode) : M.TensorNode G₂ :=
  ⟨(M.cells e).tensorNode G₂ (cellTensorIndex j), ⟨(e, cellTensorIndex j), rfl⟩⟩

/-- The vertical coordinate of a scattered Q₂ node is its affine axis image. -/
theorem rectangularQ2Node_vertical (e : E) (j : CellNode) :
    (rectangularQ2Node M e j).val 1 = (M.cells e).height / 2 * q2Axis j.2 +
      (M.cells e).center 1 := by
  change ((M.cells e).tensorNode G₂ (cellTensorIndex j)) 1 = _
  rw [PoissonRectangle.tensorNode, PiLp.add_apply, PoissonRectangle.linearPart_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, PoissonRectangleNodalGrid.evenlySpaced_two_axis]
  rfl

private theorem rectangularQ2Node_injective (e : E) :
    Function.Injective (rectangularQ2Node M e) := by
  intro j k h
  have he : (M.cells e).tensorNode G₂ (cellTensorIndex j) =
      (M.cells e).tensorNode G₂ (cellTensorIndex k) := congrArg Subtype.val h
  rw [tensorNode_eq_physicalNode, tensorNode_eq_physicalNode] at he
  exact RectangularQ2Pressure.physicalNode_injective _ he

private theorem tensorGlued_eq_sum (a : M.TensorNode G₂ → ℝ) (e : E) :
    EqOn (M.tensorGlued G₂ (M.tensorNodalData G₂ a))
      (fun x => ∑ j : CellNode, RectangularQ2Pressure.shape (rectangularQ2Box (M.cells e)) j x *
        a (rectangularQ2Node M e j)) (rectangularQ2Box (M.cells e)).cell := by
  intro x hx
  rw [M.tensorGlued_on_cell G₂ _ e (rectangularQ2Box_cell _ ▸ hx), tensorInterpolate_eq_sum]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (M.tensorNodalData_apply G₂ a (rectangularQ2Node M e j))

private def rectangleNodalPartition [Fintype E] : PoissonElementPartition Ω 0 E where
  cell e := (M.cells e).cell
  cell_le := M.cell_le
  volume_cover := M.ae_union
  volume_disjoint := M.pairwise_disjoint.aedisjoint
  neumann := fun _ => ∅
  neumann_subset_frontier := fun _ => empty_subset _
  neumann_measurable := fun _ => MeasurableSet.empty
  neumann_cover := by simp
  neumann_disjoint := by simp [Pairwise, AEDisjoint]

private theorem tensorNodalBasis_ae_eq_cell [Finite E] (e : E) (i : M.TensorNode G₂) :
    fn (M.tensorNodalBasis G₂ i : SobolevEuclidean 2 1 2 Ω) =ᵐ[
        volume.restrict ((M.cells e).cell : Set V)]
      fun x => ∑ j : CellNode, RectangularQ2Pressure.shape (rectangularQ2Box (M.cells e)) j x *
        (Pi.single i 1 : M.TensorNode G₂ → ℝ) (rectangularQ2Node M e j) := by
  classical
  rw [PoissonRectangleQ1Mesh.tensorNodalBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  have h : fn (M.tensorNodalInterpolation G₂ (Pi.single i 1)).val =ᵐ[
      volume.restrict (Ω : Set V)] M.tensorGlued G₂ (M.tensorNodalData G₂ (Pi.single i 1)) :=
    M.fn_tensorInterp G₂ _
  have hCell : fn (M.tensorNodalInterpolation G₂ (Pi.single i 1)).val =ᵐ[
      volume.restrict ((M.cells e).cell : Set V)]
        M.tensorGlued G₂ (M.tensorNodalData G₂ (Pi.single i 1)) :=
    ae_restrict_of_ae_restrict_of_subset (M.cell_le e) h
  refine hCell.trans ?_
  exact (ae_restrict_mem (M.cells e).cell.isOpen.measurableSet).mono fun x hx =>
    tensorGlued_eq_sum M _ e ((rectangularQ2Box_cell _).symm ▸ subset_closure hx)

private theorem tensorNodalBasis_incident [Finite E] (e : E) (j : CellNode) :
    fn (M.tensorNodalBasis G₂ (rectangularQ2Node M e j) : SobolevEuclidean 2 1 2 Ω) =ᵐ[
        volume.restrict ((M.cells e).cell : Set V)]
      RectangularQ2Pressure.shape (rectangularQ2Box (M.cells e)) j := by
  classical
  refine (tensorNodalBasis_ae_eq_cell M e _).trans (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne (fun he => hk (rectangularQ2Node_injective M e he))]
  · simp

private theorem tensorNodalBasis_absent [Finite E] (e : E) (i : M.TensorNode G₂)
    (hi : i ∉ range (rectangularQ2Node M e)) :
    fn (M.tensorNodalBasis G₂ i : SobolevEuclidean 2 1 2 Ω) =ᵐ[
        volume.restrict ((M.cells e).cell : Set V)] 0 := by
  classical
  refine (tensorNodalBasis_ae_eq_cell M e i).trans (Filter.Eventually.of_forall fun x => ?_)
  exact Finset.sum_eq_zero fun j _ => by
    simp [Pi.single_eq_of_ne (show rectangularQ2Node M e j ≠ i from fun h => hi ⟨j, h⟩)]

open scoped Classical in
/-- **Section 10.3** of [elman2014finite], scalar mass in (10.40). On a finite fitted
rectangular mesh, the scalar mass in the conforming biquadratic nodal basis is the
scatter sum of the exact physical nine-node cell masses. -/
theorem rectangularQ2Mass_assembly [Fintype E] :
    poissonMassMatrix (M.tensorNodalBasis G₂) =
      ∑ e, connectivity (rectangularQ2Node M e) *
        RectangularQ2Pressure.cellMass (rectangularQ2Box (M.cells e)) *
        (connectivity (rectangularQ2Node M e))ᵀ := by
  rw [assemblePoissonMassMatrix (rectangleNodalPartition M) _ (rectangularQ2Node M)
    (rectangularQ2Node_injective M) (tensorNodalBasis_absent M)]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  congr 1
  ext i j
  rw [poissonElementMass_apply]
  refine (integral_congr_ae ((tensorNodalBasis_incident M e i).mul
    (tensorNodalBasis_incident M e j))).trans ?_
  exact setIntegral_congr_set (rectangle_ae_eq_box (M.cells e))

private theorem rectangularQ2PhysicalShape_eq (R : PoissonRectangle) (j : CellNode) :
    RectangularQ2Pressure.shape (rectangularQ2Box R) j = Chapter02.rectangleQ2Shape R j := by
  funext x
  let y := R.linearPart.symm (x - R.center)
  have hy := R.linearPart.apply_symm_apply (x - R.center)
  have hx0 : y 0 = (x 0 - R.center 0) / (R.width / 2) := by
    have he := congrArg (fun v : V => v 0) hy
    rw [PoissonRectangle.linearPart_apply, Matrix.cons_val_zero, PiLp.sub_apply] at he
    exact (eq_div_iff (half_pos R.width_pos).ne').2 (by linarith only [he])
  have hx1 : y 1 = (x 1 - R.center 1) / (R.height / 2) := by
    have he := congrArg (fun v : V => v 1) hy
    rw [PoissonRectangle.linearPart_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      PiLp.sub_apply] at he
    exact (eq_div_iff (half_pos R.height_pos).ne').2 (by linarith only [he])
  unfold RectangularQ2Pressure.shape Chapter02.rectangleQ2Shape Approximation.TensorLagrange.shape
  rw [Fin.prod_univ_two]
  change RectangularQ2Pressure.axisShape j.1 (y 0) *
    RectangularQ2Pressure.axisShape j.2 (y 1) = _
  rw [hx0, hx1]

private theorem rectangleQ2Shape_contDiff (R : PoissonRectangle) (i : CellNode) :
    ContDiff ℝ 1 (Chapter02.rectangleQ2Shape R i) := by
  unfold Chapter02.rectangleQ2Shape
  simp only [RectangularQ2Pressure.axisShape_polynomial]
  have hx (k : Fin 2) : ContDiff ℝ 1 (fun x : V => x k) :=
    (EuclideanSpace.proj k : V →L[ℝ] ℝ).contDiff
  fun_prop

open scoped Classical in
/-- The physical gradient Gram matrix of the full conforming rectangular
biquadratic nodal basis is assembled from the integrated cell stiffnesses. -/
theorem rectangularQ2Stiffness_assembly [Fintype E] :
    poissonStiffness (M.tensorNodalBasis G₂) =
      ∑ e, connectivity (rectangularQ2Node M e) *
        Chapter02.rectangleQ2Stiffness (M.cells e) *
        (connectivity (rectangularQ2Node M e))ᵀ := by
  let P := rectangleNodalPartition M
  let φ (i : M.TensorNode G₂) : SobolevEuclidean 2 1 2 Ω := M.tensorNodalBasis G₂ i
  have hAsm := (assemblePoissonGalerkin P φ (rectangularQ2Node M)
    (rectangularQ2Node_injective M) 0 0 0 (tensorNodalBasis_absent M)
    (by simp [P, rectangleNodalPartition, Filter.EventuallyEq])).1
  change (Elliptic.dirichletForm Ω).gramMatrix φ = _
  rw [hAsm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hD (i : CellNode) (a : Fin 2) :
      (weakDeriv (φ (rectangularQ2Node M e i)) (MultiIndexLE.single a) : V → ℝ) =ᵐ[
          volume.restrict ((M.cells e).cell : Set V)]
        fun x => fderiv ℝ (Chapter02.rectangleQ2Shape (M.cells e) i) x
          (EuclideanSpace.single a 1) := by
    let hsub := M.cell_le e
    let u := φ (rectangularQ2Node M e i)
    let w : SobolevEuclidean 2 1 2 (M.cells e).cell :=
      restrictL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 2 volume hsub u
    have hrep : fn w =ᵐ[volume.restrict ((M.cells e).cell : Set V)]
        Chapter02.rectangleQ2Shape (M.cells e) i :=
      (fn_restrictL hsub u).trans ((tensorNodalBasis_incident M e i).trans
        (Filter.EventuallyEq.of_eq (rectangularQ2PhysicalShape_eq (M.cells e) i)))
    exact (weakDeriv_restrictL hsub u (MultiIndexLE.single a)).symm.trans
      (Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn (M.cells e).cell
        (rectangleQ2Shape_contDiff (M.cells e) i).contDiffOn hrep a)
  congr 1
  congr 1
  ext i j
  change (∫ x in ((M.cells e).cell : Set V), ∑ a : Fin 2,
    weakDeriv (φ (rectangularQ2Node M e j)) (MultiIndexLE.single a) x *
    weakDeriv (φ (rectangularQ2Node M e i)) (MultiIndexLE.single a) x) =
    Chapter02.rectangleQ2Stiffness (M.cells e) i j
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (hD i), ae_all_iff.2 (hD j)] with x hi hj
  exact Finset.sum_congr rfl fun a _ => (congrArg₂ (· * ·) (hj a) (hi a)).trans (mul_comm _ _)

open scoped Classical in
/-- **Section 10.3** of [elman2014finite], discussion after (10.41).
For the actual scalar rectangular biquadratic nodal mass $Q$, every coefficient vector $x$
satisfies $\frac14 x^T D x \le x^T Q x \le \frac{25}{16} x^T D x$, where
$D=\operatorname{diag}(Q)$. The bounds are uniform on all finite fitted rectangular meshes. -/
theorem rectangularQ2Mass_diagonalBounds [Finite E] :
    MassDiagonalBounds (1 / 4) (25 / 16) (poissonMassMatrix (M.tensorNodalBasis G₂)) := by
  let := Fintype.ofFinite E
  rw [rectangularQ2Mass_assembly M]
  exact assembledMass_diagonalBounds (rectangularQ2Node M) (rectangularQ2Node_injective M)
    _ fun e => RectangularQ2Pressure.cellMass_diagonalBounds (rectangularQ2Box (M.cells e))

private theorem blockDiagonal_quadratic {J A : Type*} [Fintype J] [Fintype A]
    [DecidableEq A] (Q : A → Matrix J J ℝ) (x : J × A → ℝ) :
    x ⬝ᵥ (blockDiagonal Q *ᵥ x) =
      ∑ a, (fun j => x (j, a)) ⬝ᵥ (Q a *ᵥ fun j => x (j, a)) := by
  have hRow (i : J) (a : A) :
      (blockDiagonal Q *ᵥ x) (i, a) = (Q a *ᵥ fun j => x (j, a)) i := by
    classical
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [dotProduct, Fintype.sum_prod_type_right]
  simp only [hRow, dotProduct]

private theorem massDiagonalBounds_blockDiagonal {J A : Type*} [Fintype J] [Fintype A]
    [DecidableEq J] [DecidableEq A] {c C : ℝ} (Q : A → Matrix J J ℝ)
    (hQ : ∀ a, MassDiagonalBounds c C (Q a)) : MassDiagonalBounds c C (blockDiagonal Q) := by
  have hDiag : diagonal (blockDiagonal Q).diag = blockDiagonal (fun a => diagonal (Q a).diag) := by
    rw [blockDiagonal_diagonal]
    congr 1
    funext p
    simp [Matrix.diag, blockDiagonal_apply]
  intro x
  rw [hDiag, blockDiagonal_quadratic, blockDiagonal_quadratic, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun a _ => (hQ a (fun j => x (j, a))).1,
    Finset.sum_le_sum fun a _ => (hQ a (fun j => x (j, a))).2⟩

section ComponentMass

variable {Ω : Opens V} {E J : Type*} [Finite E] (M : PoissonRectangleQ1Mesh Ω E)
  (nodes : J ↪ M.TensorNode G₂)

/-- The scalar space spanned by the selected physical biquadratic nodal shapes. -/
def rectangularQ2FreeScalarSpace : Submodule ℝ (SobolevEuclidean 2 1 2 Ω) :=
  Submodule.span ℝ (range fun i => (M.tensorNodalBasis G₂ (nodes i) : SobolevEuclidean 2 1 2 Ω))

/-- The retained physical nodal shapes form a basis of their scalar span. -/
def rectangularQ2FreeScalarBasis : Module.Basis J ℝ (rectangularQ2FreeScalarSpace M nodes) :=
  Module.Basis.span (((M.tensorNodalBasis G₂).linearIndependent.comp nodes nodes.injective).map'
    (M.tensorSpace G₂).subtype (Submodule.ker_subtype _))

/-- Each member of the restricted basis has the corresponding full nodal shape. -/
@[simp]
theorem rectangularQ2FreeScalarBasis_apply (i : J) :
    (rectangularQ2FreeScalarBasis M nodes i : SobolevEuclidean 2 1 2 Ω) =
      M.tensorNodalBasis G₂ (nodes i) :=
  Module.Basis.coe_span_apply _ _

/-- The physical component mass repeats the principal scalar mass on the retained nodes. -/
theorem rectangularQ2VelocityMass_eq_blockDiagonal [Finite J] :
    unsteadyVelocityMass Ω (unsteadyComponentVelocityBasis Ω (rectangularQ2FreeScalarBasis M nodes))
      = blockDiagonal (fun _ : Fin 2 =>
          (poissonMassMatrix (M.tensorNodalBasis G₂)).submatrix nodes nodes) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [unsteadyVelocityMass, Matrix.of_apply, unsteadyComponentVelocityBasis_apply,
    unsteadyVelocityMassForm_single, rectangularQ2FreeScalarBasis_apply, blockDiagonal_apply,
    Matrix.submatrix_apply]
  by_cases h : a = b
  · subst b
    simp only [ite_true]
    rfl
  · simp [h, Ne.symm h]

open scoped Classical in
/-- **Section 10.3** of [elman2014finite], discussion after (10.41).
On any subset of the physical nodes of a finite fitted rectangular mesh, the Galerkin
velocity mass in the component biquadratic nodal basis is bounded in quadratic form by
$1/4$ and $25/16$ times its diagonal. -/
theorem rectangularQ2VelocityMass_diagonalBounds [Fintype J] [DecidableEq J] :
    MassDiagonalBounds (1 / 4) (25 / 16)
      (unsteadyVelocityMass Ω
        (unsteadyComponentVelocityBasis Ω (rectangularQ2FreeScalarBasis M nodes))) := by
  rw [rectangularQ2VelocityMass_eq_blockDiagonal]
  exact massDiagonalBounds_blockDiagonal _ fun _ =>
    (rectangularQ2Mass_diagonalBounds M).submatrix nodes.injective

private theorem axisMass_diagonalBounds :
    MassDiagonalBounds (1 / 2) (5 / 4) RectangularQ2Pressure.axisMass := by
  intro x
  rw [RectangularQ2Pressure.axisMass_eq]
  simp only [diag_smul, diagonal_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  constructor <;>
    norm_num [diag, dotProduct, Matrix.mulVec, Fin.sum_univ_three] <;>
    nlinarith [sq_nonneg (x 0 + x 1 * 4 + x 2), sq_nonneg (x 0 - x 2),
      sq_nonneg (x 0 - x 1 * 2 + x 2)]

private theorem cellMass_midRow_bounds (B : AffineQ1Box 2) (x : CellNode → ℝ)
    (hx : ∀ j, j.2 ≠ 1 → x j = 0) :
    (1 / 2 : ℝ) * (x ⬝ᵥ (diagonal (RectangularQ2Pressure.cellMass B).diag *ᵥ x)) ≤
      x ⬝ᵥ (RectangularQ2Pressure.cellMass B *ᵥ x) ∧
    x ⬝ᵥ (RectangularQ2Pressure.cellMass B *ᵥ x) ≤
      (5 / 4 : ℝ) * (x ⬝ᵥ (diagonal (RectangularQ2Pressure.cellMass B).diag *ᵥ x)) := by
  let A := RectangularQ2Pressure.axisMass
  let y : Fin 3 → ℝ := fun i => x (i, 1)
  let c := B.jacobian * A 1 1
  have hc : 0 ≤ c := by
    have ha : 0 ≤ A 1 1 := by norm_num [A, RectangularQ2Pressure.axisMass_eq]
    exact mul_nonneg B.jacobian_pos.le ha
  let C := RectangularQ2Pressure.cellMass B
  have hentry (i j : Fin 3) : C (i, 1) (j, 1) = c * A i j := by
    rw [show C = B.jacobian • (A ⊗ₖ A) from RectangularQ2Pressure.cellMass_eq B]
    change B.jacobian * (A i j * A 1 1) = c * A i j
    dsimp only [c]
    ring
  have hsum (f : CellNode → ℝ) :
      (∑ j, f j * x j) = ∑ i, f (i, 1) * y i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_three, hx (i, 0) (show (0 : Fin 3) ≠ 1 by decide),
      hx (i, 2) (show (2 : Fin 3) ≠ 1 by decide)]
    simp [y]
  have hfull : x ⬝ᵥ (C *ᵥ x) = c * (y ⬝ᵥ (A *ᵥ y)) := by
    rw [dotProduct]
    simp_rw [mul_comm (x _) ((C *ᵥ x) _)]
    rw [hsum]
    simp_rw [mulVec, dotProduct, hsum, hentry, mul_assoc, ← Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec, dotProduct]
    ring
  have hdiag : x ⬝ᵥ (diagonal C.diag *ᵥ x) = c * (y ⬝ᵥ (diagonal A.diag *ᵥ y)) := by
    simp only [dotProduct, mulVec_diagonal, Matrix.diag]
    simp_rw [← mul_assoc, mul_comm (x _) (C _ _)]
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hentry]
    ring
  change (1 / 2 : ℝ) * (x ⬝ᵥ (diagonal C.diag *ᵥ x)) ≤ x ⬝ᵥ (C *ᵥ x) ∧
    x ⬝ᵥ (C *ᵥ x) ≤ (5 / 4 : ℝ) * (x ⬝ᵥ (diagonal C.diag *ᵥ x))
  rw [hfull, hdiag, mul_left_comm (1 / 2 : ℝ), mul_left_comm (5 / 4 : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left (axisMass_diagonalBounds y).1 hc,
    mul_le_mul_of_nonneg_left (axisMass_diagonalBounds y).2 hc⟩

open scoped Classical in
/-- If the retained physical nodes occur only on the middle row of each
incident cell, the homogeneous tensor mass inherits the one-axis constants. -/
theorem rectangularQ2VelocityMass_middleRow_diagonalBounds [Fintype J] [DecidableEq J]
    (hrow : ∀ e j, rectangularQ2Node M e j ∈ range nodes → j.2 = 1) :
    MassDiagonalBounds (1 / 2) (5 / 4)
      (unsteadyVelocityMass Ω
        (unsteadyComponentVelocityBasis Ω (rectangularQ2FreeScalarBasis M nodes))) := by
  let := Fintype.ofFinite E
  rw [rectangularQ2VelocityMass_eq_blockDiagonal]
  apply massDiagonalBounds_blockDiagonal
  intro _
  let A := poissonMassMatrix (M.tensorNodalBasis G₂)
  let P : Matrix (M.TensorNode G₂) J ℝ := connectivity nodes
  have hc (Q : Matrix (M.TensorNode G₂) (M.TensorNode G₂) ℝ) :
      Pᵀ * Q * P = Q.submatrix nodes nodes := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.transpose_apply, mul_ite, ite_mul]
  have hp (Q : Matrix (M.TensorNode G₂) (M.TensorNode G₂) ℝ) (x : J → ℝ) :
      x ⬝ᵥ (Q.submatrix nodes nodes *ᵥ x) = (P *ᵥ x) ⬝ᵥ (Q *ᵥ (P *ᵥ x)) := by
    rw [← hc Q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  intro x
  let z := P *ᵥ x
  change (1 / 2 : ℝ) * (x ⬝ᵥ (diagonal (A.submatrix nodes nodes).diag *ᵥ x)) ≤
    x ⬝ᵥ (A.submatrix nodes nodes *ᵥ x) ∧
    x ⬝ᵥ (A.submatrix nodes nodes *ᵥ x) ≤
      (5 / 4 : ℝ) * (x ⬝ᵥ (diagonal (A.submatrix nodes nodes).diag *ᵥ x))
  rw [diag_submatrix, ← submatrix_diagonal _ nodes nodes.injective, hp, hp]
  change (1 / 2 : ℝ) * (z ⬝ᵥ (diagonal A.diag *ᵥ z)) ≤ z ⬝ᵥ (A *ᵥ z) ∧
    z ⬝ᵥ (A *ᵥ z) ≤ (5 / 4 : ℝ) * (z ⬝ᵥ (diagonal A.diag *ᵥ z))
  let C e := RectangularQ2Pressure.cellMass (rectangularQ2Box (M.cells e))
  let L (e : E) : Matrix (M.TensorNode G₂) CellNode ℝ := connectivity (rectangularQ2Node M e)
  let Q e := L e * C e * (L e)ᵀ
  have hA : A = ∑ e, Q e := rectangularQ2Mass_assembly M
  have hD : diagonal A.diag = ∑ e, L e * diagonal (C e).diag * (L e)ᵀ := by
    rw [hA, diag_sum]
    change (diagonalAddMonoidHom (M.TensorNode G₂) ℝ) (∑ e, (Q e).diag) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    exact diagonal_scatter (rectangularQ2Node_injective M e) (C e)
  have hs (e : E) (D : Matrix CellNode CellNode ℝ) :
      z ⬝ᵥ ((L e * D * (L e)ᵀ) *ᵥ z) =
        (z ∘ rectangularQ2Node M e) ⬝ᵥ (D *ᵥ (z ∘ rectangularQ2Node M e)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
      show (L e)ᵀ *ᵥ z = z ∘ rectangularQ2Node M e from transpose_connectivity_mulVec _ _]
    exact dotProduct_comm _ _
  have hsupport (e : E) (j : CellNode) (hj : j.2 ≠ 1) :
      z (rectangularQ2Node M e j) = 0 := by
    have hn : ∀ i, rectangularQ2Node M e j ≠ nodes i :=
      fun i he => hj (hrow e j ⟨i, he.symm⟩)
    simp [z, P, Matrix.mulVec, dotProduct, hn]
  rw [hD, hA]
  dsimp only [Q]
  simp only [Matrix.sum_mulVec, dotProduct_sum, hs, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun e _ => (cellMass_midRow_bounds _ _ (hsupport e)).1,
    Finset.sum_le_sum fun e _ => (cellMass_midRow_bounds _ _ (hsupport e)).2⟩

end ComponentMass

section Poiseuille

local notation "S" => squareStokesDomain
local notation "T" => squareStokesTraceFamily
local notation "Γ" => poiseuilleOutletᶜ

private theorem measurableSet_outletComplement : MeasurableSet Γ :=
  ((measurableSet_eq_fun (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    measurable_const).inter
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurableSet_Ioo)).compl

private theorem mem_essential_of_frontier {x : V}
    (hx : x ∈ frontier (S : Set V)) (hΓ : x ∈ Γ) : x ∈ poiseuilleEssential := by
  rw [squareStokesDomain.isOpen.frontier_eq] at hx
  obtain ⟨hx₀, hx₁⟩ := (mem_closure_squareDomain_iff x).mp hx.1
  by_cases hl : x 0 = -1
  · exact Or.inl ⟨hl, hx₁⟩
  by_cases hb : x 1 = -1
  · exact Or.inr ⟨hx₀, Or.inl hb⟩
  by_cases ht : x 1 = 1
  · exact Or.inr ⟨hx₀, Or.inr ht⟩
  have hy : x 1 ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hx₁.1 (Ne.symm hb), lt_of_le_of_ne hx₁.2 ht⟩
  by_cases hr : x 0 = 1
  · exact (hΓ ⟨hr, hy⟩).elim
  · exact (hx.2 ⟨⟨lt_of_le_of_ne hx₀.1 (Ne.symm hl), lt_of_le_of_ne hx₀.2 hr⟩, hy⟩).elim

private theorem essential_eqOn_of_ae_eq {f : V → ℝ} (hf : ContinuousOn f (closure (S : Set V)))
    (h : f =ᵐ[squareStokesArclength.restrict Γ] (0 : V → ℝ)) :
    EqOn f 0 poiseuilleEssential := by
  have hArclength : ∀ᵐ x ∂squareStokesArclength, x ∈ Γ → f x = 0 :=
    (ae_restrict_iff' measurableSet_outletComplement).mp h
  let I := Ioo (-1 : ℝ) 1
  let L := planeVector (-1)
  let B := fun t => planeVector t (-1)
  let U := fun t => planeVector t 1
  have hEdge (e : ℝ → V) (he : Continuous e)
      (hμ : (volume.restrict I).map e ≤ squareStokesArclength)
      (hΓ : MapsTo e I Γ) (hcl : MapsTo e (Icc (-1 : ℝ) 1) (closure (S : Set V))) :
      ∀ t ∈ Icc (-1 : ℝ) 1, f (e t) = 0 := by
    have hMap := ae_of_ae_map he.measurable.aemeasurable (hArclength.filter_mono (ae_mono hμ))
    have hZero : f ∘ e =ᵐ[volume.restrict I] (0 : ℝ → ℝ) := by
      filter_upwards [hMap, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hI
      exact ht (hΓ hI)
    have hC : closure I = Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
    have hc : ContinuousOn (f ∘ e) (closure I) :=
      hf.comp he.continuousOn (hC.symm ▸ hcl)
    exact fun t ht => hc.eqOn_closure_of_ae_eq isOpen_Ioo continuousOn_const hZero (hC.symm ▸ ht)
  have hL := hEdge L (by unfold L planeVector; fun_prop) (by
    apply Measure.le_iff'.mpr
    intro s
    simp only [squareStokesArclength, Measure.add_apply]
    exact (le_add_of_nonneg_right zero_le).trans
      ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))) (by
    intro t _
    norm_num [L, poiseuilleOutlet]) (by
    intro t ht
    exact (mem_closure_squareDomain_iff _).mpr (by simp [L, ht]))
  have hB := hEdge B (by unfold B planeVector; fun_prop) (by
    apply Measure.le_iff'.mpr
    intro s
    simp only [squareStokesArclength, Measure.add_apply]
    exact (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)) (by
    intro t _
    norm_num [B, poiseuilleOutlet]) (by
    intro t ht
    exact (mem_closure_squareDomain_iff _).mpr (by simp [B, ht]))
  have hU := hEdge U (by unfold U planeVector; fun_prop) (by
    apply Measure.le_iff'.mpr
    intro s
    simp only [squareStokesArclength, Measure.add_apply]
    exact le_add_of_nonneg_left zero_le) (by
    intro t _
    norm_num [U, poiseuilleOutlet]) (by
    intro t ht
    exact (mem_closure_squareDomain_iff _).mpr (by simp [U, ht]))
  intro x hx
  rcases hx with ⟨hx, ht⟩ | ⟨ht, hx | hx⟩
  · convert hL (x 1) ht using 1
    apply congrArg f
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [L, hx]
  · convert hB (x 0) ht using 1
    apply congrArg f
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [B, hx]
  · convert hU (x 0) ht using 1
    apply congrArg f
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [U, hx]

private theorem squareTrace_zero_iff {u : SobolevEuclidean 2 1 2 S} {f : V → ℝ}
    (hf : ContinuousOn f (closure (S : Set V)))
    (hu : fn u =ᵐ[volume.restrict (S : Set V)] f) :
    poissonBoundaryTrace T Γ u = 0 ↔ EqOn f 0 poiseuilleEssential := by
  have ht := (poissonBoundaryTrace_ae_eq T Γ u).trans
    (ae_restrict_of_ae (squareStokesTraceFamily.traceL_ae_eq 2 ENNReal.ofNat_ne_top u f hu hf))
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ⟨fun h => essential_eqOn_of_ae_eq hf (ht.symm.trans h), fun h => ht.trans ?_⟩
  filter_upwards [ae_restrict_of_ae squareStokesBoundaryData.ae_mem_frontier,
    ae_restrict_mem measurableSet_outletComplement] with x hx hΓ
  exact h (mem_essential_of_frontier hx hΓ)

variable {I : Type*} (P : PoissonRectangleQ1Mesh S I)

private theorem tensorGlued_eq_zero_on_support (a : P.TensorNode G₂ → ℝ)
    (l : V →L[ℝ] ℝ) {x : V} (hx : x ∈ closure (S : Set V))
    (hmax : ∀ y ∈ closure (S : Set V), l y ≤ l x)
    (ha : ∀ i : P.TensorNode G₂, l i.val = l x → a i = 0) :
    P.tensorGlued G₂ (P.tensorNodalData G₂ a) x = 0 := by
  rw [P.triangulation.closure_eq_iUnion_closedK] at hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  let e := P.owner k
  have hx' : x ∈ (rectangularQ2Box (P.cells e)).cell :=
    (rectangularQ2Box_cell _).symm ▸ P.triangle_in_cell k hk
  rw [tensorGlued_eq_sum P a e hx']
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hz : RectangularQ2Pressure.shape (rectangularQ2Box (P.cells e)) j x = 0
  · rw [hz, zero_mul]
  · have he := RectangularQ2Pressure.physicalNode_mem_supportingLine_of_shape_ne_zero
      (rectangularQ2Box (P.cells e)) l hx'
      (fun y hy => hmax y (closure_mono (P.cell_le e) (rectangularQ2Box_cell _ ▸ hy))) j hz
    have hn : l (rectangularQ2Node P e j).val = l x := by
      change l ((P.cells e).tensorNode G₂ (cellTensorIndex j)) = l x
      rw [tensorNode_eq_physicalNode]
      exact he
    rw [ha _ hn, mul_zero]

private theorem tensorGlued_eq_zero_on_essential (a : P.TensorNode G₂ → ℝ)
    (ha : ∀ i : P.TensorNode G₂, i.val ∈ poiseuilleEssential → a i = 0) :
    EqOn (P.tensorGlued G₂ (P.tensorNodalData G₂ a)) 0 poiseuilleEssential := by
  have hNode (i : P.TensorNode G₂) : i.val ∈ closure (S : Set V) := by
    obtain ⟨⟨e, j⟩, hj⟩ := i.property
    exact hj ▸ closure_mono (P.cell_le e) ((P.cells e).tensorNode_mem_closure_cell G₂ j)
  intro x hx
  rcases hx with ⟨hx₀, hx₁⟩ | ⟨hx₀, hx₁ | hx₁⟩
  · have hxcl := (mem_closure_squareDomain_iff x).mpr ⟨by simp [hx₀], hx₁⟩
    apply tensorGlued_eq_zero_on_support P a (-(EuclideanSpace.proj 0)) hxcl
    · intro y hy
      change -(y 0) ≤ -(x 0)
      rw [hx₀]
      exact neg_le_neg ((mem_closure_squareDomain_iff y).mp hy).1.1
    · intro i hi
      exact ha i (Or.inl ⟨(neg_inj.mp hi).trans hx₀, ((mem_closure_squareDomain_iff _).mp
        (hNode i)).2⟩)
  · have hxcl := (mem_closure_squareDomain_iff x).mpr ⟨hx₀, by simp [hx₁]⟩
    apply tensorGlued_eq_zero_on_support P a (-(EuclideanSpace.proj 1)) hxcl
    · intro y hy
      change -(y 1) ≤ -(x 1)
      rw [hx₁]
      exact neg_le_neg ((mem_closure_squareDomain_iff y).mp hy).2.1
    · intro i hi
      exact ha i (Or.inr ⟨((mem_closure_squareDomain_iff _).mp (hNode i)).1,
        Or.inl ((neg_inj.mp hi).trans hx₁)⟩)
  · have hxcl := (mem_closure_squareDomain_iff x).mpr ⟨hx₀, by simp [hx₁]⟩
    apply tensorGlued_eq_zero_on_support P a (EuclideanSpace.proj 1) hxcl
    · intro y hy
      change y 1 ≤ x 1
      rw [hx₁]
      exact ((mem_closure_squareDomain_iff y).mp hy).2.2
    · intro i hi
      exact ha i (Or.inr ⟨((mem_closure_squareDomain_iff _).mp (hNode i)).1, Or.inr (hi.trans hx₁)⟩)

private theorem poiseuilleQ2Interpolation_trace_zero_iff (a : P.TensorNode G₂ → ℝ) :
    poissonBoundaryTrace T Γ (P.tensorNodalInterpolation G₂ a).val = 0 ↔
      ∀ i : P.TensorNode G₂, i.val ∈ poiseuilleEssential → a i = 0 := by
  change poissonBoundaryTrace T Γ (P.tensorInterp G₂ (P.tensorNodalData G₂ a)) = 0 ↔ _
  rw [squareTrace_zero_iff (P.continuousOn_tensorGlued G₂ _) (P.fn_tensorInterp G₂ _)]
  refine ⟨fun h i hi => ?_, tensorGlued_eq_zero_on_essential P a⟩
  have hz := h hi
  obtain ⟨⟨e, j⟩, hj⟩ := i.property
  change (P.cells e).tensorNode G₂ j = i.val at hj
  rw [← hj, P.tensorGlued_node, hj, P.tensorNodalData_apply G₂ a i] at hz
  exact hz

/-- The mixed Poiseuille degrees of freedom retain the interior nodes and those on
the open right outlet. The inlet and both horizontal walls include their corner nodes. -/
abbrev PoiseuilleQ2FreeNode := {i : P.TensorNode G₂ // i.val ∉ poiseuilleEssential}

/-- The free Poiseuille node numbering embeds in the common tensor numbering. -/
def poiseuilleQ2FreeNodes : PoiseuilleQ2FreeNode P ↪ P.TensorNode G₂ :=
  ⟨Subtype.val, Subtype.val_injective⟩

variable [Finite I]

private theorem poiseuilleQ2FreeScalar_mem_iff (u : SobolevEuclidean 2 1 2 S) :
    u ∈ rectangularQ2FreeScalarSpace P (poiseuilleQ2FreeNodes P) ↔
      u ∈ P.tensorSpace G₂ ∧ poissonBoundaryTrace T Γ u = 0 := by
  classical
  let X := P.tensorSpace G₂
  let Y := rectangularQ2FreeScalarSpace P (poiseuilleQ2FreeNodes P)
  let φ := P.tensorNodalBasis G₂
  have hCoords : φ.equivFun.symm = P.tensorNodalInterpolation G₂ := by
    change (P.tensorNodalBasis G₂).equivFun.symm = _
    rw [PoissonRectangleQ1Mesh.tensorNodalBasis, Module.Basis.equivFun_ofEquivFun,
      LinearEquiv.symm_symm]
  constructor
  · have hSpan : Y ≤ X ⊓ (poissonBoundaryTrace T Γ).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨(φ i.val).property, ?_⟩
      change poissonBoundaryTrace T Γ (φ i.val).val = 0
      have hBasis : φ i.val = P.tensorNodalInterpolation G₂ (Pi.single i.val 1) := by
        change P.tensorNodalBasis G₂ i.val = _
        rw [PoissonRectangleQ1Mesh.tensorNodalBasis, Module.Basis.coe_ofEquivFun,
          LinearEquiv.symm_symm]
      rw [hBasis, poiseuilleQ2Interpolation_trace_zero_iff]
      intro j hj
      apply Pi.single_eq_of_ne
      intro h
      exact i.property (by rwa [← h])
    exact fun h => hSpan h
  · rintro ⟨hu, htu⟩
    let w : X := ⟨u, hu⟩
    let a := φ.equivFun w
    have hInterp : P.tensorNodalInterpolation G₂ a = w := by
      rw [← hCoords, LinearEquiv.symm_apply_apply]
    have ha : ∀ i : P.TensorNode G₂, i.val ∈ poiseuilleEssential → a i = 0 :=
      (poiseuilleQ2Interpolation_trace_zero_iff P a).mp (hInterp.symm ▸ htu)
    have hsum : (∑ i, a i • (φ i : SobolevEuclidean 2 1 2 S)) = u := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg X.subtype (φ.sum_equivFun w)
    change u ∈ Y
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val ∈ poiseuilleEssential
    · rw [ha i hi, zero_smul]
      exact Y.zero_mem
    · exact Y.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

/-- Retaining the free scalar shapes in both components gives exactly the mixed
Poiseuille velocity space with its physical homogeneous essential trace. -/
theorem poiseuilleQ2ComponentSpace_eq_mixed :
    unsteadyComponentVelocitySpace S (rectangularQ2FreeScalarSpace P (poiseuilleQ2FreeNodes P)) =
      stokesRectangleQ2MixedTestSpace P T Γ := by
  ext u
  change (∀ a, u a ∈ rectangularQ2FreeScalarSpace P (poiseuilleQ2FreeNodes P)) ↔
    (∀ a, u a ∈ P.tensorSpace G₂) ∧ stokesBoundaryTrace S T Γ u = 0
  simp only [poiseuilleQ2FreeScalar_mem_iff]
  constructor
  · intro h
    refine ⟨fun a => (h a).1, ?_⟩
    apply PiLp.ext
    intro a
    simpa only [stokesBoundaryTrace_apply, PiLp.zero_apply] using (h a).2
  · rintro ⟨hu, ht⟩ a
    refine ⟨hu a, ?_⟩
    have h := congrArg
      (fun v : StokesBoundaryValues (squareStokesBoundaryData.σ.restrict Γ) => v a) ht
    simpa only [stokesBoundaryTrace_apply, PiLp.zero_apply] using h

/-- **Section 10.3** of [elman2014finite], the velocity basis in (10.39).
Each free physical node supplies one biquadratic shape in each coordinate direction
of the actual homogeneous mixed Poiseuille test space. -/
def poiseuilleQ2VelocityBasis :
    Module.Basis (PoiseuilleQ2FreeNode P × Fin 2) ℝ (stokesRectangleQ2MixedTestSpace P T Γ) :=
  (unsteadyComponentVelocityBasis S (rectangularQ2FreeScalarBasis P (poiseuilleQ2FreeNodes P))).map
    (LinearEquiv.ofEq _ _ (poiseuilleQ2ComponentSpace_eq_mixed P))

/-- The mixed nodal basis member is the retained scalar shape in its chosen direction. -/
theorem poiseuilleQ2VelocityBasis_apply (i : PoiseuilleQ2FreeNode P) (a : Fin 2) :
    (poiseuilleQ2VelocityBasis P (i, a) : StokesVelocity S) =
      PiLp.single 2 a (P.tensorNodalBasis G₂ i.val : SobolevEuclidean 2 1 2 S) := by
  change (unsteadyComponentVelocityBasis S
    (rectangularQ2FreeScalarBasis P (poiseuilleQ2FreeNodes P)) (i, a) : StokesVelocity S) = _
  rw [unsteadyComponentVelocityBasis_apply, rectangularQ2FreeScalarBasis_apply]
  rfl

/-- The mass in the mixed Poiseuille nodal basis repeats the physical principal scalar
mass for the free nodes in each velocity component. -/
theorem poiseuilleQ2VelocityMass_eq_blockDiagonal :
    unsteadyVelocityMass S (poiseuilleQ2VelocityBasis P) =
      blockDiagonal (fun _ : Fin 2 =>
        (poissonMassMatrix (P.tensorNodalBasis G₂)).submatrix
          (poiseuilleQ2FreeNodes P) (poiseuilleQ2FreeNodes P)) :=
  rectangularQ2VelocityMass_eq_blockDiagonal P (poiseuilleQ2FreeNodes P)

open scoped Classical in
/-- **Section 10.3** of [elman2014finite], discussion after (10.41).
For every finite fitted rectangular mesh of the Poiseuille square, let $Q$ be the mass
in the free mixed velocity basis and $D=\operatorname{diag}(Q)$. Every velocity coefficient
vector satisfies $\frac14 x^T D x \le x^T Q x \le \frac{25}{16} x^T D x$. -/
theorem poiseuilleQ2VelocityMass_diagonalBounds :
    MassDiagonalBounds (1 / 4) (25 / 16)
      (unsteadyVelocityMass S (poiseuilleQ2VelocityBasis P)) :=
  rectangularQ2VelocityMass_diagonalBounds P (poiseuilleQ2FreeNodes P)

end Poiseuille

end
end ElmanSilvesterWathen.Chapter10
