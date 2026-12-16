/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.FiniteElement.Conforming.Triangulation
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.TensorPressureMass

/-!
# Elman, Silvester and Wathen, Chapter 4: Rectangular biquadratic pressure mass

Remark 4.4 of [elman2014finite] gives the mass-to-diagonal constants for rectangular $Q_2$ pressure
approximation. The actual endpoint and midpoint Lagrange products give three one-axis eigenvalues.
Their two-axis products give the sharp cell constants $1/4$ and $25/16$ in (4.24).
-/

namespace ElmanSilvesterWathen.Chapter04
namespace RectangularQ2Pressure

open Approximation Chapter01 Matrix MeasureTheory Set
open scoped Matrix Kronecker

/-- Indices of the nine product nodes, including the four edge midpoints
and the cell center. -/
abbrev CellNode := Fin 3 × Fin 3

local notation "Plane" => FlowSpace 2

/-- The actual one-axis endpoint and midpoint Lagrange shape. -/
noncomputable def axisShape (i : Fin 3) (t : ℝ) : ℝ :=
  (Lagrange.basis Finset.univ q2Axis i).eval t

private noncomputable def a₀ : Fin 3 → ℝ := ![0, 1, 0]
private noncomputable def a₁ : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]
private noncomputable def a₂ : Fin 3 → ℝ := ![1 / 2, -1, 1 / 2]

private theorem axisShape_eq (i : Fin 3) (t : ℝ) :
    axisShape i t = a₂ i * t ^ 2 + a₁ i * t + a₀ i := by
  unfold axisShape
  fin_cases i
  · change (Lagrange.basis Finset.univ q2Axis 0).eval t = _
    rw [Lagrange.basis, show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide]
    norm_num [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Lagrange.basisDivisor, q2Axis, a₀, a₁, a₂]
    ring
  · change (Lagrange.basis Finset.univ q2Axis 1).eval t = _
    rw [Lagrange.basis, show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide]
    norm_num [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Lagrange.basisDivisor, q2Axis, a₀, a₁, a₂]
    ring
  · change (Lagrange.basis Finset.univ q2Axis 2).eval t = _
    rw [Lagrange.basis, show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
    norm_num [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Lagrange.basisDivisor, q2Axis, a₀, a₁, a₂]
    ring

/-- The endpoint and midpoint shapes have these quadratic Lagrange coefficients. -/
theorem axisShape_polynomial (i : Fin 3) (t : ℝ) :
    axisShape i t = (![1 / 2, -1, 1 / 2] : Fin 3 → ℝ) i * t ^ 2 +
      (![(-1 : ℝ) / 2, 0, 1 / 2] : Fin 3 → ℝ) i * t + (![0, 1, 0] : Fin 3 → ℝ) i :=
  axisShape_eq i t

/-- The one-axis Gram matrix uses ordinary volume on the reference interval. -/
noncomputable def axisMass : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ∫ t in Icc (-1 : ℝ) 1, axisShape i t * axisShape j t

/-- Integrating the endpoint and midpoint Lagrange polynomials gives the exact
one-axis mass. The endpoint-to-endpoint off-diagonal entry is negative. -/
theorem axisMass_eq :
    axisMass = (1 / 15 : ℝ) • !![4, 2, -1; 2, 16, 2; -1, 2, 4] := by
  ext i j
  change (∫ t in Icc (-1 : ℝ) 1, axisShape i t * axisShape j t) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  let a := a₂ i * a₂ j
  let b := a₂ i * a₁ j + a₁ i * a₂ j
  let c := a₂ i * a₀ j + a₁ i * a₁ j + a₀ i * a₂ j
  let d := a₁ i * a₀ j + a₀ i * a₁ j
  let e := a₀ i * a₀ j
  let F := fun x : ℝ => a * x ^ 5 / 5 + b * x ^ 4 / 4 + c * x ^ 3 / 3 + d * x ^ 2 / 2 + e * x
  have hF (x : ℝ) : HasDerivAt F (axisShape i x * axisShape j x) x := by
    have h₄ := ((hasDerivAt_pow 5 x).const_mul a).div_const 5
    have h₃ := ((hasDerivAt_pow 4 x).const_mul b).div_const 4
    have h₂ := ((hasDerivAt_pow 3 x).const_mul c).div_const 3
    have h₁ := ((hasDerivAt_pow 2 x).const_mul d).div_const 2
    have h₀ := (hasDerivAt_id x).const_mul e
    refine ((((h₄.add h₃).add h₂).add h₁).add h₀).congr_deriv ?_
    simp only [axisShape_eq, a, b, c, d, e]
    push_cast
    ring
  have hc : Continuous (fun x => axisShape i x * axisShape j x) := by
    simp only [axisShape_eq]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (hc.intervalIntegrable _ _)]
  fin_cases i <;> fin_cases j <;> norm_num [F, a, b, c, d, e, a₀, a₁, a₂, smul_eq_mul]

/-- On a physical interval obtained by scaling the reference coordinate by
$s>0$, the integral is $s$ times the reference Gram entry. -/
theorem axisMass_physical (m s : ℝ) (hs : 0 < s) (i j : Fin 3) :
    (∫ x in Icc (m - s) (m + s),
      axisShape i ((x - m) / s) * axisShape j ((x - m) / s)) = s * axisMass i j := by
  let f : ℝ → ℝ := fun x => axisShape i ((x - m) / s) * axisShape j ((x - m) / s)
  change (∫ x in Icc (m - s) (m + s), f x) =
    s * (∫ x in Icc (-1 : ℝ) 1, axisShape i x * axisShape j x)
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : m - s ≤ m + s),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have he : (fun x => f (s * x + m)) = fun x => axisShape i x * axisShape j x := by
    funext x
    simp only [f, add_sub_cancel_right, mul_div_cancel_left₀ _ hs.ne']
  have h := intervalIntegral.mul_integral_comp_mul_add (f := f) (a := -1) (b := 1) s m
  simpa only [he, mul_neg, mul_one, sub_eq_add_neg, add_comm (-s) m, add_comm s m] using h.symm

private def tensorIndex (i : CellNode) : Fin 2 → Fin 3 := ![i.1, i.2]

private theorem tensorIndex_injective : Function.Injective tensorIndex := by
  intro i j h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- The physical image of a $Q_2$ endpoint, edge midpoint, or center node. -/
def physicalNode (B : AffineQ1Box 2) (i : CellNode) : Plane :=
  B.map (poissonReferenceTensorNode q2Axis (tensorIndex i))

/-- The tensor Lagrange polynomial evaluated in the inverse affine coordinates. -/
noncomputable def shape (B : AffineQ1Box 2) (i : CellNode) (x : Plane) : ℝ :=
  TensorLagrange.shape q2Axis (tensorIndex i) (B.linearPart.symm (x - B.center)).ofLp

/-- The affine map preserves distinctness of the nine physical nodes. -/
theorem physicalNode_injective (B : AffineQ1Box 2) : Function.Injective (physicalNode B) := by
  intro i j h
  have he := B.linearPart.injective (add_right_cancel h)
  apply tensorIndex_injective
  funext k
  apply q2Axis_injective
  exact congrArg (fun x : Plane => x k) he

/-- All nine physical nodes lie in the closed cell. -/
theorem physicalNode_mem_cell (B : AffineQ1Box 2) (i : CellNode) :
    physicalNode B i ∈ B.cell := by
  refine ⟨_, Set.mem_pi.mpr fun a _ => ?_, rfl⟩
  change q2Axis (tensorIndex i a) ∈ Icc (-1 : ℝ) 1
  generalize tensorIndex i a = k
  fin_cases k <;> norm_num [q2Axis]

private theorem shape_pullback (B : AffineQ1Box 2) (i : CellNode) (x : Plane) :
    shape B i (B.map x) = TensorLagrange.shape q2Axis (tensorIndex i) x.ofLp := by
  simp [shape, AffineQ1Box.map]

/-- The physical cell polynomials satisfy the nodal Kronecker rule. -/
theorem shape_node (B : AffineQ1Box 2) (i j : CellNode) :
    shape B i (physicalNode B j) = if i = j then 1 else 0 := by
  rw [physicalNode, shape_pullback]
  change TensorLagrange.shape q2Axis (tensorIndex i)
    (TensorLagrange.node q2Axis (tensorIndex j)) = _
  have h := TensorLagrange.isNodalBasis (ι := Fin 2) q2Axis_injective
  by_cases hij : i = j
  · subst j
    simpa using h.eval_self (tensorIndex i)
  · rw [ite_eq_right hij]
    exact h.eval_of_ne _ _ (fun he => hij (tensorIndex_injective he))

/-- Each physical nodal polynomial is continuous. -/
theorem continuous_shape (B : AffineQ1Box 2) (i : CellNode) : Continuous (shape B i) :=
  ((referenceTensorShape_contDiff q2Axis (tensorIndex i) 1).continuous).comp
    (B.linearPart.symm.continuous.comp (continuous_id.sub continuous_const))

/-- The local physical pressure mass integrates the actual tensor shapes. -/
noncomputable def cellMass (B : AffineQ1Box 2) : Matrix CellNode CellNode ℝ :=
  Matrix.of fun i j => ∫ x in B.cell, shape B i x * shape B j x

private theorem reference_mass (i j : CellNode) :
    (∫ x in AffineQ1Box.reference 2, TensorLagrange.shape q2Axis (tensorIndex i) x.ofLp *
      TensorLagrange.shape q2Axis (tensorIndex j) x.ofLp) =
      axisMass i.1 j.1 * axisMass i.2 j.2 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  rw [AffineQ1Box.reference, (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb
    e.measurableEmbedding (fun y => TensorLagrange.shape q2Axis (tensorIndex i) y *
      TensorLagrange.shape q2Axis (tensorIndex j) y)]
  change (∫ x, _ ∂((Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)).restrict
    (Set.univ.pi fun _ => Icc (-1 : ℝ) 1))) = _
  rw [Measure.restrict_pi_pi]
  change (∫ x, (∏ a, axisShape (tensorIndex i a) (x a)) *
    (∏ a, axisShape (tensorIndex j a) (x a)) ∂
      (Measure.pi fun _ : Fin 2 => volume.restrict (Icc (-1 : ℝ) 1))) = _
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun (a : Fin 2) t =>
    axisShape (tensorIndex i a) t * axisShape (tensorIndex j a) t)]
  rw [Fin.prod_univ_two]
  rfl

/-- The exact physical cell mass is the product of the axis Gram matrices
times the absolute affine Jacobian. -/
theorem cellMass_eq (B : AffineQ1Box 2) :
    cellMass B = B.jacobian • (axisMass ⊗ₖ axisMass) := by
  have hder (x : Plane) (_ : x ∈ AffineQ1Box.reference 2) :
      HasFDerivWithinAt B.map B.linearPart.toContinuousLinearMap (AffineQ1Box.reference 2) x :=
    (B.linearPart.toContinuousLinearMap.hasFDerivAt.add_const B.center).hasFDerivWithinAt
  have hinj : Function.Injective B.map :=
    fun _ _ h => B.linearPart.injective (add_right_cancel h)
  ext i j
  change (∫ x in B.map '' AffineQ1Box.reference 2, _) =
    B.jacobian * (axisMass i.1 j.1 * axisMass i.2 j.2)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    (AffineQ1Box.isCompact_reference 2).isClosed.measurableSet hder hinj.injOn]
  simp only [smul_eq_mul, shape_pullback]
  rw [integral_const_mul, reference_mass, AffineQ1Box.jacobian]

section Spectrum

/-- The symmetric one-axis mass normalized by the inverse square roots of
its actual diagonal entries. -/
noncomputable def scaledAxisMass : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1 / 4, -1 / 4; 1 / 4, 1, 1 / 4; -1 / 4, 1 / 4, 1]

/-- Relative diagonal square-root weights, ordered endpoint, midpoint, endpoint. -/
def axisScale : Fin 3 → ℝ := ![1, 2, 1]

/-- The one-axis Gram factorization exhibits the physical diagonal normalization. -/
theorem axisMass_factor :
    axisMass = (4 / 15 : ℝ) • (diagonal axisScale * scaledAxisMass * diagonal axisScale) := by
  ext i j
  rw [axisMass_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num [axisScale, scaledAxisMass]

/-- The symmetrically diagonal-normalized two-axis mass. -/
noncomputable def scaledMass : Matrix CellNode CellNode ℝ := scaledAxisMass ⊗ₖ scaledAxisMass

private def axisModes : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; -1, 0, 2; 1, -1, 1]

private noncomputable def axisWeight : Fin 3 → ℝ := ![1 / 3, 1 / 2, 1 / 6]

/-- The one-axis eigenvalues, indexed with their multiplicities. -/
noncomputable def axisEigenvalue : Fin 3 → ℝ := ![1 / 2, 5 / 4, 5 / 4]

private theorem axis_orthogonality :
    axisModes * diagonal axisWeight * axisModesᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [axisModes, axisWeight, Matrix.one_apply]

private theorem axis_diagonalization :
    axisModes * diagonal (fun k => axisWeight k * axisEigenvalue k) * axisModesᵀ =
      scaledAxisMass := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [axisModes, axisWeight, axisEigenvalue, scaledAxisMass]

/-- The exact characteristic polynomial for one normalized axis. -/
theorem scaledAxisMass_charpoly :
    scaledAxisMass.charpoly =
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) *
        (Polynomial.X - Polynomial.C (5 / 4 : ℝ)) ^ 2 := by
  let V := diagonal axisWeight * axisModesᵀ
  have hWV : axisModes * V = 1 := by simpa only [V, ← Matrix.mul_assoc] using axis_orthogonality
  have hVW : V * axisModes = 1 := mul_eq_one_comm.mp hWV
  have hQ : axisModes * diagonal axisEigenvalue * V = scaledAxisMass := by
    dsimp only [V]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc axisModes, Matrix.diagonal_mul_diagonal]
    simpa only [Pi.mul_apply, mul_comm] using axis_diagonalization
  rw [← hQ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVW, one_mul, Matrix.charpoly_diagonal,
    Fin.prod_univ_three]
  norm_num [axisEigenvalue]
  ring

private def modes : Matrix CellNode CellNode ℝ := axisModes ⊗ₖ axisModes

private noncomputable def weight (k : CellNode) : ℝ := axisWeight k.1 * axisWeight k.2

/-- The two-axis spectrum consists of all products of the one-axis eigenvalues. -/
noncomputable def eigenvalue (k : CellNode) : ℝ := axisEigenvalue k.1 * axisEigenvalue k.2

private theorem orthogonality : modes * diagonal weight * modesᵀ = 1 := by
  change (axisModes ⊗ₖ axisModes) * diagonal (fun k : CellNode =>
    axisWeight k.1 * axisWeight k.2) * (axisModesᵀ ⊗ₖ axisModesᵀ) = _
  rw [← diagonal_kronecker_diagonal, ← mul_kronecker_mul, ← mul_kronecker_mul,
    axis_orthogonality, one_kronecker_one]

private theorem diagonalization :
    modes * diagonal (fun k => weight k * eigenvalue k) * modesᵀ = scaledMass := by
  have he (k : CellNode) : weight k * eigenvalue k =
      (axisWeight k.1 * axisEigenvalue k.1) * (axisWeight k.2 * axisEigenvalue k.2) := by
    unfold weight eigenvalue
    ring
  simp only [he]
  change (axisModes ⊗ₖ axisModes) * diagonal (fun k : CellNode =>
    (axisWeight k.1 * axisEigenvalue k.1) * (axisWeight k.2 * axisEigenvalue k.2)) *
    (axisModesᵀ ⊗ₖ axisModesᵀ) = _
  let u (k : Fin 3) := axisWeight k * axisEigenvalue k
  rw [← diagonal_kronecker_diagonal u u, ← mul_kronecker_mul, ← mul_kronecker_mul,
    axis_diagonalization, scaledMass]

/-- The two-axis normalized characteristic polynomial counts all nine
tensor eigenvalues, including repeated roots. -/
theorem scaledMass_charpoly :
    scaledMass.charpoly =
      ∏ k : CellNode, (Polynomial.X - Polynomial.C (eigenvalue k)) := by
  let V := diagonal weight * modesᵀ
  have hWV : modes * V = 1 := by simpa only [V, ← Matrix.mul_assoc] using orthogonality
  have hVW : V * modes = 1 := mul_eq_one_comm.mp hWV
  have hQ : modes * diagonal eigenvalue * V = scaledMass := by
    dsimp only [V]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc modes, Matrix.diagonal_mul_diagonal]
    simpa only [Pi.mul_apply, mul_comm] using diagonalization
  rw [← hQ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVW, one_mul, Matrix.charpoly_diagonal]

/-- The squared diagonal mass ratios and their multiplicities are
$1/4$ once, $5/8$ four times, and $25/16$ four times. -/
theorem scaledMass_charpoly_explicit :
    scaledMass.charpoly =
      (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) *
        (Polynomial.X - Polynomial.C (5 / 8 : ℝ)) ^ 4 *
        (Polynomial.X - Polynomial.C (25 / 16 : ℝ)) ^ 4 := by
  rw [scaledMass_charpoly, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, eigenvalue, axisEigenvalue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

private theorem weight_nonneg (k : CellNode) : 0 ≤ weight k := by
  have h (i : Fin 3) : 0 ≤ axisWeight i := by fin_cases i <;> norm_num [axisWeight]
  exact mul_nonneg (h k.1) (h k.2)

private theorem eigenvalue_bounds (k : CellNode) :
    (1 / 4 : ℝ) ≤ eigenvalue k ∧ eigenvalue k ≤ 25 / 16 := by
  rcases k with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [eigenvalue, axisEigenvalue]

private theorem dotProduct_congr {J : Type*} [Fintype J] (W A : Matrix J J ℝ) (x : J → ℝ) :
    x ⬝ᵥ ((W * A * Wᵀ) *ᵥ x) = (Wᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Wᵀ *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

private theorem scaledMass_quadratic_bounds (x : CellNode → ℝ) :
    (1 / 4 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (scaledMass *ᵥ x) ∧
      x ⬝ᵥ (scaledMass *ᵥ x) ≤ (25 / 16 : ℝ) * (x ⬝ᵥ x) := by
  let y := modesᵀ *ᵥ x
  have h₀ : x ⬝ᵥ x = ∑ k, weight k * (y k * y k) := by
    conv_lhs =>
      arg 2
      rw [← one_mulVec x, ← orthogonality]
    rw [dotProduct_congr]
    simp only [dotProduct, Matrix.mulVec_diagonal, y]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h₁ : x ⬝ᵥ (scaledMass *ᵥ x) = ∑ k, (weight k * (y k * y k)) * eigenvalue k := by
    rw [← diagonalization, dotProduct_congr]
    simp only [dotProduct, Matrix.mulVec_diagonal, y]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h₀, h₁, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro k _
    rw [mul_comm (1 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (eigenvalue_bounds k).1
      (mul_nonneg (weight_nonneg k) (mul_self_nonneg _))
  · apply Finset.sum_le_sum
    intro k _
    rw [mul_comm (25 / 16 : ℝ)]
    exact mul_le_mul_of_nonneg_left (eigenvalue_bounds k).2
      (mul_nonneg (weight_nonneg k) (mul_self_nonneg _))

/-- The square-root weights of the tensor cell diagonal after removing the common area factor. -/
def nodeScale (i : CellNode) : ℝ := axisScale i.1 * axisScale i.2

private theorem nodeScale_pos (i : CellNode) : 0 < nodeScale i := by
  have h (a : Fin 3) : 0 < axisScale a := by fin_cases a <;> norm_num [axisScale]
  exact mul_pos (h i.1) (h i.2)

/-- The physical cell mass factors through the diagonal square-root weights. -/
theorem cellMass_factor (B : AffineQ1Box 2) :
    cellMass B = (4 * volume.real B.cell / 225) •
      (diagonal nodeScale * scaledMass * diagonal nodeScale) := by
  rw [cellMass_eq, axisMass_factor, smul_kronecker, kronecker_smul, smul_smul,
    smul_smul, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal, scaledMass,
    AffineQ1Box.volume_cell]
  congr 1
  norm_num
  ring

/-- The physical diagonal weights are area times $4/225$, $16/225$, and
$64/225$ for corners, edge midpoints, and the center, respectively. -/
theorem cellMass_diag (B : AffineQ1Box 2) (i : CellNode) :
    (cellMass B).diag i = (4 * volume.real B.cell / 225) * (nodeScale i) ^ 2 := by
  change cellMass B i i = _
  rw [cellMass_factor, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h (a : Fin 3) : scaledAxisMass a a = 1 := by
    fin_cases a <;> norm_num [scaledAxisMass]
  have hs : scaledMass i i = 1 := by
    change scaledAxisMass i.1 i.1 * scaledAxisMass i.2 i.2 = _
    simp [h]
  rw [hs]
  ring

private theorem cellArea_pos (B : AffineQ1Box 2) : 0 < volume.real B.cell := by
  rw [AffineQ1Box.volume_cell]
  exact mul_pos B.jacobian_pos (by norm_num)

private theorem cellDiagonal_factor (B : AffineQ1Box 2) :
    diagonal (cellMass B).diag = (4 * volume.real B.cell / 225) •
      (diagonal nodeScale * diagonal nodeScale) := by
  rw [diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext i
  rw [cellMass_diag]
  change _ = (4 * volume.real B.cell / 225) * (nodeScale i * nodeScale i)
  rw [pow_two]

/-- The sharp cell comparison in (4.24) has squared endpoints $1/4$ and
$25/16$ for the actual consistent mass and its diagonal. -/
theorem cellMass_diagonalBounds (B : AffineQ1Box 2) :
    MassDiagonalBounds (1 / 4) (25 / 16) (cellMass B) := by
  intro x
  let S := diagonal nodeScale
  let c := 4 * volume.real B.cell / 225
  have hc : 0 ≤ c := (div_pos (mul_pos (by norm_num) (cellArea_pos B)) (by norm_num)).le
  have hS : Sᵀ = S := diagonal_transpose _
  have hD : diagonal (cellMass B).diag = c • (S * 1 * Sᵀ) := by
    rw [mul_one, hS]
    exact cellDiagonal_factor B
  have hQ : cellMass B = c • (S * scaledMass * Sᵀ) := by
    rw [hS, cellMass_factor]
  rw [hD, hQ, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_congr, dotProduct_congr, one_mulVec, mul_left_comm (1 / 4 : ℝ),
    mul_left_comm (25 / 16 : ℝ)]
  have h := scaledMass_quadratic_bounds (Sᵀ *ᵥ x)
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩

/-- The actual generalized cell eigenvalues have the tensor multiplicities.
Left scaling by the physical diagonal is similar to symmetric normalization. -/
theorem cellMass_diagonal_inv_mul_charpoly (B : AffineQ1Box 2) :
    ((diagonal (cellMass B).diag)⁻¹ * cellMass B).charpoly =
      (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) *
        (Polynomial.X - Polynomial.C (5 / 8 : ℝ)) ^ 4 *
        (Polynomial.X - Polynomial.C (25 / 16 : ℝ)) ^ 4 := by
  let S := diagonal nodeScale
  let D := diagonal (cellMass B).diag
  let c := 4 * volume.real B.cell / 225
  have hS : S.PosDef := Matrix.posDef_diagonal_iff.mpr nodeScale_pos
  have hD : D.PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    rw [cellMass_diag]
    exact mul_pos (div_pos (mul_pos (by norm_num) (cellArea_pos B)) (by norm_num))
      (pow_pos (nodeScale_pos i) _)
  have hSd := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hDd := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hd : D = c • (S * S) := cellDiagonal_factor B
  have hq : cellMass B = c • (S * scaledMass * S) := cellMass_factor B
  have hrel : D * (S⁻¹ * scaledMass * S) = cellMass B := by
    rw [hd, hq, Matrix.smul_mul]
    refine congrArg (c • ·) ?_
    calc
      S * S * (S⁻¹ * scaledMass * S) = S * (S * S⁻¹) * scaledMass * S := by
        noncomm_ring
      _ = _ := by rw [Matrix.mul_nonsing_inv S hSd, mul_one]
  have hn : D⁻¹ * cellMass B = S⁻¹ * scaledMass * S := by
    rw [← hrel, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul D hDd, one_mul]
  change (D⁻¹ * cellMass B).charpoly = _
  rw [hn, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSd,
    one_mul, scaledMass_charpoly_explicit]

end Spectrum

private theorem axis_mem (i : Fin 3) : q2Axis i ∈ Icc (-1 : ℝ) 1 := by
  fin_cases i <;> norm_num [q2Axis]

private theorem axisShape_node (i k : Fin 3) :
    axisShape i (q2Axis k) = if i = k then 1 else 0 := by
  unfold axisShape
  by_cases h : i = k
  · subst k
    rw [ite_eq_left rfl]
    exact Lagrange.eval_basis_self q2Axis_injective.injOn (Finset.mem_univ i)
  · rw [ite_eq_right h]
    exact Lagrange.eval_basis_of_ne h (Finset.mem_univ k)

private theorem physicalNode_xy (B : AffineQ1Box 2) (i : CellNode) :
    physicalNode B i = B.map (WithLp.toLp 2 ![q2Axis i.1, q2Axis i.2]) := by
  unfold physicalNode poissonReferenceTensorNode
  congr 2
  funext k
  fin_cases k <;> rfl

private theorem shape_xy (B : AffineQ1Box 2) (i : CellNode) (s t : ℝ) :
    shape B i (B.map (WithLp.toLp 2 ![s, t])) = axisShape i.1 s * axisShape i.2 t := by
  rw [shape_pullback]
  simp only [TensorLagrange.shape, Fin.prod_univ_two]
  rfl

/-- On a line with the first coordinate fixed at an axis node, only shapes
with the corresponding first index contribute to the trace. -/
theorem shape_on_first (B : AffineQ1Box 2) (i : CellNode) (a : Fin 3) (t : ℝ) :
    shape B i (B.map (WithLp.toLp 2 ![q2Axis a, t])) =
      if i.1 = a then axisShape i.2 t else 0 := by
  rw [shape_xy, axisShape_node]
  split_ifs <;> simp

/-- On a line with the second coordinate fixed at an axis node, only shapes
with the corresponding second index contribute to the trace. -/
theorem shape_on_second (B : AffineQ1Box 2) (i : CellNode) (a : Fin 3) (t : ℝ) :
    shape B i (B.map (WithLp.toLp 2 ![t, q2Axis a])) =
      if i.2 = a then axisShape i.1 t else 0 := by
  rw [shape_xy, axisShape_node]
  split_ifs <;> simp

/-- At a maximizer of a linear functional over a cell, a nonzero shape
must come from a physical node on the same supporting line. -/
theorem physicalNode_mem_supportingLine_of_shape_ne_zero (B : AffineQ1Box 2)
    (l : Plane →L[ℝ] ℝ) {x : Plane} (hx : x ∈ B.cell)
    (hmax : ∀ y ∈ B.cell, l y ≤ l x) (i : CellNode) (hi : shape B i x ≠ 0) :
    l (physicalNode B i) = l x := by
  obtain ⟨ξ, hξ, rfl⟩ := hx
  rw [shape_pullback] at hi
  let L := l.comp B.linearPart.toContinuousLinearMap
  have haux (k : Fin 2) :
      (q2Axis (tensorIndex i k) - ξ k) * L (EuclideanSpace.single k 1) = 0 := by
    let a := L (EuclideanSpace.single k 1)
    have hξk : ξ k ∈ Icc (-1 : ℝ) 1 := Set.mem_pi.mp hξ k (mem_univ k)
    have hc (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : (t - ξ k) * a ≤ 0 := by
      let ζ := ξ + (t - ξ k) • EuclideanSpace.single k 1
      have hζ : ζ ∈ AffineQ1Box.reference 2 := by
        refine Set.mem_pi.mpr fun j _ => ?_
        change ζ j ∈ Icc (-1 : ℝ) 1
        by_cases hj : j = k
        · subst j
          have he : ζ k = t := by
            simp [ζ, PiLp.add_apply, PiLp.smul_apply]
          rw [he]
          exact ht
        · simpa [ζ, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hj, Ne.symm hj]
            using (show ξ j ∈ Icc (-1 : ℝ) 1 from Set.mem_pi.mp hξ j (mem_univ j))
      have hm := hmax (B.map ζ) ⟨ζ, hζ, rfl⟩
      simp only [AffineQ1Box.map, ζ, map_add, map_smul, smul_eq_mul] at hm
      change (t - ξ k) * l (B.linearPart (EuclideanSpace.single k 1)) ≤ 0
      linarith only [hm]
    have hn : axisShape (tensorIndex i k) (ξ k) ≠ 0 := by
      intro h
      apply hi
      exact Finset.prod_eq_zero (Finset.mem_univ k) h
    have hend (j : Fin 3) (hj : ξ k = q2Axis j) : tensorIndex i k = j := by
      by_contra hne
      exact hn (by rw [hj, axisShape_node, ite_eq_right hne])
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have h := hc (-1) (by norm_num)
      have hj : ξ k = q2Axis 0 := by
        change ξ k = -1
        have he : -1 - ξ k = 0 :=
          le_antisymm (sub_nonpos.mpr hξk.1) (nonneg_of_mul_nonpos_left h ha)
        linarith only [he]
      rw [hend 0 hj, ← hj, sub_self, zero_mul]
    · rw [show L (EuclideanSpace.single k 1) = 0 from ha, mul_zero]
    · have h := hc 1 (by norm_num)
      have hj : ξ k = q2Axis 2 := by
        change ξ k = 1
        have he : 1 - ξ k = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_left h ha) (sub_nonneg.mpr hξk.2)
        linarith only [he]
      rw [hend 2 hj, ← hj, sub_self, zero_mul]
  let v := poissonReferenceTensorNode q2Axis (tensorIndex i) - ξ
  have hz : L v = 0 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
    exact Finset.sum_eq_zero fun k _ => haux k
  change l (B.linearPart (poissonReferenceTensorNode q2Axis (tensorIndex i)) + B.center) =
    l (B.linearPart ξ + B.center)
  simp only [map_add, add_left_inj]
  simpa only [L, v, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    map_sub, sub_eq_zero] using hz

/-- A pairing of the local traces and their active physical nodes at an interface point. -/
def TraceMatch (B C : AffineQ1Box 2) (p : CellNode ≃ CellNode) (x : Plane) : Prop :=
  ∀ j, shape B j x = shape C (p j) x ∧
    (shape B j x ≠ 0 → physicalNode B j = physicalNode C (p j))

private theorem swap_iff (a b i : Fin 3) : Equiv.swap a b i = b ↔ i = a := by
  constructor
  · intro h
    exact (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left a b).symm)
  · intro h
    subst i
    exact Equiv.swap_apply_left a b

/-- Identical parametrizations of a shared side with first coordinate fixed
match all nine traces. Only the three shared physical side nodes are active. -/
theorem match_first {B C : AffineQ1Box 2} (a b : Fin 3)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1,
      B.map (WithLp.toLp 2 ![q2Axis a, t]) = C.map (WithLp.toLp 2 ![q2Axis b, t]))
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    TraceMatch B C (Equiv.prodCongr (Equiv.swap a b) (Equiv.refl (Fin 3)))
      (B.map (WithLp.toLp 2 ![q2Axis a, t])) := by
  intro j
  let p := Equiv.prodCongr (Equiv.swap a b) (Equiv.refl (Fin 3))
  have hi : (p j).1 = b ↔ j.1 = a := swap_iff _ _ _
  constructor
  · conv_rhs => rw [h t ht, shape_on_first]
    rw [shape_on_first]
    change (if j.1 = a then axisShape j.2 t else 0) =
      if (p j).1 = b then axisShape j.2 t else 0
    simp only [hi]
  · intro hn
    have hj : j.1 = a := by
      by_contra hk
      exact hn (by rw [shape_on_first, ite_eq_right hk])
    rw [physicalNode_xy, physicalNode_xy]
    change B.map (WithLp.toLp 2 ![q2Axis j.1, q2Axis j.2]) =
      C.map (WithLp.toLp 2 ![q2Axis (p j).1, q2Axis j.2])
    rw [hj, hi.mpr hj]
    exact h _ (axis_mem j.2)

/-- Identical parametrizations of a shared side with second coordinate fixed
match all nine traces and the physical nodes carrying the trace. -/
theorem match_second {B C : AffineQ1Box 2} (a b : Fin 3)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1,
      B.map (WithLp.toLp 2 ![t, q2Axis a]) = C.map (WithLp.toLp 2 ![t, q2Axis b]))
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    TraceMatch B C (Equiv.prodCongr (Equiv.refl (Fin 3)) (Equiv.swap a b))
      (B.map (WithLp.toLp 2 ![t, q2Axis a])) := by
  intro j
  let p := Equiv.prodCongr (Equiv.refl (Fin 3)) (Equiv.swap a b)
  have hi : (p j).2 = b ↔ j.2 = a := swap_iff _ _ _
  constructor
  · conv_rhs => rw [h t ht, shape_on_second]
    rw [shape_on_second]
    change (if j.2 = a then axisShape j.1 t else 0) =
      if (p j).2 = b then axisShape j.1 t else 0
    simp only [hi]
  · intro hn
    have hj : j.2 = a := by
      by_contra hk
      exact hn (by rw [shape_on_second, ite_eq_right hk])
    rw [physicalNode_xy, physicalNode_xy]
    change B.map (WithLp.toLp 2 ![q2Axis j.1, q2Axis j.2]) =
      C.map (WithLp.toLp 2 ![q2Axis j.1, q2Axis (p j).2])
    rw [hj, hi.mpr hj]
    exact h _ (axis_mem j.1)

/-- A common vertex or other common product node identifies the unique
active nodal trace at that point. -/
theorem match_node {B C : AffineQ1Box 2} {a b : CellNode}
    (h : physicalNode B a = physicalNode C b) :
    TraceMatch B C (Equiv.prodCongr (Equiv.swap a.1 b.1) (Equiv.swap a.2 b.2))
      (physicalNode B a) := by
  intro j
  let p := Equiv.prodCongr (Equiv.swap a.1 b.1) (Equiv.swap a.2 b.2)
  have hp : p a = b := Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _)
  have hj : p j = b ↔ j = a := by rw [← hp, p.apply_eq_iff_eq]
  constructor
  · conv_rhs => rw [h, shape_node]
    rw [shape_node]
    change (if j = a then (1 : ℝ) else 0) = if p j = b then 1 else 0
    simp only [hj]
  · intro hn
    have ha : j = a := by
      by_contra hk
      exact hn (by rw [shape_node, ite_eq_right hk])
    rw [ha, hp]
    exact h

/-- A sufficient geometric condition for a conforming rectangular
intersection. A common side has the same tangential parameter in both
charts. The intersection may also be empty or a single common node. -/
inductive FittedOverlap (B C : AffineQ1Box 2) : Prop
  | disjoint (h : Disjoint B.cell C.cell)
  | node (a b : CellNode) (h : physicalNode B a = physicalNode C b)
      (cover : B.cell ∩ C.cell ⊆ {physicalNode B a})
  | firstSide (a b : Fin 3)
      (h : ∀ t ∈ Icc (-1 : ℝ) 1,
        B.map (WithLp.toLp 2 ![q2Axis a, t]) = C.map (WithLp.toLp 2 ![q2Axis b, t]))
      (cover : B.cell ∩ C.cell ⊆
        (fun t => B.map (WithLp.toLp 2 ![q2Axis a, t])) '' Icc (-1 : ℝ) 1)
  | secondSide (a b : Fin 3)
      (h : ∀ t ∈ Icc (-1 : ℝ) 1,
        B.map (WithLp.toLp 2 ![t, q2Axis a]) = C.map (WithLp.toLp 2 ![t, q2Axis b]))
      (cover : B.cell ∩ C.cell ⊆
        (fun t => B.map (WithLp.toLp 2 ![t, q2Axis a])) '' Icc (-1 : ℝ) 1)

/-- A matched intersection provides one fixed matching of the nodal
traces along the whole physical intersection. -/
theorem FittedOverlap.traceMatch {B C : AffineQ1Box 2} (h : FittedOverlap B C) :
    ∃ p : CellNode ≃ CellNode, ∀ x ∈ B.cell, x ∈ C.cell → TraceMatch B C p x := by
  cases h with
  | disjoint h =>
    exact ⟨Equiv.refl _, fun _ hx hy => (Set.disjoint_left.mp h hx hy).elim⟩
  | node a b h cover =>
    refine ⟨Equiv.prodCongr (Equiv.swap a.1 b.1) (Equiv.swap a.2 b.2), fun x hx hy => ?_⟩
    have he : x = physicalNode B a := cover ⟨hx, hy⟩
    rw [he]
    exact match_node h
  | firstSide a b h cover =>
    refine ⟨Equiv.prodCongr (Equiv.swap a b) (Equiv.refl _), fun x hx hy => ?_⟩
    obtain ⟨t, ht, rfl⟩ := cover ⟨hx, hy⟩
    exact match_first a b h t ht
  | secondSide a b h cover =>
    refine ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.swap a b), fun x hx hy => ?_⟩
    obtain ⟨t, ht, rfl⟩ := cover ⟨hx, hy⟩
    exact match_second a b h t ht

/-- Affine cells for a conforming $Q_2$ pressure mesh. The closed-cell trace
condition matches the local shapes on each intersection, identifying the
physical nodes of the shapes that have nonzero trace there. -/
structure Mesh (E : Type*) where
  cells : E → AffineQ1Box 2
  volume_disjoint : Pairwise fun e f => AEDisjoint (volume : Measure Plane)
    (cells e).cell (cells f).cell
  face_matches : ∀ e f, ∃ p : CellNode ≃ CellNode,
    ∀ x ∈ (cells e).cell, x ∈ (cells f).cell → TraceMatch (cells e) (cells f) p x

/-- Build the conforming mesh from fitted physical intersections.
Volume disjointness is an explicit mesh hypothesis. -/
def Mesh.ofFitted {E : Type*} (cells : E → AffineQ1Box 2)
    (volume_disjoint : Pairwise fun e f => AEDisjoint (volume : Measure Plane)
      (cells e).cell (cells f).cell)
    (fitted : Pairwise fun e f => FittedOverlap (cells e) (cells f)) : Mesh E where
  cells := cells
  volume_disjoint := volume_disjoint
  face_matches := by
    intro e f
    by_cases h : e = f
    · subst f
      exact ⟨Equiv.refl _, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
    · exact (fitted h).traceMatch

namespace Mesh

variable {E : Type*} (M : Mesh E)

/-- The physical mesh domain, including the common interfaces. -/
def domain : Set Plane := ⋃ e, (M.cells e).cell

/-- The distinct physical product nodes of the mesh. -/
abbrev Node : Type := ↥(Set.range fun p : E × CellNode => physicalNode (M.cells p.1) p.2)

instance [Finite E] : Finite M.Node := (Set.finite_range _).to_subtype

noncomputable instance [Fintype E] : Fintype M.Node := Fintype.ofFinite _

noncomputable instance : DecidableEq M.Node := Classical.decEq _

/-- The local-to-global map identifies matching physical nodes. -/
def node (e : E) (j : CellNode) : M.Node := ⟨physicalNode (M.cells e) j, ⟨(e, j), rfl⟩⟩

/-- Distinct local nodes remain distinct in the global numbering. -/
theorem node_injective (e : E) : Function.Injective (M.node e) :=
  fun _ _ h => physicalNode_injective (M.cells e) (congrArg Subtype.val h)

/-- The rectangular polynomial belonging to a global node on a given cell. -/
noncomputable def localShape (e : E) (i : M.Node) (x : Plane) : ℝ :=
  ∑ j : CellNode, if i = M.node e j then shape (M.cells e) j x else 0

/-- An incident node has its own physical cell polynomial. -/
theorem localShape_incident (e : E) (j : CellNode) (x : Plane) :
    M.localShape e (M.node e j) x = shape (M.cells e) j x := by
  simp [localShape, (M.node_injective e).eq_iff]

/-- A cell without the global node has identically zero local shape. -/
theorem localShape_absent (e : E) (i : M.Node) (hi : i ∉ Set.range (M.node e)) (x : Plane) :
    M.localShape e i x = 0 := by
  simp [localShape, show ∀ j, i ≠ M.node e j from fun j h => hi ⟨j, h.symm⟩]

private theorem localShape_matches (e f : E) (i : M.Node) {x : Plane}
    (he : x ∈ (M.cells e).cell) (hf : x ∈ (M.cells f).cell) :
    M.localShape e i x = M.localShape f i x := by
  obtain ⟨p, hp⟩ := M.face_matches e f
  unfold localShape
  rw [← p.sum_comp (fun j => if i = M.node f j then shape (M.cells f) j x else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hshape, hnode⟩ := hp x he hf j
  by_cases h : shape (M.cells e) j x = 0
  · simp [← hshape, h]
  · rw [show M.node e j = M.node f (p j) from Subtype.ext (hnode h), hshape]

open Classical in
/-- The glued pressure basis on the union of the cells, extended by zero off the union. -/
noncomputable def nodalShape (i : M.Node) (x : Plane) : ℝ :=
  if h : ∃ e, x ∈ (M.cells e).cell then M.localShape h.choose i x else 0

/-- The physical nodal function restricts to the corresponding cell polynomial. -/
theorem nodalShape_on_cell (e : E) (i : M.Node) {x : Plane}
    (hx : x ∈ (M.cells e).cell) : M.nodalShape i x = M.localShape e i x := by
  have h : ∃ f, x ∈ (M.cells f).cell := ⟨e, hx⟩
  rw [nodalShape, dite_eq_left h]
  exact M.localShape_matches _ e i h.choose_spec hx

/-- The matching traces imply continuity on the physical mesh. -/
theorem nodalShape_continuousOn [Finite E] (i : M.Node) :
    ContinuousOn (M.nodalShape i) M.domain := by
  apply (locallyFinite_of_finite (fun e => (M.cells e).cell)).continuousOn_iUnion
    (fun e => (M.cells e).isCompact_cell.isClosed)
  intro e
  have h : Continuous (M.localShape e i) := continuous_finsetSum _ fun j _ => by
    by_cases hij : i = M.node e j
    · simpa only [ite_eq_left hij] using continuous_shape (M.cells e) j
    · simpa only [ite_eq_right hij] using (continuous_const : Continuous (fun _ : Plane => (0 : ℝ)))
  exact h.continuousOn.congr (fun _ hx => M.nodalShape_on_cell e i hx)

/-- The glued basis takes the Kronecker values at the physical product nodes. -/
theorem nodalShape_node (i j : M.Node) : M.nodalShape i j.val = if i = j then 1 else 0 := by
  obtain ⟨⟨e, k⟩, hk⟩ := j.property
  have hj : M.node e k = j := Subtype.ext hk
  rw [← hj]
  change M.nodalShape i (physicalNode (M.cells e) k) = _
  rw [M.nodalShape_on_cell e i (physicalNode_mem_cell (M.cells e) k)]
  simp only [localShape, shape_node]
  rw [Finset.sum_eq_single k]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

/-- Off a supporting line, a node's contribution on that line vanishes. -/
theorem nodalShape_eq_zero_off_supportingLine (i : M.Node) (l : Plane →L[ℝ] ℝ)
    {x : Plane} (hx : x ∈ M.domain) (hmax : ∀ y ∈ M.domain, l y ≤ l x)
    (hi : l i.val ≠ l x) : M.nodalShape i x = 0 := by
  obtain ⟨e, he⟩ := mem_iUnion.mp hx
  rw [M.nodalShape_on_cell e i he]
  unfold localShape
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i = M.node e j
  · rw [ite_eq_left h]
    by_contra hne
    apply hi
    rw [h]
    exact physicalNode_mem_supportingLine_of_shape_ne_zero (M.cells e) l he
      (fun y hy => hmax y (mem_iUnion.mpr ⟨e, hy⟩)) j hne
  · simp [h]

/-- The local biquadratic shape is smooth in physical coordinates. -/
theorem localShape_contDiff (e : E) (i : M.Node) : ContDiff ℝ 1 (M.localShape e i) := by
    apply ContDiff.sum
    intro j _
    by_cases hij : i = M.node e j
    · simp only [ite_eq_left hij]
      exact (referenceTensorShape_contDiff q2Axis (tensorIndex j) 1).comp
        ((M.cells e).linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))
    · simp only [ite_eq_right hij]
      exact contDiff_const

/-- A conforming biquadratic nodal function has a physical $H^1$
representative when a triangular refinement resolves the rectangular cells. -/
theorem exists_nodalShape_H1 [Finite E] {Ω : TopologicalSpace.Opens Plane}
    (T : Triangulation Ω) (owner : T.elems → E)
    (hΩ : M.domain = closure (Ω : Set Plane))
    (howner : ∀ K, T.closedK K ⊆ (M.cells (owner K)).cell) (i : M.Node) :
    ∃ u : SobolevEuclidean 2 1 2 Ω,
      SobolevMultiIndex.fn u =ᵐ[volume.restrict (Ω : Set Plane)] M.nodalShape i := by
  have hs : MemSobolev (M.nodalShape i) 1 2 Ω volume := T.memSobolev_of_piecewise
    (hΩ ▸ M.nodalShape_continuousOn i) (fun K => M.localShape_contDiff (owner K) i)
    (fun K _ hx => M.nodalShape_on_cell (owner K) i (howner K (T.K_subset_closedK K hx))) 2
  exact (hs.memSobolevMultiIndex (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    ).exists_sobolevMultiIndex

/-- The Sobolev representatives of the physical biquadratic nodal functions
are linearly independent. Nodal evaluation uses the continuous representatives. -/
theorem linearIndependent_nodalShape_H1 [Finite E] {Ω : TopologicalSpace.Opens Plane}
    (hΩ : M.domain = closure (Ω : Set Plane))
    (u : M.Node → SobolevEuclidean 2 1 2 Ω)
    (hu : ∀ i, SobolevMultiIndex.fn (u i) =ᵐ[volume.restrict (Ω : Set Plane)] M.nodalShape i) :
    LinearIndependent ℝ u := by
  classical
  let _ := Fintype.ofFinite E
  refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
  let F (x : Plane) := ∑ j, a j * M.nodalShape j x
  have hF : ContinuousOn F (closure (Ω : Set Plane)) := by
    rw [← hΩ]
    exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (M.nodalShape_continuousOn j)
  have hs (J : Finset M.Node) :
      SobolevMultiIndex.fn (∑ j ∈ J, a j • u j)
        =ᵐ[volume.restrict (Ω : Set Plane)] fun x => ∑ j ∈ J, a j * M.nodalShape j x := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change SobolevMultiIndex.fn (0 : SobolevEuclidean 2 1 2 Ω)
        =ᵐ[volume.restrict (Ω : Set Plane)] (0 : Plane → ℝ)
      exact SobolevMultiIndex.fn_zero
    | insert j J hj ih =>
      simp only [Finset.sum_insert hj]
      exact (SobolevMultiIndex.fn_add _ _).trans
        (((SobolevMultiIndex.fn_smul (a j) (u j)).trans ((hu j).const_smul (a j))).add ih)
  have hzero : F =ᵐ[volume.restrict (Ω : Set Plane)] (fun _ => 0) := by
    have h := (hs Finset.univ).symm
    rw [ha] at h
    exact h.trans (SobolevMultiIndex.fn_zero)
  have hi : i.val ∈ closure (Ω : Set Plane) := by
    rw [← hΩ]
    obtain ⟨⟨e, j⟩, hj⟩ := i.property
    exact mem_iUnion.mpr ⟨e, hj ▸ physicalNode_mem_cell (M.cells e) j⟩
  have hz := hF.eqOn_closure_of_ae_eq Ω.isOpen continuousOn_const hzero hi
  change F i.val = 0 at hz
  simpa [F, M.nodalShape_node] using hz

/-- The physical pressure Gram matrix of the continuous nodal space. -/
noncomputable def mass : Matrix M.Node M.Node ℝ :=
  Matrix.of fun i j => ∫ x in M.domain, M.nodalShape i x * M.nodalShape j x

private noncomputable def cellGram (e : E) : Matrix M.Node M.Node ℝ :=
  Matrix.of fun i j => ∫ x in (M.cells e).cell, M.nodalShape i x * M.nodalShape j x

private theorem cellGram_eq_scatter (e : E) :
    M.cellGram e = connectivity (M.node e) * cellMass (M.cells e) *
      (connectivity (M.node e))ᵀ := by
  have hsub : (M.cellGram e).submatrix (M.node e) (M.node e) = cellMass (M.cells e) := by
    ext i j
    apply setIntegral_congr_fun (M.cells e).isCompact_cell.isClosed.measurableSet
    intro x hx
    simp only [M.nodalShape_on_cell e _ hx, M.localShape_incident]
  rw [← hsub]
  symm
  apply connectivity_mul_submatrix_mul_transpose (M.node_injective e)
  intro i j h
  change (∫ x in (M.cells e).cell, M.nodalShape i x * M.nodalShape j x) = 0
  trans ∫ _x in (M.cells e).cell, (0 : ℝ)
  swap
  · simp
  apply setIntegral_congr_fun (M.cells e).isCompact_cell.isClosed.measurableSet
  rcases h with h | h
  · intro x hx
    simp [M.nodalShape_on_cell e i hx, M.localShape_absent e i h]
  · intro x hx
    simp [M.nodalShape_on_cell e j hx, M.localShape_absent e j h]

variable [Fintype E]

/-- The global integral is the scatter sum of the exact physical cell integrals. -/
theorem mass_assembly :
    M.mass = ∑ e, connectivity (M.node e) * cellMass (M.cells e) *
      (connectivity (M.node e))ᵀ := by
  simp_rw [← M.cellGram_eq_scatter]
  ext i j
  have hk : IsCompact M.domain := isCompact_iUnion fun e => (M.cells e).isCompact_cell
  have hi := ((M.nodalShape_continuousOn i).mul (M.nodalShape_continuousOn j)).integrableOn_compact
    (μ := volume) hk
  have hμ := Measure.restrict_iUnion_ae M.volume_disjoint
    (fun e => (M.cells e).isCompact_cell.isClosed.measurableSet.nullMeasurableSet)
  change Integrable (fun x => M.nodalShape i x * M.nodalShape j x)
    (volume.restrict (⋃ e, (M.cells e).cell)) at hi
  rw [hμ] at hi
  rw [Matrix.sum_apply]
  change (∫ x, _ ∂volume.restrict (⋃ e, (M.cells e).cell)) = _
  rw [hμ, integral_sum_measure hi, tsum_fintype]
  rfl

/-- The global diagonal scatters the local diagonals with the same node maps. -/
theorem diagonal_assembly :
    diagonal M.mass.diag = ∑ e, connectivity (M.node e) * diagonal (cellMass (M.cells e)).diag *
      (connectivity (M.node e))ᵀ := by
  rw [M.mass_assembly]
  exact stokesPressureMassDiagonal_assembly M.node M.node_injective (fun e => cellMass (M.cells e))

/-- A global diagonal entry sums the physical diagonal weights of its incident cells. -/
theorem diagonal_entry (i : M.Node) :
    M.mass.diag i = ∑ e, ∑ j : CellNode,
      if i = M.node e j then (4 * volume.real (M.cells e).cell / 225) * (nodeScale j) ^ 2
      else 0 := by
  calc
    _ = diagonal M.mass.diag i i := by rw [diagonal_apply_eq]
    _ = _ := by
      rw [M.diagonal_assembly, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, Matrix.transpose_apply, connectivity_apply, cellMass_diag]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all

private theorem cellDiag_pos (B : AffineQ1Box 2) (j : CellNode) :
    0 < (4 * volume.real B.cell / 225) * (nodeScale j) ^ 2 :=
  mul_pos (div_pos (mul_pos (by norm_num) (cellArea_pos B)) (by norm_num))
    (pow_pos (nodeScale_pos j) _)

omit [Fintype E] in
/-- Every physical global node receives a strictly positive cell weight. -/
theorem diagonal_posDef [Finite E] : (diagonal M.mass.diag).PosDef := by
  let _ := Fintype.ofFinite E
  rw [Matrix.posDef_diagonal_iff]
  intro i
  obtain ⟨⟨e, j⟩, h⟩ := i.property
  have hn : i = M.node e j := (Subtype.ext h).symm
  rw [M.diagonal_entry]
  let v (f : E) (k : CellNode) :=
    if i = M.node f k then (4 * volume.real (M.cells f).cell / 225) * (nodeScale k) ^ 2 else 0
  change 0 < ∑ f, ∑ k, v f k
  have h₀ (f : E) (k : CellNode) : 0 ≤ v f k := by
    unfold v
    split_ifs <;> first | exact (cellDiag_pos _ _).le | exact le_rfl
  have hj : 0 < v e j := by simpa only [v, hn, ite_true] using cellDiag_pos (M.cells e) j
  exact Finset.sum_pos' (fun f _ => Finset.sum_nonneg fun k _ => h₀ f k)
    ⟨e, Finset.mem_univ e, Finset.sum_pos' (fun k _ => h₀ e k) ⟨j, Finset.mem_univ j, hj⟩⟩

/-- The global Gram matrix inherits the cell comparison without any mesh-size
or aspect-ratio factor. -/
theorem mass_diagonalBounds : MassDiagonalBounds (1 / 4) (25 / 16) M.mass := by
  rw [M.mass_assembly]
  exact assembledMass_diagonalBounds M.node M.node_injective
    (fun e => cellMass (M.cells e)) fun e => cellMass_diagonalBounds (M.cells e)

end Mesh

end RectangularQ2Pressure

open Matrix
open scoped Matrix

/-- **Remark 4.4** of [elman2014finite] for conforming rectangular $Q_2$
pressure approximation. The constants in (4.24) are $1/2$ and $5/4$. -/
theorem remark_4_4_rectangularQ2 {E : Type*} [Fintype E] (M : RectangularQ2Pressure.Mesh E)
    (q : M.Node → ℝ) (hq : q ≠ 0) :
    let D := diagonal M.mass.diag
    (1 / 2 : ℝ) ^ 2 ≤ (q ⬝ᵥ (M.mass *ᵥ q)) / (q ⬝ᵥ (D *ᵥ q)) ∧
      (q ⬝ᵥ (M.mass *ᵥ q)) / (q ⬝ᵥ (D *ᵥ q)) ≤ (5 / 4 : ℝ) ^ 2 := by
  intro D
  have hD : 0 < q ⬝ᵥ (D *ᵥ q) := by
    simpa only [star_trivial] using M.diagonal_posDef.dotProduct_mulVec_pos hq
  obtain ⟨hl, hu⟩ := M.mass_diagonalBounds q
  norm_num
  exact ⟨(le_div_iff₀ hD).2 hl, (div_le_iff₀ hD).2 hu⟩

end ElmanSilvesterWathen.Chapter04
