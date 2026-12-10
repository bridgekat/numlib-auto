/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter04.TriangularPressureMass

/-!
# Elman, Silvester and Wathen, Chapter 4: Tensor pressure mass and its diagonal

Remark 4.4 of [elman2014finite] compares the consistent and diagonal pressure masses. For affine
tensor $Q_1$ elements the comparison follows from the one-dimensional Lagrange mass integrals and a
tensor diagonalization. The constants are independent of each cell's affine Jacobian.

The rectangular $Q_2$ comparison is in `Chapter04.RectangularQ2PressureMass`. The tetrahedral $P_1$
comparison is in `Chapter04.TetrahedralPressureMass`.
-/

namespace ElmanSilvesterWathen.Chapter04

open Approximation Chapter01 Matrix MeasureTheory Set
open scoped Matrix

/-- A nondegenerate affine image of the reference box. -/
structure AffineQ1Box (d : ℕ) where
  linearPart : FlowSpace d ≃L[ℝ] FlowSpace d
  center : FlowSpace d

namespace AffineQ1Box

variable {d : ℕ}

/-- A reference corner has one endpoint index for each coordinate. -/
abbrev Corner (d : ℕ) := Fin d → Fin 2

/-- The Cartesian reference box in Euclidean coordinates. -/
def reference (d : ℕ) : Set (FlowSpace d) :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1)

/-- The affine reference-to-physical point map. -/
def map (B : AffineQ1Box d) (x : FlowSpace d) : FlowSpace d := B.linearPart x + B.center

/-- The closed physical cell of an affine box. -/
def cell (B : AffineQ1Box d) : Set (FlowSpace d) := B.map '' reference d

/-- The physical vertex with the given reference corner index. -/
def vertex (B : AffineQ1Box d) (i : Corner d) : FlowSpace d :=
  B.map (WithLp.toLp 2 (TensorLagrange.node q1Axis i))

/-- The genuine tensor Lagrange shape in inverse affine coordinates. -/
noncomputable def shape (B : AffineQ1Box d) (i : Corner d) (x : FlowSpace d) : ℝ :=
  TensorLagrange.shape q1Axis i (B.linearPart.symm (x - B.center)).ofLp

/-- The positive absolute affine volume Jacobian. -/
noncomputable def jacobian (B : AffineQ1Box d) : ℝ :=
  |LinearMap.det (B.linearPart.toContinuousLinearMap : FlowSpace d →ₗ[ℝ] FlowSpace d)|

/-- A nondegenerate affine box has strictly positive volume Jacobian. -/
theorem jacobian_pos (B : AffineQ1Box d) : 0 < B.jacobian :=
  abs_pos.mpr B.linearPart.toLinearEquiv.isUnit_det'.ne_zero

private theorem map_injective (B : AffineQ1Box d) : Function.Injective B.map :=
  fun _ _ h => B.linearPart.injective (add_right_cancel h)

/-- Distinct tensor corners have distinct physical images. -/
theorem vertex_injective (B : AffineQ1Box d) : Function.Injective B.vertex := by
  intro i j h
  have he := B.map_injective h
  funext a
  exact q1Axis_injective (congrArg (fun x : FlowSpace d => x a) he)

/-- Every physical corner lies in its closed box. -/
theorem vertex_mem_cell (B : AffineQ1Box d) (i : Corner d) : B.vertex i ∈ B.cell := by
  refine ⟨_, Set.mem_pi.mpr fun a _ => ?_, rfl⟩
  change q1Axis (i a) ∈ Icc (-1 : ℝ) 1
  generalize i a = k
  fin_cases k <;> norm_num [q1Axis]

/-- The finite Cartesian product of closed endpoint intervals is compact. -/
theorem isCompact_reference (d : ℕ) : IsCompact (reference d) := by
  exact (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- The closed affine image of the reference box is compact. -/
theorem isCompact_cell (B : AffineQ1Box d) : IsCompact B.cell :=
  (isCompact_reference d).image (B.linearPart.continuous.add continuous_const)

private theorem shape_pullback (B : AffineQ1Box d) (i : Corner d) (x : FlowSpace d) :
    B.shape i (B.map x) = TensorLagrange.shape q1Axis i x.ofLp := by
  simp [shape, map]

/-- The physical tensor shapes take their nodal values at the box corners. -/
theorem shape_vertex (B : AffineQ1Box d) (i j : Corner d) :
    B.shape i (B.vertex j) = if i = j then 1 else 0 := by
  rw [vertex, shape_pullback]
  by_cases h : i = j
  · subst j
    simpa using (TensorLagrange.isNodalBasis q1Axis_injective).eval_self i
  · simpa [h] using (TensorLagrange.isNodalBasis q1Axis_injective).eval_of_ne i j h

/-- The physical element mass integrates products of pulled-back nodal shapes. -/
noncomputable def mass (B : AffineQ1Box d) : Matrix (Corner d) (Corner d) ℝ :=
  Matrix.of fun i j => ∫ x in B.cell, B.shape i x * B.shape j x

private noncomputable def axisSign (i : Fin 2) : ℝ := q1Axis i

private noncomputable def axisShape (i : Fin 2) (x : ℝ) : ℝ := (1 + axisSign i * x) / 2

private theorem axis_lagrange (i : Fin 2) (x : ℝ) :
    (Lagrange.basis Finset.univ q1Axis i).eval x = axisShape i x := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  fin_cases i
  · change (Lagrange.basis {0, 1} q1Axis 0).eval x = axisShape 0 x
    rw [Lagrange.basis_pair_left (by decide)]
    norm_num [Lagrange.basisDivisor, axisShape, axisSign, q1Axis]
    ring
  · change (Lagrange.basis {0, 1} q1Axis 1).eval x = axisShape 1 x
    rw [Lagrange.basis_pair_right (by decide)]
    norm_num [Lagrange.basisDivisor, axisShape, axisSign, q1Axis]
    ring

/-- Each pulled-back tensor Lagrange shape is continuous. -/
theorem continuous_shape (B : AffineQ1Box d) (i : Corner d) : Continuous (B.shape i) := by
  unfold shape TensorLagrange.shape
  simp only [axis_lagrange, axisShape]
  apply continuous_finsetProd
  intro a _
  exact (continuous_const.add (continuous_const.mul
    ((PiLp.continuous_apply 2 _ a).comp
      (B.linearPart.symm.continuous.comp (continuous_id.sub continuous_const))))).div_const _

private theorem axis_integral (i j : Fin 2) :
    (∫ x in Icc (-1 : ℝ) 1, axisShape i x * axisShape j x) =
      (if i = j then 2 else 1) / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  let a := axisSign i
  let b := axisSign j
  let F := fun x : ℝ => x / 4 + ((a + b) / 8) * x ^ 2 + (a * b / 12) * x ^ 3
  have hF (x : ℝ) : HasDerivAt F (axisShape i x * axisShape j x) x := by
    have h := (((hasDerivAt_id x).div_const (4 : ℝ)).add
      ((hasDerivAt_pow 2 x).const_mul ((a + b) / 8))).add
      ((hasDerivAt_pow 3 x).const_mul (a * b / 12))
    refine h.congr_deriv ?_
    change _ = (1 + a * x) / 2 * ((1 + b * x) / 2)
    push_cast
    ring
  have hcont : Continuous (fun x => axisShape i x * axisShape j x) := by
    unfold axisShape
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (hcont.intervalIntegrable _ _)]
  fin_cases i <;> fin_cases j <;> norm_num [F, a, b, axisSign, q1Axis]

private theorem reference_integral (i j : Corner d) :
    (∫ x in reference d, TensorLagrange.shape q1Axis i x.ofLp *
      TensorLagrange.shape q1Axis j x.ofLp) =
      ∏ a, ((if i a = j a then 2 else 1) / 3 : ℝ) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  rw [reference, (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
    e.measurableEmbedding (fun y => TensorLagrange.shape q1Axis i y *
      TensorLagrange.shape q1Axis j y)]
  change (∫ x, _ ∂((Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict
    (Set.univ.pi fun _ => Icc (-1 : ℝ) 1))) = _
  rw [Measure.restrict_pi_pi]
  simp_rw [TensorLagrange.shape, axis_lagrange, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun (a : Fin d) t => axisShape (i a) t * axisShape (j a) t)]
  simp_rw [axis_integral]

/-- The physical element entries are the absolute affine Jacobian times
the product of the exact one-dimensional Lagrange mass entries. -/
theorem mass_apply (B : AffineQ1Box d) (i j : Corner d) :
    B.mass i j = B.jacobian * ∏ a, ((if i a = j a then 2 else 1) / 3 : ℝ) := by
  have hder (x : FlowSpace d) (_ : x ∈ reference d) :
      HasFDerivWithinAt B.map B.linearPart.toContinuousLinearMap (reference d) x :=
    (B.linearPart.toContinuousLinearMap.hasFDerivAt.add_const B.center).hasFDerivWithinAt
  change (∫ x in B.map '' reference d, _) = _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    (isCompact_reference d).isClosed.measurableSet hder B.map_injective.injOn]
  simp only [smul_eq_mul, shape_pullback]
  rw [integral_const_mul, reference_integral, jacobian]

section Spectrum

/-- The tensor of the one-dimensional diagonal-normalized mass matrices. -/
noncomputable def scaledMass (d : ℕ) : Matrix (Corner d) (Corner d) ℝ :=
  Matrix.of fun i j => ∏ a, if i a = j a then 1 else 1 / 2

/-- The common diagonal entry of one physical affine cell. -/
noncomputable def massDiagonal (B : AffineQ1Box d) : ℝ := B.jacobian * (2 / 3) ^ d

/-- The common physical cell diagonal is strictly positive. -/
theorem massDiagonal_pos (B : AffineQ1Box d) : 0 < B.massDiagonal :=
  mul_pos B.jacobian_pos (pow_pos (by norm_num) _)

/-- Diagonal normalization removes the entire physical Jacobian factor. -/
theorem mass_eq_scaled (B : AffineQ1Box d) : B.mass = B.massDiagonal • scaledMass d := by
  ext i j
  rw [mass_apply]
  change B.jacobian * (∏ a, ((if i a = j a then 2 else 1) / 3 : ℝ)) =
    (B.jacobian * (2 / 3) ^ d) * ∏ a, if i a = j a then 1 else 1 / 2
  rw [mul_assoc]
  congr 1
  have hc : (∏ _a : Fin d, (2 / 3 : ℝ)) = (2 / 3 : ℝ) ^ d := Finset.prod_const _
    |>.trans (by rw [Finset.card_univ, Fintype.card_fin])
  rw [← hc, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by split_ifs <;> norm_num

/-- Every corner has the same local mass diagonal entry. -/
@[simp] theorem diag_mass (B : AffineQ1Box d) (i : Corner d) :
    B.mass.diag i = B.massDiagonal := by
  simp [mass_eq_scaled, Matrix.diag, scaledMass]

private def signMode (i k : Fin 2) : ℝ := if i = 1 ∧ k = 1 then -1 else 1

private noncomputable def axisEigenvalue (k : Fin 2) : ℝ := if k = 0 then 3 / 2 else 1 / 2

private noncomputable def modes (d : ℕ) : Matrix (Corner d) (Corner d) ℝ :=
  Matrix.of fun i k => ∏ a, signMode (i a) (k a)

/-- The normalized eigenvalue indexed by a tensor of constant and alternating modes. -/
noncomputable def massModeEigenvalue (k : Corner d) : ℝ := ∏ a, axisEigenvalue (k a)

/-- All tensor modes lie between the products of the extreme axis eigenvalues. -/
theorem massModeEigenvalue_bounds (k : Corner d) :
    (1 / 2 : ℝ) ^ d ≤ massModeEigenvalue k ∧
      massModeEigenvalue k ≤ (3 / 2 : ℝ) ^ d := by
  have h (i : Fin 2) : (1 / 2 : ℝ) ≤ axisEigenvalue i ∧ axisEigenvalue i ≤ 3 / 2 := by
    fin_cases i <;> norm_num [axisEigenvalue]
  have hc (c : ℝ) : (∏ _a : Fin d, c) = c ^ d := by simp
  rw [← hc (1 / 2), ← hc (3 / 2)]
  exact ⟨Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun a _ => (h (k a)).1),
    Finset.prod_le_prod₀ (fun a _ => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (h (k a)).1)
      (fun a _ => (h (k a)).2)⟩

private theorem mode_orthogonality (d : ℕ) :
    modes d * (modes d)ᵀ = (2 : ℝ) ^ d • (1 : Matrix (Corner d) (Corner d) ℝ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, modes, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (a : Fin d) (k : Fin 2) => signMode (i a) k * signMode (j a) k)]
  have h (a b : Fin 2) : (∑ k : Fin 2, signMode a k * signMode b k) = if a = b then 2 else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, signMode]
  simp_rw [h]
  by_cases he : i = j
  · subst j
    simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

private theorem mode_diagonalization (d : ℕ) :
    modes d * diagonal massModeEigenvalue * (modes d)ᵀ =
      (2 : ℝ) ^ d • scaledMass d := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal, modes, Matrix.of_apply,
    massModeEigenvalue, Matrix.smul_apply, smul_eq_mul, scaledMass]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (a : Fin d) (k : Fin 2) =>
    (signMode (i a) k * axisEigenvalue k) * signMode (j a) k)]
  have h (a b : Fin 2) :
      (∑ k : Fin 2, (signMode a k * axisEigenvalue k) * signMode b k) =
        2 * (if a = b then 1 else 1 / 2) := by
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, signMode, axisEigenvalue]
  simp_rw [h, Finset.prod_mul_distrib]
  simp

private theorem mode_quadratic_bounds (d : ℕ) (x : Corner d → ℝ) :
    (1 / 2 : ℝ) ^ d * (x ⬝ᵥ x) ≤ x ⬝ᵥ (scaledMass d *ᵥ x) ∧
      x ⬝ᵥ (scaledMass d *ᵥ x) ≤ (3 / 2 : ℝ) ^ d * (x ⬝ᵥ x) := by
  let y := (modes d)ᵀ *ᵥ x
  have hN : y ⬝ᵥ y = 2 ^ d * (x ⬝ᵥ x) := by
    calc
      y ⬝ᵥ y = x ⬝ᵥ ((modes d * (modes d)ᵀ) *ᵥ x) := by
        symm
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      _ = _ := by rw [mode_orthogonality, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hQ : y ⬝ᵥ (diagonal massModeEigenvalue *ᵥ y) =
      2 ^ d * (x ⬝ᵥ (scaledMass d *ᵥ x)) := by
    calc
      _ = x ⬝ᵥ ((modes d * diagonal massModeEigenvalue * (modes d)ᵀ) *ᵥ x) := by
        symm
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← mulVec_transpose]
      _ = _ := by rw [mode_diagonalization, smul_mulVec, dotProduct_smul, smul_eq_mul]
  let s : ℝ := 2 ^ d
  have hs : 0 < s := by positivity
  have hb (c : ℝ) : c * (y ⬝ᵥ y) = (∑ k, c * (y k * y k)) := by
    rw [dotProduct, Finset.mul_sum]
  have hyl : (1 / 2 : ℝ) ^ d * (y ⬝ᵥ y) ≤ y ⬝ᵥ (diagonal massModeEigenvalue *ᵥ y) := by
    rw [hb]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc (y k) (massModeEigenvalue k), mul_comm (y k) (massModeEigenvalue k), mul_assoc]
    exact mul_le_mul_of_nonneg_right (massModeEigenvalue_bounds k).1 (mul_self_nonneg _)
  have hyu : y ⬝ᵥ (diagonal massModeEigenvalue *ᵥ y) ≤ (3 / 2 : ℝ) ^ d * (y ⬝ᵥ y) := by
    rw [hb]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc (y k) (massModeEigenvalue k), mul_comm (y k) (massModeEigenvalue k), mul_assoc]
    exact mul_le_mul_of_nonneg_right (massModeEigenvalue_bounds k).2 (mul_self_nonneg _)
  rw [hN, hQ, mul_left_comm ((1 / 2 : ℝ) ^ d)] at hyl
  rw [hN, hQ, mul_left_comm ((3 / 2 : ℝ) ^ d)] at hyu
  exact ⟨le_of_mul_le_mul_left hyl hs, le_of_mul_le_mul_left hyu hs⟩

/-- The affine element mass is bounded by the exact tensor constants
$(1/2)^d$ and $(3/2)^d$ times its diagonal. -/
theorem mass_diagonalBounds (B : AffineQ1Box d) :
    MassDiagonalBounds ((1 / 2) ^ d) ((3 / 2) ^ d) B.mass := by
  intro x
  have hD : diagonal B.mass.diag = B.massDiagonal • (1 : Matrix (Corner d) (Corner d) ℝ) := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [diagonal_apply_eq]
      change B.mass.diag i = B.massDiagonal * (1 : Matrix (Corner d) (Corner d) ℝ) i i
      rw [Matrix.one_apply_eq, mul_one, B.diag_mass]
    · simp [h]
  rw [hD, mass_eq_scaled, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_left_comm ((1 / 2 : ℝ) ^ d),
    mul_left_comm ((3 / 2 : ℝ) ^ d)]
  exact ⟨mul_le_mul_of_nonneg_left (mode_quadratic_bounds d x).1 B.massDiagonal_pos.le,
    mul_le_mul_of_nonneg_left (mode_quadratic_bounds d x).2 B.massDiagonal_pos.le⟩

/-- The volume of the physical affine box is the reference volume times its Jacobian. -/
theorem volume_cell (B : AffineQ1Box d) :
    volume.real B.cell = B.jacobian * (2 : ℝ) ^ d := by
  have hder (x : FlowSpace d) (_ : x ∈ reference d) :
      HasFDerivWithinAt B.map B.linearPart.toContinuousLinearMap (reference d) x :=
    (B.linearPart.toContinuousLinearMap.hasFDerivAt.add_const B.center).hasFDerivWithinAt
  have href : (volume : Measure (FlowSpace d)).real (reference d) = (2 : ℝ) ^ d := by
    let S := Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1)
    have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
    have h := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      hS.isClosed.measurableSet.nullMeasurableSet
    change (volume (WithLp.ofLp ⁻¹' S)).toReal = _
    rw [h]
    change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) S).toReal = _
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    norm_num [Real.volume_Icc]
  calc
    volume.real B.cell = ∫ _x in B.cell, (1 : ℝ) := by simp
    _ = ∫ _x in reference d, B.jacobian := by
      rw [cell, integral_image_eq_integral_abs_det_fderiv_smul volume
        (isCompact_reference d).isClosed.measurableSet hder B.map_injective.injOn]
      simp only [smul_eq_mul, mul_one]
      rfl
    _ = _ := by rw [setIntegral_const, href, smul_eq_mul, mul_comm]

/-- The local diagonal is the cell area divided by nine in two dimensions
and the cell volume divided by twenty-seven in three. -/
theorem massDiagonal_eq_volume (B : AffineQ1Box d) :
    B.massDiagonal = volume.real B.cell / (3 : ℝ) ^ d := by
  rw [massDiagonal, volume_cell, div_pow, mul_div_assoc]

/-- The factored characteristic polynomial of the diagonally normalized
tensor, including one factor for every mode even when eigenvalues coincide. -/
theorem scaledMass_charpoly (d : ℕ) :
    (scaledMass d).charpoly =
      ∏ k : Corner d, (Polynomial.X - Polynomial.C (massModeEigenvalue k)) := by
  let s : ℝ := (2 : ℝ) ^ d
  let W := modes d
  let S := s⁻¹ • Wᵀ
  let D := diagonal (massModeEigenvalue : Corner d → ℝ)
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  have hWS : W * S = 1 := by
    dsimp only [S, W]
    rw [Matrix.mul_smul, mode_orthogonality, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hSW : S * W = 1 := mul_eq_one_comm.mp hWS
  have hQ : W * D * S = scaledMass d := by
    dsimp only [S, W, D]
    rw [Matrix.mul_smul, mode_diagonalization, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [← hQ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hSW, one_mul, Matrix.charpoly_diagonal]

/-- The lower and upper tensor constants are actual roots of the local
scaled mass characteristic polynomial, including for a single-cell mesh. -/
theorem scaledMass_extreme_roots (d : ℕ) :
    (scaledMass d).charpoly.IsRoot ((1 / 2 : ℝ) ^ d) ∧
      (scaledMass d).charpoly.IsRoot ((3 / 2 : ℝ) ^ d) := by
  have h (k : Corner d) : (scaledMass d).charpoly.IsRoot (massModeEigenvalue k) := by
    rw [Polynomial.IsRoot, scaledMass_charpoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  constructor
  · simpa only [massModeEigenvalue, axisEigenvalue, show (1 : Fin 2) ≠ 0 by decide,
      ite_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h (fun _ => 1)
  · simpa only [massModeEigenvalue, axisEigenvalue, ite_true, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using h (fun _ => 0)

/-- The local normalized mass is the physical mass left-scaled by its inverse diagonal. -/
theorem mass_diagonal_inv_mul (B : AffineQ1Box d) :
    (diagonal B.mass.diag)⁻¹ * B.mass = scaledMass d := by
  let D := diagonal B.mass.diag
  have hD : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    exact fun i => (B.diag_mass i).symm ▸ B.massDiagonal_pos
  have hQ : D * scaledMass d = B.mass := by
    ext i j
    rw [mass_eq_scaled]
    change (diagonal B.mass.diag * scaledMass d) i j = B.massDiagonal * scaledMass d i j
    rw [Matrix.diagonal_mul, B.diag_mass]
  change D⁻¹ * B.mass = _
  rw [← hQ, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit), one_mul]

end Spectrum

end AffineQ1Box

/-- A finite conforming affine $Q_1$ mesh, with matching traces on cell
intersections. The matching condition pairs the corner shapes on the shared
face, with equal physical vertices for the shapes that are nonzero there. -/
structure AffineQ1Mesh (d : ℕ) (E : Type*) where
  cells : E → AffineQ1Box d
  volume_disjoint : Pairwise fun e f => AEDisjoint (volume : Measure (FlowSpace d))
    (cells e).cell (cells f).cell
  face_matches : ∀ e f, ∃ p : AffineQ1Box.Corner d ≃ AffineQ1Box.Corner d,
    ∀ x ∈ (cells e).cell, x ∈ (cells f).cell → ∀ j,
      (cells e).shape j x = (cells f).shape (p j) x ∧
      ((cells e).shape j x ≠ 0 → (cells e).vertex j = (cells f).vertex (p j))

namespace AffineQ1Mesh

open AffineQ1Box

variable {d : ℕ} {E : Type*} (M : AffineQ1Mesh d E)

/-- The domain is the union of the closed cells. -/
def domain : Set (FlowSpace d) := ⋃ e, (M.cells e).cell

/-- The distinct physical vertices of the mesh. -/
abbrev Node : Type := ↥(Set.range fun p : E × Corner d => (M.cells p.1).vertex p.2)

instance [Finite E] : Finite M.Node := (Set.finite_range _).to_subtype

noncomputable instance [Fintype E] : Fintype M.Node := Fintype.ofFinite _

noncomputable instance : DecidableEq M.Node := Classical.decEq _

/-- The physical local-to-global corner map. -/
def node (e : E) (j : Corner d) : M.Node := ⟨(M.cells e).vertex j, ⟨(e, j), rfl⟩⟩

/-- The local-to-global map is injective on each cell. -/
theorem node_injective (e : E) : Function.Injective (M.node e) :=
  fun _ _ h => (M.cells e).vertex_injective (congrArg Subtype.val h)

/-- The local polynomial for the global basis function indexed by a vertex. -/
noncomputable def localShape (e : E) (i : M.Node) (x : FlowSpace d) : ℝ :=
  ∑ j : Corner d, (if i = M.node e j then (M.cells e).shape j x else 0)

/-- Each local restriction is continuous in physical coordinates. -/
theorem localShape_continuous (e : E) (i : M.Node) : Continuous (M.localShape e i) := by
  unfold localShape
  exact continuous_finsetSum _ fun j _ => by
    split_ifs <;> first | exact (M.cells e).continuous_shape j | exact continuous_const

/-- An incident nodal shape restricts to the corresponding cell shape. -/
theorem localShape_at_node (e : E) (j : Corner d) :
    M.localShape e (M.node e j) = (M.cells e).shape j := by
  funext x
  simp [localShape, (M.node_injective e).eq_iff]

/-- A vertex absent from a cell contributes the zero function on that cell. -/
theorem localShape_off_cell (e : E) (i : M.Node) (hi : i ∉ Set.range (M.node e)) :
    M.localShape e i = 0 := by
  funext x
  simp [localShape, show ∀ j, i ≠ M.node e j from fun j h => hi ⟨j, h.symm⟩]

private theorem localShape_eq_on_overlap (e f : E) (i : M.Node) {x : FlowSpace d}
    (he : x ∈ (M.cells e).cell) (hf : x ∈ (M.cells f).cell) :
    M.localShape e i x = M.localShape f i x := by
  obtain ⟨p, hp⟩ := M.face_matches e f
  specialize hp x he hf
  unfold localShape
  rw [← p.sum_comp (fun j => if i = M.node f j then (M.cells f).shape j x else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : (M.cells e).shape j x = 0
  · simp [hz, ← (hp j).1]
  · have hn : M.node e j = M.node f (p j) := Subtype.ext ((hp j).2 hz)
    rw [hn, (hp j).1]

open Classical in
/-- The nodal pressure shape is continuous on the cell union and is extended by zero off it. -/
noncomputable def nodalShape (i : M.Node) (x : FlowSpace d) : ℝ :=
  if hx : ∃ e, x ∈ (M.cells e).cell then M.localShape hx.choose i x else 0

/-- The glued shape equals the local polynomial on each closed cell. -/
theorem nodalShape_on_cell (e : E) (i : M.Node) {x : FlowSpace d}
    (hx : x ∈ (M.cells e).cell) : M.nodalShape i x = M.localShape e i x := by
  have h : ∃ f, x ∈ (M.cells f).cell := ⟨e, hx⟩
  rw [nodalShape, dite_eq_left h]
  exact M.localShape_eq_on_overlap _ e i h.choose_spec hx

/-- Matching local face values give continuity on the whole physical mesh. -/
theorem nodalShape_continuousOn [Finite E] (i : M.Node) :
    ContinuousOn (M.nodalShape i) M.domain := by
  apply (locallyFinite_of_finite (fun e => (M.cells e).cell)).continuousOn_iUnion
    (fun e => (M.cells e).isCompact_cell.isClosed)
  exact fun e => (M.localShape_continuous e i).continuousOn.congr
    (fun _ hx => M.nodalShape_on_cell e i hx)

/-- The glued shape takes the Kronecker nodal values at the physical mesh vertices. -/
theorem nodalShape_vertex (i j : M.Node) : M.nodalShape i j.val = if i = j then 1 else 0 := by
  obtain ⟨⟨e, k⟩, hk⟩ := j.property
  have hj : M.node e k = j := Subtype.ext hk
  rw [← hj]
  change M.nodalShape i ((M.cells e).vertex k) = _
  rw [M.nodalShape_on_cell e i ((M.cells e).vertex_mem_cell k)]
  simp only [localShape, AffineQ1Box.shape_vertex]
  rw [Finset.sum_eq_single k]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

/-- The physical global pressure Gram matrix integrates the glued nodal shapes. -/
noncomputable def mass : Matrix M.Node M.Node ℝ :=
  Matrix.of fun i j => ∫ x in M.domain, M.nodalShape i x * M.nodalShape j x

private noncomputable def cellGram (e : E) : Matrix M.Node M.Node ℝ :=
  Matrix.of fun i j => ∫ x in (M.cells e).cell, M.nodalShape i x * M.nodalShape j x

variable [Fintype E]

private theorem mass_eq_sum_cellGram : M.mass = ∑ e, M.cellGram e := by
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

omit [Fintype E] in
private theorem cellGram_eq_scatter (e : E) :
    M.cellGram e = connectivity (M.node e) * (M.cells e).mass * (connectivity (M.node e))ᵀ := by
  have hsub : (M.cellGram e).submatrix (M.node e) (M.node e) = (M.cells e).mass := by
    ext i j
    apply setIntegral_congr_fun (M.cells e).isCompact_cell.isClosed.measurableSet
    intro x hx
    simp only [M.nodalShape_on_cell e _ hx, M.localShape_at_node]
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
    simp [M.nodalShape_on_cell e i hx, M.localShape_off_cell e i h]
  · intro x hx
    simp [M.nodalShape_on_cell e j hx, M.localShape_off_cell e j h]

/-- The physical nodal Gram matrix is the scatter sum of the affine cell
integrals. This identity includes vertices shared by multiple elements. -/
theorem mass_assembly :
    M.mass = ∑ e, connectivity (M.node e) * (M.cells e).mass * (connectivity (M.node e))ᵀ := by
  rw [M.mass_eq_sum_cellGram]
  exact Finset.sum_congr rfl fun e _ => M.cellGram_eq_scatter e

/-- The assembled mass diagonal is the scatter sum of the local diagonals. -/
theorem diagonal_assembly :
    diagonal M.mass.diag =
      ∑ e, connectivity (M.node e) * diagonal (M.cells e).mass.diag *
        (connectivity (M.node e))ᵀ := by
  rw [M.mass_assembly]
  exact stokesPressureMassDiagonal_assembly M.node M.node_injective (fun e => (M.cells e).mass)

/-- A global diagonal entry sums the positive cell diagonal over incident
physical corners. -/
theorem diagonal_entry (i : M.Node) :
    M.mass.diag i = ∑ e, ∑ j : Corner d,
      if i = M.node e j then (M.cells e).massDiagonal else 0 := by
  calc
    _ = diagonal M.mass.diag i i := by rw [diagonal_apply_eq]
    _ = _ := by
      rw [M.diagonal_assembly, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, Matrix.transpose_apply, connectivity_apply,
        AffineQ1Box.diag_mass]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all

omit [Fintype E] in
/-- Each mesh vertex belongs to at least one box with positive local diagonal. -/
theorem diagonal_posDef [Finite E] : (diagonal M.mass.diag).PosDef := by
  let _ := Fintype.ofFinite E
  rw [Matrix.posDef_diagonal_iff]
  intro i
  obtain ⟨⟨e, j⟩, h⟩ := i.property
  have hn : i = M.node e j := (Subtype.ext h).symm
  rw [M.diagonal_entry]
  have hn₀ (f : E) (k : Corner d) :
      0 ≤ (if i = M.node f k then (M.cells f).massDiagonal else 0) := by
    split_ifs <;> first | exact (M.cells f).massDiagonal_pos.le | exact le_rfl
  have hj := Finset.single_le_sum (fun k _ => hn₀ e k) (Finset.mem_univ j)
  have he : (∑ k : Corner d, if i = M.node e k then (M.cells e).massDiagonal else 0) ≤
      ∑ f, ∑ k : Corner d, if i = M.node f k then (M.cells f).massDiagonal else 0 :=
    Finset.single_le_sum (fun f _ => Finset.sum_nonneg (fun k _ => hn₀ f k)) (Finset.mem_univ e)
  exact ((M.cells e).massDiagonal_pos.trans_le (by simpa only [hn, ite_true] using hj)).trans_le he

/-- Uniform affine tensor bounds pass to the consistent global pressure mass. -/
theorem mass_diagonalBounds :
    MassDiagonalBounds ((1 / 2) ^ d) ((3 / 2) ^ d) M.mass := by
  rw [M.mass_assembly]
  exact assembledMass_diagonalBounds M.node M.node_injective
    (fun e => (M.cells e).mass) fun e => (M.cells e).mass_diagonalBounds

/-- The assembled generalized pressure mass eigenvalues obey the same bounds. -/
theorem mass_pencilSpectrum :
    pencilSpectrum M.mass (diagonal M.mass.diag) ⊆
      Set.Icc ((1 / 2 : ℝ) ^ d) ((3 / 2) ^ d) := by
  intro μ hμ
  obtain ⟨q, hq, he⟩ := (mem_pencilSpectrum_iff_exists _ _ _).mp hμ
  have hT : 0 < q ⬝ᵥ (diagonal M.mass.diag *ᵥ q) := by
    simpa only [star_trivial] using M.diagonal_posDef.dotProduct_mulVec_pos hq
  obtain ⟨hl, hu⟩ := M.mass_diagonalBounds q
  rw [he, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hT, le_of_mul_le_mul_right hu hT⟩

/-- The Rayleigh quotient comparing the global mass and its diagonal. -/
noncomputable def rayleigh (q : M.Node → ℝ) : ℝ :=
  (q ⬝ᵥ (M.mass *ᵥ q)) / (q ⬝ᵥ (diagonal M.mass.diag *ᵥ q))

/-- Every nonzero nodal vector satisfies the diagonal Rayleigh comparison. -/
theorem rayleigh_bounds (q : M.Node → ℝ) (hq : q ≠ 0) :
    (1 / 2 : ℝ) ^ d ≤ M.rayleigh q ∧ M.rayleigh q ≤ (3 / 2 : ℝ) ^ d := by
  have hT : 0 < q ⬝ᵥ (diagonal M.mass.diag *ᵥ q) := by
    simpa only [star_trivial] using M.diagonal_posDef.dotProduct_mulVec_pos hq
  obtain ⟨hl, hu⟩ := M.mass_diagonalBounds q
  exact ⟨(le_div_iff₀ hT).2 hl, (div_le_iff₀ hT).2 hu⟩

end AffineQ1Mesh

/-- **Remark 4.4** of [elman2014finite] for rectangles. In (4.24) the
constants $\theta$ and $\Theta$ are $1/2$ and $3/2$. -/
theorem remark_4_4_rectangularQ1 {E : Type*} [Fintype E] (M : AffineQ1Mesh 2 E)
    (q : M.Node → ℝ) (hq : q ≠ 0) :
    (1 / 2 : ℝ) ^ 2 ≤ M.rayleigh q ∧ M.rayleigh q ≤ (3 / 2 : ℝ) ^ 2 :=
  M.rayleigh_bounds q hq

/-- **Remark 4.4** of [elman2014finite] for affine bricks. In (4.24) the
constants are $1/\sqrt{8}$ and $\sqrt{27/8}$. -/
theorem remark_4_4_brickQ1 {E : Type*} [Fintype E] (M : AffineQ1Mesh 3 E)
    (q : M.Node → ℝ) (hq : q ≠ 0) :
    (1 / Real.sqrt 8) ^ 2 ≤ M.rayleigh q ∧ M.rayleigh q ≤ (Real.sqrt (27 / 8)) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num), one_pow, Real.sq_sqrt (by norm_num)]
  convert M.rayleigh_bounds q hq using 1 <;> norm_num

end ElmanSilvesterWathen.Chapter04
