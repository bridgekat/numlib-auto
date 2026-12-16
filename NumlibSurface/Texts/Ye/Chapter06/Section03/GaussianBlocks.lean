/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.GaussianMinor
import NumlibSurface.Texts.Ye.Chapter06.Section03.SquareMinor

/-!
# Ye, Section 6.3.2: Logarithmic bounds for Gaussian rectangular blocks and square minors

This module supports the proof of Theorem 6.23 of [ye1997interior]. Selecting distinct rows and
columns of a standard Gaussian matrix gives a standard Gaussian block. The logarithm of one plus the
spectral norm of a block, and the logarithm of the norm of the inverse of a square block, have first
moments bounded by logarithms of the dimensions. A square Gaussian matrix is invertible almost
surely.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator

namespace Ye

private theorem iid_indexRestriction_measurePreserving {E ι κ : Type*}
    [MeasurableSpace E] [Fintype ι] [Fintype κ] (μ : Measure E) [IsProbabilityMeasure μ]
    (f : κ ↪ ι) :
    MeasurePreserving (fun u : ι → E ↦ fun i : κ ↦ u (f i))
      (Measure.pi (fun _ : ι ↦ μ)) (Measure.pi (fun _ : κ ↦ μ)) := by
  classical
  let e : κ ≃ Set.range f := Equiv.ofInjective f f.injective
  let p : ι → Prop := fun i ↦ i ∈ Set.range f
  let g := MeasurableEquiv.piCongrLeft (fun _ : κ ↦ E) e.symm
  have hg := measurePreserving_piCongrLeft (α := fun _ : κ ↦ E) (fun _ ↦ μ) e.symm
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ) p
  have hinst : (Subtype.fintype p) = Set.fintypeRange (f : κ → ι) := Subsingleton.elim _ _
  rw [hinst] at hsplit
  convert hg.comp (measurePreserving_fst.comp hsplit) using 1
  funext u i
  have hi := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : κ ↦ E)
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) p u).1) (e i)
  rw [Equiv.symm_apply_apply] at hi
  exact hi.symm

/-- Selecting fixed distinct rows and columns leaves the same Gaussian
matrix law on the selected index sets. -/
theorem gaussianColumnMatrixLaw_submatrix_measurePreserving {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] (f : p ↪ m) (g : q ↪ n) :
    MeasurePreserving (fun A : Matrix m n ℝ ↦ A.submatrix f g)
      (gaussianColumnMatrixLaw m n) (gaussianColumnMatrixLaw p q) := by
  let μ := gaussianReal 0 1
  let U := Measure.pi (fun _ : n ↦ Measure.pi (fun _ : m ↦ μ))
  let V := Measure.pi (fun _ : q ↦ Measure.pi (fun _ : p ↦ μ))
  let F (u : n → m → ℝ) : Matrix m n ℝ := Matrix.of (fun i j ↦ u j i)
  let G (v : q → p → ℝ) : Matrix p q ℝ := Matrix.of (fun i j ↦ v j i)
  let R (u : n → m → ℝ) : q → p → ℝ := fun j i ↦ u (g j) (f i)
  let C (A : Matrix m n ℝ) : Matrix p q ℝ := A.submatrix f g
  have hF : Measurable F := Measurable.of_eval_matrix _ fun i j ↦
    (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hG : Measurable G := Measurable.of_eval_matrix _ fun i j ↦
    (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hC : Measurable C := Measurable.of_eval_matrix _ fun i j ↦
    (measurable_pi_apply (g j)).comp (measurable_pi_apply (f i))
  have hR : MeasurePreserving R U V := by
    exact (measurePreserving_pi (fun _ : q ↦ Measure.pi (fun _ : m ↦ μ))
      (fun _ : q ↦ Measure.pi (fun _ : p ↦ μ))
      (fun _ ↦ iid_indexRestriction_measurePreserving μ f)).comp
      (iid_indexRestriction_measurePreserving (Measure.pi (fun _ : m ↦ μ)) g)
  refine ⟨hC, ?_⟩
  simp only [gaussianColumnMatrixLaw_eq_independent_entries]
  change (U.map F).map C = V.map G
  rw [Measure.map_map hC hF, ← hR.map_eq, Measure.map_map hG hR.measurable]
  rfl

/-- Every entry of a Gaussian matrix has the standard scalar law. -/
theorem gaussianColumnMatrixLaw_entry_measurePreserving {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) :
    MeasurePreserving (fun A : Matrix m n ℝ ↦ A i j)
      (gaussianColumnMatrixLaw m n) (gaussianReal 0 1) := by
  let μ := gaussianReal 0 1
  let U := Measure.pi (fun _ : n ↦ Measure.pi (fun _ : m ↦ μ))
  let F (u : n → m → ℝ) : Matrix m n ℝ := Matrix.of (fun i j ↦ u j i)
  let h (A : Matrix m n ℝ) := A i j
  have hF : Measurable F := Measurable.of_eval_matrix _ fun k l ↦
    (measurable_pi_apply k).comp (measurable_pi_apply l)
  have hh : Measurable h :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hraw : MeasurePreserving (h ∘ F) U μ :=
    (measurePreserving_eval (fun _ : m ↦ μ) i).comp
      (measurePreserving_eval (fun _ : n ↦ Measure.pi (fun _ : m ↦ μ)) j)
  refine ⟨hh, ?_⟩
  rw [gaussianColumnMatrixLaw_eq_independent_entries]
  change (U.map F).map h = μ
  rw [Measure.map_map hh hF, hraw.map_eq]

/-- The logarithm of one plus the spectral norm of a Gaussian block has
mean bounded by the logarithm of one plus the number of its entries. -/
theorem gaussianBlock_norm_log_integrable (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    let μ := gaussianColumnMatrixLaw m n
    let f (A : Matrix m n ℝ) := Real.log (1 + ‖A‖)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ Real.log (1 + (Fintype.card m : ℝ) * Fintype.card n) := by
  intro μ f
  let X (ij : m × n) (A : Matrix m n ℝ) := A ij.1 ij.2
  let Z (A : Matrix m n ℝ) := ∑ ij, |X ij A|
  obtain ⟨hgi, hgb⟩ := gaussianAbsSum_log_integrable X (fun ij ↦
    gaussianColumnMatrixLaw_entry_measurePreserving ij.1 ij.2)
  have hgm : Measurable f := Real.measurable_log.comp
    (measurable_const.add measurable_realMatrix_spectralNorm)
  have hfZ (A : Matrix m n ℝ) : ‖A‖ ≤ Z A := by
    have hZ : 0 ≤ Z A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsum (ij : m × n) : |X ij A| ≤ Z A :=
      Finset.single_le_sum (f := fun k ↦ |X k A|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    have hSq : (∑ ij, |X ij A| ^ 2) ≤ (Z A) ^ 2 := by
      calc
        _ ≤ ∑ ij, |X ij A| * Z A := Finset.sum_le_sum fun ij _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hsum ij) (abs_nonneg _)
        _ = _ := by rw [← Finset.sum_mul, sq]
    rw [← Matrix.lpOpNorm_two]
    apply (Matrix.lpOpNorm_two_le_frobenius_norm A).trans
    apply le_of_sq_le_sq _ hZ
    rw [Matrix.frobenius_norm_sq_eq_sum_sq]
    simpa only [Fintype.sum_prod_type, X, Real.norm_eq_abs] using hSq
  have hf (A : Matrix m n ℝ) : f A ≤ Real.log (1 + Z A) :=
    Real.log_le_log (by positivity) (add_le_add_right (hfZ A) 1)
  have hfi : Integrable f μ := hgi.mono' hgm.aestronglyMeasurable (ae_of_all _ fun A ↦ by
    rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _)) : 0 ≤ f A)]
    exact hf A)
  refine ⟨hfi, (integral_mono hfi hgi hf).trans ?_⟩
  simpa only [Fintype.card_prod, Nat.cast_mul] using hgb


/-- The square Gaussian logarithmic inverse bound on an arbitrary finite
row and column index type. -/
theorem gaussianSquare_inverse_norm_log_integrable (m : Type*) [Fintype m] [DecidableEq m]
    [Nonempty m] :
    let μ := gaussianColumnMatrixLaw m m
    let f (A : Matrix m m ℝ) := Real.log (1 + ‖A⁻¹‖)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤
      Real.log 2 + (Real.log (2 * (Fintype.card m : ℝ) ^ 3) + 1) := by
  intro μ f
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero ((Fintype.card_pos (α := m)).ne')
  let e : Fin (d + 1) ≃ m := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hd.symm)
  let F (A : Matrix m m ℝ) := A.submatrix e e
  let g (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := Real.log (1 + ‖B⁻¹‖)
  have hmp : MeasurePreserving F μ (gaussianColumnMatrixLaw (Fin (d + 1)) (Fin (d + 1))) :=
    gaussianColumnMatrixLaw_submatrix_measurePreserving e.toEmbedding e.toEmbedding
  have he (A : Matrix m m ℝ) : g (F A) = f A := by
    unfold g F f
    rw [Matrix.inv_submatrix_equiv, Matrix.l2_opNorm_submatrix_equiv]
  obtain ⟨hgi, hgb⟩ := gaussianMinor_inverse_norm_log_integrable d
  have hfi : Integrable f μ := (hmp.integrable_comp_of_integrable hgi).congr (ae_of_all _ he)
  have heg : (∫ A, f A ∂μ) = ∫ B, g B ∂gaussianColumnMatrixLaw (Fin (d + 1)) (Fin (d + 1)) := by
    simp_rw [← he]
    rw [← hmp.map_eq]
    have hg : Measurable g := Real.measurable_log.comp
      (measurable_const.add (measurable_realMatrix_spectralNorm.comp measurable_realMatrix_inverse))
    exact (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm
  rw [heg]
  exact ⟨hfi, by simpa only [hd, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using hgb⟩

/-- Under the square Gaussian law the matrix is invertible almost surely. -/
theorem gaussianSquare_ae_isUnit_det (m : Type*) [Fintype m] [DecidableEq m] :
    ∀ᵐ A ∂gaussianColumnMatrixLaw m m, IsUnit A.det := by
  classical
  filter_upwards [gaussianColumnMatrixLaw_ae_generalPosition m m] with A hA
  have hB := hA Finset.univ (Finset.card_univ)
  have hlin : LinearIndependent ℝ Aᵀ := by
    let e : ↥(Finset.univ : Finset m) ≃ m := Equiv.subtypeUnivEquiv (fun _ ↦ Finset.mem_univ _)
    exact (linearIndependent_equiv e).mp hB
  exact (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_col_iff_isUnit.mp hlin)

section ProductBound

variable {Ω k q : Type*} [MeasurableSpace Ω] [Fintype k] [Fintype q] [DecidableEq k]
  [DecidableEq q] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem log_scaled_product_norm_integrable
    (B : Ω → Matrix k k ℝ) (C : Ω → Matrix k q ℝ) (hB : Measurable B) (hC : Measurable C)
    (w : ℝ) (hw : 0 ≤ w)
    (hBi : Integrable (fun x ↦ Real.log (1 + ‖(B x)⁻¹‖)) μ)
    (hCi : Integrable (fun x ↦ Real.log (1 + ‖C x‖)) μ) :
    let G (x : Ω) := Real.log (1 + w * ‖(B x)⁻¹ * C x‖)
    Integrable G μ ∧ (∫ x, G x ∂μ) ≤
      Real.log (1 + w) + (∫ x, Real.log (1 + ‖(B x)⁻¹‖) ∂μ) +
        ∫ x, Real.log (1 + ‖C x‖) ∂μ := by
  intro G
  let H (x : Ω) := Real.log (1 + w) + Real.log (1 + ‖(B x)⁻¹‖) + Real.log (1 + ‖C x‖)
  have hB' : Measurable (fun x ↦ (B x)⁻¹) := measurable_realMatrix_inverse.comp hB
  have hmul : Measurable (fun x ↦ (B x)⁻¹ * C x) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hB')).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hC))
  have hG : Measurable G := Real.measurable_log.comp
    (measurable_const.add (measurable_const.mul (measurable_realMatrix_spectralNorm.comp hmul)))
  have hGH (x : Ω) : G x ≤ H x := by
    have hbn : 0 ≤ ‖(B x)⁻¹‖ := norm_nonneg _
    have hcn : 0 ≤ ‖C x‖ := norm_nonneg _
    have hprod : 1 + w * ‖(B x)⁻¹ * C x‖ ≤ (1 + w) * (1 + ‖(B x)⁻¹‖) * (1 + ‖C x‖) := by
      calc
        _ ≤ 1 + w * (‖(B x)⁻¹‖ * ‖C x‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) hw) _
        _ ≤ _ := by
          nlinarith only [hw, hbn, hcn, mul_nonneg hw hbn, mul_nonneg hw hcn, mul_nonneg hbn hcn]
    have he := Real.log_le_log (by positivity : 0 < 1 + w * ‖(B x)⁻¹ * C x‖) hprod
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity)] at he
    exact he
  have hconst : Integrable (fun _ : Ω ↦ Real.log (1 + w)) μ := integrable_const _
  have hHi : Integrable H μ := (hconst.add hBi).add hCi
  have hGi : Integrable G μ := hHi.mono' hG.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (Real.log_nonneg
      (le_add_of_nonneg_right (mul_nonneg hw (norm_nonneg _))) : 0 ≤ G x)]
    exact hGH x)
  refine ⟨hGi, (integral_mono hGi hHi hGH).trans ?_⟩
  unfold H
  have hadd : Integrable (fun x ↦ Real.log (1 + w) + Real.log (1 + ‖(B x)⁻¹‖)) μ :=
    hconst.add hBi
  rw [integral_add hadd hCi, integral_add hconst hBi,
    integral_const, probReal_univ, one_smul]

end ProductBound

/-- The condition factor's logarithmic mean for fixed selected Gaussian
blocks. The selected columns are allowed to overlap. -/
theorem gaussianSubmatrix_condition_expectedLog {m n k q : Type*}
    [Fintype m] [Fintype n] [Fintype k] [Fintype q] [DecidableEq k] [DecidableEq q] [Nonempty k]
    (r : k ↪ m) (c : k ↪ n) (s : q ↪ n) {w : ℝ} (hw : 0 ≤ w) :
    let μ := gaussianColumnMatrixLaw m n
    let f (A : Matrix m n ℝ) := Real.log (1 + w * ‖(A.submatrix r c)⁻¹ * A.submatrix r s‖)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤
      Real.log (1 + w) + (Real.log 2 + (Real.log (2 * (Fintype.card k : ℝ) ^ 3) + 1)) +
        Real.log (1 + (Fintype.card k : ℝ) * Fintype.card q) := by
  intro μ f
  let B (A : Matrix m n ℝ) := A.submatrix r c
  let C (A : Matrix m n ℝ) := A.submatrix r s
  have hb : MeasurePreserving B μ (gaussianColumnMatrixLaw k k) :=
    gaussianColumnMatrixLaw_submatrix_measurePreserving r c
  have hc : MeasurePreserving C μ (gaussianColumnMatrixLaw k q) :=
    gaussianColumnMatrixLaw_submatrix_measurePreserving r s
  obtain ⟨hBi, hBb⟩ := gaussianSquare_inverse_norm_log_integrable k
  obtain ⟨hCi, hCb⟩ := gaussianBlock_norm_log_integrable k q
  obtain ⟨hfi, hfb⟩ := log_scaled_product_norm_integrable B C hb.measurable hc.measurable w hw
    (hb.integrable_comp_of_integrable hBi) (hc.integrable_comp_of_integrable hCi)
  have hBmap : (∫ A, Real.log (1 + ‖(B A)⁻¹‖) ∂μ) =
      ∫ D, Real.log (1 + ‖D⁻¹‖) ∂gaussianColumnMatrixLaw k k := by
    rw [← hb.map_eq]
    exact (integral_map hb.measurable.aemeasurable (Real.measurable_log.comp
      (measurable_const.add (measurable_realMatrix_spectralNorm.comp
        measurable_realMatrix_inverse))).aestronglyMeasurable).symm
  have hCmap : (∫ A, Real.log (1 + ‖C A‖) ∂μ) =
      ∫ D, Real.log (1 + ‖D‖) ∂gaussianColumnMatrixLaw k q := by
    rw [← hc.map_eq]
    exact (integral_map hc.measurable.aemeasurable (Real.measurable_log.comp
      (measurable_const.add measurable_realMatrix_spectralNorm)).aestronglyMeasurable).symm
  change (∫ A, f A ∂μ) ≤ _ at hfb
  refine ⟨hfi, hfb.trans ?_⟩
  rw [hBmap, hCmap]
  linarith only [hBb, hCb]

end Ye
