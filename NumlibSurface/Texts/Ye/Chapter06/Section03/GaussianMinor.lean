/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddPlantedExpectations
import Numlib.Analysis.Matrix.OperatorNorm

/-!
# Ye, Section 6.3.2: Small-ball bounds for a square Gaussian minor

This module supports the proof of Theorem 6.23 of [ye1997interior]. With the other columns fixed, a
standard Gaussian column gives each entry of the inverse of a square Gaussian matrix a reciprocal
Gaussian tail. Consequently the spectral norm of the inverse has a logarithmic first moment bounded
in terms of the dimension.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator

namespace Ye

private theorem measurable_matrixInverse_entry {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    Measurable (fun A : Matrix n n ℝ ↦ A⁻¹ i j) := by
  have hdet : Continuous (fun A : Matrix n n ℝ ↦ A.det) := Continuous.matrix_det continuous_id
  have hadj : Continuous (fun A : Matrix n n ℝ ↦ A.adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro k l
    rw [show (fun A : Matrix n n ℝ ↦ (A.updateRow j (Pi.single i 1)) k l) =
        (fun A : Matrix n n ℝ ↦ if k = j then (((Pi.single i (1 : ℝ)) : n → ℝ)) l else A k l) by
      funext A
      rw [Matrix.updateRow_apply]]
    split_ifs <;> fun_prop
  have hinv : Measurable (fun A : Matrix n n ℝ ↦ A.det⁻¹) := hdet.measurable.inv
  convert hinv.mul hadj.measurable using 1
  funext A
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Pi.mul_apply]

private noncomputable def determinantColumn {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i : n) : StrongDual ℝ (EuclideanSpace ℝ n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (A.updateCol i (WithLp.ofLp u)).det
      map_add' := fun u v ↦ by
        rw [WithLp.ofLp_add, Matrix.det_updateCol_add]
      map_smul' := fun a u ↦ by
        rw [WithLp.ofLp_smul, Matrix.det_updateCol_smul, RingHom.id_apply, smul_eq_mul] }

private theorem determinantColumn_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i : n) (u : EuclideanSpace ℝ n) :
    determinantColumn A i u = (A.updateCol i (WithLp.ofLp u)).det := rfl

private theorem inverse_entry_eq_determinantColumn_div {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) (u : EuclideanSpace ℝ n) :
    (A.updateCol i (WithLp.ofLp u))⁻¹ i j =
      determinantColumn A i (EuclideanSpace.single j 1) / determinantColumn A i u := by
  let B := A.updateCol i (WithLp.ofLp u)
  have hu : determinantColumn A i u = B.det := rfl
  have he : determinantColumn A i (EuclideanSpace.single j 1) = cramer B (Pi.single j 1) i := by
    rw [determinantColumn_apply, cramer_apply]
    change (A.updateCol i (WithLp.ofLp (PiLp.single 2 j 1))).det =
      (B.updateCol i (Pi.single j 1)).det
    rw [PiLp.ofLp_single]
    congr 1
    ext k l
    by_cases h : l = i
    · simp only [Matrix.updateCol_apply, h, ite_true]
    · simp only [B, Matrix.updateCol_apply, h, ite_false]
  change B⁻¹ i j = _
  rw [hu, he]
  by_cases h : B.det = 0
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [h]), h, div_zero, Matrix.zero_apply]
  · have hcr := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer B (Pi.single j 1)
      (isUnit_iff_ne_zero.mpr h)) i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one] at hcr
    exact (eq_div_iff h).mpr (by rw [mul_comm]; exact hcr)

private theorem unitGaussianFunctional_measurePreserving {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : StrongDual ℝ E) (hL : ‖L‖ = 1) :
    MeasurePreserving L (stdGaussian E) (gaussianReal 0 1) := by
  refine ⟨L.continuous.measurable, ?_⟩
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, hL]
  norm_num

/-- Keeping the other columns fixed, a Gaussian column yields a reciprocal
tail bound for each entry in its corresponding inverse row. -/
theorem standardGaussian_inverse_updateCol_abs_gt_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) {r : ℝ} (hr : 0 < r) :
    stdGaussian (EuclideanSpace ℝ n)
        {u : EuclideanSpace ℝ n | r < |(A.updateCol i (WithLp.ofLp u))⁻¹ i j|} ≤
      ENNReal.ofReal (2 / r) := by
  let L := determinantColumn A i
  have hratio (u : EuclideanSpace ℝ n) :
      (A.updateCol i (WithLp.ofLp u))⁻¹ i j = L (EuclideanSpace.single j 1) / L u :=
    inverse_entry_eq_determinantColumn_div A i j u
  by_cases hL : L = 0
  · have he : {u : EuclideanSpace ℝ n | r < |(A.updateCol i (WithLp.ofLp u))⁻¹ i j|} = ∅ := by
      ext u
      simp only [mem_ofPred_eq, hratio, hL, zero_apply, div_zero,
        abs_zero, mem_empty_iff_false, iff_false]
      exact hr.not_gt
    rw [he, measure_empty]
    exact zero_le
  have hL₀ : 0 < ‖L‖ := norm_pos_iff.mpr hL
  let D : StrongDual ℝ (EuclideanSpace ℝ n) := ‖L‖⁻¹ • L
  have hD : ‖D‖ = 1 := by
    unfold D
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le), inv_mul_cancel₀ hL₀.ne']
  have hnum : |L (EuclideanSpace.single j 1)| ≤ ‖L‖ := by
    have h := L.le_opNorm (EuclideanSpace.single j 1)
    change ‖L (EuclideanSpace.single j 1)‖ ≤
      ‖L‖ * ‖(PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ n)‖ at h
    simpa only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] using h
  have hsub : {u : EuclideanSpace ℝ n | r < |(A.updateCol i (WithLp.ofLp u))⁻¹ i j|} ⊆
      D ⁻¹' {x : ℝ | |x| < 1 / r} := by
    intro u hu
    change r < |(A.updateCol i (WithLp.ofLp u))⁻¹ i j| at hu
    rw [hratio, abs_div] at hu
    have hLu : 0 < |L u| := by
      by_contra! h
      rw [le_antisymm h (abs_nonneg _), div_zero] at hu
      exact hr.not_gt hu
    have hh : r * |L u| < ‖L‖ := ((lt_div_iff₀ hLu).mp hu).trans_le hnum
    change |‖L‖⁻¹ * L u| < 1 / r
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL₀.le)]
    apply (lt_div_iff₀ hr).mpr
    calc
      _ = (r * |L u|) / ‖L‖ := by rw [div_eq_inv_mul]; ring
      _ < 1 := (div_lt_one hL₀).mpr hh
  have hs : MeasurableSet {x : ℝ | |x| < 1 / r} :=
    measurableSet_lt ((continuous_abs : Continuous (abs : ℝ → ℝ)).measurable) measurable_const
  refine (measure_mono hsub).trans ?_
  rw [(unitGaussianFunctional_measurePreserving D hD).measure_preimage hs.nullMeasurableSet]
  simpa only [mul_one_div] using standardGaussian_abs_lt_le (1 / r)

/-- Each entry of the inverse of a square Gaussian matrix has an
inverse-linear upper tail. The column conditioning is performed by Fubini. -/
theorem gaussianMinor_inverse_entry_abs_gt_le (d : ℕ) (i j : Fin (d + 1))
    {r : ℝ} (hr : 0 < r) :
    gaussianColumnMatrixLaw (Fin (d + 1)) (Fin (d + 1)) {A | r < |A⁻¹ i j|} ≤
      ENNReal.ofReal (2 / r) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μ := stdGaussian E
  let ν := Measure.pi (fun _ : Fin d ↦ μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ E) i
  let F (u : Fin (d + 1) → E) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of (fun k l ↦ u l k)
  let S : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := {A | r < |A⁻¹ i j|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.comp
      (measurable_matrixInverse_entry i j))
  have hF : Measurable F := Measurable.of_eval_matrix _ (fun k l ↦
    (measurable_pi_apply k).comp
      ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.measurable.comp (measurable_pi_apply l)))
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (d + 1) ↦ μ)) (μ.prod ν) :=
    measurePreserving_piFinSuccAbove _ i
  let G (v : E × (Fin d → E)) := F (e.symm v)
  have hG : Measurable G := hF.comp e.symm.measurable
  change (Measure.pi (fun _ : Fin (d + 1) ↦ μ)).map F S ≤ _
  rw [Measure.map_apply hF hS]
  have hpre := (hmp.symm e).measure_preimage (hF hS).nullMeasurableSet
  change (μ.prod ν) (G ⁻¹' S) = (Measure.pi (fun _ : Fin (d + 1) ↦ μ)) (F ⁻¹' S) at hpre
  rw [← hpre, Measure.prod_apply_symm (hG hS)]
  have hcol (v : E) (w : Fin d → E) : G (v, w) = (G (0, w)).updateCol i (WithLp.ofLp v) := by
    ext k l
    change (e.symm (v, w) l) k =
      (F (e.symm (0, w))).updateCol i (WithLp.ofLp v) k l
    rw [Matrix.updateCol_apply]
    by_cases h : l = i
    · subst l
      rw [ite_eq_left rfl]
      change (i.insertNth (α := fun _ ↦ E) v w i : E) k = v k
      rw [Fin.insertNth_apply_same]
    · rw [ite_eq_right h]
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
      change (i.insertNth (α := fun _ ↦ E) v w (i.succAbove l) : E) k =
        (i.insertNth (α := fun _ ↦ E) 0 w (i.succAbove l) : E) k
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  calc
    _ ≤ ∫⁻ _ : Fin d → E, ENNReal.ofReal (2 / r) ∂ν := by
      apply lintegral_mono
      intro w
      change μ {v | r < |(G (v, w))⁻¹ i j|} ≤ _
      have he : {v | r < |(G (v, w))⁻¹ i j|} =
          {v : E | r < |((G (0, w)).updateCol i (WithLp.ofLp v))⁻¹ i j|} := by
        ext v
        rw [mem_ofPred_eq, mem_ofPred_eq, hcol]
      rw [he]
      exact standardGaussian_inverse_updateCol_abs_gt_le (G (0, w)) i j hr
    _ = _ := by simp


/-- The inverse, assigned the zero matrix at singular inputs, is measurable. -/
theorem measurable_realMatrix_inverse {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable (fun A : Matrix n n ℝ ↦ A⁻¹) :=
  Measurable.of_eval_matrix _ measurable_matrixInverse_entry

/-- The spectral norm is measurable with respect to the entrywise measurable
structure on finite matrices. -/
theorem measurable_realMatrix_spectralNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] : Measurable (fun A : Matrix m n ℝ ↦ ‖A‖) :=
  continuous_norm.measurable

/-- The spectral norm of a Gaussian inverse has a logarithmic first moment
with an explicit dimension bound. -/
theorem gaussianMinor_inverse_norm_log_integrable (d : ℕ) :
    let μ := gaussianColumnMatrixLaw (Fin (d + 1)) (Fin (d + 1))
    let K (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := Real.log (1 + ‖A⁻¹‖)
    Integrable K μ ∧ (∫ A, K A ∂μ) ≤ Real.log 2 + (Real.log (2 * (d + 1 : ℝ) ^ 3) + 1) := by
  intro μ K
  let n := Fin (d + 1)
  let M := Matrix n n ℝ
  let N : ℝ := (d : ℝ) + 1
  let B := 2 * N ^ 3
  let Y (A : M) := Real.log (max 1 ‖A⁻¹‖)
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hB : 1 ≤ B := by
    dsimp only [B]
    have h := one_le_pow₀ hN (n := 3)
    linarith only [h]
  have hA : Measurable (fun A : M ↦ A⁻¹) := measurable_realMatrix_inverse
  have hnorm : Measurable (fun A : M ↦ ‖A⁻¹‖) :=
    measurable_realMatrix_spectralNorm.comp hA
  have hYm : Measurable Y := Real.measurable_log.comp (measurable_const.max hnorm)
  have hYn : 0 ≤ᵐ[μ] Y := ae_of_all _ fun _ ↦ Real.log_nonneg (le_max_left _ _)
  have htail (t : ℝ) (ht : 0 < t) : μ {A | t < Y A} ≤ ENNReal.ofReal (B * Real.exp (-t)) := by
    let r := Real.exp t / N
    have hr : 0 < r := div_pos (Real.exp_pos _) hN₀
    have hsub : {A | t < Y A} ⊆ ⋃ ij : n × n, {A : M | r < |A⁻¹ ij.1 ij.2|} := by
      intro A hA
      change t < Real.log (max 1 ‖A⁻¹‖) at hA
      apply mem_iUnion.mpr
      by_contra! h
      have hnorm := Matrix.l2_opNorm_le_sqrt_card_mul_of_forall_norm_le A⁻¹ hr.le
        (fun i j ↦ by simpa only [mem_ofPred_eq, Real.norm_eq_abs] using le_of_not_gt (h (i, j)))
      rw [Matrix.lpOpNorm_two] at hnorm
      have hsq : Real.sqrt ((Fintype.card n : ℝ) * Fintype.card n) = N := by
        rw [show ((Fintype.card n : ℝ) * Fintype.card n) = N ^ 2 by
          simp [n, N, pow_two], Real.sqrt_sq hN₀.le]
      rw [hsq] at hnorm
      have he : N * r = Real.exp t := by
        dsimp only [r]
        field_simp [hN₀.ne']
      have hmax : max 1 ‖A⁻¹‖ ≤ Real.exp t :=
        max_le (Real.one_le_exp_iff.mpr ht.le) (hnorm.trans_eq he)
      rw [← Real.log_exp t] at hA
      exact ((Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hmax).not_gt hA)
    have hsingle (ij : n × n) : μ {A : M | r < |A⁻¹ ij.1 ij.2|} ≤ ENNReal.ofReal (2 / r) :=
      gaussianMinor_inverse_entry_abs_gt_le d ij.1 ij.2 hr
    calc
      _ ≤ μ (⋃ ij : n × n, {A : M | r < |A⁻¹ ij.1 ij.2|}) := measure_mono hsub
      _ ≤ ∑ ij : n × n, μ {A : M | r < |A⁻¹ ij.1 ij.2|} := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _ : n × n, ENNReal.ofReal (2 / r) := Finset.sum_le_sum fun ij _ ↦ hsingle ij
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (by norm_num) hr.le)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Nat.cast_mul]
        congr 1
        dsimp only [n, N, B, r]
        rw [Real.exp_neg, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
        field_simp [(Real.exp_pos t).ne', hN₀.ne']
  obtain ⟨hYi, hYb⟩ :=
    integrable_and_integral_le_log_add_one_of_exp_tail hYm.aemeasurable hYn hB htail
  have hKm : Measurable K := Real.measurable_log.comp (measurable_const.add hnorm)
  have hKle (A : M) : K A ≤ Real.log 2 + Y A := by
    have hb : 1 + ‖A⁻¹‖ ≤ 2 * max 1 ‖A⁻¹‖ := by
      linarith only [le_max_left (1 : ℝ) ‖A⁻¹‖, le_max_right (1 : ℝ) ‖A⁻¹‖]
    have hh := Real.log_le_log (by positivity : 0 < 1 + ‖A⁻¹‖) hb
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le (le_max_left _ _)).ne'] at hh
    exact hh
  have hgi : Integrable (fun A : M ↦ Real.log 2 + Y A) μ := (integrable_const _).add hYi
  have hKi : Integrable K μ := hgi.mono' hKm.aestronglyMeasurable (ae_of_all _ fun A ↦ by
    rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _)) : 0 ≤ K A)]
    exact hKle A)
  refine ⟨hKi, (integral_mono hKi hgi hKle).trans ?_⟩
  rw [integral_add (integrable_const _) hYi, integral_const, probReal_univ, one_smul]
  exact add_le_add_right hYb (Real.log 2)

end Ye
