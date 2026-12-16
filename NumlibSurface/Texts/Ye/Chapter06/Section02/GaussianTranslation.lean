/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section01.TransverseSphere
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianRotation

/-!
# Ye, Section 6.2.2: Independent centering and translation of Gaussian columns

This module supports the proof of Theorem 6.15 of [ye1997interior]. Rotating a Gaussian matrix by an
orthogonal frame whose first column is $e/\sqrt n$ writes its columns as centered columns, which sum
to zero, plus a common shift. The shift is an independent Gaussian vector scaled by $1/\sqrt n$.
-/

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix

namespace Ye

/-- The normalized all-ones vector can serve as the first column of an orthogonal frame. -/
theorem exists_equalFirstColumnFrame (n : ℕ) :
    ∃ F : orthogonalGroup (Fin (n + 1)) ℝ, ∀ j,
      F.val j 0 = (Real.sqrt (n + 1 : ℝ))⁻¹ := by
  let c := (Real.sqrt (n + 1 : ℝ))⁻¹
  let g : EuclideanSpace ℝ (Fin (n + 1)) := toLp 2 (fun _ ↦ c)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hg : ‖g‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [g, c, inv_pow, Real.sq_sqrt hn.le, Nat.cast_add, mul_inv_cancel₀ hn.ne']
  obtain ⟨F, hF⟩ := exists_projectionFrameAxis_eq g hg
  refine ⟨F, fun j ↦ ?_⟩
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v j) hF
  change (F.val *ᵥ Fin.cons 1 0) j = c at hj
  simpa [mulVec, dotProduct, Fin.sum_univ_succ] using hj

/-- The common translation is the first Gaussian column divided by the square root of the
number of columns. -/
noncomputable def gaussianCommonShift {m : Type*} {n : ℕ}
    (B : Matrix m (Fin (n + 1)) ℝ) : EuclideanSpace ℝ m :=
  (Real.sqrt (n + 1 : ℝ))⁻¹ • toLp 2 (fun i ↦ B i 0)

/-- The centered columns use only the tail of the original Gaussian matrix. -/
def gaussianCenteredMatrix {m : Type*} {n : ℕ}
    (F : orthogonalGroup (Fin (n + 1)) ℝ) (B : Matrix m (Fin (n + 1)) ℝ) :
    Matrix m (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin n, B i k.succ * F.val j k.succ

/-- A coordinate of the translation is a scaled entry of the first column. -/
theorem gaussianCommonShift_apply {m : Type*} {n : ℕ}
    (B : Matrix m (Fin (n + 1)) ℝ) (i : m) :
    gaussianCommonShift B i = (Real.sqrt (n + 1 : ℝ))⁻¹ * B i 0 := rfl

/-- The common shift is a measurable function of the Gaussian matrix. -/
theorem measurable_gaussianCommonShift (m : Type*) (n : ℕ) :
    Measurable (gaussianCommonShift (m := m) (n := n)) := by
  let c := (Real.sqrt (n + 1 : ℝ))⁻¹
  have h : Measurable (fun (B : Matrix m (Fin (n + 1)) ℝ) i ↦ c * B i 0) := by
    apply Measurable.of_eval
    intro i
    have hi : Measurable (fun B : Matrix m (Fin (n + 1)) ℝ ↦ B i 0) :=
      (measurable_pi_apply (0 : Fin (n + 1))).comp (measurable_pi_apply i)
    exact hi.const_mul c
  exact (MeasurableEquiv.toLp 2 (m → ℝ)).measurable.comp h

/-- The centered matrix is a measurable function of the Gaussian matrix. -/
theorem measurable_gaussianCenteredMatrix (m : Type*) {n : ℕ}
    (F : orthogonalGroup (Fin (n + 1)) ℝ) :
    Measurable (gaussianCenteredMatrix (m := m) F) := by
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun B : Matrix m (Fin (n + 1)) ℝ ↦
    ∑ k : Fin n, B i k.succ * F.val j k.succ)
  exact Finset.measurable_sum _ (fun k _ ↦
    ((measurable_pi_apply k.succ).comp (measurable_pi_apply i)).mul_const _)

/-- For a frame with normalized constant first column, rotation adds the same shift to each
centered column. -/
theorem gaussianRightOrthogonal_apply_eq_centered_add_shift {m : Type*} {n : ℕ}
    (F : orthogonalGroup (Fin (n + 1)) ℝ)
    (hF : ∀ j, F.val j 0 = (Real.sqrt (n + 1 : ℝ))⁻¹)
    (B : Matrix m (Fin (n + 1)) ℝ) (i : m) (j : Fin (n + 1)) :
    (B * F.valᵀ) i j = gaussianCenteredMatrix F B i j + gaussianCommonShift B i := by
  change (B * F.valᵀ) i j = _ + (Real.sqrt (n + 1 : ℝ))⁻¹ * B i 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hF,
    gaussianCenteredMatrix, Matrix.of_apply]
  ring

/-- For a frame with normalized constant first column, the centered columns sum to zero. -/
theorem gaussianCenteredMatrix_sum_eq_zero {m : Type*} {n : ℕ}
    (F : orthogonalGroup (Fin (n + 1)) ℝ)
    (hF : ∀ j, F.val j 0 = (Real.sqrt (n + 1 : ℝ))⁻¹)
    (B : Matrix m (Fin (n + 1)) ℝ) (i : m) : ∑ j, gaussianCenteredMatrix F B i j = 0 := by
  have hf := (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).1 F.property
  have hc : (Real.sqrt (n + 1 : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hsum (k : Fin n) : ∑ j, F.val j k.succ = 0 := by
    have hj := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ A k.succ 0) hf
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hF,
      Matrix.one_apply_ne (Fin.succ_ne_zero k),
      ← Finset.sum_mul] at hj
    exact (mul_eq_zero.mp hj).resolve_right hc
  simp only [gaussianCenteredMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]

/-- The common shift and the centered matrix are independent. The shift factor is the standard
Gaussian scaled by the reciprocal square root of the number of columns. -/
theorem gaussianColumnMatrixLaw_map_shift_centered {m : Type*} [Fintype m] {n : ℕ}
    (F : orthogonalGroup (Fin (n + 1)) ℝ) :
    (gaussianColumnMatrixLaw m (Fin (n + 1))).map
      (fun B ↦ (gaussianCommonShift B, gaussianCenteredMatrix F B)) =
    ((stdGaussian (EuclideanSpace ℝ m)).map (fun v ↦ (Real.sqrt (n + 1 : ℝ))⁻¹ • v)).prod
      ((gaussianColumnMatrixLaw m (Fin (n + 1))).map (gaussianCenteredMatrix F)) := by
  let E := EuclideanSpace ℝ m
  let γ := stdGaussian E
  let pack (u : Fin (n + 1) → E) : Matrix m (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ u j i
  let scale (v : E) : E := (Real.sqrt (n + 1 : ℝ))⁻¹ • v
  let center (u : Fin n → E) : Matrix m (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ ∑ k : Fin n, u k i * F.val j k.succ
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
  let μ := Measure.pi fun _ : Fin (n + 1) ↦ γ
  let ν := Measure.pi fun _ : Fin n ↦ γ
  have hp : Measurable pack := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (measurable_pi_apply i).comp
      ((MeasurableEquiv.toLp 2 (m → ℝ)).symm.measurable.comp (measurable_pi_apply j))
  have hscale : Measurable scale := by dsimp [scale]; fun_prop
  have hcenter : Measurable center := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable (fun u : Fin n → E ↦ ∑ k : Fin n, u k i * F.val j k.succ)
    exact Finset.measurable_sum _ (fun k _ ↦
      ((measurable_pi_apply i).comp ((MeasurableEquiv.toLp 2 (m → ℝ)).symm.measurable.comp
        (measurable_pi_apply k))).mul_const _)
  have hsplit : MeasurePreserving split μ (γ.prod ν) :=
    measurePreserving_piFinSuccAbove _ 0
  have hshiftB := measurable_gaussianCommonShift m n
  have hcenterB := measurable_gaussianCenteredMatrix m F
  have hcomp : (fun B ↦ (gaussianCommonShift B, gaussianCenteredMatrix F B)) ∘ pack =
      Prod.map scale center ∘ split := by
    funext u
    apply Prod.ext
    · rfl
    · ext i j
      simp [center, gaussianCenteredMatrix, pack, split, Fin.tail,
        MeasurableEquiv.piFinSuccAbove_apply]
  have hcentercomp : gaussianCenteredMatrix F ∘ pack = (center ∘ Prod.snd) ∘ split := by
    funext u
    exact congrArg Prod.snd (congrFun hcomp u)
  change (μ.map pack).map (fun B ↦ (gaussianCommonShift B, gaussianCenteredMatrix F B)) =
    (γ.map scale).prod ((μ.map pack).map (gaussianCenteredMatrix F))
  rw [Measure.map_map (hshiftB.prodMk hcenterB) hp, hcomp,
    ← Measure.map_map (by fun_prop) hsplit.measurable, hsplit.map_eq,
    ← Measure.map_prod_map γ ν hscale hcenter,
    Measure.map_map hcenterB hp, hcentercomp,
    ← Measure.map_map (hcenter.comp measurable_snd) hsplit.measurable, hsplit.map_eq,
    ← Measure.map_map hcenter measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

/-- In scalar coordinates the common shift is a scaled product of scalar Gaussian laws and is
independent of the centered matrix. -/
theorem gaussianColumnMatrixLaw_map_shift_centered_raw {m : Type*} [Fintype m] {n : ℕ}
    (F : orthogonalGroup (Fin (n + 1)) ℝ) :
    (gaussianColumnMatrixLaw m (Fin (n + 1))).map
      (fun B ↦ ((gaussianCommonShift B).ofLp, gaussianCenteredMatrix F B)) =
    ((Measure.pi fun _ : m ↦ gaussianReal 0 1).map
      (fun (v : m → ℝ) i ↦ (Real.sqrt (n + 1 : ℝ))⁻¹ * v i)).prod
      ((gaussianColumnMatrixLaw m (Fin (n + 1))).map (gaussianCenteredMatrix F)) := by
  let e := MeasurableEquiv.toLp 2 (m → ℝ)
  let f : EuclideanSpace ℝ m → m → ℝ := e.symm
  let scale (v : EuclideanSpace ℝ m) := (Real.sqrt (n + 1 : ℝ))⁻¹ • v
  let g : EuclideanSpace ℝ m × Matrix m (Fin (n + 1)) ℝ →
      (m → ℝ) × Matrix m (Fin (n + 1)) ℝ := Prod.map f id
  have hf : Measurable f := e.symm.measurable
  have ht : Measurable (WithLp.toLp 2 : (m → ℝ) → EuclideanSpace ℝ m) := e.measurable
  have hg : Measurable g := hf.prodMap measurable_id
  have hs : Measurable scale := by dsimp [scale]; fun_prop
  have h := congrArg (fun μ : Measure (EuclideanSpace ℝ m × Matrix m (Fin (n + 1)) ℝ) ↦ μ.map g)
    (gaussianColumnMatrixLaw_map_shift_centered (m := m) F)
  change ((gaussianColumnMatrixLaw m (Fin (n + 1))).map
    (fun B ↦ (gaussianCommonShift B, gaussianCenteredMatrix F B))).map g =
    (((stdGaussian (EuclideanSpace ℝ m)).map scale).prod
      ((gaussianColumnMatrixLaw m (Fin (n + 1))).map (gaussianCenteredMatrix F))).map
        (Prod.map f id) at h
  rw [Measure.map_map hg ((measurable_gaussianCommonShift m n).prodMk
    (measurable_gaussianCenteredMatrix m F)), ← Measure.map_prod_map _ _ hf measurable_id,
    Measure.map_id, Measure.map_map hf hs, ← map_pi_eq_stdGaussian,
    Measure.map_map (hf.comp hs) ht] at h
  exact h

end Ye
