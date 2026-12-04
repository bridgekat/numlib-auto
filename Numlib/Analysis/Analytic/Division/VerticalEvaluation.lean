/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finsupp.Option
import Numlib.Analysis.Analytic.Division.EvaluationAlgebra
import Numlib.Analysis.Analytic.Division.MultiindexEvaluation

/-!
# Analytic evaluation with a distinguished vertical variable
-/

open Set
open scoped BigOperators

namespace lp

variable {ι : Type*} [Fintype ι]
private abbrev Coordinates (ι : Type*) := (ι → ℝ) × ℝ
private abbrev Exponents (ι : Type*) := (ι →₀ ℕ) × ℕ
private abbrev Coeffs (ι : Type*) := lp (fun _ : Exponents ι ↦ ℝ) 1

/-- Bundle the horizontal coordinates and the vertical coordinate into a single vector. -/
noncomputable def verticalCoordinateEquiv : Coordinates ι ≃L[ℝ] (Option ι → ℝ) :=
  ({ toFun := fun z i ↦ i.elim z.2 z.1
     invFun := fun z ↦ (fun i ↦ z (some i), z none)
     left_inv := fun _ ↦ rfl
     right_inv := fun z ↦ by funext i; cases i <;> rfl
     map_add' := fun z w ↦ by funext i; cases i <;> rfl
     map_smul' := fun c z ↦ by funext i; cases i <;> rfl } :
       Coordinates ι ≃ₗ[ℝ] (Option ι → ℝ)).toContinuousLinearEquiv

/-- Split a multi-index into its horizontal multi-index and its distinguished exponent. -/
noncomputable def verticalExponentEquiv : (Option ι →₀ ℕ) ≃ Exponents ι :=
  Finsupp.optionEquiv.trans (Equiv.prodComm _ _)

private noncomputable def verticalMonomial (z : Coordinates ι) (a : Exponents ι) : ℝ :=
  multiindexMonomial z.1 a.1 * z.2 ^ a.2

/-- Evaluate the summable coefficient family in the horizontal and vertical variables. -/
noncomputable def evaluateVerticalCoefficients (c : Coeffs ι) (z : Coordinates ι) : ℝ :=
  ∑' a, verticalMonomial z a * c a

private theorem multiindexMonomial_verticalCoordinateEquiv (z : Coordinates ι)
    (a : Option ι →₀ ℕ) :
    multiindexMonomial (verticalCoordinateEquiv z) a =
      verticalMonomial z (verticalExponentEquiv a) := by
  unfold multiindexMonomial verticalMonomial
  rw [Fintype.prod_option]
  change z.2 ^ a none * (∏ i, z.1 i ^ a (some i)) =
    (∏ i, z.1 i ^ a.some i) * z.2 ^ a none
  simp_rw [Finsupp.some_apply]
  exact mul_comm _ _

/-- Vertical evaluation is ordinary multi-index evaluation after reindexing. -/
theorem evaluateVerticalCoefficients_eq_evaluateMultiindex (c : Coeffs ι) (z : Coordinates ι) :
    evaluateVerticalCoefficients c z = evaluateMultiindexCoefficients
      (restrictByInjection (𝕜 := ℝ) verticalExponentEquiv verticalExponentEquiv.injective c)
      (verticalCoordinateEquiv z) := by
  unfold evaluateVerticalCoefficients evaluateMultiindexCoefficients
  simp_rw [multiindexMonomial_verticalCoordinateEquiv, restrictByInjection_apply]
  exact (verticalExponentEquiv.tsum_eq (fun a ↦ verticalMonomial z a * c a)).symm

/-- An absolutely summable coefficient family with a distinguished variable evaluates
to an analytic function at the origin. -/
theorem analyticAt_evaluateVerticalCoefficients (c : Coeffs ι) :
    AnalyticAt ℝ (evaluateVerticalCoefficients c) (0 : Coordinates ι) := by
  simp_rw [show evaluateVerticalCoefficients c = _ from
    funext (evaluateVerticalCoefficients_eq_evaluateMultiindex c)]
  have h : AnalyticAt ℝ (verticalCoordinateEquiv : Coordinates ι → (Option ι → ℝ)) 0 :=
    (verticalCoordinateEquiv (ι := ι)).toContinuousLinearMap.analyticAt _
  exact (analyticAt_evaluateMultiindexCoefficients _).fun_comp_of_eq h (map_zero _)

private theorem summable_verticalMonomial (c : Coeffs ι) {z : Coordinates ι}
    (hx : ‖z.1‖ ≤ 1) (hy : ‖z.2‖ ≤ 1) :
    Summable fun a ↦ ‖verticalMonomial z a * c a‖ := by
  have h : Summable fun a ↦ ‖c a‖ := by
    simpa using (lp.memℓp c).summable (by simp : 0 < (1 : ENNReal).toReal)
  refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ ?_
  rw [verticalMonomial, norm_mul, norm_mul, norm_pow]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  calc
    _ ≤ (1 : ℝ) * 1 := mul_le_mul (norm_multiindexMonomial_le_one hx _)
      (pow_le_one₀ (norm_nonneg _) hy) (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ = 1 := one_mul _

/-- Evaluation distributes over addition on the closed coordinate unit bidisc. -/
theorem evaluateVerticalCoefficients_add (f g : Coeffs ι) {z : Coordinates ι}
    (hx : ‖z.1‖ ≤ 1) (hy : ‖z.2‖ ≤ 1) :
    evaluateVerticalCoefficients (f + g) z =
      evaluateVerticalCoefficients f z + evaluateVerticalCoefficients g z := by
  unfold evaluateVerticalCoefficients
  simp only [coeFn_add, Pi.add_apply, mul_add]
  exact (summable_verticalMonomial f hx hy).of_norm.tsum_add
    (summable_verticalMonomial g hx hy).of_norm

/-- Evaluation commutes with simultaneous scalar multiplication of the coefficients. -/
theorem evaluateVerticalCoefficients_smul (r : ℝ) (f : Coeffs ι) (z : Coordinates ι) :
    evaluateVerticalCoefficients (r • f) z = r * evaluateVerticalCoefficients f z := by
  simp only [evaluateVerticalCoefficients, coeFn_smul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ r, tsum_mul_left]

private theorem verticalMonomial_add (z : Coordinates ι) (a b : Exponents ι) :
    verticalMonomial z (a + b) = verticalMonomial z a * verticalMonomial z b := by
  change multiindexMonomial z.1 (a.1 + b.1) * z.2 ^ (a.2 + b.2) = _
  rw [multiindexMonomial_add, pow_add]
  unfold verticalMonomial
  ring

/-- On the closed coordinate unit bidisc evaluation respects the Cauchy product. -/
theorem evaluateVerticalCoefficients_convolution [DecidableEq ι] (f g : Coeffs ι)
    {z : Coordinates ι} (hx : ‖z.1‖ ≤ 1) (hy : ‖z.2‖ ≤ 1) :
    evaluateVerticalCoefficients (coefficientConvolution f g) z =
      evaluateVerticalCoefficients f z * evaluateVerticalCoefficients g z :=
  tsum_mul_coefficientConvolution_eq f g (verticalMonomial z) (verticalMonomial_add z)
    (summable_verticalMonomial f hx hy) (summable_verticalMonomial g hx hy)

private theorem multiindexMonomial_smul (x : ι → ℝ) (a : ι →₀ ℕ) (r : ℝ) :
    multiindexMonomial (r • x) a = r ^ a.degree * multiindexMonomial x a := by
  simp only [multiindexMonomial, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

/-- Coefficient radius weights equal coordinate scaling at evaluation. -/
theorem evaluateVerticalCoefficients_rescale (f : Coeffs ι) (r s : ℝ)
    (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (z : Coordinates ι) :
    evaluateVerticalCoefficients (rescaleCoefficientsByDegree Finsupp.degree f r s hr hs) z =
      evaluateVerticalCoefficients f (r • z.1, s * z.2) := by
  unfold evaluateVerticalCoefficients
  apply tsum_congr
  rintro ⟨i, j⟩
  simp only [rescaleCoefficientsByDegree_apply, verticalMonomial, multiindexMonomial_smul, mul_pow]
  ring

private theorem multiindexMonomial_zero_exponent (x : ι → ℝ) :
    multiindexMonomial x 0 = 1 := by simp [multiindexMonomial]

private theorem multiindexMonomial_at_zero_of_ne_zero {a : ι →₀ ℕ} (ha : a ≠ 0) :
    multiindexMonomial (0 : ι → ℝ) a = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (Finsupp.ext h)
  unfold multiindexMonomial
  exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

/-- Evaluation of the distinguished unit coefficient gives the vertical monomial. -/
theorem evaluateVerticalCoefficients_single_degree [DecidableEq (ι →₀ ℕ)]
    (d : ℕ) (z : Coordinates ι) :
    evaluateVerticalCoefficients (lp.single 1 (0, d) 1) z = z.2 ^ d := by
  unfold evaluateVerticalCoefficients
  rw [tsum_eq_single (0, d)]
  · simp [verticalMonomial, multiindexMonomial_zero_exponent]
  · intro a ha
    simp [ha]

/-- On the vertical axis, only the pure vertical coefficients survive. -/
theorem evaluateVerticalCoefficients_vertical (f : Coeffs ι) (t : ℝ) (ht : ‖t‖ ≤ 1) :
    evaluateVerticalCoefficients f (0, t) = ∑' j, t ^ j * f (0, j) := by
  have h := (summable_verticalMonomial f (z := (0, t)) (by simp) ht).of_norm
  unfold evaluateVerticalCoefficients
  rw [h.tsum_prod, tsum_eq_single 0]
  · simp [verticalMonomial, multiindexMonomial_zero_exponent]
  · intro i hi
    have hz : (fun j : ℕ ↦ verticalMonomial (0, t) (i, j) * f (i, j)) = 0 := by
      funext j
      simp [verticalMonomial, multiindexMonomial_at_zero_of_ne_zero hi]
    change (∑' j, verticalMonomial (0, t) (i, j) * f (i, j)) = 0
    rw [hz]
    change (∑' _ : ℕ, (0 : ℝ)) = 0
    exact tsum_zero

/-- Evaluation at the origin reads the constant coefficient. -/
theorem evaluateVerticalCoefficients_at_zero (f : Coeffs ι) :
    evaluateVerticalCoefficients f 0 = f (0, 0) := by
  change evaluateVerticalCoefficients f (0, 0) = _
  rw [evaluateVerticalCoefficients_vertical f 0 (by simp), tsum_eq_single 0]
  · simp
  · intro i hi
    simp [zero_pow hi]

/-- Keeping one fixed vertical degree gives an analytic horizontal coefficient function. -/
theorem analyticAt_verticalColumn (f : Coeffs ι) (j : ℕ) :
    AnalyticAt ℝ (fun x : ι → ℝ ↦ ∑' i, multiindexMonomial x i * f (i, j)) 0 :=
  analyticAt_evaluateMultiindexCoefficients (restrictByInjection (𝕜 := ℝ) (fun i ↦ (i, j))
    (fun _ _ h ↦ (Prod.mk.inj h).1) f)

/-- At the horizontal origin a vertical column evaluates to its constant coefficient. -/
theorem verticalColumn_at_zero (f : Coeffs ι) (j : ℕ) :
    (∑' i, multiindexMonomial (0 : ι → ℝ) i * f (i, j)) = f (0, j) := by
  rw [tsum_eq_single 0]
  · simp [multiindexMonomial_zero_exponent]
  · intro i hi
    simp [multiindexMonomial_at_zero_of_ne_zero hi]

/-- A coefficient family with bounded vertical support evaluates to a polynomial in the
vertical coordinate, with analytic horizontal coefficient functions. -/
theorem evaluateVerticalCoefficients_remainder (f : Coeffs ι) (d : ℕ)
    (hf : ∀ i j, d ≤ j → f (i, j) = 0)
    {z : Coordinates ι} (hx : ‖z.1‖ ≤ 1) (hy : ‖z.2‖ ≤ 1) :
    evaluateVerticalCoefficients f z =
      ∑ j ∈ Finset.range d, (∑' i, multiindexMonomial z.1 i * f (i, j)) * z.2 ^ j := by
  have h := (summable_verticalMonomial f hx hy).of_norm
  unfold evaluateVerticalCoefficients
  have hflip : (∑' a : Exponents ι, verticalMonomial z a * f a) =
      ∑' j, ∑' i, verticalMonomial z (i, j) * f (i, j) := by
    refine ((Equiv.prodComm (ι →₀ ℕ) ℕ).symm.tsum_eq
      (fun a ↦ verticalMonomial z a * f a)).symm.trans ?_
    exact h.prod_symm.tsum_prod
  rw [hflip, tsum_eq_sum (s := Finset.range d)]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← tsum_mul_right]
    exact tsum_congr fun i ↦ by
      unfold verticalMonomial
      ring
  · intro j hj
    have hj' : d ≤ j := Nat.le_of_not_gt fun h ↦ hj (Finset.mem_range.mpr h)
    have hz : (fun i : ι →₀ ℕ ↦ verticalMonomial z (i, j) * f (i, j)) = 0 := by
      funext i
      simp [hf i j hj']
    rw [hz]
    change (∑' _ : ι →₀ ℕ, (0 : ℝ)) = 0
    exact tsum_zero

end lp
