/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Finsupp.Weight
import Numlib.Analysis.Analytic.Division.CoefficientTail

/-!
# Analytic evaluation of summable multi-index coefficients
-/

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace lp

variable {ι : Type*} [Fintype ι]
private abbrev Coeffs (ι : Type*) := lp (fun _ : ι →₀ ℕ ↦ ℝ) 1

/-- Evaluate a multi-index monomial at the given coordinates. -/
noncomputable def multiindexMonomial (x : ι → ℝ) (m : ι →₀ ℕ) : ℝ :=
  ∏ i, x i ^ m i

/-- Adding exponents multiplies the monomials. -/
theorem multiindexMonomial_add (x : ι → ℝ) (m n : ι →₀ ℕ) :
    multiindexMonomial x (m + n) = multiindexMonomial x m * multiindexMonomial x n := by
  simp [multiindexMonomial, pow_add, Finset.prod_mul_distrib]

/-- A monomial has norm at most one on the closed coordinate unit ball. -/
theorem norm_multiindexMonomial_le_one {x : ι → ℝ} (hx : ‖x‖ ≤ 1) (m : ι →₀ ℕ) :
    ‖multiindexMonomial x m‖ ≤ 1 := by
  rw [multiindexMonomial, norm_prod]
  calc
    _ ≤ ∏ _ : ι, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans hx))
    _ = 1 := by simp

/-- Evaluate absolutely summable multi-index coefficients as a power series. -/
noncomputable def evaluateMultiindexCoefficients (c : Coeffs ι) (x : ι → ℝ) : ℝ :=
  ∑' m, multiindexMonomial x m * c m

omit [Fintype ι] in
private theorem summable_coeff_norm (c : Coeffs ι) : Summable fun m ↦ ‖c m‖ := by
  simpa using (lp.memℓp c).summable (by simp : 0 < (1 : ENNReal).toReal)

/-- Evaluation converges absolutely at every point of the closed coordinate unit ball. -/
theorem summable_norm_evaluateMultiindexCoefficients (c : Coeffs ι)
    {x : ι → ℝ} (hx : ‖x‖ ≤ 1) :
    Summable fun m ↦ ‖multiindexMonomial x m * c m‖ := by
  apply (summable_coeff_norm c).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro m
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_multiindexMonomial_le_one hx m)

private abbrev Slots (m : ι →₀ ℕ) := (i : ι) × Fin (m i)

private theorem card_slots (m : ι →₀ ℕ) :
    Fintype.card (Slots m) = m.degree := by
  rw [Fintype.card_sigma, Finsupp.degree_eq_sum]
  simp

private noncomputable def monomialSlots (m : ι →₀ ℕ) {n : ℕ} (hm : m.degree = n) :
    Slots m ≃ Fin n :=
  Fintype.equivFinOfCardEq ((card_slots m).trans hm)

private noncomputable def monomialMultilinear (m : ι →₀ ℕ) {n : ℕ} (hm : m.degree = n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ι → ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun k ↦ ContinuousLinearMap.proj (R := ℝ) ((monomialSlots m hm).symm k).1)

private theorem monomialMultilinear_apply (m : ι →₀ ℕ) {n : ℕ} (hm : m.degree = n)
    (x : ι → ℝ) :
    monomialMultilinear m hm (fun _ ↦ x) = multiindexMonomial x m := by
  rw [monomialMultilinear, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  change (∏ k : Fin n, x ((monomialSlots m hm).symm k).1) = _
  calc
    _ = ∏ k : Slots m, x k.1 :=
      Fintype.prod_equiv (monomialSlots m hm).symm _ _ (fun _ ↦ rfl)
    _ = _ := by simp [Fintype.prod_sigma, multiindexMonomial]

private theorem norm_monomialMultilinear_le (m : ι →₀ ℕ) {n : ℕ} (hm : m.degree = n) :
    ‖monomialMultilinear m hm‖ ≤ 1 := by
  let P (k : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
    ((monomialSlots m hm).symm k).1
  have hproj (k : Fin n) : ‖P k‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact norm_le_pi_norm x ((monomialSlots m hm).symm k).1
  calc
    _ ≤ ‖ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ‖ * ∏ k, ‖P k‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ 1 := by
      rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
      calc
        _ ≤ ∏ _ : Fin n, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hproj k)
        _ = 1 := by simp

private abbrev HomogeneousIndex (ι : Type*) (n : ℕ) := {m : ι →₀ ℕ // m.degree = n}

private noncomputable instance homogeneousFintype (n : ℕ) : Fintype (HomogeneousIndex ι n) :=
  (Finsupp.finite_of_degree_eq n).fintype

private noncomputable def multiindexTaylor (c : Coeffs ι) :
    FormalMultilinearSeries ℝ (ι → ℝ) ℝ :=
  fun n ↦ ∑ m : HomogeneousIndex ι n, c m.1 • monomialMultilinear m.1 m.2

private theorem norm_multiindexTaylor_le (c : Coeffs ι) (n : ℕ) :
    ‖multiindexTaylor c n‖ ≤ ‖c‖ := by
  calc
    _ ≤ ∑ m : HomogeneousIndex ι n, ‖c m.1 • monomialMultilinear m.1 m.2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m : HomogeneousIndex ι n, ‖c m.1‖ :=
      Finset.sum_le_sum fun m _ ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_monomialMultilinear_le m.1 m.2)
    _ ≤ ‖c‖ := by
      have hsum := tsum_comp_le_tsum_of_inj (summable_coeff_norm c) (fun _ ↦ norm_nonneg _)
        (Subtype.coe_injective (p := fun m : ι →₀ ℕ ↦ m.degree = n))
      simpa only [Function.comp_apply, tsum_fintype, ← norm_eq_tsum_norm_one] using hsum

private theorem multiindexTaylor_apply (c : Coeffs ι) (n : ℕ) (x : ι → ℝ) :
    multiindexTaylor c n (fun _ ↦ x) =
      ∑' m : HomogeneousIndex ι n, multiindexMonomial x m.1 * c m.1 := by
  rw [tsum_fintype]
  simp only [multiindexTaylor, sum_apply, smul_apply, smul_eq_mul, monomialMultilinear_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

/-- The sum of absolutely summable multi-index coefficients is analytic at the origin. -/
theorem analyticAt_evaluateMultiindexCoefficients (c : Coeffs ι) :
    AnalyticAt ℝ (evaluateMultiindexCoefficients c) (0 : ι → ℝ) := by
  let p := multiindexTaylor c
  have hr : 1 ≤ p.radius := by
    have hb (n : ℕ) : ‖p n‖ * ((1 : ℝ≥0) : ℝ) ^ n ≤ ‖c‖ := by
      simpa using norm_multiindexTaylor_le c n
    simpa using p.le_radius_of_bound ‖c‖ hb
  apply (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).analyticAt.congr
  have hnear : ∀ᶠ x : ι → ℝ in 𝓝 0, ‖x‖ ≤ 1 :=
    (show ∀ᶠ x : ι → ℝ in 𝓝 0, x ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one).mono
      fun _ hx ↦ (mem_ball_zero_iff.mp hx).le
  filter_upwards [hnear] with x hx
  have hs := (summable_norm_evaluateMultiindexCoefficients c hx).of_norm.hasSum
  have he := (hs.tsum_fiberwise (fun m : ι →₀ ℕ ↦ m.degree)).tsum_eq
  calc
    p.sum x = ∑' n, ∑' m : HomogeneousIndex ι n, multiindexMonomial x m.1 * c m.1 :=
      tsum_congr fun n ↦ multiindexTaylor_apply c n x
    _ = evaluateMultiindexCoefficients c x := he

end lp
