/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Dual
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianGeneralPosition
import NumlibSurface.Texts.Ye.Chapter06.Section02.SignArrangements

/-!
# Ye, Section 6.2.2: Exact Gaussian feasibility probabilities

This module proves Corollaries 6.11 and 6.12 of [ye1997interior]. For an $m \times (n+1)$ matrix
with independent standard Gaussian entries, every sign pattern of the columns has the same
probability, so the count of sign patterns of a hyperplane arrangement in general position gives the
probability that (6.5) is feasible:
$$2^{-n} \sum_{j=0}^{n-m} \binom{n}{j}.$$

## Main results

* Corollary 6.11, `Ye.corollary_6_11`: the probability that (6.5) is feasible.
* Corollary 6.12, `Ye.corollary_6_12`: the probability that (6.5) has an interior feasible point.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace Ye

section GaussianPatterns

private def gaussianMatrixForms {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ := fun i ↦ dotProductEquiv ℝ (Fin m) (Aᵀ i)

private theorem gaussianMatrixForms_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) (y : Fin m → ℝ) : gaussianMatrixForms A i y = (Aᵀ *ᵥ y) i := rfl

private theorem gaussianMatrixForms_generalPosition {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsColumnGeneralPosition A) :
    IsLinearGeneralPosition (gaussianMatrixForms A) := by
  classical
  intro k hk e
  have hk' : k ≤ m := by simpa [Module.finrank_fin_fun] using hk
  let C := Finset.univ.map e
  have hC : C.card = k := by simp [C]
  obtain ⟨B, hCB, _, hB⟩ := Finset.exists_subsuperset_card_eq (n := m) C.subset_univ
    (by simpa only [hC] using hk') (by simpa using hmn)
  have hB' : B.card = Fintype.card (Fin m) := by simpa using hB
  let u : Fin k → B := fun i ↦ ⟨e i, hCB (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
  have hu : Function.Injective u := fun i j hij ↦ e.injective (congrArg Subtype.val hij)
  have hli := (hA B hB').comp u hu
  let ell := dotProductEquiv ℝ (Fin m)
  exact hli.map' ell.toLinearMap (LinearMap.ker_eq_bot.mpr ell.injective)

/-- Matrices whose column functionals realize the specified sign pattern. -/
def gaussianLinearSignEvent {m n : ℕ} (s : Fin n → Bool) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | RealizesLinearSigns (gaussianMatrixForms A) s}

private theorem measurableSet_gaussianLinearSignEvent {m n : ℕ} (s : Fin n → Bool) :
    MeasurableSet (gaussianLinearSignEvent (m := m) s) := by
  apply IsOpen.measurableSet
  let T (y : Fin m → ℝ) (i : Fin n) :=
    {A : Matrix (Fin m) (Fin n) ℝ | 0 < (if s i then 1 else -1) * (Aᵀ *ᵥ y) i}
  have he : gaussianLinearSignEvent (m := m) s = ⋃ y, ⋂ i, T y i := by
    ext A
    simp [gaussianLinearSignEvent, RealizesLinearSigns, T, gaussianMatrixForms_apply]
  rw [he]
  apply isOpen_iUnion
  intro y
  apply isOpen_iInter_of_finite
  intro i
  have h : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ (Aᵀ *ᵥ y) i) := by
    simp only [mulVec, dotProduct, transpose_apply]
    apply continuous_finsetSum
    intro j _
    have hj : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A j i) :=
      (continuous_apply i).comp (continuous_apply j)
    exact hj.mul continuous_const
  exact isOpen_lt continuous_const (continuous_const.mul h)

private def signedGaussianMatrix {m n : ℕ} (s : Fin n → Bool) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j ↦ (if s j then 1 else -1) * A i j)

private theorem signedGaussianMatrix_measurePreserving {m n : ℕ} (s : Fin n → Bool) :
    MeasurePreserving (signedGaussianMatrix (m := m) s)
      (gaussianColumnMatrixLaw (Fin m) (Fin n)) (gaussianColumnMatrixLaw (Fin m) (Fin n)) := by
  let ν := gaussianReal 0 1
  let μ := Measure.pi (fun _ : Fin m ↦ ν)
  let ρ := Measure.pi (fun _ : Fin n ↦ μ)
  let f (v : Fin n → Fin m → ℝ) := Matrix.of (fun i j ↦ v j i)
  let g (v : Fin n → Fin m → ℝ) := fun j i ↦ (if s j then (1 : ℝ) else -1) * v j i
  have hf : Measurable f := Measurable.of_eval_matrix _ (fun i j ↦
    (measurable_pi_apply i).comp (measurable_pi_apply j))
  have hs : Measurable (signedGaussianMatrix (m := m) s) :=
    Measurable.of_eval_matrix _ (fun i j ↦ measurable_const.mul
      ((measurable_pi_apply j).comp (measurable_pi_apply i)))
  have hg : MeasurePreserving g ρ ρ := by
    refine measurePreserving_pi (fun _ : Fin n ↦ μ) (fun _ : Fin n ↦ μ)
      (f := fun j (v : Fin m → ℝ) i ↦ (if s j then (1 : ℝ) else -1) * v i) ?_
    intro j
    refine measurePreserving_pi (fun _ : Fin m ↦ ν) (fun _ : Fin m ↦ ν)
      (f := fun _ (x : ℝ) ↦ (if s j then 1 else -1) * x) ?_
    intro i
    cases s j
    · simp only [Bool.false_eq_true, ite_false, neg_one_mul]
      exact ⟨measurable_neg, by simpa [ν] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
    · simp only [ite_true, one_mul]
      exact MeasurePreserving.id ν
  refine ⟨hs, ?_⟩
  rw [gaussianColumnMatrixLaw_eq_independent_entries]
  change (ρ.map f).map (signedGaussianMatrix s) = ρ.map f
  rw [Measure.map_map hs hf]
  change ρ.map (f ∘ g) = ρ.map f
  rw [← Measure.map_map hf hg.measurable, hg.map_eq]

private theorem gaussianLinearSignEvent_prob_eq {m n : ℕ} (s : Fin n → Bool) :
    (gaussianColumnMatrixLaw (Fin m) (Fin n)).real (gaussianLinearSignEvent s) =
      (gaussianColumnMatrixLaw (Fin m) (Fin n)).real (gaussianLinearSignEvent (fun _ ↦ true)) := by
  have he : gaussianLinearSignEvent (m := m) s =
      signedGaussianMatrix s ⁻¹' gaussianLinearSignEvent (fun _ ↦ true) := by
    ext A
    simp only [gaussianLinearSignEvent, mem_ofPred_eq, mem_preimage, RealizesLinearSigns,
      gaussianMatrixForms_apply, ite_true, one_mul]
    apply exists_congr
    intro y
    apply forall_congr'
    intro j
    have h : ((signedGaussianMatrix s A)ᵀ *ᵥ y) j =
        (if s j then 1 else -1) * (Aᵀ *ᵥ y) j := by
      simp only [mulVec, dotProduct, transpose_apply, signedGaussianMatrix, Matrix.of_apply,
        Finset.mul_sum, mul_assoc]
    rw [h]
  rw [he]
  exact congrArg ENNReal.toReal ((signedGaussianMatrix_measurePreserving s).measure_preimage
    (measurableSet_gaussianLinearSignEvent (fun _ ↦ true)).nullMeasurableSet)

/-- Equal Gaussian probabilities for all sign assignments convert the almost-sure
arrangement count into the probability of a strictly positive dual vector. -/
theorem gaussianLinearSignEvent_probability {m n : ℕ} (hmn : m ≤ n) (s : Fin n → Bool) :
    (gaussianColumnMatrixLaw (Fin m) (Fin n)).real (gaussianLinearSignEvent s) =
      (signArrangementCount n m : ℝ) / (2 : ℝ) ^ n := by
  classical
  let μ := gaussianColumnMatrixLaw (Fin m) (Fin n)
  let E (b : Fin n → Bool) := gaussianLinearSignEvent (m := m) b
  let J (b : Fin n → Bool) := (E b).indicator (1 : Matrix (Fin m) (Fin n) ℝ → ℝ)
  let p := μ.real (E (fun _ ↦ true))
  have hp : ∀ b, μ.real (E b) = p := gaussianLinearSignEvent_prob_eq
  have hsum : (∑ b : Fin n → Bool, μ.real (E b)) = (signArrangementCount n m : ℝ) := by
    have hI (b : Fin n → Bool) : Integrable (J b) μ :=
      (integrable_const _).indicator (measurableSet_gaussianLinearSignEvent b)
    calc
      _ = ∑ b : Fin n → Bool, ∫ A, J b A ∂μ := by
        apply Finset.sum_congr rfl
        intro b _
        exact (integral_indicator_one (measurableSet_gaussianLinearSignEvent b)).symm
      _ = ∫ A, ∑ b : Fin n → Bool, J b A ∂μ :=
        (integral_finsetSum _ (fun b _ ↦ hI b)).symm
      _ = ∫ _A, (signArrangementCount n m : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [gaussianColumnMatrixLaw_ae_generalPosition (Fin m) (Fin n)] with A hA
        have hcard := realizedLinearSigns_card_of_generalPosition (gaussianMatrixForms A)
          (gaussianMatrixForms_generalPosition hmn A hA)
        rw [Module.finrank_fin_fun] at hcard
        have hterm (b : Fin n → Bool) : J b A =
            if b ∈ realizedLinearSigns (gaussianMatrixForms A) then 1 else 0 := by
          simp [J, E, gaussianLinearSignEvent, Set.indicator, mem_realizedLinearSigns]
        simp_rw [hterm]
        rw [Finset.sum_boole]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]
      _ = _ := by simp
  simp_rw [hp] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  change μ.real (E s) = _
  rw [hp, eq_div_iff (by positivity)]
  simpa only [mul_comm] using hsum

end GaussianPatterns

private theorem sum_choose_split (n m : ℕ) (hm : m ≤ n + 1) :
    (∑ j ∈ Finset.range m, n.choose j) +
      (∑ j ∈ Finset.range (n + 1 - m), n.choose j) = 2 ^ n := by
  let d := n + 1 - m
  have hsum : m + d = n + 1 := by omega
  calc
    _ = (∑ j ∈ Finset.range m, n.choose j) +
        (∑ j ∈ Finset.range d, n.choose (m + j)) := by
      congr 1
      rw [← Finset.sum_range_reflect (fun j ↦ n.choose (m + j)) d]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have he : m + (d - 1 - j) = n - j := by omega
      rw [he, Nat.choose_symm (by omega)]
    _ = ∑ j ∈ Finset.range (m + d), n.choose j := (Finset.sum_range_add _ _ _).symm
    _ = _ := by rw [hsum, Nat.sum_range_choose]

/-- **Corollary 6.11.** The probability of nonzero nonnegative Gaussian
kernel feasibility is the binomial tail with parameter equal to the nullity. -/
theorem corollary_6_11 {m n : ℕ} (hm : m ≤ n + 1) :
    (gaussianColumnMatrixLaw (Fin m) (Fin (n + 1))).real
      {A | homogeneousLinearFeasibility A} =
      (∑ j ∈ Finset.range (n + 1 - m), (n.choose j : ℝ)) / (2 : ℝ) ^ n := by
  let μ := gaussianColumnMatrixLaw (Fin m) (Fin (n + 1))
  let D := gaussianLinearSignEvent (m := m) (fun _ : Fin (n + 1) ↦ true)
  have hD : MeasurableSet D := measurableSet_gaussianLinearSignEvent _
  have he : {A : Matrix (Fin m) (Fin (n + 1)) ℝ | homogeneousLinearFeasibility A} = Dᶜ := by
    ext A
    simp only [D, gaussianLinearSignEvent, mem_compl_iff, mem_ofPred_eq, RealizesLinearSigns,
      ite_true, one_mul, gaussianMatrixForms_apply,
      ← not_homogeneousLinearFeasibility_iff_positive_dual, not_not]
  have hp := gaussianLinearSignEvent_probability hm (fun _ ↦ true)
  rw [signArrangementCount_eq_binomial, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, pow_succ] at hp
  rw [he, probReal_compl_eq_one_sub hD]
  change 1 - μ.real D = _
  rw [show μ.real D = (2 * ∑ j ∈ Finset.range m, (n.choose j : ℝ)) / ((2 : ℝ) ^ n * 2) from hp]
  have hs := congrArg (fun x : ℕ ↦ (x : ℝ)) (sum_choose_split n m hm)
  push_cast at hs
  field_simp
  linarith only [hs]

/-- **Corollary 6.12.** The probability of strictly positive Gaussian
kernel feasibility equals the same binomial tail. -/
theorem corollary_6_12 {m n : ℕ} (hm : m ≤ n + 1) :
    (gaussianColumnMatrixLaw (Fin m) (Fin (n + 1))).real
      {A | ∃ x : Fin (n + 1) → ℝ, A *ᵥ x = 0 ∧ ∀ i, 0 < x i} =
      (∑ j ∈ Finset.range (n + 1 - m), (n.choose j : ℝ)) / (2 : ℝ) ^ n := by
  let μ := gaussianColumnMatrixLaw (Fin m) (Fin (n + 1))
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin (n + 1)) := by simpa using hm
  have h : ({A | ∃ x : Fin (n + 1) → ℝ, A *ᵥ x = 0 ∧ ∀ i, 0 < x i} : Set _) =ᵐ[μ]
      {A | homogeneousLinearFeasibility A} := by
    filter_upwards [gaussianColumnMatrixLaw_ae_generalPosition (Fin m) (Fin (n + 1))] with A hA
    constructor
    · rintro ⟨x, hx, hpos⟩
      have hne : x ≠ 0 := fun h ↦ (lt_irrefl 0) (h ▸ hpos 0)
      exact ⟨x, hx, fun i ↦ (hpos i).le, hne⟩
    · exact homogeneous_positive_of_column_generalPosition hcard hA
  rw [Measure.real, measure_congr h]
  exact corollary_6_11 hm

end Ye
