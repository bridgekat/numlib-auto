/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section02.GaussianWitnessShell
import NumlibSurface.Texts.Ye.Chapter06.Section02.PhaseOneDecision
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddExpectedTermination

/-!
# Ye, Section 6.2.2: Polynomial witnesses and Phase I termination with high probability

This module proves Theorems 6.15 and 6.16 of [ye1997interior]. For a standard Gaussian matrix with
$n + 1$ columns, one of (6.5) and (6.11) has a witness with positive coordinates in
$[(n+1)^{-2}, n+1]$, except with probability at most $2m/(n+1)^2$. By Theorem 6.6 the standard
Phase I run then returns an exact certificate within $O(\sqrt n \log n)$ iterations. The proof uses
the shell estimate for the independent common shift of the columns.

## Main results

* Theorem 6.15, `Ye.theorem_6_15`: with high probability, a feasible point of (6.5) or (6.11)
  satisfies (6.9) or (6.10).
* Theorem 6.16, `Ye.theorem_6_16`: with high probability the Phase I run decides (6.5) within the
  budget `Ye.gaussianPhaseOneIterationBound`.
-/

open Filter Matrix MeasureTheory Set
open scoped Matrix Pointwise Topology ENNReal

namespace Ye

private theorem centeredMatrix_mulVec_one {m n : ℕ}
    (F : orthogonalGroup (Fin (n + 1)) ℝ)
    (hF : ∀ j, F.val j 0 = (Real.sqrt (n + 1 : ℝ))⁻¹)
    (B : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    gaussianCenteredMatrix F B *ᵥ (1 : Fin (n + 1) → ℝ) = 0 := by
  funext i
  simpa [mulVec, dotProduct] using gaussianCenteredMatrix_sum_eq_zero F hF B i

private theorem measurableSet_centeredMatrix (m n : ℕ) :
    MeasurableSet {G : Matrix (Fin m) (Fin (n + 1)) ℝ |
      G *ᵥ (1 : Fin (n + 1) → ℝ) = 0} := by
  apply (isClosed_eq _ continuous_const).measurableSet
  apply continuous_pi
  intro i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  exact continuous_finsetSum _ (fun j _ ↦ (continuous_apply j).comp (continuous_apply i))

/-- The Gaussian matrix law has polynomially bounded homogeneous witnesses
with failure probability at most 2m/(n+1)^2. -/
theorem gaussianPolynomialWitness_prob_ge {m n : ℕ} (hn : 1 ≤ n) :
    1 - (2 * (m : ℝ)) / ((n : ℝ) + 1) ^ 2 ≤
      (gaussianColumnMatrixLaw (Fin m) (Fin (n + 1))).real
        {A | HasPolynomialHomogeneousWitness A (((n : ℝ) + 1) ^ 2)⁻¹} := by
  obtain ⟨F, hF⟩ := exists_equalFirstColumnFrame n
  let μ := gaussianColumnMatrixLaw (Fin m) (Fin (n + 1))
  let N := (n : ℝ) + 1
  let t := 1 - (N ^ 2)⁻¹
  let c := (Real.sqrt N)⁻¹
  let C := gaussianCenteredMatrix (m := Fin m) F
  let ν := μ.map C
  let J (B : Matrix (Fin m) (Fin (n + 1)) ℝ) := ((gaussianCommonShift B).ofLp, C B)
  let R (B : Matrix (Fin m) (Fin (n + 1)) ℝ) := B * F.valᵀ
  let S := gaussianWitnessShell m (n + 1) t
  let E := {A : Matrix (Fin m) (Fin (n + 1)) ℝ |
    HasPolynomialHomogeneousWitness A (N ^ 2)⁻¹}
  have hN : 2 ≤ N := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [N]
    linarith
  have hNsq : 1 < N ^ 2 := by nlinarith [sq_nonneg (N - 2)]
  have ht : 0 < t := sub_pos.mpr (inv_lt_one_of_one_lt₀ hNsq)
  have ht₁ : t ≤ 1 := sub_le_self _ (by positivity)
  have hC : Measurable C := measurable_gaussianCenteredMatrix _ F
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).mpr inferInstance
  have hJ : Measurable J :=
    ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurable.comp
      (measurable_gaussianCommonShift _ _)).prodMk hC
  have hpush : μ.map J = (scaledScalarGaussianLaw m c).prod ν :=
    gaussianColumnMatrixLaw_map_shift_centered_raw F
  let : IsProbabilityMeasure (μ.map J) :=
    (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr inferInstance
  have hν : ∀ᵐ G ∂ν, G *ᵥ (1 : Fin (n + 1) → ℝ) = 0 :=
    (ae_map_iff hC.aemeasurable (measurableSet_centeredMatrix m n)).2
      (Eventually.of_forall (centeredMatrix_mulVec_one F hF))
  have hshell : (μ.map J).real S ≤ (2 * (m : ℝ)) * (1 - t) := by
    rw [hpush]
    exact gaussianWitnessShell_prod_le c ht ht₁ ν (hν.mono fun _ h ↦
      gaussianFeasibilityHull_zero_mem h)
  have hrot : MeasurePreserving R μ μ := gaussianColumnMatrixLaw_right_orthogonal _ F
  have hs : MeasurableSet S := measurableSet_gaussianWitnessShell _ _ _
  have hsub : J ⁻¹' Sᶜ ⊆ R ⁻¹' E := by
    intro B hB
    have hR : R B = gaussianShiftedMatrix (C B) (-(gaussianCommonShift B).ofLp) := by
      ext i j
      change (B * F.valᵀ) i j = _
      rw [gaussianRightOrthogonal_apply_eq_centered_add_shift F hF B i j]
      change C B i j + gaussianCommonShift B i = C B i j - -gaussianCommonShift B i
      rw [sub_neg_eq_add]
    change HasPolynomialHomogeneousWitness (R B) (N ^ 2)⁻¹
    rw [hR, ← sub_sub_cancel 1 (N ^ 2)⁻¹]
    exact polynomialHomogeneousWitness_of_outside_shell
      (centeredMatrix_mulVec_one F hF B) ht ht₁ hB
  have hmeasure : (μ.map J).real Sᶜ ≤ μ.real E := by
    have hle : μ (R ⁻¹' E) ≤ μ E := calc
      _ ≤ (μ.map R) E := Measure.le_map_apply hrot.measurable.aemeasurable E
      _ = _ := by rw [hrot.map_eq]
    unfold Measure.real
    rw [Measure.map_apply hJ hs.compl]
    exact ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hsub).trans hle)
  rw [probReal_compl_eq_one_sub hs] at hmeasure
  have hlow := (sub_le_sub_left hshell 1).trans hmeasure
  simpa [t, div_eq_mul_inv, N, E, μ] using hlow

private theorem highProbability_of_gaussian_lowerBound (m : ℕ → ℕ)
    (E : (n : ℕ) → Set (Matrix (Fin (m n)) (Fin (n + 1)) ℝ))
    (h : ∀ (n : ℕ), 1 ≤ n → 1 - 2 / ((n : ℝ) + 1) ≤
      (gaussianColumnMatrixLaw (Fin (m n)) (Fin (n + 1))).real (E n)) :
    withHighProbability (fun n ↦ gaussianColumnMatrixLaw (Fin (m n)) (Fin (n + 1))) E := by
  have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hl : Tendsto (fun n : ℕ ↦ 1 - 2 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((eventually_ge_atTop 1).mono (fun n hn ↦ h n hn))
    (Eventually.of_forall (fun _ ↦ measureReal_le_one))

private theorem gaussianWitness_failure_le {m n : ℕ} (hmn : m ≤ n + 1) :
    (2 * (m : ℝ)) / ((n : ℝ) + 1) ^ 2 ≤ 2 / ((n : ℝ) + 1) := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hm : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hmn
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : 0 ≤ (2 : ℝ)))
    (sq_nonneg ((n : ℝ) + 1))
  convert hh using 1
  field_simp

/-- **Theorem 6.15.** With high probability, one of the homogeneous
alternatives has a witness whose positive coordinates lie in
the interval from (n+1)⁻² to n+1. The iteration analysis can use exponent 2. -/
theorem theorem_6_15 (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n + 1) :
    withHighProbability (fun n ↦ gaussianColumnMatrixLaw (Fin (m n)) (Fin (n + 1)))
      (fun n ↦ {A | HasPolynomialHomogeneousWitness A (((n : ℝ) + 1) ^ 2)⁻¹}) :=
  highProbability_of_gaussian_lowerBound m _ fun n hn ↦
    (sub_le_sub_left (gaussianWitness_failure_le (hm n)) 1).trans
      (gaussianPolynomialWitness_prob_ge hn)

/-- The Phase I iteration budget in a Gaussian matrix with n+1 columns. -/
noncomputable def gaussianPhaseOneIterationBound (n : ℕ) : ℕ :=
  ⌈2 * Real.sqrt ((n : ℝ) + 1 + 1) *
      (Real.log (32 / 3) + 6 * Real.log ((n : ℝ) + 1))⌉₊

/-- The actual homogeneous predictor–corrector run returns an exact certificate
at a checked iterate within the Gaussian Phase I budget. -/
def GaussianPhaseOneSuccess {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ) : Prop :=
  ∃ (hA : LinearIndependent ℝ A) (k : ℕ), k ≤ gaussianPhaseOneIterationBound n ∧
    ∃ out, phaseOneDecision (phaseOnePredictorRun A hA 2 k) = some out ∧
      IsPhaseOneDecision A out

/-- A polynomial witness and full row rank suffice for acceptance within the budget. -/
theorem gaussianPhaseOneSuccess_of_witness {m n : ℕ} {A : Matrix (Fin m) (Fin (n + 1)) ℝ}
    (hA : LinearIndependent ℝ A)
    (hw : HasPolynomialHomogeneousWitness A (((n : ℝ) + 1) ^ 2)⁻¹) :
    GaussianPhaseOneSuccess A := by
  let N := (n : ℝ) + 1
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN₂ : N ≤ N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = N := by simp [N]
  have hw' :
      (∃ x : Fin (n + 1) → ℝ, A *ᵥ x = 0 ∧ ∀ i, (N ^ 2)⁻¹ ≤ x i ∧ x i ≤ N ^ 2) ∨
      (∃ y : Fin m → ℝ, ∀ i, (N ^ 2)⁻¹ ≤ (Aᵀ *ᵥ y) i ∧ (Aᵀ *ᵥ y) i ≤ N ^ 2) := by
    rcases hw with ⟨x, hx, hb⟩ | ⟨y, hb⟩
    · exact Or.inl ⟨x, hx, fun i ↦ ⟨(hb i).1, (hcard ▸ (hb i).2).trans hN₂⟩⟩
    · exact Or.inr ⟨y, fun i ↦ ⟨(hb i).1, (hcard ▸ (hb i).2).trans hN₂⟩⟩
  obtain ⟨k, hk, out, hout, hcert⟩ := theorem_6_6 A hA 2 (by simpa only [hcard] using hw')
  rw [hcard] at hk
  norm_num at hk
  exact ⟨hA, k, hk, out, hout, hcert⟩

/-- The Gaussian predictor–corrector decision fails to accept within the budget
with probability at most 2m/(n+1)^2. -/
theorem gaussianPhaseOneSuccess_prob_ge {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n + 1) :
    1 - (2 * (m : ℝ)) / ((n : ℝ) + 1) ^ 2 ≤
      (gaussianColumnMatrixLaw (Fin m) (Fin (n + 1))).real {A | GaussianPhaseOneSuccess A} := by
  let μ := gaussianColumnMatrixLaw (Fin m) (Fin (n + 1))
  let E := {A : Matrix (Fin m) (Fin (n + 1)) ℝ |
    HasPolynomialHomogeneousWitness A (((n : ℝ) + 1) ^ 2)⁻¹}
  let G := {A : Matrix (Fin m) (Fin (n + 1)) ℝ | LinearIndependent ℝ A}
  have hae : ∀ᵐ A ∂μ, LinearIndependent ℝ A :=
    gaussianColumnMatrixLaw_ae_independent_rows (by simpa using hmn)
  have heq : E =ᵐ[μ] E ∩ G := by
    filter_upwards [hae] with A hA
    change LinearIndependent ℝ A at hA
    change (A ∈ E) ↔ (A ∈ E ∧ LinearIndependent ℝ A)
    simp [hA]
  have hsub : E ∩ G ⊆ {A | GaussianPhaseOneSuccess A} :=
    fun _ h ↦ gaussianPhaseOneSuccess_of_witness h.2 h.1
  calc
    _ ≤ μ.real E := gaussianPolynomialWitness_prob_ge hn
    _ = μ.real (E ∩ G) := measureReal_congr heq
    _ ≤ _ := measureReal_mono hsub

/-- **Theorem 6.16.** With high probability the standard Phase I run returns
an exact primal or dual certificate within the explicit Gaussian budget. -/
theorem theorem_6_16 (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n + 1) :
    withHighProbability (fun n ↦ gaussianColumnMatrixLaw (Fin (m n)) (Fin (n + 1)))
      (fun _ ↦ {A | GaussianPhaseOneSuccess A}) :=
  highProbability_of_gaussian_lowerBound m _ fun n hn ↦
    (sub_le_sub_left (gaussianWitness_failure_le (hm n)) 1).trans
      (gaussianPhaseOneSuccess_prob_ge hn (hm n))

/-- The explicit Gaussian Phase I budget grows as the square root of the number
of columns times its logarithm. -/
theorem gaussianPhaseOneIterationBound_le {n : ℕ} (hn : 1 ≤ n) :
    (gaussianPhaseOneIterationBound n : ℝ) ≤
      42 * Real.sqrt ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
  let N := (n : ℝ) + 1
  have hN : 2 ≤ N := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [N]
    linarith
  have hl : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have hl₀ : (1 : ℝ) / 2 ≤ Real.log N := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h, hl]
  have hs₁ : 1 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith only [hN]
  have hs₂ : Real.sqrt (N + 1) ≤ 2 * Real.sqrt N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hN, Real.sq_sqrt (show 0 ≤ N by linarith)]
  have hlog : Real.log (32 / 3) ≤ 4 * Real.log N := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith only [hl]
  have hQ : 0 ≤ 2 * Real.sqrt (N + 1) * (Real.log (32 / 3) + 6 * Real.log N) :=
    mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
  change (⌈2 * Real.sqrt (N + 1) * (Real.log (32 / 3) + 6 * Real.log N)⌉₊ : ℝ) ≤ _
  calc
    _ ≤ 2 * Real.sqrt (N + 1) * (Real.log (32 / 3) + 6 * Real.log N) + 1 :=
      (Nat.ceil_lt_add_one hQ).le
    _ ≤ 40 * Real.sqrt N * Real.log N + 1 := by
      have hlast : Real.log (32 / 3) + 6 * Real.log N ≤ 10 * Real.log N := by
        linarith only [hlog]
      nlinarith only [mul_le_mul hs₂ hlast
        (add_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
        (show 0 ≤ 2 * Real.sqrt N by positivity)]
    _ ≤ 42 * Real.sqrt N * Real.log N := by
      nlinarith only [mul_le_mul hs₁ hl₀ (by norm_num) (Real.sqrt_nonneg N)]

end Ye
