/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonRun
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddCondition

/-!
# Ye, Section 6.3.2: Expected exact termination for the fixed-fraction homogeneous run

This module proves Theorem 6.23 of [ye1997interior]. For Todd's degenerate model, the homogeneous
self-dual predictor–corrector run with the fixed uniform step fraction terminates with an exact
optimal solution of the LP, by the test of Lemma 6.21, after an expected number of iterations of
order $\sqrt n \log n$.

## Main results

* Theorem 6.23, `Ye.theorem_6_23`: the first exact termination occurs within an integrable budget
  with expectation at most $44\sqrt{n+1}\log(n+1)$.

## Deviations from the source

* **Theorem 6.23** (reading). The algorithm is the homogeneous predictor–corrector run with a fixed
  step fraction, and the $O(\sqrt n \log n)$ bound is made explicit. See `Ye.theorem_6_23`.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

namespace Ye

/-- A Gaussian matrix with at least as many columns as rows has independent
rows almost surely, by restricting to a fixed square column minor. -/
theorem gaussianColumnMatrixLaw_ae_independent_rows {m n : Type*} [Fintype m] [Fintype n]
    (hmn : Fintype.card m ≤ Fintype.card n) :
    ∀ᵐ A ∂gaussianColumnMatrixLaw m n, LinearIndependent ℝ A := by
  classical
  let f : m ↪ n := (Fintype.equivFin m).toEmbedding.trans
    ((Fin.castLEEmb hmn).trans (Fintype.equivFin n).symm.toEmbedding)
  have hmp := gaussianColumnMatrixLaw_submatrix_measurePreserving (Function.Embedding.refl m) f
  filter_upwards [hmp.quasiMeasurePreserving.ae (gaussianSquare_ae_isUnit_det m)] with A hA
  let B := Matrix.submatrix A (Function.Embedding.refl m) f
  have hB : LinearIndependent ℝ B.row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr hA)
  let R : (n → ℝ) →ₗ[ℝ] (m → ℝ) :=
    { toFun := fun v j ↦ v (f j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact LinearIndependent.of_comp R hB

private theorem toddQuarterExpectation_le (n : ℕ) (hn : 1 ≤ n) :
    let N := (n : ℝ) + 1
    1 + 2 * Real.sqrt N *
      (2 * Real.log (1 + (n : ℝ)) + (1 + 2 * Real.log 2 + 6 * Real.log (1 + (n : ℝ))) -
        Real.log (1 - 1 / 4) + 2 * (Real.log (2 * (n : ℝ)) + 1)) ≤
      44 * Real.sqrt N * Real.log N := by
  intro N
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hN : 2 ≤ N := by dsimp only [N]; linarith only [hn₁]
  have hN₀ : 0 < N := by positivity
  have hlog₂ : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have hlower : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  have hlog : (1 : ℝ) / 2 ≤ Real.log N := hlower.trans hlog₂
  have hsqrt : 1 ≤ Real.sqrt N := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith only [hN] : 1 ≤ N)
  have hlogN : Real.log (1 + (n : ℝ)) = Real.log N := by rw [add_comm]
  have hlogS : Real.log (2 * (n : ℝ)) ≤ Real.log 2 + Real.log N := by
    rw [Real.log_mul (by norm_num) hn₀.ne']
    have hnN : (n : ℝ) ≤ N := le_add_of_nonneg_right zero_le_one
    have h := Real.log_le_log hn₀ hnN
    linarith only [h]
  have hlogη : -Real.log (1 - 1 / 4 : ℝ) ≤ Real.log 2 := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h₁ : 2 * Real.log (1 + (n : ℝ)) + (1 + 2 * Real.log 2 + 6 * Real.log (1 + (n : ℝ))) -
        Real.log (1 - 1 / 4) + 2 * (Real.log (2 * (n : ℝ)) + 1) ≤ 21 * Real.log N := by
    linarith only [hlog₂, hlog, hlogN, hlogS, hlogη]
  have h₂ : 1 ≤ 2 * Real.sqrt N * Real.log N := by
    have h := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ Real.log N by linarith only [hlog])
    linarith only [h, hlog]
  have hprod := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * Real.sqrt N by positivity)
  linarith only [hprod, h₂]

variable {m p z : Type*} [Fintype m] [Fintype p] [Fintype z]
  [DecidableEq p] [DecidableEq z] [Nonempty m] [Nonempty p]

local notation "Sample" => Matrix m (p ⊕ z) ℝ × ((p → ℝ) × (z → ℝ)) × (m → ℝ)

/-- **Theorem 6.23** of [ye1997interior]. Consider Todd's degenerate model with $m \le n$ rows,
where the multiplier coordinates have an arbitrary common probability law $\nu$. There is an
integrable iteration count $K$ with
$$\mathbb{E}[K] \le 44\sqrt{n+1}\,\log(n+1)$$
such that almost surely the constraint rows are independent and the homogeneous self-dual
predictor–corrector run first passes the exact termination test of Lemma 6.21 at some iteration
$k \le K$.

**Reading.** The source applies "the homogeneous and self-dual algorithm" with the termination
scheme of Section 6.3.1 and bounds the expected count by $O(\sqrt n \log n)$. The algorithm is taken
to be the predictor–corrector run with the fixed uniform step fraction, and the constant is
explicit. -/
theorem theorem_6_23 (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmn : Fintype.card m ≤ Fintype.card (p ⊕ z)) :
    let μ := toddDegenerateModel m p z ν
    let n := (Fintype.card (p ⊕ z) : ℝ)
    ∃ K : Sample → ℕ,
      Integrable (fun a ↦ (K a : ℝ)) μ ∧
      (∫ a, (K a : ℝ) ∂μ) ≤ 44 * Real.sqrt (n + 1) * Real.log (n + 1) ∧
      ∀ᵐ a ∂μ,
        ∃ hA : LinearIndependent ℝ a.1,
          let P := toddDegenerateProgram a.1 a.2.1.1 a.2.1.2 a.2.2
          let Q (k : ℕ) := (homogeneousFixedPredictorCorrectorRun P hA k).1
          ∃ k ≤ K a, ToddExactTermination P (Q k) ∧
            ∀ j < k, ¬ToddExactTermination P (Q j) := by
  classical
  intro μ n
  let n₀ := Fintype.card (p ⊕ z)
  let I := toddPrimalSupport p z
  let μA := gaussianColumnMatrixLaw m (p ⊕ z)
  let μX := (Measure.pi (fun _ : p ↦ gaussianReal 0 1)).prod
    (Measure.pi (fun _ : z ↦ gaussianReal 0 1))
  let μπ := Measure.pi (fun _ : m ↦ ν)
  have hf : MeasurePreserving (fun a : Sample ↦ a.1) μ μA :=
    measurePreserving_fst (ν := μX.prod μπ)
  obtain ⟨T, hT, hLi, hLb⟩ := toddMatrixFactor_expectedLog (m := m) (p := p) (z := z)
  let L (A : Matrix m (p ⊕ z) ℝ) :=
    Real.log (1 + Real.sqrt n * ‖T A * lpColumnBlock A Iᶜ‖)
  let C := 1 + 2 * Real.log 2 + 6 * Real.log (1 + n)
  have hC : Integrable (fun a : Sample ↦ L a.1) μ ∧
      (∫ a : Sample, L a.1 ∂μ) ≤ C := by
    refine ⟨hf.integrable_comp_of_integrable hLi, ?_⟩
    have hmap : (∫ a : Sample, L a.1 ∂μ) = ∫ A, L A ∂μA := by
      have hLm : AEStronglyMeasurable L μA := hLi.aestronglyMeasurable
      rw [← hf.map_eq] at hLm ⊢
      exact (integral_map hf.measurable.aemeasurable hLm).symm
    rw [hmap]
    exact hLb
  have hh := toddSampleTerminationBudget_expected_le ν (η := 1 / 4) (by norm_num) (by norm_num)
    (fun a : Sample ↦ T a.1) hC
  let K (a : Sample) := toddTerminationBudget n₀
    (toddProjectionTolerance (toddDegenerateProgram a.1 a.2.1.1 a.2.1.2 a.2.2) (1 / 4)
      (toddPlantedMinimum (toddPlantedPrimal a.2.1.1) (toddPlantedSlack a.2.1.2))
      (toddPlantedSum (toddPlantedPrimal a.2.1.1) (toddPlantedSlack a.2.1.2)) (T a.1))
  refine ⟨K, hh.1, hh.2.trans (toddQuarterExpectation_le n₀ (Fintype.card_pos)), ?_⟩
  have hsupport := toddDegenerateModel_ae_support_ne_zero (m := m) (p := p) (z := z) ν
  filter_upwards [hf.quasiMeasurePreserving.ae (gaussianColumnMatrixLaw_ae_independent_rows hmn),
    hsupport, hf.quasiMeasurePreserving.ae hT] with a hA hs hTa
  let P := toddDegenerateProgram a.1 a.2.1.1 a.2.1.2 a.2.2
  let Q (k : ℕ) := (homogeneousFixedPredictorCorrectorRun P hA k).1
  have hθ (k : ℕ) : (Q k).theta = (1 - predictorCorrectorUniformStep (n₀ + 1)) ^ k := by
    simpa only [n₀, Q, Fintype.card_sum, Fintype.card_unit] using
      homogeneousFixedPredictorCorrectorRun_theta P hA k
  have hs₀ : (Q 0).theta = 1 := (hθ 0).trans (pow_zero _)
  have hstep (k : ℕ) : (Q (k + 1)).theta ≤
      (1 - predictorCorrectorUniformStep (n₀ + 1)) * (Q k).theta := by
    rw [hθ, hθ, pow_succ, mul_comm]
  exact ⟨hA, toddExactTermination_first_exit a.1 a.2.1.1 a.2.1.2 a.2.2 hs.1 hs.2
    (by norm_num) (by norm_num) (T a.1) hTa Q hs₀
    (fun k ↦ (homogeneousFixedPredictorCorrectorRun P hA k).property) hstep⟩


/-- Every measurable iteration count for first exact projection success
on the fixed-fraction homogeneous run inherits the expected bound. -/
theorem theorem_6_23_of_aeMeasurable_firstExit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmn : Fintype.card m ≤ Fintype.card (p ⊕ z))
    (stop : Sample → ℕ) (hmeas : AEMeasurable stop (toddDegenerateModel m p z ν))
    (hstop : ∀ᵐ a ∂toddDegenerateModel m p z ν, ∀ hA : LinearIndependent ℝ a.1,
      let P := toddDegenerateProgram a.1 a.2.1.1 a.2.1.2 a.2.2
      let Q (k : ℕ) := (homogeneousFixedPredictorCorrectorRun P hA k).1
      ∀ j < stop a, ¬ToddExactTermination P (Q j)) :
    let μ := toddDegenerateModel m p z ν
    let n := (Fintype.card (p ⊕ z) : ℝ)
    Integrable (fun a ↦ (stop a : ℝ)) μ ∧
      (∫ a, (stop a : ℝ) ∂μ) ≤ 44 * Real.sqrt (n + 1) * Real.log (n + 1) := by
  intro μ n
  obtain ⟨K, hKi, hKb, hK⟩ := theorem_6_23 (m := m) (p := p) (z := z) ν hmn
  have hle : (fun a ↦ (stop a : ℝ)) ≤ᵐ[μ] fun a ↦ (K a : ℝ) := by
    filter_upwards [hK, hstop] with a ha hnone
    obtain ⟨hA, k, hk, hkTerm, _⟩ := ha
    have hstopk : stop a ≤ k := le_of_not_gt fun h ↦ hnone hA k h hkTerm
    exact_mod_cast hstopk.trans hk
  have hm : AEMeasurable (fun a ↦ (stop a : ℝ)) μ :=
    (by fun_prop : Measurable (fun k : ℕ ↦ (k : ℝ))).comp_aemeasurable hmeas
  have hi : Integrable (fun a ↦ (stop a : ℝ)) μ := hKi.mono' hm.aestronglyMeasurable
    (hle.mono fun a ha ↦ by rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)])
  exact ⟨hi, (integral_mono_ae hi hKi hle).trans hKb⟩

end Ye
