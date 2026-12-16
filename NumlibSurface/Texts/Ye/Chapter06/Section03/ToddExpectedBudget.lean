/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.Floor
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddIterationBudget
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddPlantedExpectations

/-!
# Ye, Section 6.3.2: Expected first-exit budget from the three logarithmic estimates

This module supports the proof of Theorem 6.23 of [ye1997interior]. The deterministic iteration
budget after (6.28) is a sum of logarithms of the planted sum $\hat\rho$, of $1/\hat\xi$ and of the
conditioning factor of the selected minor. Combining the three logarithmic expectations bounds the
expected budget by $44\sqrt{n+1}\log(n+1)$.
-/

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace Ye

variable {m p z : Type*} [Fintype m] [Fintype p] [Fintype z] [DecidableEq p]
  [DecidableEq z] [Nonempty (p ⊕ z)]

local notation "Sample" => Matrix m (p ⊕ z) ℝ × ((p → ℝ) × (z → ℝ)) × (m → ℝ)

/-- The real-valued deterministic iteration budget evaluated on a Todd sample. -/
noncomputable def toddSampleTerminationBudget (η : ℝ)
    (a : Sample) (T : Matrix (toddPrimalSupport p z) m ℝ) : ℝ :=
  toddTerminationBudget (Fintype.card (p ⊕ z))
    (toddProjectionTolerance (toddDegenerateProgram a.1 a.2.1.1 a.2.1.2 a.2.2) η
      (toddPlantedMinimum (toddPlantedPrimal a.2.1.1) (toddPlantedSlack a.2.1.2))
      (toddPlantedSum (toddPlantedPrimal a.2.1.1) (toddPlantedSlack a.2.1.2)) T)

/-- The budget in the proof of Theorem 6.23 has an explicit expectation
bound once the log moment of the matrix factor is available. -/
theorem toddSampleTerminationBudget_expected_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1)
    (T : Sample → Matrix (toddPrimalSupport p z) m ℝ)
    {C : ℝ}
    (hC :
      let n := (Fintype.card (p ⊕ z) : ℝ)
      let I := toddPrimalSupport p z
      let L (a : Sample) := Real.log (1 + Real.sqrt n * ‖T a * lpColumnBlock a.1 Iᶜ‖)
      Integrable L (toddDegenerateModel m p z ν) ∧
        (∫ a, L a ∂toddDegenerateModel m p z ν) ≤ C) :
    let n := (Fintype.card (p ⊕ z) : ℝ)
    let K (a : Sample) := toddSampleTerminationBudget η a (T a)
    Integrable K (toddDegenerateModel m p z ν) ∧
      (∫ a, K a ∂toddDegenerateModel m p z ν) ≤
        1 + 2 * Real.sqrt (n + 1) *
          (2 * Real.log (1 + n) + C - Real.log (1 - η) + 2 * (Real.log (2 * n) + 1)) := by
  intro n K
  let μ := toddDegenerateModel m p z ν
  let I := toddPrimalSupport p z
  let x (a : Sample) := toddPlantedPrimal (z := z) a.2.1.1
  let s (a : Sample) := toddPlantedSlack (p := p) a.2.1.2
  let ξ (a : Sample) := toddPlantedMinimum (x a) (s a)
  let ρ (a : Sample) := toddPlantedSum (x a) (s a)
  let P (a : Sample) := toddDegenerateProgram a.1 a.2.1.1 a.2.1.2 a.2.2
  let ε (a : Sample) := toddProjectionTolerance (P a) η (ξ a) (ρ a) (T a)
  let U (a : Sample) := Real.log (ρ a)
  let V (a : Sample) := -Real.log (min 1 (ξ a))
  let L (a : Sample) := Real.log (1 + Real.sqrt n * ‖T a * lpColumnBlock a.1 Iᶜ‖)
  let g (a : Sample) := 2 * U a + L a - Real.log (1 - η) + 2 * V a
  let r := 2 * Real.sqrt (n + 1)
  have hr : 0 ≤ r := by positivity
  have hgood : ∀ᵐ a ∂μ, 0 < ξ a ∧ 1 ≤ ρ a := by
    filter_upwards [toddDegenerateModel_ae_support_ne_zero (m := m) (p := p) (z := z) ν] with a h
    exact toddPlantedMinimum_pos_toddPlantedSum_ge_one h.1 h.2
  have hε : ∀ᵐ a ∂μ, ε a ∈ Ioc 0 1 := hgood.mono fun a ha ↦
    toddProjectionTolerance_mem_Ioc (P a) (T a) hη hη₁ ha.1 ha.2
  have heq : (fun a ↦ Real.log (1 / ε a)) =ᵐ[μ] g := by
    filter_upwards [hgood] with a ha
    have he := log_inv_toddProjectionTolerance (P a) (T a) hη₁ ha.1
      (zero_lt_one.trans_le ha.2)
    change Real.log (1 / ε a) =
      2 * U a + L a - Real.log (1 - η) - 2 * Real.log (min 1 (ξ a)) at he
    change Real.log (1 / ε a) = g a
    rw [he]
    unfold g V
    ring
  obtain ⟨hU, hUb⟩ := toddPlantedSum_expectedLog (m := m) (p := p) (z := z) ν
  obtain ⟨hV, hVb⟩ := toddPlantedMinimum_expectedLog (m := m) (p := p) (z := z) ν
  obtain ⟨hL, hLb⟩ := hC
  have hg : Integrable g μ := ((hU.const_mul 2).add hL |>.sub (integrable_const _)).add
    (hV.const_mul 2)
  have hg' : Integrable (fun a ↦ 1 + r * g a) μ := (integrable_const _).add (hg.const_mul _)
  have hmeas : AEMeasurable K μ := by
    let κ := predictorCorrectorUniformStep (Fintype.card (p ⊕ z) + 1)
    have hnat : Measurable (fun k : ℕ ↦ (k : ℝ)) := by fun_prop
    have hreal : AEMeasurable (fun a ↦ Real.log (1 / ε a) / κ) μ :=
      (hg.aemeasurable.congr heq.symm).div aemeasurable_const
    exact hnat.comp_aemeasurable (Nat.measurable_ceil.comp_aemeasurable hreal)
  have hK : K ≤ᵐ[μ] (fun a ↦ 1 + r * g a) := by
    filter_upwards [hε, heq] with a ha he
    have hbound := toddTerminationBudget_le (Fintype.card (p ⊕ z)) ha.1 ha.2
    rw [he] at hbound
    exact hbound
  have hKi : Integrable K μ := hg'.mono' hmeas.aestronglyMeasurable (hK.mono fun a ha ↦ by
    have hn : 0 ≤ K a := Nat.cast_nonneg _
    rwa [Real.norm_of_nonneg hn])
  refine ⟨hKi, (integral_mono_ae hKi hg' hK).trans ?_⟩
  change (∫ a, 1 + r * g a ∂μ) ≤ _
  rw [integral_add (integrable_const 1) (hg.const_mul r), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  gcongr
  have h₂U : Integrable (fun a ↦ 2 * U a) μ := hU.const_mul 2
  have h₂V : Integrable (fun a ↦ 2 * V a) μ := hV.const_mul 2
  have hUL : Integrable (fun a ↦ 2 * U a + L a) μ := h₂U.add hL
  have hUL' : Integrable (fun a ↦ 2 * U a + L a - Real.log (1 - η)) μ :=
    hUL.sub (integrable_const _)
  change (∫ a, (2 * U a + L a - Real.log (1 - η)) + 2 * V a ∂μ) ≤ _
  rw [integral_add hUL' h₂V, integral_sub hUL (integrable_const _), integral_add h₂U hL,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  linarith only [hUb, hVb, hLb]

end Ye
