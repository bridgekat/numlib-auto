/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.GaussianBlocks
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddExpectedBudget

/-!
# Ye, Section 6.3.2: Uniform logarithmic conditioning for Todd's selected square minor

This module supports the proof of Theorem 6.23 of [ye1997interior]. In Todd's degenerate model, a
fixed square minor of the planted primal block of the Gaussian matrix gives a generalized inverse
$T$, and the logarithm of $1 + \sqrt n\,\|T A_Z\|$ has an expectation bounded by a logarithm of the
dimensions.
-/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

namespace Ye

private theorem expectedLog_of_minor {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] [Nonempty k] [Nonempty n]
    (I : Finset n) (r : k ↪ m) (c : k ↪ n) (s : ↥(Iᶜ) ↪ n)
    (hminor : ∀ A : Matrix m n ℝ, IsUnit (A.submatrix r c).det →
      ∃ T : Matrix I m ℝ, lpColumnBlock A I * T * lpColumnBlock A I = lpColumnBlock A I ∧
        ‖T * lpColumnBlock A Iᶜ‖ = ‖(A.submatrix r c)⁻¹ * A.submatrix r s‖) :
    let μ := gaussianColumnMatrixLaw m n
    ∃ T : Matrix m n ℝ → Matrix I m ℝ,
      (∀ᵐ A ∂μ, lpColumnBlock A I * T A * lpColumnBlock A I = lpColumnBlock A I) ∧
      let L (A : Matrix m n ℝ) := Real.log (1 + Real.sqrt (Fintype.card n : ℝ) *
        ‖T A * lpColumnBlock A Iᶜ‖)
      Integrable L μ ∧ (∫ A, L A ∂μ) ≤
        1 + 2 * Real.log 2 + 6 * Real.log (1 + (Fintype.card n : ℝ)) := by
  classical
  intro μ
  let N := (Fintype.card n : ℝ)
  let d := (Fintype.card k : ℝ)
  let q := (Fintype.card ↥(Iᶜ) : ℝ)
  have ex (A : Matrix m n ℝ) : ∃ T : Matrix I m ℝ, IsUnit (A.submatrix r c).det →
      lpColumnBlock A I * T * lpColumnBlock A I = lpColumnBlock A I ∧
      ‖T * lpColumnBlock A Iᶜ‖ = ‖(A.submatrix r c)⁻¹ * A.submatrix r s‖ := by
    by_cases h : IsUnit (A.submatrix r c).det
    · obtain ⟨T, ht⟩ := hminor A h
      exact ⟨T, fun _ ↦ ht⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose T hT using ex
  let G (A : Matrix m n ℝ) := Real.log (1 + Real.sqrt N *
    ‖(A.submatrix r c)⁻¹ * A.submatrix r s‖)
  let L (A : Matrix m n ℝ) := Real.log (1 + Real.sqrt N * ‖T A * lpColumnBlock A Iᶜ‖)
  obtain ⟨hGi, hGb⟩ := gaussianSubmatrix_condition_expectedLog r c s (Real.sqrt_nonneg N)
  have hunit : ∀ᵐ A ∂μ, IsUnit (A.submatrix r c).det :=
    (gaussianColumnMatrixLaw_submatrix_measurePreserving r c).quasiMeasurePreserving.ae
      (gaussianSquare_ae_isUnit_det k)
  have hGeq : L =ᵐ[μ] G := hunit.mono fun A ha ↦ by unfold L G; rw [(hT A ha).2]
  have hLi : Integrable L μ := hGi.congr hGeq.symm
  refine ⟨T, hunit.mono fun A ha ↦ (hT A ha).1, hLi, ?_⟩
  change (∫ A, L A ∂μ) ≤ _
  rw [integral_congr_ae hGeq]
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := n)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Fintype.card_pos (α := k)
  have hdN : d ≤ N := by
    dsimp only [d, N]
    exact_mod_cast Fintype.card_le_of_injective c c.injective
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hqN : q ≤ N := by
    dsimp only [q, N]
    exact_mod_cast Fintype.card_le_of_injective s s.injective
  have h₁ : Real.log (1 + Real.sqrt N) ≤ Real.log (1 + N) := Real.log_le_log (by positivity)
    (add_le_add_right (Real.sqrt_le_self_iff.mpr (Or.inr hN)) _)
  have h₂ : Real.log (2 * d ^ 3) ≤ Real.log 2 + 3 * Real.log (1 + N) := by
    rw [← show Real.log ((1 + N) ^ 3) = 3 * Real.log (1 + N) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (by linarith only [hdN]) _) (by norm_num))
  have h₃ : Real.log (1 + d * q) ≤ 2 * Real.log (1 + N) := by
    rw [← show Real.log ((1 + N) ^ 2) = 2 * Real.log (1 + N) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    have hb := mul_le_mul hdN hqN hq hN₀.le
    nlinarith only [hb, hN]
  have hGb' : (∫ A, G A ∂μ) ≤
      Real.log (1 + Real.sqrt N) + (Real.log 2 + (Real.log (2 * d ^ 3) + 1)) +
        Real.log (1 + d * q) := hGb
  linarith only [hGb', h₁, h₂, h₃]

variable {m p z : Type*} [Fintype m] [Fintype p] [Fintype z]
  [DecidableEq p] [DecidableEq z] [Nonempty m] [Nonempty p]

/-- There is a generalized inverse from a fixed square minor of the planted
positive block, with the conditioning log moment used in Theorem 6.23. -/
theorem toddMatrixFactor_expectedLog :
    let I := toddPrimalSupport p z
    let μ := gaussianColumnMatrixLaw m (p ⊕ z)
    ∃ T : Matrix m (p ⊕ z) ℝ → Matrix I m ℝ,
      (∀ᵐ A ∂μ, lpColumnBlock A I * T A * lpColumnBlock A I = lpColumnBlock A I) ∧
      let L (A : Matrix m (p ⊕ z) ℝ) := Real.log (1 + Real.sqrt (Fintype.card (p ⊕ z) : ℝ) *
        ‖T A * lpColumnBlock A Iᶜ‖)
      Integrable L μ ∧ (∫ A, L A ∂μ) ≤
        1 + 2 * Real.log 2 + 6 * Real.log (1 + (Fintype.card (p ⊕ z) : ℝ)) := by
  classical
  intro I μ
  let col : I ↪ p ⊕ z := ⟨Subtype.val, Subtype.val_injective⟩
  let oth : ↥(Iᶜ) ↪ p ⊕ z := ⟨Subtype.val, Subtype.val_injective⟩
  let : Nonempty I := ⟨⟨Sum.inl (Classical.arbitrary p), Finset.mem_map.mpr
    ⟨_, Finset.mem_univ _, rfl⟩⟩⟩
  rcases le_total (Fintype.card I) (Fintype.card m) with h | h
  · let r : I ↪ m := (Fintype.equivFin I).toEmbedding.trans
      ((Fin.castLEEmb h).trans (Fintype.equivFin m).symm.toEmbedding)
    apply expectedLog_of_minor I r col oth
    intro A hA
    exact exists_homogeneousRowMinorInverse (lpColumnBlock A I) (lpColumnBlock A Iᶜ) r hA
  · let c : m ↪ I := (Fintype.equivFin m).toEmbedding.trans
      ((Fin.castLEEmb h).trans (Fintype.equivFin I).symm.toEmbedding)
    apply expectedLog_of_minor I (Function.Embedding.refl m) (c.trans col) oth
    intro A hA
    exact exists_homogeneousColumnMinorInverse (lpColumnBlock A I) (lpColumnBlock A Iᶜ) c hA

end Ye
