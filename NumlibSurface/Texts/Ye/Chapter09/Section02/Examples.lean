/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import NumlibSurface.Texts.Ye.Chapter09.Section02.CertificateClasses
import NumlibSurface.Texts.Ye.Chapter09.Section03.Examples

/-!
# Ye, Section 9.2.2: Two LCP examples

The two stated solutions in Example 9.2 and the certificate calculation
in Example 9.3 follow directly from their coordinates. The text's
description of which iterate is reached records numerical behavior.

## Deviations from the source

* **Example 9.2** (correction). The source places the example in $\mathcal G$; it has a negative-gap
  certificate. See `Ye.example_9_2_not_mem_lcpPotentialClass`.
-/

open Matrix

namespace Ye

/-- **Example 9.2** of [ye1997interior]. Its printed coefficient matrix. -/
def lcpExample92Matrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, -1]

/-- **Example 9.3** of [ye1997interior]. Its printed coefficient matrix. -/
def lcpExample93Matrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 2, 0]

private theorem lcpExample92_mulVec (x : Fin 2 → ℝ) :
    lcpExample92Matrix *ᵥ x + ![2, 0] = ![2 - x 1, x 0 - x 1] := by
  ext i
  fin_cases i <;> norm_num [lcpExample92Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring

private theorem lcpExample93_mulVec (x : Fin 2 → ℝ) :
    lcpExample93Matrix *ᵥ x + ![-1, -1] = ![x 0 - x 1 - 1, 2 * x 0 - 1] := by
  ext i
  fin_cases i <;> norm_num [lcpExample93Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring

private theorem lcpExample93_transpose_mulVec (π : Fin 2 → ℝ) :
    lcpExample93Matrixᵀ *ᵥ π = ![π 0 + 2 * π 1, -π 0] := by
  ext i
  fin_cases i <;> norm_num [lcpExample93Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Example 9.2** of [ye1997interior]. Its two complementary solutions
are the reported nontrivial pair and the trivial pair. -/
theorem example_9_2_solutions (x s : Fin 2 → ℝ) :
    LinearComplementaritySolution lcpExample92Matrix ![2, 0] x s ↔
      (x = ![2, 2] ∧ s = 0) ∨ (x = 0 ∧ s = ![2, 0]) := by
  constructor
  · rintro ⟨⟨he, hxn, hsn⟩, hc⟩
    rw [lcpExample92_mulVec] at he
    have h0 := congrFun he (0 : Fin 2)
    have h1 := congrFun he (1 : Fin 2)
    change s 0 = 2 - x 1 at h0
    change s 1 = x 0 - x 1 at h1
    have hx₁ : 0 ≤ x 1 := hxn 1
    have hs₁ : 0 ≤ s 1 := hsn 1
    by_cases hz : x 0 = 0
    · right
      have hz' : x 1 = 0 := by linarith only [h1, hx₁, hs₁, hz]
      constructor
      · ext i
        fin_cases i <;> simp [hz, hz']
      · rw [he, hz, hz']
        norm_num
    · left
      have hs₀ : s 0 = 0 := (mul_eq_zero.mp (hc 0)).resolve_left hz
      have h₂ : x 1 = 2 := by linarith only [h0, hs₀]
      have h₃ : s 1 = 0 := (mul_eq_zero.mp (hc 1)).resolve_left (h₂ ▸ two_ne_zero)
      have h₄ : x 0 = 2 := by linarith only [h₂, h₃, h1]
      constructor
      · ext i
        fin_cases i <;> simp [h₂, h₄]
      · ext i
        fin_cases i <;> simp [hs₀, h₃]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [lcpExample92_mulVec]
        ext i
        fin_cases i <;> norm_num
      · intro i
        fin_cases i <;> norm_num
      · intro i
        fin_cases i <;> norm_num
      · intro i
        fin_cases i <;> norm_num

/-- **Example 9.2** of [ye1997interior]. The vector $\pi = (9/10, -1)$ belongs to
$\Sigma^+(M, q)$ for the data of Example 9.2. -/
theorem example_9_2_negative_gap_certificate :
    ![(9 / 10 : ℝ), -1] ∈ lcpNegativeGapCertificates lcpExample92Matrix ![2, 0] := by
  let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 1 / 2], ![3 / 2, 1 / 2])
  refine ⟨p, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [lcpExample92_mulVec]
    ext i
    fin_cases i <;> norm_num [p]
  · intro i
    fin_cases i <;> norm_num [p]
  · intro i
    fin_cases i <;> norm_num [p]
  · intro i
    fin_cases i <;> norm_num [p]
  · intro i
    fin_cases i <;> norm_num [p]
  · intro i
    fin_cases i <;> norm_num [p]
  · intro i
    fin_cases i <;> norm_num [p, lcpExample92Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [p, dotProduct, Fin.sum_univ_two]

/-- **Example 9.3** of [ye1997interior]. Its stated starting point
has positive coordinates and positive slack. -/
theorem example_9_3_strict_feasible :
    (![3, 1], ![1, 5]) ∈ lcpPotentialInterior lcpExample93Matrix ![-1, -1] := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [lcpExample93_mulVec]
    ext i
    fin_cases i <;> norm_num
  all_goals
    intro i
    fin_cases i <;> norm_num

/-- **Example 9.3** of [ye1997interior]. The corrected gap is positive
whenever both trial slack vectors are strictly positive. -/
theorem example_9_3_no_negative_gap_certificate :
    lcpNegativeGapCertificates lcpExample93Matrix ![-1, -1] = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro π ⟨p, hp, hx, hs, hneg⟩
  have he := hp.1.1
  rw [lcpExample93_mulVec] at he
  have h0 : p.2 0 = p.1 0 - p.1 1 - 1 := congrFun he 0
  have h1 : p.2 1 = 2 * p.1 0 - 1 := congrFun he 1
  have hslack : 0 < p.1 0 - p.1 1 - 1 + π 0 + 2 * π 1 := by
    have hi := hs 0
    rw [lcpExample93_transpose_mulVec, Pi.add_apply, h0] at hi
    change 0 < p.1 0 - p.1 1 - 1 + (π 0 + 2 * π 1) at hi
    linarith only [hi]
  have hbar : 0 < p.1 1 - π 1 := hx 1
  have hs₀ : 0 < p.2 0 := hp.2.2 0
  have hx₁ : 0 < p.1 1 := hp.2.1 1
  have hmain : 0 ≤ p.1 1 * (p.1 0 - 1) :=
    mul_nonneg hx₁.le (by linarith only [h0, hs₀, hx₁])
  simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one] at hneg
  rw [h0, h1] at hneg
  nlinarith only [hneg, hslack, hbar, hmain, sq_nonneg (p.1 0 - 1)]

/-- **Example 9.2** of [ye1997interior]. Its negative-gap certificate excludes the printed data from
$\mathcal G$.

**Correction.** The source introduces Example 9.3 as "another nonconvex LCP [that] also belongs to
$\mathcal G$", which places Example 9.2 in $\mathcal G$. The negative-gap certificate
`Ye.example_9_2_negative_gap_certificate` shows that it does not belong to $\mathcal G$. -/
theorem example_9_2_not_mem_lcpPotentialClass :
    (lcpExample92Matrix, (![2, 0] : Fin 2 → ℝ)) ∉ lcpPotentialClass (Fin 2) := by
  intro h
  have hc := example_9_2_negative_gap_certificate
  have he : lcpNegativeGapCertificates lcpExample92Matrix ![2, 0] = ∅ := h.2
  rw [he] at hc
  exact hc.elim

/-- **Example 9.3** of [ye1997interior]. Its printed data belong to
$\mathcal G$ by strict feasibility and the absence of negative-gap certificates. -/
theorem example_9_3_mem_lcpPotentialClass :
    (lcpExample93Matrix, (![-1, -1] : Fin 2 → ℝ)) ∈ lcpPotentialClass (Fin 2) :=
  ⟨⟨_, example_9_3_strict_feasible⟩, example_9_3_no_negative_gap_certificate⟩

/-- Counterexample to the solvability claim at the end of **§9.2.2** of [ye1997interior] at a
single tolerance. For the matrix of Example 9.5 and $q = -e$ there are a strictly feasible pair
and a tolerance $\epsilon > 0$ at which $\gamma(M, q, \epsilon) > 0$ (with $\rho = 1$), although
the LCP has no complementary solution. -/
theorem lcpPositiveCondition_single_tolerance_counterexample :
    ∃ (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (ε : ℝ),
      0 < ε ∧ p ∈ lcpPotentialInterior glcpExample95Matrix (-1) ∧
      0 < lcpConditionNumber glcpExample95Matrix (-1) 1
        (lpPrimalDualPotential 1 p.1 p.2) ε ∧
      ¬ ∃ x s, LinearComplementaritySolution glcpExample95Matrix (-1) x s := by
  let p : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (2, ![21, 1, 3])
  let Ψ := lpPrimalDualPotential 1 p.1 p.2
  let B := Real.exp ((Ψ - (Fintype.card (Fin 3) : ℝ) * Real.log (Fintype.card (Fin 3))) / 1)
  have hp : p ∈ lcpPotentialInterior glcpExample95Matrix (-1) :=
    ⟨glcpExamples_strict_start.2.1, glcpExamples_strict_start.2.2.2.1,
      fun i ↦ (glcpExamples_strict_start.2.2.2.2 i).2.1⟩
  refine ⟨p, B + 1, add_pos (Real.exp_pos _) zero_lt_one, hp, ?_, example_9_5_no_solution⟩
  have he : lcpConditionNumber glcpExample95Matrix (-1) 1 Ψ (B + 1) = ⊤ :=
    lcpConditionNumber_eq_top_of_potential_bound zero_lt_one (lt_add_of_pos_right B zero_lt_one)
  rw [he]
  exact EReal.coe_lt_top 0

end Ye
