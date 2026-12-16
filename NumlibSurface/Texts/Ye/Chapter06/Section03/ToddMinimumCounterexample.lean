/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddDegenerateModel

/-!
# Ye, Section 6.3.2: The homogenizing coordinate in Proposition 6.20

This module refutes the bound printed in Proposition 6.20 of [ye1997interior]. For the planted
instance with one row, two columns, $A = (1, 1)$ and planted values $4$ and $4$, we have
$\hat\xi = 4$ and $\hat\rho = 9$, but every strictly self-complementary normalized solution of
(HSDP) has $\xi_h^* \le 1/3 < 4/9$.

## Main results

* `Ye.proposition_6_20_counterexample`: no strictly self-complementary solution meets the printed
  bound in this instance.
-/

open Matrix
open scoped Matrix

namespace Ye

private abbrev ToddColumns := Unit ⊕ Unit

private def toddMinimumExample : LinearProgram Unit ToddColumns :=
  toddDegenerateProgram (fun _ _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 4) 0

/-- Counterexample to **Proposition 6.20** of [ye1997interior] as printed. In the planted instance
of Todd's model with one row, $A = (1, 1)$, planted values $4$ and $4$ and multiplier $0$, no
strictly self-complementary solution of (HSDP) has $\xi_h^* \ge \hat\xi/\hat\rho = 4/9$. -/
theorem proposition_6_20_counterexample_size {q : HomogeneousSelfDualPoint Unit ToddColumns}
    (hq : IsHomogeneousTerminationSolution toddMinimumExample q) :
    homogeneousTerminationSize q ≤ 1 / 3 := by
  let i : ToddColumns := Sum.inl ()
  let j : ToddColumns := Sum.inr ()
  have hθ := hq.2.1
  obtain ⟨hA, hS, hK, _⟩ := hq.1.1
  simp only [hθ, zero_smul, sub_zero, mul_zero, add_zero] at hA hS hK
  have ha : q.x i + q.x j - q.tau * 4 = 0 := by
    simpa [i, j, toddMinimumExample, toddDegenerateProgram, toddPlantedPrimal,
      mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hA ()
  have hs₁ : -q.y () = q.s i := by
    have h : -((1 : ℝ) * q.y ()) = q.s i := by
      simpa [i, toddMinimumExample, toddDegenerateProgram, toddPlantedSlack, Matrix.transpose,
        mulVec, dotProduct] using congrFun hS i
    simpa only [one_mul] using h
  have hs₂ : -q.y () + q.tau * 4 = q.s j := by
    have h : -((1 : ℝ) * q.y ()) + q.tau * 4 = q.s j := by
      simpa [j, toddMinimumExample, toddDegenerateProgram, toddPlantedSlack, Matrix.transpose,
        mulVec, dotProduct] using congrFun hS j
    simpa only [one_mul] using h
  have hκeq : 4 * q.y () - 4 * q.x j = q.kappa := by
    simpa [j, toddMinimumExample, toddDegenerateProgram, toddPlantedPrimal, toddPlantedSlack,
      mulVec, dotProduct, Fintype.sum_sum_type] using hK
  have hxi := hq.1.2.1 j
  have hsi := hq.1.2.2.2.1 i
  have hκ := hq.1.2.2.2.2
  change 0 ≤ q.x j at hxi
  change 0 ≤ q.s i at hsi
  have hκ' : q.kappa = 0 := by linarith only [hκeq, hκ, hxi, hsi, hs₁]
  have hy : q.y () = 0 := by linarith only [hκeq, hκ', hxi, hsi, hs₁]
  have hxj : q.x j = 0 := by linarith only [hκeq, hκ', hy]
  have hnorm := homogeneousSelfDual_normalization hq.1
  rw [homogeneousSelfDualOffsets_unitStart, hθ, mul_zero, sub_zero] at hnorm
  have hnorm' : q.x i + q.x j + (q.s i + q.s j) + q.tau + q.kappa = 2 + 1 := by
    simpa [i, j, dotProduct, Fintype.sum_sum_type] using hnorm
  have ht : q.tau = 1 / 3 := by linarith only [hnorm', ha, hs₁, hs₂, hxj, hy, hκ']
  have hsmall := hq.size_bounds.2.2 (Sum.inr ())
  change homogeneousTerminationSize q ≤ q.tau + q.kappa at hsmall
  rw [hκ', add_zero, ht] at hsmall
  exact hsmall

/-- The unqualified lower bound of Proposition 6.20 fails for a planted
instance, since the printed ratio is four ninths in this example. -/
theorem proposition_6_20_counterexample :
    let P := toddDegenerateProgram (m := Unit) (p := Unit) (z := Unit)
      (fun _ _ ↦ 1) (fun _ ↦ 4) (fun _ ↦ 4) 0
    let x := toddPlantedPrimal (p := Unit) (z := Unit) (fun _ ↦ 4)
    let s := toddPlantedSlack (p := Unit) (z := Unit) (fun _ ↦ 4)
    ¬ ∃ q, IsHomogeneousTerminationSolution P q ∧
      toddPlantedMinimum x s / toddPlantedSum x s ≤ homogeneousTerminationSize q := by
  intro P x s
  rintro ⟨q, hq, hle⟩
  have hs := proposition_6_20_counterexample_size hq
  have hρ : toddPlantedSum x s = 9 := by
    norm_num [x, s, toddPlantedSum, toddPlantedPrimal, toddPlantedSlack, dotProduct,
      Fintype.sum_sum_type]
  have hξ : toddPlantedMinimum x s = 4 := by
    unfold toddPlantedMinimum
    have h (i : ToddColumns) : x i + s i = 4 := by
      cases i <;> norm_num [x, s, toddPlantedPrimal, toddPlantedSlack]
    simp only [h]
    exact Finset.inf'_const _ _
  rw [hρ, hξ] at hle
  linarith

end Ye
