/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousWeightedTermination

/-!
# Ye, Section 5.3.2: Weighted termination on the homogeneous run

The homogeneous predictor–corrector run of Section 5.3.2 of [ye1997interior], with the uniform
predictor fraction, reaches the tolerance of the weighted termination projection, after which the
projection returns a strictly self-complementary solution.

## Main results

* `Ye.homogeneousFixedPredictorCorrectorRun_weighted_exact`: the run followed by the weighted
  projection returns an exact solution, with a cubic charge for the final solve.
-/

open Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]

/-- The corrected fixed-fraction version of the §5.3.2 predictor–corrector
method reaches the printed weighted termination cutoff. The final
compatible weighted solve has a cubic arithmetic charge. -/
theorem homogeneousFixedPredictorCorrectorRun_weighted_exact (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {z : HomogeneousSelfDualPoint m n}
    (hz : IsHomogeneousTerminationSolution P z) :
    let ε := homogeneousWeightedTerminationTolerance P z (1 / 4)
    let ρ := predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))
    ∃ k ≤ ⌈Real.log (1 / ε) / ρ⌉₊,
      let a := (homogeneousFixedPredictorCorrectorRun P hA k).1
      (homogeneousWeightedTermination P a).2 ≤ 24 * (8 * (Fintype.card n + 1)) ^ 3 ∧
        ∃ w, (homogeneousWeightedTermination P a).1 = some w ∧
          IsHomogeneousTerminationSolution P
            (homogeneousWeightedNormalize P (homogeneousSupportDecode w)) := by
  intro ε ρ
  have hε : 0 < ε := homogeneousWeightedTerminationTolerance_pos (by norm_num) hz
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := homogeneousPredictorUniformStep_mem n
  let K := ⌈Real.log (1 / ε) / ρ⌉₊
  let a := (homogeneousFixedPredictorCorrectorRun P hA K).1
  have hk : Real.log (1 / ε) ≤ (K : ℝ) * ρ := (div_le_iff₀ hρ.1).mp (Nat.le_ceil _)
  have hrate : 1 - ρ ≤ Real.exp (-ρ) := by
    have h := Real.add_one_le_exp (-ρ)
    linarith
  have ha : a.theta ≤ ε := calc
    _ = (1 - ρ) ^ K := homogeneousFixedPredictorCorrectorRun_theta P hA K
    _ ≤ Real.exp (-ρ) ^ K := pow_le_pow_left₀ (sub_nonneg.mpr hρ.2.le) hrate _
    _ = Real.exp (-(K : ℝ) * ρ) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ ε := by
      rw [← Real.exp_log hε]
      apply Real.exp_le_exp.mpr
      rw [one_div, Real.log_inv] at hk
      linarith
  have hm : Fintype.card m ≤ Fintype.card n := by
    simpa [Module.finrank_pi_fintype] using hA.fintype_card_le_finrank
  exact ⟨K, le_rfl, homogeneousWeightedTermination_operations_le P a hm,
    homogeneousWeightedTermination_of_tolerance (by norm_num) (by norm_num)
      (homogeneousFixedPredictorCorrectorRun P hA K).property hz ha⟩

end Ye
