/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter04.Section05.PredictorCorrector

/-!
# Ye, Section 7.2: Relative predictor product and gap bound

The predictor root of [ye1997interior] controls how far the step falls short of
one. With a positive stopping tolerance, the gap estimate also accounts for the
cap on the predictor search.

## Main results

* Equation (7.2), `Ye.predictorCorrectorStepBound_deficit_le`.
* Equation (7.3), `Ye.IsPredictorCorrectorIteration.gap_le_max_directionProduct`.
* `Ye.predictorCorrectorRun_gap_le_max_sq` gives the tolerance-aware quadratic recurrence
  from a quadratic bound on the unscaled direction product.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

/-- **Equation (7.2)** of [ye1997interior]. The deficit of the quadratic
predictor root is at most the scaled direction product. -/
theorem predictorCorrectorStepBound_deficit_le {η μ R : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hR : 0 ≤ R) :
    1 - predictorCorrectorStepBound η μ R ≤ R / (η * μ) := by
  let c := R / (η * μ)
  let t := Real.sqrt (1 + 4 * c)
  have hc : 0 ≤ c := div_nonneg hR (mul_pos hη hμ).le
  have ht : t ^ 2 = 1 + 4 * c := Real.sq_sqrt (by positivity)
  have ht₁ : 1 ≤ t := Real.one_le_sqrt.mpr (by linarith only [hc])
  have hden : 0 < 1 + t := by linarith only [ht₁]
  change 1 - 2 / (1 + Real.sqrt (1 + 4 * R / (η * μ))) ≤ c
  rw [show 1 + 4 * R / (η * μ) = 1 + 4 * c by dsimp [c]; ring]
  change 1 - 2 / (1 + t) ≤ c
  have he : 1 - 2 / (1 + t) = 4 * c / (1 + t) ^ 2 := by
    field_simp [hden.ne']
    nlinarith only [ht]
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < (1 + t) ^ 2)).2
  have hh : (4 : ℝ) ≤ (1 + t) ^ 2 := by
    have h2 : (2 : ℝ) ≤ 1 + t := by linarith only [ht₁]
    exact (show (4 : ℝ) = 2 ^ 2 by norm_num) ▸ pow_le_pow_left₀ (by norm_num) h2 2
  nlinarith only [mul_le_mul_of_nonneg_left hh hc]

variable {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] [DecidableEq m] [DecidableEq n]

/-- The norm of the coordinatewise product of the affine predictor directions. -/
noncomputable def predictorCorrectorDirectionProduct {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) : ℝ :=
  let d := predictorCorrectorPredictor q
  ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖

/-- **Equation (7.1)** of [ye1997interior]. The coordinatewise product of the
affine predictor directions, relative to the current mean complementarity. -/
noncomputable def predictorCorrectorRelativeProduct {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) : n → ℝ :=
  let d := predictorCorrectorPredictor q
  fun i ↦ (d.primal i * d.slack i) / pathFollowingMean q.x q.ys.2

/-- The relative product norm is the unscaled norm divided by the mean. -/
theorem predictorCorrectorRelativeProduct_norm {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) :
    ‖WithLp.toLp 2 (predictorCorrectorRelativeProduct q)‖ =
      predictorCorrectorDirectionProduct q / pathFollowingMean q.x q.ys.2 := by
  let d := predictorCorrectorPredictor q
  let μ := pathFollowingMean q.x q.ys.2
  have he : predictorCorrectorRelativeProduct q =
      μ⁻¹ • (fun i ↦ d.primal i * d.slack i) := by
    funext i
    exact div_eq_inv_mul _ _
  rw [he, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr q.pathFollowingMean_pos), ← div_eq_inv_mul]
  rfl

/-- **Equation (7.2)** of [ye1997interior] for a positive tolerance. The largest
admissible step has deficit bounded by the larger of the tolerance deficit
and the root bound. -/
theorem predictorCorrectorParameter_deficit_le {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (q : PrimalDualPotentialState P)
    (hq : q ∈ centralNeighborhoodTwo P (1 / 4)) {ε θ : ℝ}
    (hε : 0 < ε) (hεg : ε < q.gap)
    (hθ : IsGreatest (predictorCorrectorDomain q ε) θ) :
    1 - θ ≤ max (ε / q.gap) (predictorCorrectorDirectionProduct q /
      ((1 / 4) * pathFollowingMean q.x q.ys.2)) := by
  let ρ := predictorCorrectorDirectionProduct q
  let μ := pathFollowingMean q.x q.ys.2
  let cap := 1 - ε / q.gap
  let t := predictorCorrectorStepBound (1 / 4) μ ρ
  have hb : min cap t ≤ θ := lemma_4_17 hA q hq hε hεg hθ
  rcases min_le_iff.mp hb with hcap | hroot
  · have h : 1 - θ ≤ ε / q.gap := by linarith only [hcap]
    exact h.trans (le_max_left _ _)
  · have hdef : 1 - t ≤ ρ / ((1 / 4) * μ) :=
      predictorCorrectorStepBound_deficit_le (by norm_num) q.pathFollowingMean_pos (norm_nonneg _)
    exact ((sub_le_sub_left hroot 1).trans hdef).trans (le_max_right _ _)

/-- **Equation (7.3)** of [ye1997interior] for the implemented tolerance-capped
predictor–corrector run. The corrected gap is bounded by the tolerance or the
scaled predictor product. -/
theorem IsPredictorCorrectorIteration.gap_le_max_directionProduct {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    {q next : PrimalDualPotentialState P} (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
    (h : IsPredictorCorrectorIteration P ε q next) :
    next.gap ≤ max ε ((4 * (Fintype.card n : ℝ)) * predictorCorrectorDirectionProduct q) := by
  rcases h with ⟨hstop, rfl⟩ | ⟨hbefore, θ, hθ, p, hp, hpx, hpy, hnx, hny⟩
  · exact hstop.trans (le_max_left _ _)
  let ρ := predictorCorrectorDirectionProduct q
  let μ := pathFollowingMean q.x q.ys.2
  let N : ℝ := Fintype.card n
  have hgapPred : p.gap = (1 - θ) * q.gap := by
    rw [p.gap_eq_dotProduct, hpx, hpy]
    exact (predictorCorrectorPredictor_spec hA q hε hθ.1).2.2.1
  have hgapNext : next.gap = p.gap := by
    rw [next.gap_eq_dotProduct, hnx, hny]
    exact (predictorCorrectorCorrection_spec hA p hp).2.2.1
  rw [hgapNext, hgapPred]
  have hdef := predictorCorrectorParameter_deficit_le hA q hq hε hbefore hθ
  rcases le_max_iff.mp hdef with hcap | hroot
  · have h := mul_le_mul_of_nonneg_right hcap q.gap_pos.le
    rw [div_mul_cancel₀ _ q.gap_pos.ne'] at h
    exact h.trans (le_max_left _ _)
  · have h := mul_le_mul_of_nonneg_right hroot q.gap_pos.le
    have he : ρ / ((1 / 4) * μ) * q.gap = (4 * N) * ρ := by
      rw [q.gap_eq_card_mul_pathFollowingMean]
      have hμ : μ ≠ 0 := q.pathFollowingMean_pos.ne'
      change ρ / ((1 / 4) * μ) * (N * μ) = _
      field_simp [hμ]
    change (1 - θ) * q.gap ≤ ρ / ((1 / 4) * μ) * q.gap at h
    rw [he] at h
    exact h.trans (le_max_right _ _)

/-- A uniform quadratic predictor-product bound gives a quadratic next-gap
bound with the positive tolerance retained. -/
theorem predictorCorrectorRun_gap_le_max_sq {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4))
    {C : ℝ} (k : ℕ)
    (hC : let q := predictorCorrectorRun P hA hε q₀ hq₀ k
      predictorCorrectorDirectionProduct q ≤ C * q.gap ^ 2) :
    let q := predictorCorrectorRun P hA hε q₀ hq₀
    (q (k + 1)).gap ≤ max ε (((4 * (Fintype.card n : ℝ)) * C) * (q k).gap ^ 2) := by
  intro q
  have h := (predictorCorrectorRun_succ_iteration P hA hε q₀ hq₀ k).gap_le_max_directionProduct
    hA hε (lemma_4_16 P hA hε q₀ hq₀ k)
  have hprod := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ (4 * (Fintype.card n : ℝ)))
  rw [← mul_assoc] at hprod
  exact h.trans (max_le_max le_rfl hprod)

end Ye
