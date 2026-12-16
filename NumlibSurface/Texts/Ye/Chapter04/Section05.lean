/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.DirectionBounds

/-!
# Ye, Section 4.5: Adaptive path-following algorithms

In the adaptive path-following algorithms of [ye1997interior], the second-order term in the
complementarity equation is the coordinatewise product of the two scaled Newton directions. Its size
governs how far a step can move in a neighborhood of the central path.

## Main results

* Lemma 4.14, `Ye.lemma_4_14`, bounds the coordinatewise product in the Euclidean and
  supremum norms.
* Lemma 4.15, `Ye.lemma_4_15`, bounds the scaled residual for the predictor and centering
  steps.
-/

namespace Ye

/-- **Lemma 4.14** of [ye1997interior]. For an orthogonal decomposition $r=p+q$, the coordinatewise
product $Pq$ has Euclidean norm at most $\sqrt{2}\|r\|_2^2/4$. The $j$th coordinate lies between
$-\|r\|_2^2/4$ and $r_j^2/4$. The negative part and full supremum norms are bounded by
$\|r\|_2^2/4\le n\|r\|_\infty^2/4$, and the positive part supremum norm is bounded by
$\|r\|_\infty^2/4$. -/
theorem lemma_4_14 {ι : Type*} [Fintype ι] (p q r : ι → ℝ)
    (hr : ∀ i, p i + q i = r i) (hortho : ∑ i, p i * q i = 0) :
    ‖WithLp.toLp 2 (fun i => p i * q i)‖ ≤ Real.sqrt 2 / 4 * ‖WithLp.toLp 2 r‖ ^ 2 ∧
      (∀ i, -(‖WithLp.toLp 2 r‖ ^ 2 / 4) ≤ p i * q i ∧ p i * q i ≤ r i ^ 2 / 4) ∧
      ‖fun i => min (p i * q i) 0‖ ≤ ‖WithLp.toLp 2 r‖ ^ 2 / 4 ∧
      ‖WithLp.toLp 2 r‖ ^ 2 / 4 ≤ (Fintype.card ι : ℝ) * ‖r‖ ^ 2 / 4 ∧
      ‖fun i => max (p i * q i) 0‖ ≤ ‖r‖ ^ 2 / 4 ∧
      ‖fun i => p i * q i‖ ≤ ‖WithLp.toLp 2 r‖ ^ 2 / 4 := by
  obtain ⟨hEucl, hcoord⟩ := InteriorPoint.orthogonal_mul_bounds p q r hr hortho
  have hcoordSup (i : ι) : r i ^ 2 ≤ ‖r‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (r i)) (norm_le_pi_norm r i) 2
  have hcoordL2 (i : ι) : r i ^ 2 ≤ ‖WithLp.toLp 2 r‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (r j)) (Finset.mem_univ i)
  refine ⟨hEucl, hcoord, ?_, ?_, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _), neg_le]
    exact le_min (hcoord i).1 (neg_nonpos.mpr (by positivity))
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    calc
      ∑ i, r i ^ 2 ≤ ∑ _ : ι, ‖r‖ ^ 2 := Finset.sum_le_sum (fun i _ => hcoordSup i)
      _ = (Fintype.card ι : ℝ) * ‖r‖ ^ 2 := by simp
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((hcoord i).2.trans (div_le_div_of_nonneg_right (hcoordSup i) (by norm_num)))
      (by positivity)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(hcoord i).1, (hcoord i).2.trans
      (div_le_div_of_nonneg_right (hcoordL2 i) (by norm_num))⟩

/-- The scaled residual of the complementarity equation for centering parameter $\gamma$
and mean product $\mu$ has coordinates $(\gamma\mu-x_i s_i)/\sqrt{x_i s_i}$. -/
noncomputable def scaledDirectionResidual {ι : Type*} (γ μ : ℝ) (x s : ι → ℝ) : ι → ℝ :=
  InteriorPoint.scaledResidual (γ * μ) (fun i => x i * s i)

/-- **Lemma 4.15** of [ye1997interior]. In the predictor case the scaled residual has squared norm
$n\mu$. A Euclidean neighborhood of radius $\eta\mu$ bounds the squared centering residual by
$\eta^2\mu/(1-\eta)$. In a wide neighborhood with $0<\gamma\le 2(1-\eta)$, the squared residual norm
is at most $n\mu$. For the two-sided neighborhood, the coordinate bounds after normalization by
$\sqrt\mu$ imply an infinity norm bound of $(1+\eta)\mu$ for the squared residual. -/
theorem lemma_4_15 {ι : Type*} [Fintype ι] (x s : ι → ℝ) {μ η : ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (hμ : 0 < μ)
    (hmean : ∑ i, x i * s i = (Fintype.card ι : ℝ) * μ) :
    ‖WithLp.toLp 2 (scaledDirectionResidual 0 μ x s)‖ ^ 2 = (Fintype.card ι : ℝ) * μ ∧
    (0 < η → η < 1 → ‖WithLp.toLp 2 (fun i => x i * s i - μ)‖ ≤ η * μ →
      ‖WithLp.toLp 2 (scaledDirectionResidual 1 μ x s)‖ ^ 2 ≤ η ^ 2 * μ / (1 - η)) ∧
    (∀ γ, 0 < η → η < 1 → 0 < γ → γ < 1 → γ ≤ 2 * (1 - η) →
      (∀ i, (1 - η) * μ ≤ x i * s i) →
      ‖WithLp.toLp 2 (scaledDirectionResidual γ μ x s)‖ ^ 2 ≤ (Fintype.card ι : ℝ) * μ ∧
      ((∀ i, x i * s i ≤ (1 + η) * μ) →
        (∀ i, -Real.sqrt (1 + η) ≤ scaledDirectionResidual γ μ x s i / Real.sqrt μ ∧
          scaledDirectionResidual γ μ x s i / Real.sqrt μ ≤ Real.sqrt (1 - η)) ∧
        ‖scaledDirectionResidual γ μ x s‖ ^ 2 ≤ (1 + η) * μ)) := by
  have hv (i : ι) := mul_pos (hx i) (hs i)
  refine ⟨?_, ?_, ?_⟩
  · rw [scaledDirectionResidual, zero_mul,
      InteriorPoint.scaledResidual_norm_sq _ _ (fun i => (hv i).le), ← hmean]
    exact Finset.sum_congr rfl fun i _ => by
      rw [zero_sub, neg_sq, pow_two, mul_div_cancel_right₀ _ (hv i).ne']
  · intro hη hη₁ hn
    simpa only [scaledDirectionResidual, one_mul] using
      InteriorPoint.scaledResidual_narrow (fun i => x i * s i) hη hη₁ hμ hv hn
  · intro γ hη hη₁ hγ _ hγ₁ hvl
    have hwide := InteriorPoint.scaledResidual_wide (fun i => x i * s i) hγ.le hγ₁ hμ hv hvl
    refine ⟨hwide.trans hmean.le, fun hvu => ?_⟩
    have hcoord (i : ι) :=
      InteriorPoint.scaledResidual_coordinate hη₁ hγ.le hγ₁ hμ (hv i) (hvl i) (hvu i)
    refine ⟨hcoord, ?_⟩
    have hb : 0 ≤ (1 + η) * μ := by positivity
    have hsup : ‖scaledDirectionResidual γ μ x s‖ ≤ Real.sqrt ((1 + η) * μ) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      rw [Real.norm_eq_abs, Real.sqrt_mul (by positivity), abs_le]
      have hroot := Real.sqrt_pos.2 hμ
      change -(Real.sqrt (1 + η) * Real.sqrt μ) ≤ (γ * μ - x i * s i) / Real.sqrt (x i * s i) ∧
        (γ * μ - x i * s i) / Real.sqrt (x i * s i) ≤ Real.sqrt (1 + η) * Real.sqrt μ
      exact ⟨by simpa only [neg_mul] using (le_div_iff₀ hroot).1 (hcoord i).1,
        ((div_le_iff₀ hroot).1 (hcoord i).2).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hroot.le)⟩
    simpa only [Real.sq_sqrt hb] using pow_le_pow_left₀ (norm_nonneg _) hsup 2

end Ye
