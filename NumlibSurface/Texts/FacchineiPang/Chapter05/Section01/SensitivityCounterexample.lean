/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section01.Sensitivity

/-!
# Escaping solutions outside a bounded localization

The unique zero of $t/(1+t^2)$ has a positive derivative. On the whole line arbitrarily
small constant shifts create zeros far from the original zero. This is why the proofs
of Proposition 5.1.2 and Lemma 5.1.7 of [facchinei2003finite] use a bounded neighborhood.
-/

open Filter Metric Set
open scoped Topology

namespace FacchineiPang.Chapter05

/-- Without boundedness of the localization, the claims of Proposition 5.1.2 and Lemma
5.1.7 fail. On the real line the field $F(t)=t/(1+t^2)$ has the unique zero $0$ and has
Bouligand derivative the identity there. Shifting it by $q_k=-F(k+1)$ gives solutions
$z_k=k+1$, which escape while the fields converge uniformly. The ratio of displacement
to perturbation admits no uniform bound. -/
theorem proposition_5_1_2_lemma_5_1_7_unbounded_counterexample :
    let F : ℝ → ℝ := fun t ↦ t / (1 + t ^ 2)
    let z : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let q : ℕ → ℝ := fun k ↦ -F (z k)
    let G : ℕ → ℝ → ℝ := fun k t ↦ q k + F t
    Continuous F ∧ HasBouligandDerivativeAt F id 0 ∧
      (∀ v : ℝ, v ≠ 0 → 0 < inner ℝ v v) ∧
      (∀ t, IsVariationalInequalitySolution F 0 0 univ t ↔ t = 0) ∧
      (∀ k, Continuous (G k)) ∧ TendstoUniformlyOn G F atTop univ ∧
      (∀ k, IsVariationalInequalitySolution (G k) 0 0 univ (z k)) ∧
      ¬ Tendsto z atTop (𝓝 0) ∧
      ∀ c > 0, ∃ k, c * ‖q k‖ < ‖z k‖ := by
  dsimp only
  let F : ℝ → ℝ := fun t ↦ t / (1 + t ^ 2)
  let z : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let q : ℕ → ℝ := fun k ↦ -F (z k)
  let G : ℕ → ℝ → ℝ := fun k t ↦ q k + F t
  change Continuous F ∧ HasBouligandDerivativeAt F id 0 ∧
    (∀ v : ℝ, v ≠ 0 → 0 < inner ℝ v v) ∧
    (∀ t, IsVariationalInequalitySolution F 0 0 univ t ↔ t = 0) ∧
    (∀ k, Continuous (G k)) ∧ TendstoUniformlyOn G F atTop univ ∧
    (∀ k, IsVariationalInequalitySolution (G k) 0 0 univ (z k)) ∧
    ¬ Tendsto z atTop (𝓝 0) ∧ ∀ c > 0, ∃ k, c * ‖q k‖ < ‖z k‖
  have hden (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
  have hF : Continuous F := continuous_id.div (continuous_const.add (continuous_id.pow 2))
    (fun t ↦ (hden t).ne')
  have hstrict : HasStrictDerivAt F 1 0 := by
    have hconst : HasStrictDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasStrictDerivAt_const 0 1
    have hd := (hasStrictDerivAt_id (0 : ℝ)).fun_div (hconst.add (hasStrictDerivAt_pow 2 0))
      (hden 0).ne'
    simpa [F] using hd
  have hlin : HasStrictFDerivAt F (ContinuousLinearMap.id ℝ ℝ) 0 := by
    rwa [hasStrictFDerivAt_iff_hasStrictDerivAt, ContinuousLinearMap.id_apply]
  have hzpos (k : ℕ) : 0 < z k := by dsimp [z]; positivity
  have hqle (k : ℕ) : ‖q k‖ ≤ 1 / z k := by
    have hp : 0 ≤ F (z k) := div_nonneg (hzpos k).le (hden _).le
    rw [Real.norm_eq_abs, show q k = -F (z k) from rfl, abs_neg, abs_of_nonneg hp]
    change z k / (1 + z k ^ 2) ≤ 1 / z k
    exact (div_le_div_iff₀ (hden _) (hzpos k)).2 (by nlinarith)
  have hq0 : Tendsto q atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hqle ?_)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hF, hlin.hasStrongBouligandDerivativeAt.1, fun v hv ↦ ?_, fun t ↦ ?_,
    fun _ ↦ continuous_const.add hF, ?_, fun k ↦ ?_, ?_, ?_⟩
  · rw [Real.inner_apply]
    exact mul_self_pos.mpr hv
  · rw [isVariationalInequalitySolution_zero_zero_univ_iff]
    change t / (1 + t ^ 2) = 0 ↔ t = 0
    refine ⟨fun h ↦ (div_eq_zero_iff.mp h).resolve_right (hden t).ne', ?_⟩
    rintro rfl
    exact zero_div _
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hq0 ε hε] with k hk t _
    rw [dist_eq_norm, show F t - G k t = -q k by dsimp only [G]; abel, norm_neg]
    rwa [dist_zero_right] at hk
  · rw [isVariationalInequalitySolution_zero_zero_univ_iff]
    exact neg_add_cancel _
  · intro h
    have hsmall := Metric.tendsto_nhds.1 h 1 zero_lt_one
    obtain ⟨k, hk⟩ := hsmall.exists
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (hzpos k)] at hk
    exact (le_add_of_nonneg_left (Nat.cast_nonneg k)).not_gt hk
  · intro c hc
    obtain ⟨k, hk⟩ := exists_nat_gt (max c 1)
    have hkc : c ≤ z k := by dsimp [z]; linarith [le_max_left c (1 : ℝ)]
    have hk1 : 1 < z k := by dsimp [z]; linarith [le_max_right c (1 : ℝ)]
    refine ⟨k, (mul_le_mul_of_nonneg_left (hqle k) hc.le).trans_lt ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos (hzpos k), ← mul_div_assoc, mul_one]
    exact ((div_le_one₀ (hzpos k)).2 hkc).trans_lt hk1

end FacchineiPang.Chapter05
