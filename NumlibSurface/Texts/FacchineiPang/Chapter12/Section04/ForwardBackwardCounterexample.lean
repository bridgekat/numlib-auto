/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section04.ForwardBackward

/-!
# Summable forward–backward errors need not give a geometric rate
-/

open ConvexAnalysis Filter Metric Set
open scoped InnerProductSpace Topology

namespace FacchineiPang.Chapter12

private def identityGraph : SetRel ℝ ℝ := {p | p.2 = p.1}

private theorem identityGraph_strong : IsStronglyMonotoneRelWith identityGraph 1 := by
  intro p hp q hq
  change p.2 = p.1 at hp
  change q.2 = q.1 at hq
  rw [hp, hq, real_inner_self_eq_norm_sq, one_mul]

private theorem identityGraph_maximal : IsMaximalMonotoneRel (innerₗ ℝ) identityGraph := by
  refine (identityGraph_strong.isMonotoneRel zero_le_one).isMaximalMonotoneRel_of_surjOn one_pos ?_
  intro z _
  refine ⟨(z / 2, z / 2), rfl, ?_⟩
  simp only [one_smul]
  ring

private noncomputable def slowRun (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ 2

private theorem slowRun_pos (k : ℕ) : 0 < slowRun k := by
  unfold slowRun
  positivity

private theorem slowRun_summable : Summable slowRun := by
  change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
  simpa only [Real.rpow_two, sq_abs] using
    (Real.summable_one_div_nat_add_rpow (1 : ℝ) 2).mpr (by norm_num)

private theorem slowRun_not_rlinear : ¬ IsRLinearConvergence slowRun (0 : ℝ) := by
  rintro ⟨C, hC, q, hq, hbound⟩
  have hqabs : |q| < 1 := (abs_of_pos hq.1).symm ▸ hq.2
  have hbase := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hqabs).const_mul (9 : ℝ)
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 2) ^ 2 * q ^ k) atTop (𝓝 0) := by
    have hbase' : Tendsto (fun k : ℕ => 9 * ((k : ℝ) ^ 2 * q ^ k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hbase
    have hnonneg : ∀ᶠ k : ℕ in atTop, 0 ≤ ((k : ℝ) + 2) ^ 2 * q ^ k :=
      Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg hq.1.le _)
    refine squeeze_zero' hnonneg ?_ hbase'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hs : ((k : ℝ) + 2) ^ 2 ≤ (3 * k) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg hq.1.le k)]
  have hlim' : Tendsto (fun k : ℕ => C * (((k : ℝ) + 2) ^ 2 * q ^ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  have hge : ∀ᶠ k : ℕ in atTop, 1 ≤ C * (((k : ℝ) + 2) ^ 2 * q ^ k) := by
    filter_upwards [hbound] with k hk
    rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (slowRun_pos (k + 1)).le] at hk
    change 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ C * q ^ k at hk
    have hp : 0 < ((k : ℝ) + 2) ^ 2 := by positivity
    have he : ((k + 1 : ℕ) : ℝ) + 1 = k + 2 := by push_cast; ring
    rw [he, div_le_iff₀ hp] at hk
    linarith only [hk, show C * q ^ k * ((k : ℝ) + 2) ^ 2 = C * (((k : ℝ) + 2) ^ 2 * q ^ k) by ring]
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (ge_of_tendsto hlim' hge)

/-- The inexact setting of Corollary 12.4.8 of [facchinei2003finite] admits
a strongly monotone backward graph, a zero forward map, and summable errors
with no R-linear rate to the unique zero. -/
theorem not_isRLinear_forwardBackward_summableError_counterexample :
    ∃ (A : SetRel ℝ ℝ) (x ε : ℕ → ℝ),
      IsMaximalMonotoneRel (innerₗ ℝ) A ∧ IsStronglyMonotoneRelWith A 1 ∧
      Prod.fst '' (A : Set (ℝ × ℝ)) = univ ∧
      {a | (a, 0) ∈ addOperatorRel A (0 : ℝ → ℝ)} = {0} ∧
      Summable ε ∧ IsInexactForwardBackwardRun A 0 1 ε x (fun k => x k / 2) ∧
      ¬ IsRLinearConvergence x 0 := by
  let ε (k : ℕ) := slowRun (k + 1) + slowRun k
  have hε : Summable ε := ((summable_nat_add_iff 1).mpr slowRun_summable).add slowRun_summable
  refine ⟨identityGraph, slowRun, ε, identityGraph_maximal, identityGraph_strong,
    ?_, ?_, hε, ?_, slowRun_not_rlinear⟩
  · exact eq_univ_of_forall fun x => ⟨(x, x), rfl, rfl⟩
  · ext x
    simp [identityGraph, eq_comm]
  · refine ⟨fun k => ⟨(slowRun k, slowRun k), rfl, rfl⟩, fun k => ?_, fun k => ?_⟩
    · refine ⟨slowRun k / 2, rfl, ?_⟩
      change slowRun k - 1 • (0 : ℝ) = slowRun k / 2 + 1 • (slowRun k / 2)
      simp only [smul_zero, sub_zero, one_smul]
      ring
    · refine (norm_sub_le _ _).trans ?_
      change ‖slowRun (k + 1)‖ + ‖slowRun k / 2‖ ≤ slowRun (k + 1) + slowRun k
      rw [Real.norm_of_nonneg (slowRun_pos _).le,
        Real.norm_of_nonneg (div_nonneg (slowRun_pos _).le (by norm_num))]
      linarith only [(slowRun_pos k).le]

end FacchineiPang.Chapter12
