/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Numlib.Analysis.Variational.Inequality.Gap.DGapResidual
import Numlib.Analysis.Variational.Inequality.Product.PFunctions

/-!
# Global scaled natural residual bounds on product sets
-/

open Metric Set

namespace DGap

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]
  {K : ∀ i, Set (E i)} {F : PiLp 2 E → PiLp 2 E} {x₀ : PiLp 2 E} {b : ℝ}

local notation "V" => PiLp 2 E
local notation "P" => ProductVI.feasible K

/-- A uniform P block pairing and a field growth estimate from a reference
solution give a pointwise scaled natural residual bound. -/
theorem norm_sub_le_mul_residualNorm_of_pointwise_growth
    (hcl : ∀ i, IsClosed (K i)) (hcv : ∀ i, Convex ℝ (K i)) (hb : 0 < b)
    (hx₀ : IsVariationalInequalitySolution F 0 0 P x₀) (x : V)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (hP : ∃ i, μ * ‖x - x₀‖ ^ 2 ≤ ProductVI.blockPairing F x x₀ i)
    (hGrowth : ‖F x - F x₀‖ ≤ L * ‖x - x₀‖) :
    ‖x - x₀‖ ≤ (b + L) / μ * residualNorm P F b x := by
  let hne : (ProductVI.feasible K).Nonempty :=
    ⟨x₀, (isVariationalInequalitySolution_zero_zero_iff.mp hx₀).1⟩
  let hKcl := ProductVI.isClosed_feasible hcl
  let hKcv := ProductVI.convex_feasible hcv
  let y := point hne hKcl hKcv isSymmetricCoercive_id.isCoercive hb F x
  let r := x - y
  let u := x - x₀
  let g := F x - F x₀
  have hR : residualNorm P F b x = ‖r‖ := residualNorm_eq_norm_sub_point hne hKcl hKcv hb F x
  obtain ⟨i, hi⟩ := hP
  have hpoint : IsVariationalInequalitySolution (fun z => F x + b • (z - x)) 0 0 P y :=
    isVariationalInequalitySolution_zero_zero_iff.mpr (point_spec hne hKcl hKcv
      isSymmetricCoercive_id.isCoercive hb F x)
  have hyi := isVariationalInequalitySolution_zero_zero_pi_iff.mp hpoint i
  have hxi := isVariationalInequalitySolution_zero_zero_pi_iff.mp hx₀ i
  have htest := hyi.2 (x₀ i) hxi.1
  have hbase := hxi.2 (y i) hyi.1
  have he : y i - x₀ i = u i - r i := by simp only [u, r, PiLp.sub_apply]; abel
  have hr : y i - x i = -r i := by simp [r, PiLp.sub_apply, neg_sub]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] at htest
  rw [hr, smul_neg, ← sub_eq_add_neg, ← neg_sub (y i) (x₀ i), he, inner_neg_right, neg_nonneg,
    inner_sub_left, real_inner_smul_left] at htest
  rw [he] at hbase
  have hPair : inner ℝ (g i) (u i) ≤ inner ℝ (g i) (r i) + b * inner ℝ (r i) (u i) := by
    change inner ℝ (F x i - F x₀ i) (u i) ≤
      inner ℝ (F x i - F x₀ i) (r i) + b * inner ℝ (r i) (u i)
    rw [inner_sub_left, inner_sub_left]
    rw [inner_sub_right (F x i) (u i) (r i), inner_sub_right (r i) (u i) (r i),
      real_inner_self_eq_norm_sq] at htest
    rw [inner_sub_right (F x₀ i) (u i) (r i)] at hbase
    linarith only [htest, hbase, mul_nonneg hb.le (sq_nonneg ‖r i‖)]
  have hg : inner ℝ (g i) (r i) ≤ (L * ‖u‖) * ‖r‖ :=
    (real_inner_le_norm _ _).trans <| mul_le_mul
      ((PiLp.norm_apply_le g i).trans hGrowth) (PiLp.norm_apply_le r i)
      (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))
  have hu : inner ℝ (r i) (u i) ≤ ‖r‖ * ‖u‖ :=
    (real_inner_le_norm _ _).trans <| mul_le_mul
      (PiLp.norm_apply_le r i) (PiLp.norm_apply_le u i) (norm_nonneg _) (norm_nonneg _)
  change μ * ‖u‖ ^ 2 ≤ inner ℝ (g i) (u i) at hi
  have hall : μ * ‖u‖ ^ 2 ≤ (b + L) * ‖r‖ * ‖u‖ := by
    nlinarith only [hi, hPair, hg, mul_le_mul_of_nonneg_left hu hb.le]
  have hc : 0 ≤ (b + L) / μ := div_nonneg (add_nonneg hb.le hL) hμ.le
  change ‖u‖ ≤ (b + L) / μ * residualNorm P F b x
  rw [hR]
  rcases (norm_nonneg u).eq_or_lt with he0 | hpos
  · rw [← he0]
    exact mul_nonneg hc (norm_nonneg _)
  · rw [pow_two, ← mul_assoc] at hall
    have hh := le_of_mul_le_mul_right hall hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ, mul_comm]
    exact hh

/-- Either a global field growth bound at the solution or compactness with local
Lipschitz continuity yields a global natural residual error bound for the product VI. -/
theorem exists_norm_sub_le_mul_residualNorm_of_uniformlyP
    (hcl : ∀ i, IsClosed (K i)) (hcv : ∀ i, Convex ℝ (K i)) (hb : 0 < b)
    (hx₀ : IsVariationalInequalitySolution F 0 0 P x₀) (hF : ProductVI.IsUniformlyPOn F univ)
    (h : (∃ L ≥ 0, ∀ x : V, ‖F x - F x₀‖ ≤ L * ‖x - x₀‖) ∨
      (IsCompact P ∧ LocallyLipschitzOn univ F)) :
    ∃ η > (0 : ℝ), ∀ x : V, ‖x - x₀‖ ≤ η * residualNorm P F b x := by
  obtain ⟨μ, hμ, hP⟩ := hF
  have hPoint (L : ℝ) (hL : 0 ≤ L) (x : V) (hx : ‖F x - F x₀‖ ≤ L * ‖x - x₀‖) :=
    norm_sub_le_mul_residualNorm_of_pointwise_growth hcl hcv hb hx₀ x hμ hL
      (hP (mem_univ x) (mem_univ x₀)) hx
  rcases h with ⟨L, hL, hLip⟩ | ⟨hK, hF⟩
  · exact ⟨(b + L) / μ, div_pos (add_pos_of_pos_of_nonneg hb hL) hμ, fun x =>
      hPoint L hL x (hLip x)⟩
  · let _ := FiniteDimensional.proper ℝ V
    let hne : Set.Nonempty P := ⟨x₀, (isVariationalInequalitySolution_zero_zero_iff.mp hx₀).1⟩
    let hKcl := ProductVI.isClosed_feasible hcl
    let hKcv := ProductVI.convex_feasible hcv
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun y => y - x₀)
      (continuous_id.sub continuous_const).continuousOn
    let R := 2 * max M 0 + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    obtain ⟨L, hL⟩ := (hF.mono (subset_univ (closedBall x₀ R))).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall x₀ R)
    let η := max 2 ((b + L) / μ)
    refine ⟨η, zero_lt_two.trans_le (le_max_left _ _), fun x => ?_⟩
    by_cases hnear : x ∈ closedBall x₀ R
    · have hLip := hL.dist_le_mul x hnear x₀ (mem_closedBall_self hR)
      rw [dist_eq_norm, dist_eq_norm] at hLip
      exact (hPoint L L.coe_nonneg x hLip).trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (norm_nonneg _))
    · let y := point hne hKcl hKcv isSymmetricCoercive_id.isCoercive hb F x
      have hy : y ∈ P := (point_spec hne hKcl hKcv isSymmetricCoercive_id.isCoercive hb F x).1
      have hdist : ‖x - x₀‖ ≤ residualNorm P F b x + M := by
        rw [residualNorm_eq_norm_sub_point hne hKcl hKcv hb]
        calc
          _ = ‖(x - y) + (y - x₀)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (hM y hy))
      have hfar : R < ‖x - x₀‖ := by
        by_contra! hh
        exact hnear (mem_closedBall.mpr (by rwa [dist_eq_norm]))
      have htwo : ‖x - x₀‖ ≤ 2 * residualNorm P F b x := by
        dsimp only [R] at hfar
        linarith only [hfar, hdist, le_max_left M (0 : ℝ)]
      exact htwo.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end DGap
