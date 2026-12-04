/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.PowerMonotonicity
import Numlib.Analysis.Variational.Inequality.Product.NaturalMap

/-!
# Blockwise power growth on products
-/

open Bornology Metric Set
open scoped InnerProductSpace

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "V" => PiLp 2 E

/-- A block lower bound of power greater than one gives a unique solution to a
continuous variational inequality on a nonempty closed convex product. -/
theorem existsUnique_solution_of_blockPower [∀ i, FiniteDimensional ℝ (E i)]
    {K : ∀ i, Set (E i)} {F : V → V} {ξ μ : ℝ}
    (hne : (feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i))
    (hcv : ∀ i, Convex ℝ (K i)) (hF : ContinuousOn F (feasible K))
    (hξ : 1 < ξ) (hμ : 0 < μ)
    (hP : ∀ x ∈ feasible K, ∀ y ∈ feasible K, ∃ i, μ * ‖x - y‖ ^ ξ ≤ blockPairing F x y i) :
    ∃! a, IsVariationalInequalitySolution F 0 0 (feasible K) a := by
  obtain ⟨u, hu⟩ := hne
  have hB : IsBounded (weakRadialSublevel K F u) := by
    refine isBounded_closedBall.subset
      (t := closedBall u ((‖F u‖ / μ) ^ (ξ - 1)⁻¹)) fun x hx => ?_
    rw [mem_closedBall, dist_eq_norm]
    apply Real.le_rpow_div_of_mul_rpow_le_mul (norm_nonneg _) hμ (norm_nonneg _) hξ
    obtain ⟨i, hi⟩ := hP x hx.1 u hu
    rw [blockPairing, inner_sub_left] at hi
    have hc := (real_inner_le_norm (-F u i) ((x - u) i)).trans
      (mul_le_mul (norm_neg (F u i) ▸ PiLp.norm_apply_le (F u) i) (PiLp.norm_apply_le (x - u) i)
        (norm_nonneg _) (norm_nonneg _))
    rw [inner_neg_left] at hc
    exact (hi.trans (sub_le_sub_right (hx.2 i) _)).trans
      (by simpa only [zero_sub, PiLp.sub_apply] using hc)
  have hp : IsPOn F (feasible K) := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := hP x hx y hy
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    exact ⟨i, (mul_pos hμ (Real.rpow_pos_of_pos hpos ξ)).trans_le hi⟩
  obtain ⟨a, ha⟩ := (compact_nonempty_solutions_of_isBounded_weakRadialSublevel
    hcl hcv hF hu hB).1
  exact ⟨a, ha, fun b hb => hp.subsingleton_solutions hb ha⟩

/-- A blockwise power bound at the solution yields a pointwise Hölder estimate
for the natural residual wherever the centered field increment is bounded. -/
theorem norm_sub_le_rpow_naturalMap_of_blockPower [∀ i, CompleteSpace (E i)]
    {K : ∀ i, Set (E i)} {F : V → V} {ξ μ : ℝ}
    (hcl : ∀ i, IsClosed (K i)) (hcv : ∀ i, Convex ℝ (K i))
    {a x : V} (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a)
    (hξ : 1 < ξ) (hμ : 0 < μ)
    (hP : ∃ i, μ * ‖x - a‖ ^ ξ ≤ blockPairing F x a i)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : ‖F x - F a‖ ≤ L * ‖x - a‖) :
    ‖x - a‖ ≤ ((1 + L) / μ) ^ (1 / (ξ - 1)) *
      ‖variationalInequalityNaturalMap (feasible K) F x‖ ^ (1 / (ξ - 1)) := by
  let r := ‖variationalInequalityNaturalMap (feasible K) F x‖
  obtain ⟨i, hi⟩ := hP
  have h : μ * ‖x - a‖ ^ ξ ≤ ((1 + L) * r) * ‖x - a‖ := by
    calc
      _ ≤ (1 + L) * ‖x - a‖ * r :=
        hi.trans (blockPairing_le_naturalMap_of_norm_sub_le hcl hcv ha hL hL₀ i)
      _ = _ := by ring
  have he := Real.le_rpow_div_of_mul_rpow_le_mul (norm_nonneg _) hμ
    (mul_nonneg (by positivity) (norm_nonneg _)) hξ h
  rw [show (1 + L) * r / μ = ((1 + L) / μ) * r by ring,
    Real.mul_rpow (by positivity) (norm_nonneg _), ← one_div] at he
  exact he

end ProductVI
