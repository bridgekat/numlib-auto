/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Numlib.Analysis.Analytic.PowerComparison
import Numlib.Analysis.Calculus.FiniteSelection

/-!
# Compact power comparison for finite analytic selections on the line
-/

open Bornology Metric Set
open scoped NNReal

namespace RealAnalyticGeometry

/-- A continuous finite selection of analytic functions admits the same
compact power comparison as its pieces. The upper comparator is Lipschitz. -/
theorem exists_compact_power_comparison_of_analytic_finiteSelection_real
    {ι : Type*} [Finite ι] {S : Set ℝ} {f g : ℝ → ℝ} {pieces : ι → ℝ → ℝ} {K : ℝ≥0}
    (hS : IsCompact S) (hf : IsFiniteSelectionOn f pieces S)
    (hp : ∀ i, AnalyticOnNhd ℝ (pieces i) S) (hg : LipschitzOnWith K g S)
    (hzero : ∀ x ∈ S, f x = 0 → g x = 0) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ S, ρ * |g x| ^ N ≤ |f x| := by
  classical
  let := Fintype.ofFinite ι
  let D (i : ι) := S ∩ (fun x ↦ f x - pieces i x) ⁻¹' ({0} : Set ℝ)
  have hD (i : ι) : IsCompact (D i) := hS.of_isClosed_subset
    ((hf.1.sub (hp i).continuousOn).preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton)
    inter_subset_left
  have he (i : ι) {x : ℝ} (hx : x ∈ D i) : f x = pieces i x := sub_eq_zero.mp hx.2
  have hbound (i : ι) : ∃ c > (0 : ℝ), ∃ n : ℕ, ∀ x ∈ D i, c * |g x| ^ n ≤ |f x| := by
    obtain ⟨c, hc, n, _, hb⟩ :=
      exists_compact_power_comparison_of_analyticOnNhd_real_of_lipschitzOnWith
        (hD i) ((hp i).mono inter_subset_left) (hg.mono inter_subset_left) fun x hx hz ↦
          hzero x hx.1 ((he i hx).trans hz)
    exact ⟨c, hc, n, fun x hx ↦ (hb x hx).trans_eq (congrArg abs (he i hx).symm)⟩
  choose c hc n hb using hbound
  obtain ⟨B, hB, hBb⟩ :=
    (hS.image_of_continuousOn hg.continuousOn).isBounded.subset_ball_lt 0 (0 : ℝ)
  let N := max 1 (Finset.univ.sup n)
  have hN (i : ι) : n i ≤ N := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  let C (i : ι) := c i / B ^ (N - n i)
  have hCpos : ∀ r ∈ range C, 0 < r := by
    rintro _ ⟨i, rfl⟩
    exact div_pos (hc i) (pow_pos hB _)
  obtain ⟨ρ, hρ, hC⟩ := (Set.finite_range C).isCompact.exists_forall_le' continuousOn_id hCpos
  refine ⟨ρ, hρ, N, Nat.one_pos.trans_le (le_max_left _ _), fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hf.2 x hx
  have hiD : x ∈ D i := ⟨hx, sub_eq_zero.mpr hi⟩
  have hxB : |g x| ≤ B := by
    have hh := hBb (mem_image_of_mem g hx)
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact hh.le
  calc
    ρ * |g x| ^ N ≤ C i * |g x| ^ N :=
      mul_le_mul_of_nonneg_right (hC _ (mem_range_self i)) (pow_nonneg (abs_nonneg _) _)
    _ = (c i * |g x| ^ n i) * (|g x| ^ (N - n i) / B ^ (N - n i)) := by
      have hpow := pow_add |g x| (n i) (N - n i)
      rw [Nat.add_sub_of_le (hN i)] at hpow
      change c i / B ^ (N - n i) * |g x| ^ N = _
      rw [hpow]
      ring
    _ ≤ c i * |g x| ^ n i := mul_le_of_le_one_right
      (mul_nonneg (hc i).le (pow_nonneg (abs_nonneg _) _))
      ((div_le_one (pow_pos hB _)).mpr (pow_le_pow_left₀ (abs_nonneg _) hxB _))
    _ ≤ |f x| := hb i x hiD

/-- On a compact real domain a finite analytic residual controls a power
of the distance to any set containing the residual's zeros there. -/
theorem exists_compact_distance_power_comparison_of_analytic_finiteSelection_real
    {ι : Type*} [Finite ι] {T S : Set ℝ} {r : ℝ → ℝ} {pieces : ι → ℝ → ℝ}
    (hT : IsCompact T) (hr : IsFiniteSelectionOn r pieces T)
    (hp : ∀ i, AnalyticOnNhd ℝ (pieces i) T) (hnonneg : ∀ x ∈ T, 0 ≤ r x)
    (hzero : ∀ x ∈ T, r x = 0 → x ∈ S) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ T, ρ * infDist x S ^ N ≤ r x := by
  obtain ⟨ρ, hρ, N, hN, hbound⟩ := exists_compact_power_comparison_of_analytic_finiteSelection_real
    hT hr hp (lipschitz_infDist_pt S).lipschitzOnWith
    (fun x hx hz ↦ infDist_zero_of_mem (hzero x hx hz))
  exact ⟨ρ, hρ, N, hN, fun x hx ↦ by
    simpa only [abs_of_nonneg infDist_nonneg, abs_of_nonneg (hnonneg x hx)] using hbound x hx⟩

end RealAnalyticGeometry
