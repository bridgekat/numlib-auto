/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.ConeExistence

/-!
# Strict feasibility for P* complementarity

A strictly feasible reference point controls both the positive block
pairings and the total radial pairing on the weak radial sublevel.
-/

open Bornology Metric Set
open scoped BigOperators

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E
local notation "D(" K ")" => (feasibleCone K : Set V)

private theorem exists_mul_norm_le_inner_of_mem_interior_dual
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {D : Set W} {g : W} (hg : g ∈ interior (PointedCone.dual (innerₗ W) D : Set W)) :
    ∃ δ > (0 : ℝ), ∀ x ∈ D, δ * ‖x‖ ≤ inner ℝ g x := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hg)
  refine ⟨ε / 2, by positivity, fun x hx => ?_⟩
  by_cases hzero : x = 0
  · simp [hzero]
  have hnorm := norm_pos_iff.mpr hzero
  let t := (ε / 2) / ‖x‖
  have ht : 0 < t := div_pos (by positivity) hnorm
  have htδ : t * ‖x‖ = ε / 2 := div_mul_cancel₀ _ hnorm.ne'
  have hin : g - t • x ∈ ball g ε := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, htδ]
    linarith
  have hd := PointedCone.mem_dual.mp (hball hin) hx
  rw [innerₗ_apply_apply, real_inner_comm (g - t • x) x, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg] at hd
  calc
    ε / 2 * ‖x‖ = t * ‖x‖ ^ 2 := by rw [← htδ]; ring
    _ ≤ inner ℝ g x := hd

/-- A continuous P* field on a closed product cone gives a nonempty compact
solution set when it has a strictly feasible reference point. -/
theorem IsPStarOnWith.compact_nonempty_solutions_of_mem_interior_dual
    {K : ∀ i, PointedCone ℝ (E i)} {F : V → V} {σ : ℝ}
    (hP : IsPStarOnWith F D(K) σ) (hcl : ∀ i, IsClosed (K i : Set (E i)))
    (hF : ContinuousOn F D(K)) {u : V} (hu : u ∈ D(K))
    (hint : F u ∈ interior (PointedCone.dual (innerₗ V) D(K) : Set V)) :
    let S := {x | IsVariationalInequalitySolution F 0 0 D(K) x}
    S.Nonempty ∧ IsCompact S := by
  obtain ⟨δ, hδ, hδD⟩ := exists_mul_norm_le_inner_of_mem_interior_dual hint
  let C := ∑ i, max 0 (inner ℝ (F u i) (u i))
  have hzero : IsVariationalInequalitySolution (fun _ => F u) 0 0 D(K) 0 := by
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨(feasibleCone K).zero_mem, ?_⟩
    intro y hy
    have hd := PointedCone.mem_dual.mp (interior_subset hint) hy
    simpa only [innerₗ_apply_apply, real_inner_comm y, sub_zero] using hd
  have hB : IsBounded (weakRadialSublevel (fun i => (K i : Set (E i))) F u) := by
    refine isBounded_closedBall.subset
      (t := closedBall 0 ((inner ℝ (F u) u + σ * C) / δ)) fun x hx => ?_
    rw [mem_closedBall, dist_zero_right]
    apply (le_div_iff₀ hδ).mpr
    have hnonneg (i : ι) : 0 ≤ inner ℝ (F u i) (x i) := by
      have ht := (isVariationalInequalitySolution_zero_zero_pi_iff.mp hzero i).2 (x i) (hx.1 i)
      simpa only [PiLp.zero_apply, sub_zero] using ht
    have hpair (i : ι) : blockPairing F x u i ≤ inner ℝ (F u i) (u i) := by
      rw [blockPairing, inner_sub_left, inner_sub_right (F u i)]
      linarith only [hx.2 i, hnonneg i]
    have hC : (∑ i, max 0 (blockPairing F x u i)) ≤ C :=
      Finset.sum_le_sum fun i _ => max_le_max_left 0 (hpair i)
    have hs : -σ * C ≤ inner ℝ (F x - F u) (x - u) :=
      (mul_le_mul_of_nonpos_left hC (neg_nonpos.mpr hP.1.le)).trans (hP.2 hx.1 hu)
    have hr : inner ℝ (F x) (x - u) ≤ 0 := by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonpos fun i _ => hx.2 i
    rw [inner_sub_left, inner_sub_right (F u)] at hs
    linarith only [hs, hr, hδD x hx.1]
  exact compact_nonempty_solutions_of_isBounded_weakRadialSublevel hcl
    (fun i => (K i : ConvexCone ℝ (E i)).convex) hF hu hB

end ProductVI
