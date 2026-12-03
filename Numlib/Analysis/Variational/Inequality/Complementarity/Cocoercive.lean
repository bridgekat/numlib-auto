/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Analysis.Variational.Inequality.Coercivity
import Numlib.Analysis.Variational.Inequality.Complementarity

/-!
# Compactness and existence for cocoercive complementarity

An interior-dual field value at an ambient point gives a positive radial lower
bound on the cone up to an additive constant. The constant comes from completing
the square in the cocoercivity estimate.
-/

open Bornology Metric Set

namespace Complementarity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : V → V}

/-- A globally cocoercive field gives a nonempty compact solution set on a closed
convex cone if its value at some ambient point lies in the interior of the dual cone. -/
theorem compact_nonempty_solutions_of_cocoercive_of_mem_interior_dual
    [FiniteDimensional ℝ V] (K : PointedCone ℝ V) (hcl : IsClosed (K : Set V))
    (hF : ContinuousOn F (K : Set V)) (hco : IsCocoerciveOn F univ) {u : V}
    (hu : F u ∈ interior (PointedCone.dual (innerₗ V) (K : Set V) : Set V)) :
    {x | IsSolution (K : Set V) F x}.Nonempty ∧ IsCompact {x | IsSolution (K : Set V) F x} := by
  obtain ⟨c, hc, hcoco⟩ := hco
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hlinear (x : V) (hx : x ∈ K) : δ * ‖x‖ ≤ inner ℝ (F u) x := by
    by_cases hzero : x = 0
    · simp [hzero]
    have hnorm := norm_pos_iff.mpr hzero
    let t := δ / ‖x‖
    have ht : 0 < t := div_pos hδ hnorm
    have htδ : t * ‖x‖ = δ := div_mul_cancel₀ _ hnorm.ne'
    have hin : F u - t • x ∈ ball (F u) ε := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht, htδ]
      dsimp only [δ]
      linarith
    have hd := PointedCone.mem_dual.mp (hball hin) hx
    rw [innerₗ_apply_apply, real_inner_comm (F u - t • x) x, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg] at hd
    calc
      δ * ‖x‖ = t * ‖x‖ ^ 2 := by rw [← htδ]; ring
      _ ≤ inner ℝ (F u) x := hd
  let C := ‖u‖ ^ 2 / (4 * c)
  have hc4 : 0 < 4 * c := by positivity
  have hC : 4 * c * C = ‖u‖ ^ 2 := by
    dsimp only [C]
    exact mul_div_cancel₀ _ hc4.ne'
  have hradial (x : V) :
      inner ℝ (F u) x - C ≤ inner ℝ (F x) x := by
    let D := ‖F x - F u‖
    have hco' : c * D ^ 2 ≤ inner ℝ (F x - F u) (x - u) := hcoco (mem_univ x) (mem_univ u)
    have habs := abs_real_inner_le_norm (F x - F u) u
    have hlow : -(‖u‖ * D) ≤ inner ℝ (F x - F u) u := by
      change |inner ℝ (F x - F u) u| ≤ D * ‖u‖ at habs
      rw [mul_comm D] at habs
      linarith only [habs, neg_abs_le (inner ℝ (F x - F u) u)]
    have hcomplete : 0 ≤ c * D ^ 2 - ‖u‖ * D + C := by
      refine nonneg_of_mul_nonneg_right ?_ hc4
      nlinarith only [sq_nonneg (2 * c * D - ‖u‖), hC]
    rw [inner_sub_right, inner_sub_left] at hco'
    linarith only [hco', hlow, hcomplete]
  have hB : IsBounded {x ∈ (K : Set V) | inner ℝ (F x) (x - (0 : V)) ≤ 0} := by
    apply (isBounded_closedBall (x := (0 : V)) (r := C / δ)).subset
    rintro x ⟨hx, hr⟩
    rw [sub_zero] at hr
    apply mem_closedBall_zero_iff.mpr
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm ‖x‖]
    linarith only [hlinear x hx, hradial x, hr]
  have hK : Convex ℝ (K : Set V) := (K : ConvexCone ℝ V).convex
  have hS := compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
    hcl hK hF K.zero_mem hB
  have heq : {x | IsVariationalInequalitySolution F 0 0 (K : Set V) x} =
      {x | IsSolution (K : Set V) F x} := by
    ext x
    exact isVariationalInequalitySolution_iff (ConvexAnalysis.isCone_coe_pointedCone K) K.zero_mem
  rwa [heq] at hS

end Complementarity
