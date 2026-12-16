/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# The identity-regularization alternative for complementarity

For a closed convex cone, solve the VI on a ball truncation. The cone projection
either lies in that ball, giving a solution of the original problem, or its
radial truncation gives a solution of a positively regularized problem. The
latter has norm exactly the chosen radius. A bound on the natural residual
then gives compact solvability under radial copositivity and norm coercivity.
-/

open Bornology Filter Metric Set

namespace Complementarity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : V → V}

private theorem isSolution_or_regularized_of_truncated [CompleteSpace V] (K : PointedCone ℝ V)
    (hcl : IsClosed (K : Set V)) {r : ℝ} (hr : 0 < r) {x : V}
    (hx : IsVariationalInequalitySolution F 0 0 ((K : Set V) ∩ closedBall 0 r) x) :
    IsSolution (K : Set V) F x ∨
      ‖x‖ = r ∧ ∃ t > (0 : ℝ), IsSolution (K : Set V) (fun y => F y + t • y) x := by
  let D := (K : Set V) ∩ closedBall 0 r
  have hK : Convex ℝ (K : Set V) := (K : ConvexCone ℝ V).convex
  have hne : (K : Set V).Nonempty := ⟨0, K.zero_mem⟩
  have hD : Convex ℝ D := hK.inter (convex_closedBall 0 r)
  have hDcl : IsClosed D := hcl.inter isClosed_closedBall
  have hDne : D.Nonempty := ⟨0, K.zero_mem, mem_closedBall_self hr.le⟩
  have hcp {G : V → V} {y : V} : IsVariationalInequalitySolution G 0 0 (K : Set V) y ↔
      IsSolution (K : Set V) G y :=
    isVariationalInequalitySolution_iff (ConvexAnalysis.isCone_coe_pointedCone K) K.zero_mem
  let p := x - F x
  let z := bestApprox (K : Set V) p
  have hxP : bestApprox D p = x := by
    have hxVI := isVariationalInequalitySolution_zero_zero_iff.mp hx
    refine (bestApprox_eq_iff hDne hDcl hD).mpr ⟨hxVI.1, fun y hy => ?_⟩
    rw [show p - x = -F x by dsimp only [p]; abel, inner_neg_left, neg_nonpos]
    exact hxVI.2 y hy
  have hzP : z ∈ (K : Set V) ∧ ∀ y ∈ (K : Set V), inner ℝ (p - z) (y - z) ≤ 0 :=
    (bestApprox_eq_iff hne hcl hK).mp rfl
  by_cases hz : ‖z‖ ≤ r
  · have hzD : z ∈ D := ⟨hzP.1, mem_closedBall_zero_iff.mpr hz⟩
    have hz' : bestApprox D p = z :=
      (bestApprox_eq_iff hDne hDcl hD).mpr ⟨hzD, fun y hy => hzP.2 y hy.1⟩
    have hxz : x = z := hxP.symm.trans hz'
    refine Or.inl (hcp.mp (isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hxz ▸ hzP.1, ?_⟩))
    intro y hy
    have hy' := hzP.2 y hy
    rw [← hxz, show p - x = -F x by dsimp only [p]; abel,
      inner_neg_left, neg_nonpos] at hy'
    exact hy'
  · have hzr : r < ‖z‖ := lt_of_not_ge hz
    have hzpos := hr.trans hzr
    let s := r / ‖z‖
    have hsp : 0 < s := div_pos hr hzpos
    have hslt : s < 1 := (div_lt_one hzpos).mpr hzr
    have hsmul : s * ‖z‖ = r := div_mul_cancel₀ _ hzpos.ne'
    let u := s • z
    have hueq : u = s • z := rfl
    have hunorm : ‖u‖ = r := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsp, hsmul]
    have huK : u ∈ K := K.smul_mem hsp.le hzP.1
    have huD : u ∈ D := ⟨huK, mem_closedBall_zero_iff.mpr hunorm.le⟩
    have hzcp : IsSolution (K : Set V) (fun y => y - p) z := by
      refine hcp.mp (isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hzP.1, fun y hy => ?_⟩)
      rw [← neg_sub p z, inner_neg_left, neg_nonneg]
      exact hzP.2 y hy
    obtain ⟨_, hzdual, hzortho⟩ := isSolution_iff.mp hzcp
    change z - p ∈ PointedCone.dual (innerₗ V) (K : Set V) at hzdual
    change inner ℝ z (z - p) = 0 at hzortho
    have huP : bestApprox D p = u := by
      refine (bestApprox_eq_iff hDne hDcl hD).mpr ⟨huD, fun y hy => ?_⟩
      rw [show p - u = -((z - p) + (s - 1) • z) by
        rw [sub_smul, one_smul]; dsimp only [u]; abel, inner_neg_left, neg_nonpos,
        inner_add_left, real_inner_smul_left]
      have hbase : 0 ≤ inner ℝ (z - p) (y - u) := by
        have hy' := PointedCone.mem_dual.mp hzdual hy.1
        rw [innerₗ_apply_apply, real_inner_comm (z - p) y] at hy'
        rw [inner_sub_right, hueq, real_inner_smul_right, real_inner_comm z (z - p),
          hzortho, mul_zero, sub_zero]
        exact hy'
      have hdir : inner ℝ z (y - u) ≤ 0 := by
        rw [inner_sub_right, hueq, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonpos]
        have hy_norm := mem_closedBall_zero_iff.mp hy.2
        calc
          inner ℝ z y ≤ ‖z‖ * ‖y‖ := real_inner_le_norm z y
          _ ≤ ‖z‖ * r := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg z)
          _ = s * ‖z‖ ^ 2 := by rw [← hsmul]; ring
      exact add_nonneg hbase (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hslt.le) hdir)
    have hxu : x = u := hxP.symm.trans huP
    let t := ‖z‖ / r - 1
    have htp : 0 < t := sub_pos.mpr ((one_lt_div hr).mpr hzr)
    have hpz : (t + 1) • x = z := by
      rw [hxu, show t + 1 = ‖z‖ / r by dsimp only [t]; ring, hueq, smul_smul]
      have hratio : (‖z‖ / r) * s = 1 := by dsimp only [s]; field_simp
      rw [hratio, one_smul]
    have hpF : F x + t • x = z - p := by
      rw [← hpz, add_smul, one_smul]
      dsimp only [p]
      abel
    refine Or.inr ⟨hxu ▸ hunorm, t, htp, isSolution_iff.mpr ?_⟩
    refine ⟨hxu ▸ huK, ?_, ?_⟩
    · rwa [hpF]
    · rw [hpF, hxu, hueq, real_inner_smul_left, hzortho, mul_zero]

/-- For every positive radius, a continuous conic complementarity problem has a solution
or some positive identity regularization has a solution of exactly that norm. -/
theorem exists_isSolution_or_exists_regularized_norm_eq [FiniteDimensional ℝ V]
    (K : PointedCone ℝ V) (hcl : IsClosed (K : Set V)) (hF : ContinuousOn F (K : Set V))
    {r : ℝ} (hr : 0 < r) :
    (∃ x, IsSolution (K : Set V) F x) ∨
      ∃ x, ‖x‖ = r ∧ ∃ t > (0 : ℝ), IsSolution (K : Set V) (fun y => F y + t • y) x := by
  have := FiniteDimensional.completeSpace ℝ V
  let D := (K : Set V) ∩ closedBall 0 r
  have hK : Convex ℝ (K : Set V) := (K : ConvexCone ℝ V).convex
  have hDv : Convex ℝ D := hK.inter (convex_closedBall 0 r)
  have hDc : IsCompact D := (isCompact_closedBall 0 r).inter_left hcl
  have hDne : D.Nonempty := ⟨0, K.zero_mem, mem_closedBall_self hr.le⟩
  obtain ⟨x, hx⟩ :=
    (compact_nonempty_setOf_isVariationalInequalitySolution hDne hDc hDv
      (hF.mono inter_subset_left)).1
  exact (isSolution_or_regularized_of_truncated K hcl hr hx).imp (fun h => ⟨x, h⟩)
    (fun h => ⟨x, h⟩)

/-- A continuous cone complementarity problem is solvable or its positive identity
regularizations have solutions at a sequence of norms tending to infinity. -/
theorem exists_isSolution_or_regularized_sequence [FiniteDimensional ℝ V] (K : PointedCone ℝ V)
    (hcl : IsClosed (K : Set V)) (hF : ContinuousOn F (K : Set V)) :
    (∃ x, IsSolution (K : Set V) F x) ∨
      ∃ (x : ℕ → V) (t : ℕ → ℝ), Tendsto (fun n => ‖x n‖) atTop atTop ∧
        ∀ n, 0 < t n ∧ IsSolution (K : Set V) (fun y => F y + t n • y) (x n) := by
  classical
  by_cases h : ∃ x, IsSolution (K : Set V) F x
  · exact Or.inl h
  · have h' (n : ℕ) : ∃ x, ∃ t > (0 : ℝ), ‖x‖ = (n : ℝ) + 1 ∧
        IsSolution (K : Set V) (fun y => F y + t • y) x := by
      obtain ⟨x, hx, t, ht, hm⟩ :=
        (exists_isSolution_or_exists_regularized_norm_eq K hcl hF (r := (n : ℝ) + 1)
          (by positivity)).resolve_left h
      exact ⟨x, t, ht, hx, hm⟩
    choose x t ht hx hm using h'
    refine Or.inr ⟨x, t, ?_, fun n => ⟨ht n, hm n⟩⟩
    have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [hx] using tendsto_atTop_add_const_right atTop (1 : ℝ) hNat

private theorem norm_naturalMap_le_of_regularized_shift [CompleteSpace V]
    (K : PointedCone ℝ V) (hcl : IsClosed (K : Set V))
    (hRad : ∀ x ∈ (K : Set V), 0 ≤ inner ℝ (F x - F 0) x)
    {q x : V} {t : ℝ} (ht : 0 ≤ t)
    (hx : IsSolution (K : Set V) (fun y => q + F y + t • y) x) :
    ‖variationalInequalityNaturalMap (K : Set V) F x‖ ≤ ‖q‖ + ‖q + F 0‖ := by
  have hK : Convex ℝ (K : Set V) := (K : ConvexCone ℝ V).convex
  have hne : (K : Set V).Nonempty := ⟨0, K.zero_mem⟩
  have htx : t * ‖x‖ ≤ ‖q + F 0‖ := by
    by_cases hx0 : x = 0
    · simp only [hx0, norm_zero, mul_zero, norm_nonneg]
    · have hxp := norm_pos_iff.mpr hx0
      obtain ⟨hxK, _, ho⟩ := isSolution_iff.mp hx
      have hr := hRad x hxK
      rw [inner_sub_left, sub_nonneg] at hr
      have hq : -‖q + F 0‖ * ‖x‖ ≤ inner ℝ (q + F 0) x := by
        linarith only [neg_abs_le (inner ℝ (q + F 0) x), abs_real_inner_le_norm (q + F 0) x]
      change inner ℝ x (q + F x + t • x) = 0 at ho
      rw [real_inner_comm (q + F x + t • x) x, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq] at ho
      rw [inner_add_left] at hq
      exact (mul_le_mul_iff_of_pos_right hxp).mp (by nlinarith only [ho, hr, hq])
  have hxVI := (isVariationalInequalitySolution_iff
    (ConvexAnalysis.isCone_coe_pointedCone K) K.zero_mem).mpr hx
  have hxP : x = bestApprox (K : Set V) (x - (q + F x + t • x)) :=
    sub_eq_zero.mp ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hK).mp hxVI)
  calc
    ‖variationalInequalityNaturalMap (K : Set V) F x‖ =
        ‖bestApprox (K : Set V) (x - (q + F x + t • x)) -
          bestApprox (K : Set V) (x - F x)‖ :=
      congrArg (fun y => ‖y - bestApprox (K : Set V) (x - F x)‖) hxP
    _ ≤ ‖(x - (q + F x + t • x)) - (x - F x)‖ :=
      norm_bestApprox_sub_bestApprox_le hne hcl hK _ _
    _ = ‖q + t • x‖ := by
      rw [show (x - (q + F x + t • x)) - (x - F x) = -(q + t • x) by abel, norm_neg]
    _ ≤ ‖q‖ + ‖q + F 0‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      exact add_le_add le_rfl htx

/-- Radial copositivity and bounded norm sublevels of the natural map imply
nonempty compact solution sets for every constant shift of the field. -/
theorem compact_nonempty_solutions_add_of_bounded_naturalMap_sublevels [FiniteDimensional ℝ V]
    (K : PointedCone ℝ V) (hcl : IsClosed (K : Set V)) (hF : ContinuousOn F (K : Set V))
    (hRad : ∀ x ∈ (K : Set V), 0 ≤ inner ℝ (F x - F 0) x)
    (hB : ∀ η : ℝ, IsBounded {x ∈ (K : Set V) | ‖variationalInequalityNaturalMap K F x‖ ≤ η})
    (q : V) :
    {x | IsSolution (K : Set V) (fun y => q + F y) x}.Nonempty ∧
      IsCompact {x | IsSolution (K : Set V) (fun y => q + F y) x} := by
  have := FiniteDimensional.completeSpace ℝ V
  let η := ‖q‖ + ‖q + F 0‖
  let T := {x ∈ (K : Set V) | ‖variationalInequalityNaturalMap K F x‖ ≤ η}
  let S := {x | IsSolution (K : Set V) (fun y => q + F y) x}
  have hT : IsBounded T := hB η
  have hFq : ContinuousOn (fun y => q + F y) (K : Set V) := continuousOn_const.add hF
  have hTreg {t : ℝ} {x : V} (ht : 0 ≤ t) (hx : IsSolution (K : Set V)
      (fun y => q + F y + t • y) x) : x ∈ T :=
    ⟨(isSolution_iff.mp hx).1, norm_naturalMap_le_of_regularized_shift K hcl hRad ht hx⟩
  have hS : S.Nonempty := by
    by_contra hn
    obtain ⟨R, hR⟩ := hT.subset_closedBall (0 : V)
    have hr : 0 < max 0 R + 1 := by positivity
    rcases exists_isSolution_or_exists_regularized_norm_eq K hcl hFq hr with hsol | hreg
    · exact hn hsol
    · obtain ⟨x, hx, t, ht, hsolution⟩ := hreg
      have hnorm := mem_closedBall_zero_iff.mp (hR (hTreg ht.le hsolution))
      linarith only [hx, hnorm, le_max_right (0 : ℝ) R]
  have hsub : S ⊆ T := by
    intro x hx
    have hreg : IsSolution (K : Set V) (fun y => q + F y + (0 : ℝ) • y) x := by
      simpa only [zero_smul, add_zero] using
        (show IsSolution (K : Set V) (fun y => q + F y) x from hx)
    exact hTreg le_rfl hreg
  have hScl : IsClosed S := by
    have heq : S = {x | IsVariationalInequalitySolution (fun y => q + F y) 0 0 (K : Set V) x} := by
      ext x
      exact (isVariationalInequalitySolution_iff
        (ConvexAnalysis.isCone_coe_pointedCone K) K.zero_mem).symm
    rw [heq]
    exact isClosed_setOf_isVariationalInequalitySolution_zero_zero hcl hFq
  exact ⟨hS, Metric.isCompact_of_isClosed_isBounded hScl (hT.subset hsub)⟩

end Complementarity
