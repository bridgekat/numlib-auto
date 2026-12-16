/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Analysis.Variational.Inequality.Existence

/-!
# Complementarity existence from bounded regularizations

A continuous radial cutoff changes the field from the original one inside a ball
to a copositive reference field near the boundary of a larger ball. Copositivity
excludes a boundary solution of the truncated variational inequality whenever zero
is the only complementary point of the reference field. An interior solution is
then localized to the smaller ball by the bound on positively regularized solutions.
-/

open Bornology Metric Set

namespace Complementarity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F G : V → V}

/-- A truncated variational inequality solution whose radial pairing is nonnegative
already solves conic complementarity. Testing zero gives orthogonality, and testing
small positive multiples of cone vectors gives dual feasibility. -/
private theorem isSolution_of_truncated_of_inner_nonneg (K : PointedCone ℝ V)
    {r : ℝ} (hr : 0 < r) {x : V}
    (hx : IsVariationalInequalitySolution G 0 0 ((K : Set V) ∩ closedBall 0 r) x)
    (hRad : 0 ≤ inner ℝ (G x) x) : IsSolution (K : Set V) G x := by
  obtain ⟨hx, h⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  have hu := h 0 ⟨K.zero_mem, mem_closedBall_self hr.le⟩
  rw [zero_sub, inner_neg_right, neg_nonneg] at hu
  have hz := le_antisymm hu hRad
  refine isSolution_iff.mpr ⟨hx.1, PointedCone.mem_dual.mpr fun {y} hy => ?_,
    (real_inner_comm (G x) x).trans hz⟩
  let s := r / (1 + ‖y‖)
  have hn : 0 < 1 + ‖y‖ := by positivity
  have hs : 0 < s := div_pos hr hn
  have hprod : s * (1 + ‖y‖) = r := div_mul_cancel₀ _ hn.ne'
  have hyD : s • y ∈ (K : Set V) ∩ closedBall 0 r := by
    refine ⟨K.smul_mem hs.le hy, mem_closedBall_zero_iff.mpr ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    nlinarith only [hprod, hs.le]
  have htest := h (s • y) hyD
  rw [inner_sub_right, real_inner_smul_right, hz, sub_zero] at htest
  rw [innerₗ_apply_apply, real_inner_comm (G x) y]
  exact nonneg_of_mul_nonneg_right htest hs

/-- Suppose a continuous reference field is radially nonnegative on the cone
and every point complementary to the reference field is zero. If the solution
sets of all positive reference regularizations of a continuous field have
bounded union, then the original field has a complementary point. -/
theorem exists_isSolution_of_bounded_regularizations [FiniteDimensional ℝ V]
    (K : PointedCone ℝ V) (hcl : IsClosed (K : Set V))
    (hF : ContinuousOn F (K : Set V)) (hG : ContinuousOn G (K : Set V))
    (hRad : ∀ x ∈ (K : Set V), 0 ≤ inner ℝ (G x) x)
    (hzero : ∀ x, IsSolution (K : Set V) G x → x = 0)
    (hB : IsBounded (⋃ (t : ℝ) (_ : 0 < t),
      {x | IsSolution (K : Set V) (fun y => F y + t • G y) x})) :
    ∃ x, IsSolution (K : Set V) F x := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨r, hr, hbr⟩ := hB.subset_ball_lt 0 (0 : V)
  have hr' : 0 < r + 1 := add_pos hr zero_lt_one
  let θ (x : V) := min 1 (max 0 (‖x‖ - r))
  let H (x : V) := (1 - θ x) • F x + θ x • G x
  have hθ (x : V) : θ x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hθ₀ {x : V} (hx : ‖x‖ ≤ r) : θ x = 0 := by
    dsimp only [θ]
    rw [max_eq_left (sub_nonpos.mpr hx), min_eq_right zero_le_one]
  have hθ₁ {x : V} (hx : r + 1 ≤ ‖x‖) : θ x = 1 := by
    exact min_eq_left ((show (1 : ℝ) ≤ ‖x‖ - r by linarith only [hx]).trans (le_max_right _ _))
  have hcθ : Continuous θ :=
    continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))
  have hcH : ContinuousOn H (K : Set V) :=
    (((continuous_const.sub hcθ).continuousOn.smul hF).add (hcθ.continuousOn.smul hG))
  let D := (K : Set V) ∩ closedBall 0 (r + 1)
  have hK : Convex ℝ (K : Set V) := (K : ConvexCone ℝ V).convex
  have hcD : IsCompact D := (isCompact_closedBall 0 _).inter_left hcl
  have hvD : Convex ℝ D := hK.inter (convex_closedBall 0 _)
  have hnD : D.Nonempty := ⟨0, K.zero_mem, mem_closedBall_self hr'.le⟩
  obtain ⟨x, hx⟩ := (compact_nonempty_setOf_isVariationalInequalitySolution hnD hcD hvD
    (hcH.mono inter_subset_left)).1
  have hxVI : IsVariationalInequalitySolution H 0 0 D x := hx
  obtain ⟨hxD, hxH⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hxVI
  have hxK : x ∈ (K : Set V) := hxD.1
  have hxint : ‖x‖ < r + 1 := by
    by_contra! hxnorm
    have hθx : θ x = 1 := hθ₁ hxnorm
    have hxG : IsVariationalInequalitySolution G 0 0 D x :=
      isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hxD, by
        simpa only [H, hθx, sub_self, zero_smul, one_smul, zero_add] using hxH⟩
    have hxGcp := isSolution_of_truncated_of_inner_nonneg K hr' hxG (hRad x hxK)
    exact hr'.not_ge (by simpa only [hzero x hxGcp, norm_zero] using hxnorm)
  have hxglobal := hxVI.of_inter_of_mem_interior hK
    (ball_subset_interior_closedBall (mem_ball_zero_iff.mpr hxint))
  have hxineq := (isVariationalInequalitySolution_zero_zero_iff.mp hxglobal).2
  have hcp {J : V → V} : IsVariationalInequalitySolution J 0 0 (K : Set V) x ↔
      IsSolution (K : Set V) J x :=
    isVariationalInequalitySolution_iff (ConvexAnalysis.isCone_coe_pointedCone K) K.zero_mem
  have hθx0 : θ x = 0 := by
    by_contra hθx
    have ht : 0 < θ x := lt_of_le_of_ne (hθ x).1 (Ne.symm hθx)
    rcases (hθ x).2.lt_or_eq with ht1 | ht1
    · have hd : 0 < 1 - θ x := sub_pos.mpr ht1
      let t := θ x / (1 - θ x)
      have htp : 0 < t := div_pos ht hd
      have hmul : (1 - θ x) * t = θ x := mul_div_cancel₀ _ hd.ne'
      have heq : H x = (1 - θ x) • (F x + t • G x) := by
        rw [smul_add, smul_smul, hmul]
      have hreg : IsSolution (K : Set V) (fun y => F y + t • G y) x := by
        refine hcp.mp (isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hxK, fun y hy => ?_⟩)
        have hip := hxineq y hy
        rw [heq, real_inner_smul_left] at hip
        exact nonneg_of_mul_nonneg_right hip hd
      have hxB := hbr (mem_iUnion₂.mpr ⟨t, htp, hreg⟩)
      exact hθx (hθ₀ (mem_ball_zero_iff.mp hxB).le)
    · have hxG : IsSolution (K : Set V) G x :=
        hcp.mp (isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hxK, by
          simpa only [H, ht1, sub_self, zero_smul, one_smul, zero_add] using hxineq⟩)
      exact hθx (hθ₀ (by rw [hzero x hxG, norm_zero]; exact hr.le))
  exact ⟨x, hcp.mp (isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hxK, by
    simpa only [H, hθx0, sub_zero, one_smul, zero_smul, add_zero] using hxineq⟩)⟩

end Complementarity
