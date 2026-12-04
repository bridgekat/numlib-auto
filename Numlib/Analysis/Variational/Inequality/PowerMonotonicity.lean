/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Coercivity
import Numlib.Analysis.Variational.Inequality.Monotonicity

/-!
# Variational inequalities for power-monotone operators

A continuous power-monotone operator on a nonempty closed convex set in finite dimension
has a unique variational inequality solution. A uniform power lower bound and a Lipschitz
upper bound give a quantitative estimate on distance to that solution in terms of the natural
residual. This estimate can be tested at any point for which the two bounds hold with the
solution, including a point outside the feasible set.
-/

open Bornology Metric Set

/-- Cancel the common nonnegative factor and take a positive power. -/
theorem Real.le_rpow_div_of_mul_rpow_le_mul {r c B ξ : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hB : 0 ≤ B) (hξ : 1 < ξ) (h : c * r ^ ξ ≤ B * r) : r ≤ (B / c) ^ (ξ - 1)⁻¹ := by
  rcases hr.eq_or_lt with hr | hr
  · rw [← hr]
    exact Real.rpow_nonneg (div_nonneg hB hc.le) _
  have hrpow : r ^ ξ = r ^ (ξ - 1) * r := by
    conv_lhs => rw [← sub_add_cancel ξ 1, Real.rpow_add hr, Real.rpow_one]
  rw [hrpow, ← mul_assoc] at h
  refine (Real.le_rpow_inv_iff_of_pos hr.le (div_nonneg hB hc.le) (sub_pos.mpr hξ)).mpr ?_
  rw [le_div_iff₀ hc, mul_comm]
  exact le_of_mul_le_mul_right h hr

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {K : Set V} {F : V → V} {ξ : ℝ}

/-- A continuous power-monotone operator on a nonempty closed convex set in finite dimension
has a unique variational inequality solution. The power lower bound makes the radial
nonpositive sublevel set about any point of the feasible set bounded. -/
theorem existsUnique_isVariationalInequalitySolution_of_isPowerMonotoneOn
    [FiniteDimensional ℝ V] (hne : K.Nonempty) (hclosed : IsClosed K) (hK : Convex ℝ K)
    (hF : ContinuousOn F K) (hm : IsPowerMonotoneOn F K ξ) :
    ∃! x, IsVariationalInequalitySolution F 0 0 K x := by
  have huniq := subsingleton_setOf_isVariationalInequalitySolution_of_strictlyMonotoneOn
    hm.isStrictlyMonotoneOn
  obtain ⟨u, hu⟩ := hne
  obtain ⟨hξ, c, hc, h⟩ := hm
  have hB : IsBounded {x ∈ K | inner ℝ (F x) (x - u) ≤ 0} := by
    refine isBounded_closedBall.subset
      (t := closedBall u ((‖F u‖ / c) ^ (ξ - 1)⁻¹)) fun x hx => ?_
    rw [mem_closedBall, dist_eq_norm]
    refine Real.le_rpow_div_of_mul_rpow_le_mul (norm_nonneg _) hc (norm_nonneg _) hξ ?_
    have hmain := h hx.1 hu
    rw [inner_sub_left] at hmain
    have hCauchy := real_inner_le_norm (-F u) (x - u)
    rw [inner_neg_left, norm_neg] at hCauchy
    linarith only [hmain, hCauchy, hx.2]
  obtain ⟨⟨x, hx⟩, -⟩ :=
    compact_nonempty_setOf_isVariationalInequalitySolution_of_isBounded_radial_nonpos
      hclosed hK hF hu hB
  exact ⟨x, hx, fun y hy => huniq hy hx⟩

variable [CompleteSpace V]

/-- If the field difference between a point $x$ and a solution $u$ satisfies a power
monotonicity bound with constant $c$ and a Lipschitz bound with constant $L$, then
$$\|x-u\| \le ((L+1)/c)^{1/(\xi-1)}
  \|x-P_K(x-F(x))\|^{1/(\xi-1)}.$$
The extra $1$ comes from pairing $x-u$ with the projection residual. -/
theorem IsVariationalInequalitySolution.norm_sub_le_rpow_naturalMap
    {x u : V} {c : ℝ} {L : NNReal} (hu : IsVariationalInequalitySolution F 0 0 K u)
    (hclosed : IsClosed K) (hK : Convex ℝ K) (hξ : 1 < ξ) (hc : 0 < c)
    (hmono : c * ‖x - u‖ ^ ξ ≤ inner ℝ (F x - F u) (x - u))
    (hL : ‖F x - F u‖ ≤ (L : ℝ) * ‖x - u‖) :
    ‖x - u‖ ≤ (((L : ℝ) + 1) / c) ^ (ξ - 1)⁻¹ *
      ‖variationalInequalityNaturalMap K F x‖ ^ (ξ - 1)⁻¹ := by
  obtain ⟨huK, hVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hu
  have hne : K.Nonempty := ⟨u, huK⟩
  let p := bestApprox K (x - F x)
  let r := variationalInequalityNaturalMap K F x
  let d := x - u
  let w := F x - F u
  have hp : p ∈ K := bestApprox_mem hne hclosed hK _
  have hproj : 0 ≤ inner ℝ (F x - r) (u - p) := by
    have h := inner_sub_bestApprox_le_zero hne hclosed hK (x - F x) u huK
    change inner ℝ (x - F x - p) (u - p) ≤ 0 at h
    rw [show x - F x - p = -(F x - r) by change _ = -(F x - (x - p)); abel,
      inner_neg_left, neg_nonpos] at h
    exact h
  have hu_p : inner ℝ (F u) (u - p) ≤ 0 := by
    rw [← neg_sub p u, inner_neg_right, neg_nonpos]
    exact hVI p hp
  have hpair : 0 ≤ inner ℝ (w - r) (r - d) := by
    rw [show r - d = u - p by change x - p - (x - u) = u - p; abel,
      show w - r = (F x - r) - F u by change F x - F u - r = _; abel,
      inner_sub_left, sub_nonneg]
    exact hu_p.trans hproj
  have hupper : inner ℝ w d ≤ inner ℝ w r + inner ℝ r d := by
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at hpair
    linarith only [hpair, sq_nonneg ‖r‖]
  have hbound : c * ‖d‖ ^ ξ ≤ (((L : ℝ) + 1) * ‖r‖) * ‖d‖ := by
    calc
      c * ‖d‖ ^ ξ ≤ inner ℝ w d := hmono
      _ ≤ inner ℝ w r + inner ℝ r d := hupper
      _ ≤ ‖w‖ * ‖r‖ + ‖r‖ * ‖d‖ := add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
      _ ≤ ((L : ℝ) * ‖d‖) * ‖r‖ + ‖r‖ * ‖d‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hL (norm_nonneg r)) le_rfl
      _ = (((L : ℝ) + 1) * ‖r‖) * ‖d‖ := by ring
  have h := Real.le_rpow_div_of_mul_rpow_le_mul (norm_nonneg _) hc
    (mul_nonneg (by positivity : 0 ≤ (L : ℝ) + 1) (norm_nonneg r)) hξ hbound
  rw [show ((L : ℝ) + 1) * ‖r‖ / c = (((L : ℝ) + 1) / c) * ‖r‖ by ring,
    Real.mul_rpow (by positivity) (norm_nonneg r)] at h
  exact h
