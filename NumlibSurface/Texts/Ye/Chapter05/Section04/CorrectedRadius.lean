/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedEnvelope

/-!
# Ye, Section 5.4: The radius certificate of Algorithm 5.2

The last part of the proof of Theorem 5.14 of [ye1997interior]: if an optimal pair with
$\|(x^*, s^*)\|_\infty \le \rho$ exists, every iterate satisfies $\theta\rho\|(x, s)\|_1 \le 2x^Ts$.
Hence failure of this radius guard excludes every optimal pair bounded by $\rho$.

## Main definitions

* `Ye.correctedInfeasibleRadiusGuard`: the non-strict radius guard.

## Main results

* `Ye.not_bounded_optimal_pair_of_not_correctedInfeasibleRadiusGuard`: failure of the guard excludes
  the bounded optimal pairs.
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The weak radius guard in the corrected Algorithm 5.2. -/
def correctedInfeasibleRadiusGuard (ρ : ℝ) (q : InfeasibleInteriorState m n) : Prop :=
  q.theta * ρ * infeasibleInteriorOneNorm q ≤ 2 * q.gap

/-- A bounded optimal pair and the initialized iteration share the affine
residuals on their segment at the current residual factor. The mixed
complementarity pairings yield Ye's radius bound including equality. -/
theorem correctedInfeasibleRadiusGuard_of_bounded_optimal_pair
    {P : LinearProgram m n} {ρ : ℝ} (hρ : 0 < ρ)
    {q : InfeasibleInteriorState m n} (hq : IsCorrectedInfeasibleState P ρ q)
    {xs : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hx : xs ∈ P.primalOptimal) (hy : ys ∈ P.dualOptimal)
    (hxs : ∀ i, xs i ≤ ρ) (hys : ∀ i, ys.2 i ≤ ρ) :
    correctedInfeasibleRadiusGuard ρ q := by
  let q₀ : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
  let X := q.theta • q₀.x + (1 - q.theta) • xs
  let Y := q.theta • q₀.y + (1 - q.theta) • ys.1
  let S := q.theta • q₀.s + (1 - q.theta) • ys.2
  obtain ⟨hAx, hx₀⟩ := P.mem_primalFeasible.mp hx.1
  obtain ⟨hAy, hy₀⟩ := P.mem_dualFeasible.mp hy.1
  obtain ⟨_, ws, hwf, hw⟩ := (P.strong_duality_theorem_1_12 xs).mp hx
  have hobj : P.primalObjective xs = P.dualObjective ys :=
    le_antisymm (hw.le.trans (isMaxOn_iff.mp hy.2 ws hwf))
      (LinearProgram.weak_duality_theorem_1_11 hx.1 hy.1)
  have hc := (LinearProgram.objective_eq_iff_complementary hx.1 hy.1).mp hobj
  have hPA : P.A *ᵥ (X - q.x) = 0 := by
    have hh := hq.primal_ray
    change P.A *ᵥ q.x - P.b = q.theta • (P.A *ᵥ q₀.x - P.b) at hh
    rw [smul_sub, sub_eq_iff_eq_add] at hh
    unfold X
    rw [mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, hAx, hh, sub_smul, one_smul]
    abel
  have hDA : P.Aᵀ *ᵥ (Y - q.y) + (S - q.s) = 0 := by
    have hh := hq.dual_ray
    change P.Aᵀ *ᵥ q.y + q.s - P.c = q.theta • (P.Aᵀ *ᵥ q₀.y + q₀.s - P.c) at hh
    rw [smul_sub, sub_eq_iff_eq_add] at hh
    unfold Y S
    rw [mulVec_sub, sub_add_sub_comm, hh, mulVec_add, mulVec_smul, mulVec_smul,
      add_add_add_comm, ← smul_add, ← smul_add, hAy, sub_smul, one_smul]
    abel
  have ho : (X - q.x) ⬝ᵥ (S - q.s) = 0 := by
    have hDS : S - q.s = -(P.Aᵀ *ᵥ (Y - q.y)) :=
      eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hDA)
    rw [hDS, dotProduct_neg, dotProduct_transpose_mulVec,
      hPA, dotProduct_zero, neg_zero]
  have hmixed : X ⬝ᵥ q.s + q.x ⬝ᵥ S = X ⬝ᵥ S + q.gap := by
    unfold InfeasibleInteriorState.gap
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at ho
    linarith only [ho]
  have hX (i : n) : q.theta * ρ ≤ X i := by
    change q.theta * ρ ≤ q.theta * ρ + (1 - q.theta) * xs i
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq.theta_le_one) (hx₀ i))
  have hS (i : n) : q.theta * ρ ≤ S i := by
    change q.theta * ρ ≤ q.theta * ρ + (1 - q.theta) * ys.2 i
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq.theta_le_one) (hy₀ i))
  have hlower : q.theta * ρ * infeasibleInteriorOneNorm q ≤ X ⬝ᵥ q.s + q.x ⬝ᵥ S := by
    simp only [infeasibleInteriorOneNorm, abs_of_pos (hq.x_pos _), abs_of_pos (hq.s_pos _),
      mul_add, Finset.mul_sum, dotProduct]
    rw [add_comm (∑ i, q.theta * ρ * q.x i)]
    exact add_le_add
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hX i) (hq.s_pos i).le)
      (Finset.sum_le_sum fun i _ ↦ by
        rw [mul_comm (q.theta * ρ) (q.x i)]
        exact mul_le_mul_of_nonneg_left (hS i) (hq.x_pos i).le)
  have hu (i : n) : X i * S i ≤ q.theta * (q₀.x i * q₀.s i) := by
    have hsum : xs i + ys.2 i ≤ ρ := by
      rcases mul_eq_zero.mp (hc i) with h | h
      · simpa only [h, zero_add] using hys i
      · simpa only [h, add_zero] using hxs i
    have hcap := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (mul_nonneg hq.theta_pos.le (sub_nonneg.mpr hq.theta_le_one)) hρ.le)
    have hquad := congrArg ((1 - q.theta) ^ 2 * ·) (hc i)
    change (q.theta * ρ + (1 - q.theta) * xs i) *
      (q.theta * ρ + (1 - q.theta) * ys.2 i) ≤ q.theta * (ρ * ρ)
    nlinarith only [hcap, hquad]
  have hupper : X ⬝ᵥ S ≤ q.theta * q₀.gap := by
    simp only [InfeasibleInteriorState.gap, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hu i
  unfold correctedInfeasibleRadiusGuard
  exact hlower.trans (hmixed.le.trans (by linarith only [hupper, hq.gap_scale]))

/-- Failure of the corrected radius test excludes every optimal pair
whose primal and slack coordinates are bounded by the start radius. -/
theorem not_bounded_optimal_pair_of_not_correctedInfeasibleRadiusGuard
    {P : LinearProgram m n} {ρ : ℝ} (hρ : 0 < ρ)
    {q : InfeasibleInteriorState m n} (hq : IsCorrectedInfeasibleState P ρ q)
    (h : ¬ correctedInfeasibleRadiusGuard ρ q) :
    ¬ ∃ x ∈ P.primalOptimal, ∃ ys ∈ P.dualOptimal,
      (∀ j, x j ≤ ρ) ∧ (∀ j, ys.2 j ≤ ρ) := by
  rintro ⟨x, hx, ys, hy, hxs, hys⟩
  exact h (correctedInfeasibleRadiusGuard_of_bounded_optimal_pair hρ hq hx hy hxs hys)

end Ye
