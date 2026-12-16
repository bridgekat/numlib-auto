/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter03.Section02.Newton

/-!
# Ye, Section 3.2.2: Damped dual potential algorithm

The damped dual Newton step fixes the Euclidean norm of the relative slack
change. Until the proximity falls below $3/4$, the fraction $1/3$ increases
the analytic potential by at least $1/6$ per step.
This is §3.2.2 of [ye1997interior].

## Main results

* Ye's Equation (3.10), proved as `Ye.dualPotentialStep_potential_increase`,
  bounds the analytic potential increase from a damped step.
* `Ye.theorem_3_4` bounds the number of steps to approach the analytic center.

## Deviations from the source

* **§3.2.2, identity before Equation (3.10)** (typo). The source prints $\alpha\|p(s)\|_2^2$; the
  sum is $\alpha\|p(s)\|_2$. See `Ye.sum_dualPotentialStep_slack_displacement`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The sum of the scaled dual Newton residual is minus its squared Euclidean norm. -/
theorem sum_dualCenterPrimalFit_residual (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {s : n → ℝ} (hs : ∀ i, 0 < s i) :
    (∑ i, (dualCenterPrimalFit A s i * s i - 1)) = -(dualCenterProximity A s) ^ 2 := by
  let D := diagonal (fun i => (s i)⁻¹)
  let B := A * D
  let x := dualCenterPrimalFit A s
  let dy := dualAnalyticNewtonDirection A s
  let v : n → ℝ := fun i => x i * s i
  let r : n → ℝ := fun i => v i - 1
  let e : n → ℝ := fun _ => 1
  have hr : r = Bᵀ *ᵥ dy := by
    have hB : Bᵀ = D * Aᵀ := by simp [B, D, transpose_mul]
    rw [hB, ← mulVec_mulVec]
    ext i
    rw [mulVec_diagonal]
    simpa only [r, v, x, dy, mul_comm (x i) (s i)] using dualCenterPrimalFit_residual A hs i
  have hD : D *ᵥ v = x := by
    ext i
    simp only [D, v, mulVec_diagonal, mul_comm (x i) (s i), ← mul_assoc,
      inv_mul_cancel₀ (hs i).ne', one_mul]
  have hker : B *ᵥ v = 0 := by
    change (A * D) *ᵥ v = 0
    rw [← mulVec_mulVec, hD, dualCenterPrimalFit_mulVec_eq_zero A hA hs]
  have hv : v = r + e := by ext i; simp [r, e]
  have hp : v ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_transpose_mulVec, hker, dotProduct_zero]
  rw [hv, add_dotProduct, dotProduct_self_eq_norm_sq] at hp
  change (∑ i, r i) = -(‖(WithLp.toLp 2 r : EuclideanSpace ℝ n)‖) ^ 2
  have hs' : e ⬝ᵥ r = ∑ i, r i := by simp [dotProduct, e]
  rw [hs'] at hp
  nlinarith only [hp]

/-- **Section 3.2.2** of [ye1997interior]. For nonnegative $\alpha$ and positive
proximity, the relative slack displacement has Euclidean norm $\alpha$. -/
noncomputable def dualPotentialStep (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ)
    (α : ℝ) : m → ℝ :=
  let s := polytopeSlack A c y
  y + (α / dualCenterProximity A s) • dualAnalyticNewtonDirection A s

/-- The relative change in each slack is the negative scaled fit residual
multiplied by the normalized step length. -/
theorem dualPotentialStep_slack_displacement (A : Matrix m n ℝ)
    {c : n → ℝ} {y : m → ℝ} (hy : y ∈ strictAnalyticPolytope A c) (α : ℝ) (i : n) :
    let s := polytopeSlack A c y
    let sNext := polytopeSlack A c (dualPotentialStep A c y α)
    (sNext i - s i) / s i =
      -(α / dualCenterProximity A s) * (dualCenterPrimalFit A s i * s i - 1) := by
  let s := polytopeSlack A c y
  let η := dualCenterProximity A s
  let dy := dualAnalyticNewtonDirection A s
  let t := α / η
  have hs := mem_strictAnalyticPolytope.mp hy
  have hp := dualCenterPrimalFit_residual A hs i
  change s i * dualCenterPrimalFit A s i - 1 = (s i)⁻¹ * (Aᵀ *ᵥ dy) i at hp
  change ((c - Aᵀ *ᵥ (y + t • dy)) i - s i) / s i =
    -t * (dualCenterPrimalFit A s i * s i - 1)
  rw [mulVec_add, mulVec_smul, mul_comm (dualCenterPrimalFit A s i) (s i), hp]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [s, polytopeSlack, Pi.sub_apply]
  ring

/-- **Section 3.2.2** of [ye1997interior], preceding Equation (3.10).
The linear potential improvement $e^T S^{-1}(s^+-s)$ is $\alpha\|p(s)\|_2$.

**Typo.** The source prints $\alpha\|p(s)\|_2^2$ for this sum. The normalization of the
step by $\|p(s)\|_2$ cancels one factor of the norm. -/
theorem sum_dualPotentialStep_slack_displacement (A : Matrix m n ℝ)
    (hA : LinearIndependent ℝ A) {c : n → ℝ} {y : m → ℝ}
    (hy : y ∈ strictAnalyticPolytope A c)
    (hη : 0 < dualCenterProximity A (polytopeSlack A c y)) (α : ℝ) :
    let s := polytopeSlack A c y
    let sNext := polytopeSlack A c (dualPotentialStep A c y α)
    (∑ i, (sNext i - s i) / s i) = α * dualCenterProximity A s := by
  let s := polytopeSlack A c y
  let η := dualCenterProximity A s
  have hn : η ≠ 0 := hη.ne'
  have hs := mem_strictAnalyticPolytope.mp hy
  simp_rw [dualPotentialStep_slack_displacement A hy α, ← Finset.mul_sum,
    sum_dualCenterPrimalFit_residual A hA hs]
  change -(α / η) * (-η ^ 2) = α * η
  field_simp [hn]

/-- **Equation (3.10)** of [ye1997interior]. The damped dual step remains strictly
feasible and increases the analytic potential by the linear improvement minus
the quadratic logarithm remainder. -/
theorem dualPotentialStep_potential_increase (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {c : n → ℝ} {y : m → ℝ} (hy : y ∈ strictAnalyticPolytope A c) {α : ℝ}
    (hα : 0 ≤ α) (hα₁ : α < 1) (hη : 0 < dualCenterProximity A (polytopeSlack A c y)) :
    let s := polytopeSlack A c y
    let yNext := dualPotentialStep A c y α
    yNext ∈ strictAnalyticPolytope A c ∧
      α * dualCenterProximity A s - α ^ 2 / (2 * (1 - α)) ≤
        dualAnalyticPotential (polytopeSlack A c yNext) - dualAnalyticPotential s := by
  let s := polytopeSlack A c y
  let η := dualCenterProximity A s
  let x := dualCenterPrimalFit A s
  let r : n → ℝ := fun i => x i * s i - 1
  let t := α / η
  let d : n → ℝ := (-t) • r
  let yNext := dualPotentialStep A c y α
  let sNext := polytopeSlack A c yNext
  have hs := mem_strictAnalyticPolytope.mp hy
  have hdisplacement (i : n) : (sNext i - s i) / s i = d i :=
    dualPotentialStep_slack_displacement A hy α i
  have hcoord (i : n) : sNext i = s i * (1 + d i) := by
    have hi := (div_eq_iff (hs i).ne').mp (hdisplacement i)
    linarith only [hi]
  have hd₂ : ‖(WithLp.toLp 2 d : EuclideanSpace ℝ n)‖ = α := by
    change ‖(WithLp.toLp 2 ((-t) • r) : EuclideanSpace ℝ n)‖ = α
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hα hη.le)]
    exact div_mul_cancel₀ α hη.ne'
  have hd (i : n) : |d i| ≤ α := hd₂ ▸ PiLp.norm_apply_le (WithLp.toLp 2 d) i
  have hdp (i : n) : 0 < 1 + d i := by
    have hb := (neg_le_neg (hd i)).trans (neg_abs_le (d i))
    linarith only [hb, hα₁]
  have hsNext : yNext ∈ strictAnalyticPolytope A c := by
    apply mem_strictAnalyticPolytope.mpr
    intro i
    change 0 < sNext i
    rw [hcoord]
    exact mul_pos (hs i) (hdp i)
  have hdsum : (∑ i, d i) = α * η := by
    simp_rw [← hdisplacement]
    exact sum_dualPotentialStep_slack_displacement A hA hy hη α
  have hsup : ‖d‖ ≤ α := (pi_norm_le_iff_of_nonneg hα).mpr hd
  have hlog := (lemma_3_1 d (hsup.trans_lt hα₁)).1
  rw [hd₂, hdsum] at hlog
  have hrem : α ^ 2 / (2 * (1 - ‖d‖)) ≤ α ^ 2 / (2 * (1 - α)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (sub_pos.mpr hα₁))
      (by linarith only [hsup])
  have hlogeq (i : n) : Real.log (sNext i) = Real.log (s i) + Real.log (1 + d i) := by
    rw [hcoord, Real.log_mul (hs i).ne' (hdp i).ne']
  refine ⟨hsNext, ?_⟩
  change α * η - α ^ 2 / (2 * (1 - α)) ≤
    (∑ i, Real.log (sNext i)) - ∑ i, Real.log (s i)
  simp_rw [hlogeq, Finset.sum_add_distrib]
  linarith only [hlog, hrem]

/-- The dual potential algorithm takes normalized dual Newton steps with the
fraction $1/3$ and stops when the proximity is below $3/4$. -/
noncomputable def dualPotentialRun (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (k : ℕ) :
    m → ℝ :=
  (fun w => if dualCenterProximity A (polytopeSlack A c w) < 3 / 4 then w
    else dualPotentialStep A c w (1 / 3))^[k] y

/-- **Theorem 3.4** of [ye1997interior]. The damped dual potential iteration reaches
proximity strictly below $3/4$ within one plus the ceiling of six times the
initial potential gap from the analytic center. -/
theorem theorem_3_4 (A : Matrix m n ℝ) (hA : LinearIndependent ℝ A)
    {c : n → ℝ} {y ya : m → ℝ} (hy : y ∈ strictAnalyticPolytope A c)
    (ha : IsDualAnalyticCenter A c ya) :
    let pot := fun w => dualAnalyticPotential (polytopeSlack A c w)
    ∃ k ≤ ⌈6 * (pot ya - pot y)⌉₊ + 1,
      dualPotentialRun A c y k ∈ strictAnalyticPolytope A c ∧
      dualCenterProximity A (polytopeSlack A c (dualPotentialRun A c y k)) < 3 / 4 := by
  let pot := fun w => dualAnalyticPotential (polytopeSlack A c w)
  let u := dualPotentialRun A c y
  let K := ⌈6 * (pot ya - pot y)⌉₊ + 1
  change ∃ k ≤ K, u k ∈ strictAnalyticPolytope A c ∧
    dualCenterProximity A (polytopeSlack A c (u k)) < 3 / 4
  by_contra! hnone
  have hind (k : ℕ) (hk : k ≤ K) :
      u k ∈ strictAnalyticPolytope A c ∧ pot y + (k : ℝ) / 6 ≤ pot (u k) := by
    induction k with
    | zero => exact ⟨hy, by simp [u, dualPotentialRun]⟩
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      obtain ⟨hfeas, hpot⟩ := ih hk'
      have hη : (3 / 4 : ℝ) ≤ dualCenterProximity A (polytopeSlack A c (u k)) :=
        hnone k hk' hfeas
      have hb := dualPotentialStep_potential_increase A hA hfeas (α := 1 / 3) (by norm_num)
        (by norm_num) ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hη)
      have hstep : u (k + 1) = dualPotentialStep A c (u k) (1 / 3) := by
        have he : u (k + 1) = (if dualCenterProximity A (polytopeSlack A c (u k)) < 3 / 4
          then u k else dualPotentialStep A c (u k) (1 / 3)) :=
          Function.iterate_succ_apply' _ _ _
        rw [he, ite_eq_right (not_lt_of_ge hη)]
      refine ⟨hstep ▸ hb.1, ?_⟩
      rw [hstep]
      have hb' :
          (1 / 3 : ℝ) * dualCenterProximity A (polytopeSlack A c (u k)) - 1 / 12 ≤
            pot (dualPotentialStep A c (u k) (1 / 3)) - pot (u k) := by
        convert hb.2 using 1
        norm_num
      push_cast
      linarith only [hb', hη, hpot]
  obtain ⟨hfeas, hmin⟩ := hind K le_rfl
  have hmax : pot (u K) ≤ pot ya := ha.potential_le hfeas
  have hceil : 6 * (pot ya - pot y) ≤ (⌈6 * (pot ya - pot y)⌉₊ : ℝ) := Nat.le_ceil _
  have hK : 6 * (pot ya - pot y) < (K : ℝ) := by
    dsimp only [K]
    push_cast
    linarith only [hceil]
  linarith only [hmin, hmax, hK]

end Ye
