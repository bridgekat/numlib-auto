/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section04

/-!
# Ye, Section 5.4: Algorithm 5.2

Algorithm 5.2 of [ye1997interior] starts at $\rho(0, e, e)$, solves the Newton equations with the
infeasible residuals and centering parameter $\gamma$, and takes the largest step that keeps the
iterate in $\mathcal{N}(\eta)$ and satisfies the gap envelope
$(x + \alpha d_x)^T(s + \alpha d_s) \le (1 - \alpha(1 - \gamma))x^Ts$. Both residuals contract by
the factor $1 - \alpha$ (Equation (5.18)). The exact gap is
$(1 - \alpha(1 - \gamma))x^Ts + \alpha^2 d_x^Td_s$, so the envelope holds at a positive step exactly
when $d_x^Td_s \le 0$, and Lemma 5.15 fails without this sign condition.

## Main definitions

* Algorithm 5.2, `Ye.infeasibleInteriorRun`: the runs of Algorithm 5.2.

## Main results

* Equation (5.18) and Exercise 5.9, `Ye.infeasibleInteriorTrial_residuals`: the residuals contract
  by the same factor.
* `Ye.infeasibleInteriorTrial_gapEnvelope_iff`: the envelope holds at a positive step exactly when
  $d_x^Td_s \le 0$.
* `Ye.lemma_5_15_counterexample`: the absolute bounds of Lemma 5.15 do not give a positive step.

## Deviations from the source

* **Algorithm 5.2** (typo). The source prints a strict radius guard, which fails at the start; the
  guard is non-strict. See `Ye.infeasibleInteriorRun`.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The original variables and their common residual scale. -/
structure InfeasibleInteriorState (m n : Type*) where
  /-- Primal vector. -/
  x : n → ℝ
  /-- Equality multiplier. -/
  y : m → ℝ
  /-- Dual slack vector. -/
  s : n → ℝ
  /-- Common factor on the initial residuals. -/
  theta : ℝ

/-- The prescribed initialization in Algorithm 5.2. -/
def infeasibleInteriorStart (ρ : ℝ) : InfeasibleInteriorState m n :=
  ⟨fun _ ↦ ρ, 0, fun _ ↦ ρ, 1⟩

/-- The affine and complementarity Newton equations of Algorithm 5.2. -/
def infeasibleInteriorNewtonSystem (P : LinearProgram m n) (q : InfeasibleInteriorState m n)
    (γ : ℝ) (d : (n → ℝ) × ((m → ℝ) × (n → ℝ))) : Prop :=
  P.A *ᵥ d.1 = P.b - P.A *ᵥ q.x ∧
  P.Aᵀ *ᵥ d.2.1 + d.2.2 = P.c - (P.Aᵀ *ᵥ q.y + q.s) ∧
  ∀ j, q.x j * d.2.2 j + q.s j * d.1 j =
    γ * ((q.x ⬝ᵥ q.s) / Fintype.card n) - q.x j * q.s j

/-- Take a common step along the infeasible Newton direction. -/
def infeasibleInteriorTrial (q : InfeasibleInteriorState m n)
    (d : (n → ℝ) × ((m → ℝ) × (n → ℝ))) (α : ℝ) : InfeasibleInteriorState m n :=
  ⟨q.x + α • d.1, q.y + α • d.2.1, q.s + α • d.2.2, (1 - α) * q.theta⟩

/-- The sum of absolute values of the primal vector and dual slack. -/
noncomputable def infeasibleInteriorOneNorm (q : InfeasibleInteriorState m n) : ℝ :=
  (∑ j, |q.x j|) + ∑ j, |q.s j|

/-- The loop guard of Algorithm 5.2: the gap $x^Ts$ exceeds $\epsilon$, and
$\|(x, s)\|_1 \le 2 x^Ts / (\theta \rho)$. -/
def infeasibleInteriorGuard (ρ ε : ℝ) (q : InfeasibleInteriorState m n) : Prop :=
  ε < q.x ⬝ᵥ q.s ∧ infeasibleInteriorOneNorm q ≤ 2 / (q.theta * ρ) * (q.x ⬝ᵥ q.s)

/-- The line search tests the entire step interval in the one-sided
neighborhood and uses the gap envelope printed in Algorithm 5.2. -/
def infeasibleInteriorAdmissible (P : LinearProgram m n) (ρ η γ : ℝ)
    (q : InfeasibleInteriorState m n) (d : (n → ℝ) × ((m → ℝ) × (n → ℝ))) : Set ℝ :=
  let q₀ : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
  {t ∈ Icc (0 : ℝ) 1 | ∀ α ∈ Icc 0 t,
    let r := infeasibleInteriorTrial q d α
    (r.x, (r.y, r.s)) ∈ infeasibleStartingNeighborhood P q₀.x (q₀.y, q₀.s) η ∧
      r.x ⬝ᵥ r.s ≤ (1 - α * (1 - γ)) * (q.x ⬝ᵥ q.s)}

/-- **Algorithm 5.2** of [ye1997interior], with the printed gap envelope. Starting from
$(y^0, x^0, s^0) = \rho(0, e, e)$ and $\theta^0 = 1$, while the guard
`Ye.infeasibleInteriorGuard` holds, the iteration solves the Newton equations with centering
parameter $\gamma$ and takes the greatest step $\bar\alpha \in [0, 1]$ such that every
$\alpha \in [0, \bar\alpha]$ keeps the trial point in $\mathcal{N}(\eta)$ and satisfies
$(x + \alpha d_x)^T(s + \alpha d_s) \le (1 - \alpha(1 - \gamma)) x^Ts$. A run is extended by
its terminal point after the guard fails.

**Typo.** The source prints the strict radius guard
$\|(x^k, s^k)\|_1 < 2 (x^k)^T s^k / (\theta^k \rho)$, which holds with equality at the
prescribed start (`Ye.infeasibleInteriorStart_guard_equality`), so that the printed loop
never runs. The proof of Theorem 5.14 derives the non-strict inequality, which is the guard
here. -/
def infeasibleInteriorRun (P : LinearProgram m n) (ρ η γ ε : ℝ)
    (run : ℕ → InfeasibleInteriorState m n) : Prop :=
  run 0 = infeasibleInteriorStart ρ ∧ ∀ k,
    (infeasibleInteriorGuard ρ ε (run k) →
      ∃ d, infeasibleInteriorNewtonSystem P (run k) γ d ∧
        ∃ α, IsGreatest (infeasibleInteriorAdmissible P ρ η γ (run k) d) α ∧
          run (k + 1) = infeasibleInteriorTrial (run k) d α) ∧
    (¬ infeasibleInteriorGuard ρ ε (run k) → run (k + 1) = run k)

/-- **Equation (5.18)** of [ye1997interior]. The two residuals contract
by the same factor along any infeasible Newton direction. -/
theorem infeasibleInteriorTrial_residuals {P : LinearProgram m n} {q : InfeasibleInteriorState m n}
    {γ : ℝ} {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q γ d) (α : ℝ) :
    let r := infeasibleInteriorTrial q d α
    P.A *ᵥ r.x - P.b = (1 - α) • (P.A *ᵥ q.x - P.b) ∧
      P.Aᵀ *ᵥ r.y + r.s - P.c = (1 - α) • (P.Aᵀ *ᵥ q.y + q.s - P.c) := by
  dsimp [infeasibleInteriorTrial]
  constructor
  · rw [mulVec_add, mulVec_smul, hd.1, sub_smul, one_smul, smul_sub, smul_sub]
    abel
  · rw [mulVec_add, mulVec_smul, add_add_add_comm, ← smul_add, hd.2.1,
      sub_smul, one_smul, smul_sub, smul_sub]
    abel

/-- The exact gap contains a quadratic cross term. -/
theorem infeasibleInteriorTrial_gap [Nonempty n] {P : LinearProgram m n}
    {q : InfeasibleInteriorState m n} {γ : ℝ} {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q γ d) (α : ℝ) :
    let r := infeasibleInteriorTrial q d α
    r.x ⬝ᵥ r.s = (1 - α * (1 - γ)) * (q.x ⬝ᵥ q.s) + α ^ 2 * (d.1 ⬝ᵥ d.2.2) := by
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset n) = Finset.univ) fun j _ ↦ hd.2.2 j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  change q.x ⬝ᵥ d.2.2 + q.s ⬝ᵥ d.1 =
    ↑(Fintype.card n) * (γ * ((q.x ⬝ᵥ q.s) / ↑(Fintype.card n))) - q.x ⬝ᵥ q.s at hsum
  rw [dotProduct_comm q.s d.1] at hsum
  have hn : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have hlin : q.x ⬝ᵥ d.2.2 + d.1 ⬝ᵥ q.s = (γ - 1) * (q.x ⬝ᵥ q.s) := by
    rw [hsum]
    field_simp [hn]
  simp only [infeasibleInteriorTrial, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  linear_combination α * hlin

/-- At a positive step, the printed gap envelope holds exactly when the
cross term is nonpositive. -/
theorem infeasibleInteriorTrial_gapEnvelope_iff [Nonempty n] {P : LinearProgram m n}
    {q : InfeasibleInteriorState m n} {γ α : ℝ}
    {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q γ d) (hα : 0 < α) :
    let r := infeasibleInteriorTrial q d α
    r.x ⬝ᵥ r.s ≤ (1 - α * (1 - γ)) * (q.x ⬝ᵥ q.s) ↔ d.1 ⬝ᵥ d.2.2 ≤ 0 := by
  dsimp only
  rw [infeasibleInteriorTrial_gap hd α, add_le_iff_nonpos_right]
  constructor
  · intro h
    exact le_of_not_gt fun hp ↦ (not_lt_of_ge h) (mul_pos (pow_pos hα _) hp)
  · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)

omit [Fintype m] in
/-- The radius test of Algorithm 5.2 holds with equality at the prescribed start:
$\|(x^0, s^0)\|_1 = 2 (x^0)^T s^0 / (\theta^0 \rho)$ for $\rho > 0$. -/
theorem infeasibleInteriorStart_guard_equality {ρ : ℝ} (hρ : 0 < ρ) :
    let q : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
    infeasibleInteriorOneNorm q = 2 / (q.theta * ρ) * (q.x ⬝ᵥ q.s) := by
  simp [infeasibleInteriorStart, infeasibleInteriorOneNorm, abs_of_pos hρ,
    dotProduct, nsmul_eq_mul]
  field_simp [hρ.ne']
  ring

/-- **Lemma 5.15** of [ye1997interior], counterexample. For a one-variable LP with
$\eta = \gamma = 1/2$, a point in $\mathcal{N}(1/2)$ and its Newton direction satisfy both absolute
bounds of the lemma, but no positive step satisfies the printed gap envelope, so that
$\bar\alpha = 0$. -/
theorem lemma_5_15_counterexample :
    ∃ (P : LinearProgram Unit Unit) (q : InfeasibleInteriorState Unit Unit)
      (d : (Unit → ℝ) × ((Unit → ℝ) × (Unit → ℝ))),
      (q.x, (q.y, q.s)) ∈ infeasibleStartingNeighborhood P
        (fun _ ↦ 1) (0, fun _ ↦ 1) (1 / 2) ∧
      infeasibleInteriorNewtonSystem P q (1 / 2) d ∧
      (∀ j, |d.1 j * d.2.2 j - (1 / 2) * (d.1 ⬝ᵥ d.2.2) / Fintype.card Unit| ≤ 1 / 2) ∧
      |d.1 ⬝ᵥ d.2.2| ≤ 1 / 2 ∧
      ∀ α ∈ infeasibleInteriorAdmissible P 1 (1 / 2) (1 / 2) q d, α = 0 := by
  let P : LinearProgram Unit Unit := ⟨1, fun _ ↦ 3 / 4, fun _ ↦ 3 / 4⟩
  let q : InfeasibleInteriorState Unit Unit := infeasibleInteriorStart 1
  let d : (Unit → ℝ) × ((Unit → ℝ) × (Unit → ℝ)) :=
    (fun _ ↦ -1 / 4, 0, fun _ ↦ -1 / 4)
  have hd : infeasibleInteriorNewtonSystem P q (1 / 2) d := by
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      norm_num [P, q, d, infeasibleInteriorStart, dotProduct, Pi.sub_apply, Pi.add_apply]
  refine ⟨P, q, d, ?_, hd, ?_, ?_, ?_⟩
  · norm_num [infeasibleStartingNeighborhood, q, infeasibleInteriorStart, dotProduct]
  · intro j
    norm_num [d, dotProduct]
  · norm_num [d, dotProduct]
  · intro α hα
    by_contra hne
    have ha : 0 < α := lt_of_le_of_ne hα.1.1 (Ne.symm hne)
    have he := (hα.2 α ⟨hα.1.1, le_rfl⟩).2
    have hc := (infeasibleInteriorTrial_gapEnvelope_iff hd ha).mp he
    norm_num [d, dotProduct] at hc

end Ye
