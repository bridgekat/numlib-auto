/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section05

/-!
# Ye, Section 5.4: Infeasible-starting algorithm

Section 5.4 of [ye1997interior] starts from $x^0 > 0$, $s^0 > 0$ and $y^0$ that need not be
feasible. Theorem 5.13 concerns the infeasible central system
$$Xs = \mu e, \quad Ax - b = \nu(Ax^0 - b), \quad A^Ty + s - c = \nu(A^Ty^0 + s^0 - c),$$
which is the central system of the linear program with data $b + \nu(Ax^0 - b)$ and
$c + \nu(A^Ty^0 + s^0 - c)$. This module proves Theorem 5.13 under strict feasibility of that
program, which holds for $0 < \nu \le 1$ when (LP) and (LD) are feasible, and defines the infeasible
central path and its neighborhood $\mathcal{N}(\eta)$.

## Main definitions

* §5.4, `Ye.infeasibleCentralSystem`: the infeasible central system.
* §5.4, `Ye.infeasibleStartingNeighborhood`: the neighborhood $\mathcal{N}(\eta)$.

## Main results

* Theorem 5.13, `Ye.theorem_5_13`: with independent rows and a strictly feasible shifted program,
  the system has a unique solution.
* `Ye.theorem_5_13_of_feasible`: the same for $0 < \nu \le 1$ when (LP) and (LD) are feasible.
* `Ye.theorem_5_13_counterexample`: the system can have no solution for $\nu > 1$.

## Deviations from the source

* **Theorem 5.13** (correction). Existence needs strict feasibility of the shifted program, which
  can fail for $\nu > 1$. See `Ye.theorem_5_13` and `Ye.theorem_5_13_counterexample`.
-/

namespace Ye

open Matrix Set

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Shift the LP data by the scaled residuals of the prescribed starting pair. -/
def infeasibleStartingLP (P : LinearProgram m n) (x₀ : n → ℝ)
    (ys₀ : (m → ℝ) × (n → ℝ)) (ν : ℝ) : LinearProgram m n :=
  ⟨P.A, P.b + ν • (P.A *ᵥ x₀ - P.b), P.c + ν • (P.Aᵀ *ᵥ ys₀.1 + ys₀.2 - P.c)⟩

/-- **§5.4** of [ye1997interior]. The infeasible central system is the
ordinary central system of the LP with modified right-hand side and cost. -/
def infeasibleCentralSystem (P : LinearProgram m n) (x₀ : n → ℝ)
    (ys₀ : (m → ℝ) × (n → ℝ)) (μ ν : ℝ)
    (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) : Prop :=
  IsLPCentralPoint (infeasibleStartingLP P x₀ ys₀ ν) μ x ys

/-- The equivalent equations express the original residuals as multiples of
their starting values. -/
theorem infeasibleCentralSystem_iff (P : LinearProgram m n)
    (x₀ : n → ℝ) (ys₀ : (m → ℝ) × (n → ℝ)) (μ ν : ℝ)
    (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) :
    infeasibleCentralSystem P x₀ ys₀ μ ν x ys ↔
      (P.A *ᵥ x - P.b = ν • (P.A *ᵥ x₀ - P.b) ∧ ∀ j, 0 < x j) ∧
      (P.Aᵀ *ᵥ ys.1 + ys.2 - P.c = ν • (P.Aᵀ *ᵥ ys₀.1 + ys₀.2 - P.c) ∧
        ∀ j, 0 < ys.2 j) ∧
      0 < μ ∧ ∀ j, x j * ys.2 j = μ := by
  unfold infeasibleCentralSystem IsLPCentralPoint
  rw [LinearProgram.mem_primalInterior, LinearProgram.mem_dualInterior]
  simp only [infeasibleStartingLP, sub_eq_iff_eq_add,
    add_comm (ν • (P.A *ᵥ x₀ - P.b)) P.b,
    add_comm (ν • (P.Aᵀ *ᵥ ys₀.1 + ys₀.2 - P.c)) P.c]

/-- **Theorem 5.13** of [ye1997interior], with the necessary strict
feasibility condition on the shifted LP. A full-row-rank matrix then
gives a unique positive central point for every positive parameter.

**Correction.** The source asserts a unique solution for every $x^0 > 0$, $s^0 > 0$, $y^0$
and every $\mu, \nu > 0$. The system is the central system of the LP with data
$b + \nu(Ax^0 - b)$ and $c + \nu(A^Ty^0 + s^0 - c)$, which need not be strictly feasible:
`Ye.theorem_5_13_counterexample` gives a one-dimensional LP with independent rows and
feasible primal and dual problems with no solution at $\nu = 3$. Here the shifted LP is
assumed strictly feasible; `Ye.theorem_5_13_of_feasible` shows that this holds for
$0 < \nu \le 1$ when the original problems are feasible. -/
theorem theorem_5_13 (P : LinearProgram m n) (hA : Function.Injective P.Aᵀ.mulVec)
    (x₀ : n → ℝ) (ys₀ : (m → ℝ) × (n → ℝ)) {μ ν : ℝ} (hμ : 0 < μ)
    (hp : (infeasibleStartingLP P x₀ ys₀ ν).primalInterior.Nonempty)
    (hd : (infeasibleStartingLP P x₀ ys₀ ν).dualInterior.Nonempty) :
    ∃! p : (n → ℝ) × ((m → ℝ) × (n → ℝ)), infeasibleCentralSystem P x₀ ys₀ μ ν p.1 p.2 :=
  theorem_2_16 (P := infeasibleStartingLP P x₀ ys₀ ν) hA hp hd hμ

/-- A convex combination with a positive starting pair makes both shifted
problems strictly feasible when the original programs are feasible and
the residual multiplier is in $(0,1]$. -/
theorem infeasibleStartingLP_strict_of_feasible {P : LinearProgram m n}
    {x₀ : n → ℝ} {ys₀ : (m → ℝ) × (n → ℝ)}
    (hx₀ : ∀ j, 0 < x₀ j) (hs₀ : ∀ j, 0 < ys₀.2 j)
    (hp : P.primalFeasible.Nonempty) (hd : P.dualFeasible.Nonempty) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) :
    (infeasibleStartingLP P x₀ ys₀ ν).primalInterior.Nonempty ∧
      (infeasibleStartingLP P x₀ ys₀ ν).dualInterior.Nonempty := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨ys, hys⟩ := hd
  let α := 1 - ν
  have hα : 0 ≤ α := sub_nonneg.mpr hν₁
  let Q := infeasibleStartingLP P x₀ ys₀ ν
  constructor
  · refine ⟨α • x + ν • x₀, Q.mem_primalInterior.mpr ⟨?_, fun j ↦ ?_⟩⟩
    · change P.A *ᵥ (α • x + ν • x₀) = P.b + ν • (P.A *ᵥ x₀ - P.b)
      rw [mulVec_add, mulVec_smul, mulVec_smul, hx.1, smul_sub]
      unfold α
      rw [sub_smul, one_smul]
      abel
    · change 0 < α * x j + ν * x₀ j
      exact add_pos_of_nonneg_of_pos (mul_nonneg hα (hx.2 j)) (mul_pos hν₀ (hx₀ j))
  · refine ⟨(α • ys.1 + ν • ys₀.1, α • ys.2 + ν • ys₀.2),
      Q.mem_dualInterior.mpr ⟨?_, fun j ↦ ?_⟩⟩
    · change P.Aᵀ *ᵥ (α • ys.1 + ν • ys₀.1) + (α • ys.2 + ν • ys₀.2) =
        P.c + ν • (P.Aᵀ *ᵥ ys₀.1 + ys₀.2 - P.c)
      rw [mulVec_add, mulVec_smul, mulVec_smul, add_add_add_comm, ← smul_add, ← smul_add,
        hys.1, smul_sub]
      unfold α
      rw [sub_smul, one_smul]
      abel
    · change 0 < α * ys.2 j + ν * ys₀.2 j
      exact add_pos_of_nonneg_of_pos (mul_nonneg hα (hys.2 j)) (mul_pos hν₀ (hs₀ j))

/-- A feasible original primal-dual pair gives the claimed infeasible
central point at every positive complementarity parameter and residual
multiplier at most one. -/
theorem theorem_5_13_of_feasible {P : LinearProgram m n} (hA : Function.Injective P.Aᵀ.mulVec)
    {x₀ : n → ℝ} {ys₀ : (m → ℝ) × (n → ℝ)} (hx₀ : ∀ j, 0 < x₀ j) (hs₀ : ∀ j, 0 < ys₀.2 j)
    (hp : P.primalFeasible.Nonempty) (hd : P.dualFeasible.Nonempty)
    {μ ν : ℝ} (hμ : 0 < μ) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) :
    ∃! p : (n → ℝ) × ((m → ℝ) × (n → ℝ)), infeasibleCentralSystem P x₀ ys₀ μ ν p.1 p.2 := by
  obtain ⟨hp', hd'⟩ := infeasibleStartingLP_strict_of_feasible hx₀ hs₀ hp hd hν₀ hν₁
  exact theorem_5_13 P hA x₀ ys₀ hμ hp' hd'

/-- **Theorem 5.13** of [ye1997interior], counterexample. For the LP minimizing $x$ subject
to $x = 1$, $x \ge 0$, which has independent rows and feasible primal and dual problems,
and the start $x^0 = 1/2$, $y^0 = 0$, $s^0 = 1$, the infeasible central system has no
solution at $\mu = 1$ and $\nu = 3$. -/
theorem theorem_5_13_counterexample :
    ∃ (P : LinearProgram Unit Unit) (x₀ : Unit → ℝ) (ys₀ : (Unit → ℝ) × (Unit → ℝ)),
      Function.Injective P.Aᵀ.mulVec ∧ P.primalFeasible.Nonempty ∧ P.dualFeasible.Nonempty ∧
      (∀ j, 0 < x₀ j) ∧ (∀ j, 0 < ys₀.2 j) ∧
      ¬ ∃ x ys, infeasibleCentralSystem P x₀ ys₀ 1 3 x ys := by
  let P : LinearProgram Unit Unit := ⟨1, 1, 1⟩
  let x₀ : Unit → ℝ := fun _ ↦ 1 / 2
  let ys₀ : (Unit → ℝ) × (Unit → ℝ) := (0, 1)
  refine ⟨P, x₀, ys₀, ?_, ⟨1, ?_⟩, ⟨(0, 1), ?_⟩, ?_, ?_, ?_⟩
  · intro y z h
    simpa [P] using h
  · refine ⟨?_, by simp⟩
    change (1 : Matrix Unit Unit ℝ) *ᵥ (1 : Unit → ℝ) = 1
    rw [one_mulVec]
  · refine ⟨?_, by simp⟩
    change ((1 : Matrix Unit Unit ℝ)ᵀ) *ᵥ (0 : Unit → ℝ) + 1 = 1
    rw [mulVec_zero, zero_add]
  · intro j
    norm_num [x₀]
  · exact fun _ ↦ one_pos
  · rintro ⟨x, ys, h⟩
    have hr := (infeasibleCentralSystem_iff P x₀ ys₀ 1 3 x ys).mp h
    have he := congrFun hr.1.1 ()
    norm_num [P, x₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
    linarith only [he, hr.1.2 ()]

/-- The infeasible central path couples the residual multiplier to the
ratio of the current and initial complementarity gaps. -/
def infeasibleStartingCentralPath (P : LinearProgram m n) (x₀ : n → ℝ)
    (ys₀ : (m → ℝ) × (n → ℝ)) : Set ((n → ℝ) × ((m → ℝ) × (n → ℝ))) :=
  {p | ∃ μ > 0, infeasibleCentralSystem P x₀ ys₀ μ
    ((p.1 ⬝ᵥ p.2.2) / (x₀ ⬝ᵥ ys₀.2)) p.1 p.2}

/-- **§5.4** of [ye1997interior]. The infeasible neighborhood combines a
one-sided product bound with relative Euclidean bounds on both residuals.
The inequalities remain defined when an initial residual is zero. -/
def infeasibleStartingNeighborhood (P : LinearProgram m n) (x₀ : n → ℝ)
    (ys₀ : (m → ℝ) × (n → ℝ)) (η : ℝ) : Set ((n → ℝ) × ((m → ℝ) × (n → ℝ))) :=
  {p | (∀ j, 0 < p.1 j) ∧ (∀ j, 0 < p.2.2 j) ∧
    let μ := (p.1 ⬝ᵥ p.2.2) / Fintype.card n
    let ratio := (p.1 ⬝ᵥ p.2.2) / (x₀ ⬝ᵥ ys₀.2)
    (∀ j, η * μ ≤ p.1 j * p.2.2 j) ∧
      ‖(WithLp.toLp 2 (P.A *ᵥ p.1 - P.b) : EuclideanSpace ℝ m)‖ ≤
        ratio * ‖(WithLp.toLp 2 (P.A *ᵥ x₀ - P.b) : EuclideanSpace ℝ m)‖ ∧
      ‖(WithLp.toLp 2 (P.Aᵀ *ᵥ p.2.1 + p.2.2 - P.c) : EuclideanSpace ℝ n)‖ ≤
        ratio * ‖(WithLp.toLp 2 (P.Aᵀ *ᵥ ys₀.1 + ys₀.2 - P.c) : EuclideanSpace ℝ n)‖}


/-- At residual multiplier one, the positive starting pair is strictly
feasible for the shifted LP. -/
theorem infeasibleStartingLP_one {P : LinearProgram m n} {x₀ : n → ℝ}
    {ys₀ : (m → ℝ) × (n → ℝ)} (hx₀ : ∀ j, 0 < x₀ j) (hs₀ : ∀ j, 0 < ys₀.2 j) :
    x₀ ∈ (infeasibleStartingLP P x₀ ys₀ 1).primalInterior ∧
      ys₀ ∈ (infeasibleStartingLP P x₀ ys₀ 1).dualInterior := by
  let Q := infeasibleStartingLP P x₀ ys₀ 1
  refine ⟨Q.mem_primalInterior.mpr ⟨?_, hx₀⟩, Q.mem_dualInterior.mpr ⟨?_, hs₀⟩⟩
  · change P.A *ᵥ x₀ = P.b + (1 : ℝ) • (P.A *ᵥ x₀ - P.b)
    rw [one_smul]
    abel
  · change P.Aᵀ *ᵥ ys₀.1 + ys₀.2 =
      P.c + (1 : ℝ) • (P.Aᵀ *ᵥ ys₀.1 + ys₀.2 - P.c)
    rw [one_smul]
    abel

/-- At fixed parameters the strictly feasible shifted central system has a
bounded solution set under the full-row-rank hypothesis. -/
theorem infeasibleCentralSystem_isBounded (P : LinearProgram m n)
    (hA : Function.Injective P.Aᵀ.mulVec)
    (x₀ : n → ℝ) (ys₀ : (m → ℝ) × (n → ℝ)) {μ ν : ℝ} (hμ : 0 < μ)
    (hp : (infeasibleStartingLP P x₀ ys₀ ν).primalInterior.Nonempty)
    (hd : (infeasibleStartingLP P x₀ ys₀ ν).dualInterior.Nonempty) :
    Bornology.IsBounded {p : (n → ℝ) × ((m → ℝ) × (n → ℝ)) |
      infeasibleCentralSystem P x₀ ys₀ μ ν p.1 p.2} := by
  obtain ⟨p, hp', huniq⟩ := theorem_5_13 P hA x₀ ys₀ hμ hp hd
  have h : {q : (n → ℝ) × ((m → ℝ) × (n → ℝ)) |
      infeasibleCentralSystem P x₀ ys₀ μ ν q.1 q.2} = {p} := by
    ext q
    exact ⟨huniq q, fun hq ↦ (Set.mem_singleton_iff.mp hq).symm ▸ hp'⟩
  rw [h]
  exact Bornology.isBounded_singleton

end Ye
