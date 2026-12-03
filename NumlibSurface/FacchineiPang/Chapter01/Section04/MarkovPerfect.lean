/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.MarkovPerfect

/-!
# Markov perfect equilibria

Section 1.4.3 of [facchinei2003finite] considers a symmetric alternating-move
pricing game. The complementarity equation maximizes the moving player's reward
and evaluates the waiting player's reward at the opponent's reaction probabilities.
-/

open Set MarkovPerfect

namespace FacchineiPang.Chapter01

variable {n : ℕ}

/-- Equation (1.4.10) of [facchinei2003finite]. The reaction probabilities in each
row sum to one. -/
def equation_1_4_10 (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i, ∑ j, X i j = 1

/-- The moving player's Bellman maximum, the first part of Equation (1.4.11)
of [facchinei2003finite]. -/
def equation_1_4_11_moving (P : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (v w : Fin n → ℝ) : Prop :=
  ∀ i, IsGreatest (range (fun j => P j i + δ * w j)) (v i)

/-- The waiting maximum printed in Equation (1.4.11) of [facchinei2003finite]. -/
def equation_1_4_11_waiting (P : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (v w : Fin n → ℝ) : Prop :=
  ∀ i, IsGreatest (range (fun j => P i j + δ * v j)) (w i)

/-- The two probability-weighted policy evaluations in Equation (1.4.12)
of [facchinei2003finite]. -/
def equation_1_4_12 (P X : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (v w : Fin n → ℝ) : Prop :=
  (∀ i, v i = movingReward P δ X w i) ∧ ∀ i, w i = waitingReward P δ X v i

/-- At an equilibrium, the moving reward satisfies the Bellman maximum. -/
theorem equation_1_4_11_moving_of_isEquilibrium {P X : Matrix (Fin n) (Fin n) ℝ}
    {δ : ℝ} {v w : Fin n → ℝ} (h : IsEquilibrium P δ X v w) : equation_1_4_11_moving P δ v w :=
  h.isGreatest_moving

/-- **Proposition 1.4.4** of [facchinei2003finite], with the waiting reward evaluated
against the opponent's strategy. A symmetric reaction matrix is an equilibrium if and
only if it extends to the solution of the printed nonlinear complementarity system.
The waiting maximum printed in Equation (1.4.11) is incompatible with that system. -/
theorem proposition_1_4_4 (P X : Matrix (Fin n) (Fin n) ℝ) {δ : ℝ}
    (hP : ∀ i j, 0 < P i j) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    (∃ v w : Fin n → ℝ, IsEquilibrium P δ X v w) ↔
      ∃ v w : Fin n → ℝ, Complementarity.IsNonlinearSolution (residual P δ) (pack X v w) :=
  exists_congr fun _ => exists_congr fun _ => isEquilibrium_iff_isNonlinearSolution hP hδ.le hδ₁

/-- A two-price counterexample to Proposition 1.4.4 with both maxima from
Equation (1.4.11). The NCP yields the waiting reward $8$ in state zero, while
maximizing over the opponent's actions would require a reward of at least $9.5$. -/
theorem proposition_1_4_4_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j => if i = 0 then if j = 0 then 4 else 5 else if j = 0 then 1 else 2
    let X : Matrix (Fin 2) (Fin 2) ℝ := fun _ j => if j = 0 then 1 else 0
    (∀ i j, 0 < P i j) ∧
      (∃ v w : Fin 2 → ℝ, Complementarity.IsNonlinearSolution (residual P (1 / 2)) (pack X v w)) ∧
      ¬ ∃ v w : Fin 2 → ℝ, equation_1_4_12 P X (1 / 2) v w ∧
        ∀ i j, P i j + (1 / 2 : ℝ) * v j ≤ w i := by
  dsimp only
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j => if i = 0 then if j = 0 then 4 else 5 else if j = 0 then 1 else 2
  let X : Matrix (Fin 2) (Fin 2) ℝ := fun _ j => if j = 0 then 1 else 0
  change (∀ i j, 0 < P i j) ∧
    (∃ v w : Fin 2 → ℝ, Complementarity.IsNonlinearSolution (residual P (1 / 2)) (pack X v w)) ∧
    ¬ ∃ v w : Fin 2 → ℝ, equation_1_4_12 P X (1 / 2) v w ∧
      ∀ i j, P i j + (1 / 2 : ℝ) * v j ≤ w i
  have hP (i j : Fin 2) : 0 < P i j := by
    fin_cases i <;> fin_cases j <;> norm_num [P]
  refine ⟨hP, ?_, ?_⟩
  · apply (proposition_1_4_4 P X hP (by norm_num) (by norm_num)).mp
    let v (i : Fin 2) : ℝ := if i = 0 then 8 else 9
    let w (i : Fin 2) : ℝ := if i = 0 then 8 else 5
    refine ⟨v, w, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> norm_num [X]
    · intro i
      norm_num [X, Fin.sum_univ_two]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [P, v, w]
    · intro i
      fin_cases i <;> norm_num [movingReward, Fin.sum_univ_two, P, X, v, w]
    · intro i
      fin_cases i <;> norm_num [waitingReward, Fin.sum_univ_two, P, X, v, w]
  · rintro ⟨v, w, he, hmax⟩
    have hv0 := he.1 0
    have hv1 := he.1 1
    have hw0 := he.2 0
    have hbad := hmax 0 1
    norm_num [movingReward, waitingReward, Fin.sum_univ_two, P, X] at hv0 hv1 hw0 hbad
    linarith

end FacchineiPang.Chapter01
