/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.EReal.Basic
import NumlibSurface.Texts.Ye.Chapter09.Section02.ProjectedStep

/-!
# Ye, Section 9.2.1: The condition-based LCP iteration bound

An extended infimum includes the case where the initial point already
passes the gap test and the truncation is empty.

## Deviations from the source

* **§9.2.1, gap bound on the potential sublevel** (typo). The source prints $x^T s \le \psi^0/\rho$
  for $\log(x^T s) \le \psi^0/\rho$. See `Ye.lcpPotentialGap_le`.
* **Theorem 9.10** (generalization). Every $\rho > 0$ is allowed, with an explicit count, in place
  of $\rho = \theta(n)$. See `Ye.theorem_9_10`.
-/

open Matrix WithLp

namespace Ye

variable {n : Type*} [Fintype n]

/-- **Algorithm 9.2** of [ye1997interior]. Apply the projected update
while the gap is at least the specified tolerance. -/
noncomputable def algorithm_9_2 [DecidableEq n] (M : Matrix n n ℝ)
    (p₀ : (n → ℝ) × (n → ℝ)) (ρ ε : ℝ) : ℕ → (n → ℝ) × (n → ℝ)
  | 0 => p₀
  | k + 1 =>
    let p := algorithm_9_2 M p₀ ρ ε k
    if ε ≤ p.1 ⬝ᵥ p.2 then lcpPotentialStep M p ρ else p

/-- **Algorithm 9.2** of [ye1997interior]. Strict feasibility holds at
each iterate and at the stopping pair. -/
theorem algorithm_9_2_interior [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p₀ : (n → ℝ) × (n → ℝ)} {ρ ε : ℝ}
    (hp₀ : p₀ ∈ lcpPotentialInterior M q) (hν : 0 ≤ (Fintype.card n : ℝ) + ρ) (k : ℕ) :
    algorithm_9_2 M p₀ ρ ε k ∈ lcpPotentialInterior M q := by
  induction k with
  | zero => exact hp₀
  | succ k ih =>
    rw [algorithm_9_2]
    dsimp only
    split
    · exact lcpPotentialStep_interior ih hν
    · exact ih

/-- **§9.2.1** of [ye1997interior]. The potential sublevel gives an exponential upper bound on the
complementarity gap.

**Typo.** The source prints $x^T s \le \psi^0/\rho$ for $\psi(x,s) \le \psi^0$. The intended bound
is $\log(x^T s) \le \psi^0/\rho$, which follows from the arithmetic-geometric mean inequality as in
the preceding display; the declaration proves the sharper bound with $n \log n$ subtracted from
$\psi^0$. -/
theorem lcpPotentialGap_le [Nonempty n] {p : (n → ℝ) × (n → ℝ)} {ρ Ψ : ℝ}
    (hρ : 0 < ρ) (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2 i)
    (hpot : lpPrimalDualPotential ρ p.1 p.2 ≤ Ψ) :
    p.1 ⬝ᵥ p.2 ≤ Real.exp ((Ψ - (Fintype.card n : ℝ) * Real.log (Fintype.card n)) / ρ) :=
  (gap_le_exp_lpPrimalDualPotential hρ hx hs).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (sub_le_sub_right hpot _) hρ.le))

/-- **Equation (9.18)** of [ye1997interior]. The LCP condition number
is the infimum of squared projected norms on the strict feasible
potential sublevel with gap at least $\epsilon$. -/
noncomputable def lcpConditionNumber [DecidableEq n] (M : Matrix n n ℝ) (q : n → ℝ)
    (ρ Ψ ε : ℝ) : EReal :=
  sInf {r | ∃ p ∈ lcpPotentialInterior M q,
    ε ≤ p.1 ⬝ᵥ p.2 ∧ lpPrimalDualPotential ρ p.1 p.2 ≤ Ψ ∧
      r = ((‖(toLp 2 (lcpScaledGradient M p ρ) :
        EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ ^ 2 : ℝ) : EReal)}

/-- **Theorem 9.10** of [ye1997interior]. The fixed decrease is the
condition number capped at one, divided by twice the radius denominator. -/
noncomputable def lcpConditionDecrement (n : Type*) [Fintype n] (ρ : ℝ) (γ : EReal) : ℝ :=
  (min γ 1).toReal / (2 * (Fintype.card n + ρ + 2))

/-- **Theorem 9.10** of [ye1997interior]. The initial potential minus the
gap threshold, divided by the fixed decrease, bounds the iteration count. -/
noncomputable def lcpConditionIterationBound (n : Type*) [Fintype n]
    (ρ Ψ ε : ℝ) (γ : EReal) : ℕ :=
  let T := (Fintype.card n : ℝ) * Real.log (Fintype.card n) + ρ * Real.log ε
  ⌈(Ψ - T) / lcpConditionDecrement n ρ γ⌉₊ + 1

/-- **Theorem 9.10** of [ye1997interior], iteration bound. With positive condition number, the
actual LCP algorithm first passes the absolute gap test within the stated potential budget.

**Generalization.** The source takes $\rho = \theta(n)$ and states the count with $O(\cdot)$. The
declaration holds for every $\rho > 0$, gives the explicit count `Ye.lcpConditionIterationBound`,
and assumes a supplied strictly feasible start. -/
theorem theorem_9_10 [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p₀ : (n → ℝ) × (n → ℝ)} {ρ ε : ℝ}
    (hp₀ : p₀ ∈ lcpPotentialInterior M q) (hρ : 0 < ρ) (hε : 0 < ε)
    (hγ : 0 < lcpConditionNumber M q ρ (lpPrimalDualPotential ρ p₀.1 p₀.2) ε) :
    let Ψ := lpPrimalDualPotential ρ p₀.1 p₀.2
    let γ := lcpConditionNumber M q ρ Ψ ε
    let p := algorithm_9_2 M p₀ ρ ε
    ∃ k ≤ lcpConditionIterationBound n ρ Ψ ε γ, p k ∈ lcpPotentialInterior M q ∧
      (p k).1 ⬝ᵥ (p k).2 < ε ∧ ∀ j < k, ε ≤ (p j).1 ⬝ᵥ (p j).2 := by
  let p := algorithm_9_2 M p₀ ρ ε
  let Φ := fun x : (n → ℝ) × (n → ℝ) ↦ lpPrimalDualPotential ρ x.1 x.2
  let Ψ := Φ p₀
  let γ := lcpConditionNumber M q ρ Ψ ε
  let γ' : EReal := min γ 1
  let δ := lcpConditionDecrement n ρ γ
  let T := (Fintype.card n : ℝ) * Real.log (Fintype.card n) + ρ * Real.log ε
  let K := lcpConditionIterationBound n ρ Ψ ε γ
  let stop := fun k ↦ (p k).1 ⬝ᵥ (p k).2 < ε
  have hν : 0 ≤ (Fintype.card n : ℝ) + ρ := by positivity
  have hγ' : 0 < γ' := lt_min hγ (by norm_num)
  have hγ'top : γ' ≠ ⊤ := ne_of_lt ((min_le_right γ 1).trans_lt (EReal.coe_lt_top 1))
  have hγ'bot : γ' ≠ ⊥ := ne_of_gt ((show (⊥ : EReal) < 0 by norm_num).trans hγ')
  have hreal : (γ'.toReal : EReal) = γ' := EReal.coe_toReal hγ'top hγ'bot
  have hδ : 0 < δ := by
    change 0 < γ'.toReal / (2 * (Fintype.card n + ρ + 2))
    exact div_pos (EReal.toReal_pos hγ' hγ'top) (by positivity)
  have hfeas (k : ℕ) := algorithm_9_2_interior (ε := ε) hp₀ hν k
  have hdec (k : ℕ) (hk : ¬ stop k) (hΦ : Φ (p k) ≤ Ψ) :
      Φ (p (k + 1)) - Φ (p k) ≤ -δ := by
    let G := ‖(toLp 2 (lcpScaledGradient M (p k) ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖
    have hD : 0 ≤ 2 * ((Fintype.card n : ℝ) + ρ + 2) := by positivity
    have hgap : ε ≤ (p k).1 ⬝ᵥ (p k).2 := not_lt.mp hk
    have hγG : γ ≤ ((G ^ 2 : ℝ) : EReal) :=
      sInf_le ⟨p k, hfeas k, hgap, hΦ, rfl⟩
    have hG : γ'.toReal ≤ G ^ 2 :=
      EReal.coe_le_coe_iff.mp (hreal.symm ▸ (min_le_left γ 1).trans hγG)
    have h1 : γ'.toReal ≤ 1 :=
      EReal.coe_le_coe_iff.mp (hreal.symm ▸ (min_le_right γ 1))
    have hmin : δ ≤ min (G ^ 2 / (2 * ((Fintype.card n : ℝ) + ρ + 2)))
        (1 / (2 * ((Fintype.card n : ℝ) + ρ + 2))) :=
      le_min (div_le_div_of_nonneg_right hG hD) (div_le_div_of_nonneg_right h1 hD)
    have he : p (k + 1) = lcpPotentialStep M (p k) ρ := by
      change algorithm_9_2 M p₀ ρ ε (k + 1) = _
      rw [algorithm_9_2, ite_eq_left hgap]
    exact he.symm ▸ (lcpPotentialStep_decrease (hfeas k) hν).trans (neg_le_neg hmin)
  have hK : Ψ - T < (K : ℝ) * δ := by
    apply (div_lt_iff₀ hδ).mp
    have hceil := Nat.le_ceil ((Ψ - T) / δ)
    change _ < (↑(⌈(Ψ - T) / δ⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith only [hceil]
  have hstop : ∃ k ≤ K, stop k := by
    by_contra! hnone
    have hdrop (k : ℕ) (hk : k ≤ K) : Φ (p k) - Ψ ≤ -(k : ℝ) * δ := by
      induction k with
      | zero => simp [p, algorithm_9_2, Ψ]
      | succ k ih =>
        have hk' := Nat.le_of_succ_le hk
        have hi := ih hk'
        have hΦ : Φ (p k) ≤ Ψ := by
          linarith only [hi, mul_nonneg (Nat.cast_nonneg k) hδ.le]
        have hd := hdec k (hnone k hk') hΦ
        push_cast
        linarith only [hi, hd]
    have hp := hfeas K
    have hΦ : Φ (p K) < T := by linarith only [hdrop K le_rfl, hK]
    have hlog : (Φ (p K) - (Fintype.card n : ℝ) * Real.log (Fintype.card n)) / ρ <
        Real.log ε := by
      apply (div_lt_iff₀ hρ).mpr
      dsimp [T] at hΦ
      linarith only [hΦ]
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log hε] at hexp
    exact hnone K le_rfl ((lcpPotentialGap_le hρ hp.2.1 hp.2.2 le_rfl).trans_lt hexp)
  have hex : ∃ k, stop k := ⟨hstop.choose, hstop.choose_spec.2⟩
  refine ⟨Nat.find hex, (Nat.find_min' hex hstop.choose_spec.2).trans hstop.choose_spec.1,
    hfeas _, Nat.find_spec hex, ?_⟩
  exact fun j hj ↦ not_lt.mp (Nat.find_min hex hj)

end Ye
