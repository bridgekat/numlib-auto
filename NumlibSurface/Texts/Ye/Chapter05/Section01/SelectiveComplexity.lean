/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveRun

/-!
# Ye, Section 5.1: Iteration and arithmetic bounds for Algorithm 5.1

Theorem 5.2 of [ye1997interior] states that Algorithm 5.1 with $\rho = \sqrt n$ terminates in
$O(\sqrt n \log(R/\epsilon))$ iterations and uses $O(n^3 \log(R/\epsilon))$ arithmetic operations.
This module defines the iteration budget given by the initial potential and a dense arithmetic
charge for initialization, the trial evaluations and the rank-one updates, and proves Theorem 5.2.

## Main results

* Theorem 5.2, `Ye.theorem_5_2`: the first iterate with gap at most $\epsilon$ occurs within the
  iteration budget, and the total charge is $O(n^3 \log(R/\epsilon))$.

## Deviations from the source

* **Theorem 5.2** (reading). The work of the exact dual line search is a supplied charge of at most
  $L n^2 k$ after $k$ iterations. See `Ye.theorem_5_2`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]

/-- The available potential decrease above the tolerance includes the
initial analytic potential excess. -/
noncomputable def rankOnePotentialIterationBudget {P : LinearProgram m n}
    (q₀ : PrimalDualPotentialState P) (ε : ℝ) : ℝ :=
  let N := (Fintype.card n : ℝ)
  q₀.potential (Real.sqrt N) - N * Real.log N - Real.sqrt N * Real.log ε

/-- The first acceptable gap occurs within the potential budget divided by
the fixed decrease of the selective step. -/
theorem rankOnePotentialRun_firstExit {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) :
    let q := rankOnePotentialRun hA hε q₀
    ∃ k ≤ ⌈rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)⌉₊,
      (q k).point.gap ≤ ε ∧ ∀ j < k, ε < (q j).point.gap := by
  classical
  intro q
  let N := (Fintype.card n : ℝ)
  let ρ := Real.sqrt N
  let δ : ℝ := 9 / 250
  let budget := rankOnePotentialIterationBudget q₀ ε
  let K := ⌈budget / δ⌉₊
  have hδ : 0 < δ := by norm_num [δ]
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by
    change 0 < (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n))
  have hbudget : q₀.potential ρ = N * Real.log N + ρ * Real.log ε + budget := by
    change q₀.potential ρ = _ + (q₀.potential ρ - N * Real.log N - ρ * Real.log ε)
    ring
  have hK : budget ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hex : ∃ k ≤ K, (q k).point.gap ≤ ε := by
    by_contra! hnone
    have hdesc (k : ℕ) (hk : k ≤ K) :
        (q k).point.potential ρ ≤ q₀.potential ρ - (k : ℝ) * δ := by
      induction k with
      | zero =>
        change q₀.potential ρ ≤ q₀.potential ρ - (0 : ℕ) * δ
        simp
      | succ k ih =>
        have hstep : (q (k + 1)).point.potential ρ ≤ (q k).point.potential ρ - δ :=
          (rankOnePotentialRun_succ_step hA hε q₀ k).decreases hA (hnone (k + 1) hk)
        have ih' := ih ((Nat.le_succ k).trans hk)
        push_cast
        linarith only [hstep, ih']
    have hlast := (q K).point.potential_eq_barrierExcess_add_log_gap ρ
    have hbar := (q K).point.barrierExcess_nonneg
    have hlog := mul_lt_mul_of_pos_left (Real.log_lt_log hε (hnone K le_rfl)) hρ
    linarith only [hdesc K le_rfl, hlast, hbar, hlog, hbudget, hK]
  obtain ⟨j, hj, hgap⟩ := hex
  let h : ∃ k, (q k).point.gap ≤ ε := ⟨j, hgap⟩
  exact ⟨Nat.find h, (Nat.find_min' h hgap).trans hj, Nat.find_spec h,
    fun i hi ↦ lt_of_not_ge (Nat.find_min h hi)⟩

/-- A dense arithmetic charge for initialization, evaluation of the two
affine trial coefficient vectors and the fixed primal direction, and cached
rank-one updates. The separately supplied dual-search charge includes any
work needed to select a minimizing trial or a tolerance exit. A square
root in a step normalization is counted as one scalar operation. -/
def rankOnePotentialArithmeticCharge (m n k : ℕ) (updates search : ℝ) : ℝ :=
  12 * (m : ℝ) ^ 2 * n + 40 * ((m : ℝ) * n + n) * k + 16 * (m : ℝ) ^ 2 * updates + search

/-- **Theorem 5.2** of [ye1997interior], with an explicit charge for
Algorithm 5.1's exact dual line search. The first exit satisfies the
source iteration order; a quadratic per-iteration dual-search charge
gives the source total arithmetic order in the dense model.

**Reading.** The source does not count the work of the exact dual line search in Step 2 of
Algorithm 5.1. The theorem takes this work as a supplied cumulative charge of at most
$L n^2 k$ after $k$ iterations, and states the iteration and arithmetic orders with explicit
constants. -/
theorem theorem_5_2 {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A)
    (hmn : Fintype.card m ≤ Fintype.card n) {ε R C L : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 1 ≤ R) (hL : 0 ≤ L)
    (q₀ : PrimalDualPotentialState P)
    (hinitial :
      let N := (Fintype.card n : ℝ)
      q₀.potential (Real.sqrt N) ≤ N * Real.log N + C * Real.sqrt N * Real.log R)
    (search : ℕ → ℝ) (hsearch : ∀ k, search k ≤ L * (Fintype.card n : ℝ) ^ 2 * k) :
    let N := (Fintype.card n : ℝ)
    let q := rankOnePotentialRun hA hε q₀
    let B := (250 / 9 : ℝ) * (max C 1) * Real.sqrt N * Real.log (R / ε)
    ∃ k ≤ ⌈B⌉₊, (q k).point.gap ≤ ε ∧ (∀ j < k, ε < (q j).point.gap) ∧
      let updates := ∑ j ∈ Finset.range k,
        ((selectivePotentialResetIndices (q j) (q (j + 1)).point).card : ℝ)
      rankOnePotentialArithmeticCharge (Fintype.card m) (Fintype.card n) k
        updates (search k) ≤ N ^ 3 *
          (136 + L + (124 + L) * (250 / 9 : ℝ) * (max C 1) * Real.log (R / ε)) := by
  intro N q B
  let M := (Fintype.card m : ℝ)
  let r := Real.sqrt N
  let b := (250 / 9 : ℝ) * (max C 1) * Real.log (R / ε)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hMN : M ≤ N := by
    dsimp only [M, N]
    exact_mod_cast hmn
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := n)
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : 1 ≤ r := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hrN : r ≤ N := Real.sqrt_le_self_iff.mpr (Or.inr hN)
  have hr₂ : r * r = N := Real.mul_self_sqrt hN₀
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hlogε : 0 ≤ -Real.log ε :=
    neg_nonneg.mpr (Real.log_nonpos hε.le hε₁)
  have hlog : 0 ≤ Real.log (R / ε) := Real.log_nonneg ((one_le_div hε).mpr (hε₁.trans hR))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hbudget : rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ) ≤ B := by
    apply (div_le_iff₀ (by norm_num : 0 < (9 / 250 : ℝ))).mpr
    have hC := mul_le_mul_of_nonneg_right (le_max_left C 1) hlogR
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right C 1) hlogε
    have hS : C * Real.log R - Real.log ε ≤ (max C 1) * Real.log (R / ε) := by
      rw [Real.log_div hR₀.ne' hε.ne', mul_sub]
      linarith only [hC, h₁]
    have hp := mul_le_mul_of_nonneg_left hS hr
    change q₀.potential r - N * Real.log N - r * Real.log ε ≤ B * (9 / 250 : ℝ)
    have he : B * (9 / 250 : ℝ) = r * ((max C 1) * Real.log (R / ε)) := by
      dsimp only [B, r]
      ring
    rw [he]
    linarith only [hinitial, hp]
  obtain ⟨k, hk₀, hgap, hfirst⟩ := rankOnePotentialRun_firstExit hA hε q₀
  have hk := hk₀.trans (Nat.ceil_le_ceil hbudget)
  refine ⟨k, hk, hgap, hfirst, ?_⟩
  intro updates
  have hU : updates ≤ (11 / 4 : ℝ) * (k : ℝ) * r :=
    rankOnePotentialRun_updateCount_le hA hε q₀ k
  have hU₀ : 0 ≤ updates := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hk' : (k : ℝ) ≤ 1 + r * b := by
    have hc : (k : ℝ) ≤ (⌈B⌉₊ : ℝ) := by exact_mod_cast hk
    have hb : B + 1 = 1 + r * b := by dsimp only [B, r, b]; ring
    exact hc.trans ((Nat.ceil_lt_add_one hB).le.trans_eq hb)
  have hM₂ : M ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hM hMN 2
  have hcore : M * N + N ≤ 2 * N ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hMN hN₀
    have hn := mul_le_mul_of_nonneg_right hN hN₀
    nlinarith only [hm, hn]
  have hNN : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hcoef : 0 ≤ 124 + L := by positivity
  have hwork : rankOnePotentialArithmeticCharge (Fintype.card m) (Fintype.card n) k
      updates (search k) ≤ 12 * N ^ 3 + (124 + L) * N ^ 2 * r * k := by
    change 12 * M ^ 2 * N + 40 * (M * N + N) * k + 16 * M ^ 2 * updates + search k ≤ _
    have hinit := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM₂ (by norm_num : (0 : ℝ) ≤ 12)) hN₀
    have hsteps := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcore (by norm_num : (0 : ℝ) ≤ 40)) hNN
    have hprev : 80 * N ^ 2 * (k : ℝ) ≤ 80 * N ^ 2 * r * k := by
      have h := mul_le_mul_of_nonneg_left hr₁ (show 0 ≤ 80 * N ^ 2 by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right h hNN
    have hupdates := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ (by norm_num : (0 : ℝ) ≤ 16))
      hU hU₀ (by positivity : 0 ≤ 16 * N ^ 2)
    have hsrch : search k ≤ L * N ^ 2 * r * k := by
      have h := mul_le_mul_of_nonneg_left hr₁ (show 0 ≤ L * N ^ 2 by positivity)
      exact (hsearch k).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_right h hNN)
    linarith only [hinit, hsteps, hprev, hupdates, hsrch]
  have hku := mul_le_mul_of_nonneg_left hk' (show 0 ≤ (124 + L) * N ^ 2 * r by positivity)
  have hnr := mul_le_mul_of_nonneg_left hrN (show 0 ≤ (124 + L) * N ^ 2 by positivity)
  have he : (124 + L) * N ^ 2 * r * (1 + r * b) =
      (124 + L) * N ^ 2 * r + (124 + L) * N ^ 3 * b := by
    rw [mul_add, mul_one]
    rw [show (124 + L) * N ^ 2 * r * (r * b) = (124 + L) * N ^ 2 * (r * r) * b by ring, hr₂]
    ring
  rw [he] at hku
  have hh : 12 * N ^ 3 + (124 + L) * N ^ 2 * r * k ≤
      N ^ 3 * (136 + L + (124 + L) * b) := by
    linarith only [hku, hnr]
  have he' : (124 + L) * b =
      (124 + L) * (250 / 9 : ℝ) * (max C 1) * Real.log (R / ε) := by
    dsimp only [b]
    ring
  rw [he'] at hh
  exact hwork.trans hh

end Ye
