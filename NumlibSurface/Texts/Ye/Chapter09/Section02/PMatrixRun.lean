/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02.PMatrixCondition
import NumlibSurface.Texts.Ye.Chapter09.Section02.PolynomialBudget

/-!
# Ye, Section 9.2.3: The P-matrix iteration bound

The uniform projected-norm lower bound supplies the reciprocal
condition number in the exact LCP budget.

## Deviations from the source

* **Theorem 9.20** (reading). The assumption $\psi(x^0,s^0) \le O(n \log n)$ is made explicit and
  retained in the count. See `Ye.theorem_9_20`.
-/

open Matrix

namespace Ye

/-- **Theorem 9.20** of [ye1997interior]. When the least symmetric
eigenvalue is negative, the reciprocal residual bound is the maximum
of the stated eigenvalue ratio and one. -/
theorem lcpPMatrixReciprocalBound_eq {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsPMatrix M) :
    1 / lcpPMatrixResidualBound M =
      if lcpLeastSymmetricEigenvalue M < 0 then
        max (|lcpLeastSymmetricEigenvalue M| / ((Fintype.card n : ℝ) * pMatrixNumber M)) 1
      else 1 := by
  let a := (Fintype.card n : ℝ) * pMatrixNumber M
  let b := |lcpLeastSymmetricEigenvalue M|
  have hcard : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : 0 < a := mul_pos hcard (pMatrixNumber_pos hM)
  unfold lcpPMatrixResidualBound
  by_cases he : lcpLeastSymmetricEigenvalue M < 0
  · rw [ite_eq_left he, ite_eq_left he]
    change 1 / min (a / b) 1 = max (b / a) 1
    have hb : 0 < b := abs_pos.mpr he.ne
    by_cases hab : a ≤ b
    · rw [min_eq_left ((div_le_one hb).2 hab), max_eq_left ((one_le_div ha).2 hab)]
      rw [div_div_eq_mul_div, one_mul]
    · have hba := (le_of_not_ge hab)
      rw [min_eq_right ((one_le_div hb).2 hba), max_eq_right ((div_le_one ha).2 hba), div_one]
  · simp only [ite_eq_right he, div_one]

/-- **Theorem 9.20** of [ye1997interior]. The actual P-matrix run has the condition-based iteration
bound and the counted cubic normal-solve work at every accepted update.

**Reading.** The source assumes $\psi(x^0,s^0) \le O(n \log n)$ and states the count with
$O(\cdot)$. Here the initial potential is at most $n \log n + B$ with an explicit $B \ge 0$, and the
explicit count retains $B$. -/
theorem theorem_9_20 {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {p₀ : (Fin n → ℝ) × (Fin n → ℝ)}
    {ε B : ℝ} (hp₀ : p₀ ∈ lcpPotentialInterior M q) (hM : IsPMatrix M)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B)
    (hinit : let ρ : ℝ := 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))
      lpPrimalDualPotential ρ p₀.1 p₀.2 ≤ (n : ℝ) * Real.log n + B) :
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let ρ : ℝ := 2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ))
    let R := 1 / lcpPMatrixResidualBound M
    let p := algorithm_9_2 M p₀ ρ ε
    ∃ k, p k ∈ lcpPotentialInterior M q ∧ (p k).1 ⬝ᵥ (p k).2 < ε ∧
      (∀ j < k, ε ≤ (p j).1 ⬝ᵥ (p j).2) ∧
      (k : ℝ) ≤ 2 + 14 * (n : ℝ) * R * (B + 4 * (n : ℝ) * Real.log (1 / ε)) ∧
      (∑ j ∈ Finset.range k, (lcpDensePotentialMultiplier M (p j) ρ).2) ≤ k * (28 * n ^ 3) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let N : ℝ := n
  let ρ : ℝ := 2 * N + Real.sqrt (2 * N)
  let V := lcpPMatrixResidualBound M
  let R := 1 / V
  let L := Real.log (1 / ε)
  let Ψ := lpPrimalDualPotential ρ p₀.1 p₀.2
  let γ := lcpConditionNumber M q ρ Ψ ε
  let p := algorithm_9_2 M p₀ ρ ε
  have hN : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast hn
  have hρ : 0 < ρ := by dsimp [ρ]; linarith only [hN, Real.sqrt_nonneg (2 * N)]
  have hρ₄ : ρ ≤ 4 * N := by
    have hN₀ : 0 ≤ N := zero_le_one.trans hN
    have hquad := mul_nonneg hN₀ (sub_nonneg.mpr hN)
    have hs : Real.sqrt (2 * N) ≤ 2 * N := Real.sqrt_le_iff.2
      ⟨by linarith only [hN], by nlinarith only [hquad, hN]⟩
    dsimp [ρ]
    linarith only [hs]
  have hV : 0 < V := lcpPMatrixResidualBound_pos hM
  have hV₁ : V ≤ 1 := by
    dsimp only [V, lcpPMatrixResidualBound]
    split
    · exact min_le_right _ _
    · exact le_rfl
  have hR : 1 ≤ R := (one_le_div hV).2 hV₁
  have hγ : (V : EReal) ≤ γ :=
    proposition_9_17 hM (by simp only [Fintype.card_fin]; exact le_rfl)
  have hγ₀ : 0 < γ := (EReal.coe_lt_coe_iff.2 hV).trans_le hγ
  have hrecip : ((1 / R : ℝ) : EReal) ≤ γ := by
    change ((1 / (1 / V) : ℝ) : EReal) ≤ _
    rw [div_div_eq_mul_div, one_mul, div_one]
    exact hγ
  obtain ⟨k, hk, hp, hstop, hprev⟩ := theorem_9_10 hp₀ hρ hε hγ₀
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hε).mpr hε₁)
  have hlog : L = -Real.log ε := by simp [L, Real.log_div one_ne_zero hε.ne']
  have hBN : 0 ≤ B + 4 * N * L := by positivity
  have hbudget : Ψ - ((Fintype.card (Fin n) : ℝ) * Real.log (Fintype.card (Fin n)) +
      ρ * Real.log ε) ≤ B + 4 * N * L := by
    simp only [Fintype.card_fin]
    have hi := mul_le_mul_of_nonneg_right hρ₄ hL
    dsimp only [Ψ]
    linarith only [hinit, hi, show ρ * L = ρ * -Real.log ε by rw [hlog]]
  have hK := lcpConditionIterationBound_le (Fin n) hρ.le hBN hR hrecip hbudget
  simp only [Fintype.card_fin] at hK
  have hk' : (k : ℝ) ≤ 2 + 14 * N * R * (B + 4 * N * L) := by
    refine (Nat.cast_le.2 hk).trans (hK.trans ?_)
    have hfactor : 2 * (N + ρ + 2) ≤ 14 * N := by linarith only [hN, hρ₄]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfactor (zero_lt_one.trans_le hR).le) hBN) 2
  refine ⟨k, hp, hstop, hprev, hk', ?_⟩
  calc
    _ ≤ ∑ _j ∈ Finset.range k, 28 * n ^ 3 :=
      Finset.sum_le_sum fun j _ ↦ theorem_9_10_arithmetic hn M (p j) ρ
    _ = _ := by simp

end Ye
