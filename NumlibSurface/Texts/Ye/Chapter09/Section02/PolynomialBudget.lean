/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionRun
import NumlibSurface.Texts.Ye.Chapter09.Section02.DenseNormalSolve

/-!
# Ye, Section 9.2.1: LCP arithmetic bound from the reciprocal condition number

The exact bound keeps the initial potential excess explicit, together
with the cost of forming and solving each dense normal equation.

## Deviations from the source

* **Corollary 9.11** (reading). Polynomial solvability is stated as an explicit arithmetic count
  from a supplied strictly feasible start. See `Ye.corollary_9_11`.
-/

open Matrix

namespace Ye

/-- **Theorem 9.10** of [ye1997interior]. Upper bounds for the initial
potential budget and the reciprocal condition number imply an explicit
iteration bound. -/
theorem lcpConditionIterationBound_le (n : Type*) [Fintype n]
    {ρ Ψ ε B R : ℝ} {γ : EReal}
    (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hR : 1 ≤ R) (hγ : ((1 / R : ℝ) : EReal) ≤ γ)
    (hpotential : Ψ - ((Fintype.card n : ℝ) * Real.log (Fintype.card n) + ρ * Real.log ε) ≤ B) :
    (lcpConditionIterationBound n ρ Ψ ε γ : ℝ) ≤ 2 + (2 * (Fintype.card n + ρ + 2)) * R * B := by
  let a : EReal := min γ 1
  let D : ℝ := 2 * (Fintype.card n + ρ + 2)
  let δ := lcpConditionDecrement n ρ γ
  let V := Ψ - ((Fintype.card n : ℝ) * Real.log (Fintype.card n) + ρ * Real.log ε)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hD : 0 < D := by positivity
  have hamin : ((1 / R : ℝ) : EReal) ≤ a :=
    le_min hγ (EReal.coe_le_coe ((div_le_one hR₀).mpr hR))
  have ha : 0 < a := (EReal.coe_lt_coe_iff.2 (one_div_pos.mpr hR₀)).trans_le hamin
  have hatop : a ≠ ⊤ := ((min_le_right γ 1).trans_lt (EReal.coe_lt_top 1)).ne
  have habot : a ≠ ⊥ := ((EReal.bot_lt_coe 0).trans ha).ne'
  have hareal : 1 / R ≤ a.toReal := EReal.coe_le_coe_iff.mp
    ((EReal.coe_toReal hatop habot).symm ▸ hamin)
  have ha₀ : 0 < a.toReal := EReal.toReal_pos ha hatop
  have hδ : 0 < δ := div_pos ha₀ hD
  have hDR : 0 < D * R := mul_pos hD hR₀
  have hδlower : 1 / (D * R) ≤ δ := by
    change 1 / (D * R) ≤ a.toReal / D
    rw [mul_comm D R, ← div_div]
    exact div_le_div_of_nonneg_right hareal hD.le
  have hscaled : V / δ ≤ (D * R) * B := by
    apply (div_le_iff₀ hδ).2
    calc
      V ≤ B := hpotential
      _ = (D * R) * B * (1 / (D * R)) := by field_simp
      _ ≤ (D * R) * B * δ := mul_le_mul_of_nonneg_left hδlower (mul_nonneg hDR.le hB)
  have hceil := Nat.ceil_mono hscaled
  have hceil' := Nat.ceil_lt_add_one (mul_nonneg hDR.le hB)
  have hcast : (⌈V / δ⌉₊ : ℝ) ≤ (⌈(D * R) * B⌉₊ : ℝ) := by exact_mod_cast hceil
  change ((⌈V / δ⌉₊ + 1 : ℕ) : ℝ) ≤ 2 + (D * R) * B
  push_cast
  linarith only [hcast, hceil']

/-- **Corollary 9.11** of [ye1997interior]. With an initial excess bound and a reciprocal condition
number bound, the actual first tolerance exit has the stated normal-equation arithmetic budget.

**Reading.** The source states polynomial solvability when $1/\gamma(M,q,\epsilon)$ is polynomially
bounded. The declaration makes this explicit: a strictly feasible start is supplied, its potential
exceeds $n \log n$ by at most $B$, $\rho \le Cn$, and $1/\gamma \le R$; the arithmetic count of the
run is then bounded by an explicit polynomial in $n$, $R$, $B$ and $\log(1/\epsilon)$. -/
theorem corollary_9_11 {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {p₀ : (Fin n → ℝ) × (Fin n → ℝ)}
    {ρ ε B R C : ℝ} (hp₀ : p₀ ∈ lcpPotentialInterior M q)
    (hρ : 0 < ρ) (hρC : ρ ≤ C * n) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hinit : lpPrimalDualPotential ρ p₀.1 p₀.2 ≤ (n : ℝ) * Real.log n + B)
    (hγ : ((1 / R : ℝ) : EReal) ≤
      lcpConditionNumber M q ρ (lpPrimalDualPotential ρ p₀.1 p₀.2) ε) :
    let p := algorithm_9_2 M p₀ ρ ε
    ∃ k, p k ∈ lcpPotentialInterior M q ∧ (p k).1 ⬝ᵥ (p k).2 < ε ∧
      (∀ j < k, ε ≤ (p j).1 ⬝ᵥ (p j).2) ∧
      ((∑ j ∈ Finset.range k, (lcpDensePotentialMultiplier M (p j) ρ).2 : ℕ) : ℝ) ≤
        (28 * (n : ℝ) ^ 3) *
          (2 + 2 * ((1 + C) * n + 2) * R * (B + C * n * Real.log (1 / ε))) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Ψ := lpPrimalDualPotential ρ p₀.1 p₀.2
  let γ := lcpConditionNumber M q ρ Ψ ε
  let L := Real.log (1 / ε)
  let p := algorithm_9_2 M p₀ ρ ε
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hγ₀ : 0 < γ := (EReal.coe_lt_coe_iff.2 (one_div_pos.mpr hR₀)).trans_le hγ
  obtain ⟨k, hk, hp, hstop, hprev⟩ := theorem_9_10 hp₀ hρ hε hγ₀
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hε).mpr hε₁)
  have hlog : L = -Real.log ε := by simp [L, Real.log_div one_ne_zero hε.ne']
  have hBC : 0 ≤ B + C * n * L := add_nonneg hB (mul_nonneg (hρ.le.trans hρC) hL)
  have hpotential : Ψ - ((Fintype.card (Fin n) : ℝ) * Real.log (Fintype.card (Fin n)) +
      ρ * Real.log ε) ≤ B + C * n * L := by
    simp only [Fintype.card_fin]
    have hi := mul_le_mul_of_nonneg_right hρC hL
    dsimp only [Ψ]
    linarith only [hinit, hi, show ρ * L = ρ * -Real.log ε by rw [hlog]]
  have hK := lcpConditionIterationBound_le (Fin n) hρ.le hBC hR hγ hpotential
  simp only [Fintype.card_fin] at hK
  have hk' : (k : ℝ) ≤ 2 + 2 * ((1 + C) * n + 2) * R * (B + C * n * L) := by
    refine (Nat.cast_le.2 hk).trans (hK.trans ?_)
    have hD : 2 * ((n : ℝ) + ρ + 2) ≤ 2 * ((1 + C) * n + 2) := by linarith only [hρC]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hR₀.le) hBC
    simpa only [mul_assoc, add_mul, one_mul] using add_le_add_right h (2 : ℝ)
  refine ⟨k, hp, hstop, hprev, ?_⟩
  have hcost : (∑ j ∈ Finset.range k, (lcpDensePotentialMultiplier M (p j) ρ).2) ≤
      k * (28 * n ^ 3) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, 28 * n ^ 3 :=
        Finset.sum_le_sum fun j _ ↦ theorem_9_10_arithmetic hn M (p j) ρ
      _ = _ := by simp
  have hcost' := (show ((∑ j ∈ Finset.range k, (lcpDensePotentialMultiplier M (p j) ρ).2 : ℕ) : ℝ)
      ≤ (k : ℝ) * (28 * (n : ℝ) ^ 3) by exact_mod_cast hcost)
  exact hcost'.trans (by
    rw [mul_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left hk' (by positivity))

end Ye
