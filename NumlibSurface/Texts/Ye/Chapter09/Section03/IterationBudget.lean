/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.Run

/-!
# Ye, Section 9.3.2: Explicit GLCP iteration bounds

The dimension-dependent estimates retain the starting potential
excess and the additive effect of an integer budget.
-/

namespace Ye

variable {n d : Type*} [Fintype n] [Fintype d]

/-- **Theorems 9.23–9.24** of [ye1997interior]. A nonnegative bound on
the starting potential excess gives an explicit bound on the integer
budget. The third block contributes $d\log R$. -/
theorem glcpPotentialIterationBound_le
    {p₀ : GlcpPotentialPoint n d} {ρ R ε σ : ℝ}
    (hρ : 0 ≤ ρ) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1) (hσ : 0 ≤ σ)
    (hstart : glcpPotential ρ p₀ ≤ (Fintype.card n : ℝ) * Real.log (Fintype.card n) + σ) :
    (glcpPotentialIterationBound p₀ ρ R ε : ℝ) ≤
      2 + (2 * ((Fintype.card n : ℝ) + ρ + 2)) *
        (σ + (Fintype.card d : ℝ) * Real.log R + ρ * Real.log (1 / ε)) := by
  let D : ℝ := (Fintype.card n : ℝ) + ρ + 2
  let budget := glcpPotential ρ p₀ - ((Fintype.card n : ℝ) * Real.log (Fintype.card n) -
    (Fintype.card d : ℝ) * Real.log R + ρ * Real.log ε)
  let upper := σ + (Fintype.card d : ℝ) * Real.log R + ρ * Real.log (1 / ε)
  have hD : 0 ≤ 2 * D := by positivity
  have hlog := Real.log_nonneg ((one_le_div hε).2 hε')
  have hupper : 0 ≤ upper := by
    dsimp [upper]
    positivity [Real.log_nonneg hR]
  have hbu : budget ≤ upper := by
    dsimp [budget, upper]
    rw [Real.log_div one_ne_zero hε.ne', Real.log_one, zero_sub]
    linarith only [hstart]
  have hdiv : budget / (1 / (2 * D)) ≤ (2 * D) * upper := by
    rw [div_div_eq_mul_div, div_one]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbu hD
  have hceil := Nat.ceil_mono hdiv
  have hceil' := Nat.ceil_lt_add_one (mul_nonneg hD hupper)
  change ((⌈budget / (1 / (2 * D))⌉₊ + 1 : ℕ) : ℝ) ≤ 2 + 2 * D * upper
  push_cast
  have hcast : (⌈budget / (1 / (2 * D))⌉₊ : ℝ) ≤ ⌈(2 * D) * upper⌉₊ := by
    exact_mod_cast hceil
  linarith only [hceil', hcast]

/-- **Theorem 9.23** of [ye1997interior]. With coefficient $ν=n+ρ$
at least two, the exact budget is quadratic in $ν$ in the tolerance term
and linear in $ν$ in the initial and third-block terms. -/
theorem theorem_9_23_iteration_bound
    {p₀ : GlcpPotentialPoint n d} {ρ R ε σ : ℝ}
    (hρ : 0 ≤ ρ) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1) (hσ : 0 ≤ σ)
    (hν : 2 ≤ (Fintype.card n : ℝ) + ρ)
    (hstart : glcpPotential ρ p₀ ≤ (Fintype.card n : ℝ) * Real.log (Fintype.card n) + σ) :
    let ν : ℝ := Fintype.card n + ρ
    (glcpPotentialIterationBound p₀ ρ R ε : ℝ) ≤
      2 + 4 * ν ^ 2 * Real.log (1 / ε) + 4 * ν * (σ + Fintype.card d * Real.log R) := by
  let ν : ℝ := Fintype.card n + ρ
  let L := Real.log (1 / ε)
  let S := σ + (Fintype.card d : ℝ) * Real.log R
  have hν' : 2 ≤ ν := hν
  have hS : 0 ≤ S := by dsimp [S]; positivity [Real.log_nonneg hR]
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hε).2 hε')
  have hρν : ρ ≤ ν := le_add_of_nonneg_left (by positivity)
  refine (glcpPotentialIterationBound_le hρ hR hε hε' hσ hstart).trans ?_
  change 2 + 2 * (ν + 2) * (S + ρ * L) ≤ 2 + 4 * ν ^ 2 * L + 4 * ν * S
  calc
    _ ≤ 2 + 4 * ν * (S + ν * L) := by
      have hi := mul_le_mul_of_nonneg_right hρν hL
      have hc : 2 * (ν + 2) ≤ 4 * ν := by linarith only [hν']
      have hb : 0 ≤ S + ρ * L := by positivity
      have hv : 0 ≤ 4 * ν := by linarith only [hν']
      exact add_le_add_right (mul_le_mul hc (add_le_add_right hi S) hb hv) 2
    _ = _ := by ring

/-- **Theorem 9.24** of [ye1997interior]. The specified coefficient gives
a tolerance term quadratic in $2n+d$ and a term linear in $2n+d$ for the
initial excess and the third-block bound. -/
theorem theorem_9_24_iteration_bound [Nonempty n]
    {p₀ : GlcpPotentialPoint n d} {R ε σ : ℝ}
    (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1) (hσ : 0 ≤ σ)
    (hstart : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      let ρ : ℝ := Fintype.card n + Fintype.card d + Real.sqrt N
      glcpPotential ρ p₀ ≤ (Fintype.card n : ℝ) * Real.log (Fintype.card n) + σ) :
    let N : ℝ := 2 * Fintype.card n + Fintype.card d
    let ρ : ℝ := Fintype.card n + Fintype.card d + Real.sqrt N
    (glcpPotentialIterationBound p₀ ρ R ε : ℝ) ≤
      2 + 12 * N ^ 2 * Real.log (1 / ε) + 6 * N * (σ + Fintype.card d * Real.log R) := by
  let N : ℝ := 2 * Fintype.card n + Fintype.card d
  let ρ : ℝ := Fintype.card n + Fintype.card d + Real.sqrt N
  let L := Real.log (1 / ε)
  let S := σ + (Fintype.card d : ℝ) * Real.log R
  have hcard : 1 ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 ≤ (Fintype.card d : ℝ) := Nat.cast_nonneg _
  have hN : 2 ≤ N := by dsimp [N]; linarith only [hcard, hd]
  have hsqrt : Real.sqrt N ≤ N :=
    Real.sqrt_le_iff.2 ⟨by linarith only [hN], by
      nlinarith only [mul_nonneg (sub_nonneg.2 hN) (show 0 ≤ N by linarith only [hN]), hN]⟩
  have hρ : 0 ≤ ρ := by positivity
  have hν : (Fintype.card n : ℝ) + ρ + 2 ≤ 3 * N := by
    dsimp [ρ]
    linarith only [hsqrt, hN, show N = 2 * (Fintype.card n : ℝ) + Fintype.card d from rfl]
  have hρN : ρ ≤ 2 * N := by
    dsimp [ρ]
    linarith only [hsqrt, hN, hcard, show N = 2 * (Fintype.card n : ℝ) + Fintype.card d from rfl]
  have hS : 0 ≤ S := by dsimp [S]; positivity [Real.log_nonneg hR]
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hε).2 hε')
  refine (glcpPotentialIterationBound_le hρ hR hε hε' hσ hstart).trans ?_
  change 2 + 2 * ((Fintype.card n : ℝ) + ρ + 2) * (S + ρ * L) ≤
    2 + 12 * N ^ 2 * L + 6 * N * S
  calc
    _ ≤ 2 + 6 * N * (S + 2 * N * L) := by
      have hi := mul_le_mul_of_nonneg_right hρN hL
      have hc : 2 * ((Fintype.card n : ℝ) + ρ + 2) ≤ 6 * N := by linarith only [hν]
      have hb : 0 ≤ S + ρ * L := by positivity
      have hv : 0 ≤ 6 * N := by linarith only [hN]
      exact add_le_add_right (mul_le_mul hc (add_le_add_right hi S) hb hv) 2
    _ = _ := by ring

end Ye
