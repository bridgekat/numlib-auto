/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02.ProjectedStep
import NumlibSurface.Texts.Ye.Chapter09.Section03.Nonpositive

/-!
# Ye, Section 9.2.2: The LCP small projected-gradient test

The two-block certificate is the empty-third-block instance of the
GLCP projected residual argument.
-/

open Matrix WithLp

namespace Ye

variable {n : Type*} [Fintype n]

/-- **Lemma 9.14** of [ye1997interior]. Pair the two LCP blocks with the
trial slacks in the sign convention of Equations (9.13)–(9.14). -/
noncomputable def lcpLinearizedGap (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (π : n → ℝ) : ℝ :=
  p.1 ⬝ᵥ (p.2 + Mᵀ *ᵥ π) + p.2 ⬝ᵥ (p.1 - π)

private theorem lcpLinearizedGap_eq_glcp [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (π : n → ℝ) :
    glcpLinearizedGap M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p) (-π) =
      lcpLinearizedGap M p π := by
  simp [glcpLinearizedGap, glcpLinearizedDualSlacks, lcpLinearizedGap, lcpPotentialPoint,
    mulVec_neg, transpose_neg, neg_mulVec, one_mulVec, dotProduct, sub_eq_add_neg]

/-- **§9.2.2** of [ye1997interior]. At a strictly feasible pair the
combined trial gap equals $2\Delta-q^T\pi$. -/
theorem lcpLinearizedGap_eq {M : Matrix n n ℝ} {q π : n → ℝ}
    {p : (n → ℝ) × (n → ℝ)} (hp : p ∈ lcpPotentialInterior M q) :
    lcpLinearizedGap M p π = 2 * (p.1 ⬝ᵥ p.2) - q ⬝ᵥ π := by
  classical
  rw [← lcpLinearizedGap_eq_glcp]
  have h := glcpLinearizedGap_eq (lcpPotentialInterior_iff_glcp.mp hp).1 (π := -π)
  simpa [glcpObjective, lcpPotentialPoint, neg_dotProduct, dotProduct_neg] using h

/-- **Lemma 9.14** of [ye1997interior]. A projected norm below one
implies both trial slacks are strictly positive and their combined
gap is strictly between the printed bounds. -/
theorem lemma_9_14 [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p : (n → ℝ) × (n → ℝ)} {ρ : ℝ}
    (hp : p ∈ lcpPotentialInterior M q) (hν : 0 < (Fintype.card n : ℝ) + ρ)
    (hsmall : ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ < 1) :
    let N : ℝ := 2 * Fintype.card n
    let ν : ℝ := Fintype.card n + ρ
    let Δ := p.1 ⬝ᵥ p.2
    let π := lcpPotentialMultiplier M p ρ
    (∀ i, 0 < (p.2 + Mᵀ *ᵥ π) i) ∧ (∀ i, 0 < (p.1 - π) i) ∧
      (N - Real.sqrt N) / ν * Δ < lcpLinearizedGap M p π ∧
      lcpLinearizedGap M p π < (N + Real.sqrt N) / ν * Δ := by
  obtain ⟨hs, hx, _, hlo, hhi⟩ := lemma_9_22 (lcpPotentialInterior_iff_glcp.mp hp) hν hsmall
  let π := lcpPotentialMultiplier M p ρ
  let π' := glcpPotentialMultiplier M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p) ρ
  have hneg : π' = -π := by simp [π, π', lcpPotentialMultiplier]
  have hs' : ∀ i, 0 < (p.2 + Mᵀ *ᵥ π) i := by
    change ∀ i, 0 < (p.2 - Mᵀ *ᵥ π') i at hs
    simpa [hneg, mulVec_neg, sub_neg_eq_add] using hs
  have hx' : ∀ i, 0 < (p.1 - π) i := by
    change ∀ i, 0 < (p.1 - (-1 : Matrix n n ℝ)ᵀ *ᵥ π') i at hx
    simpa [hneg, transpose_neg, one_mulVec, neg_mulVec] using hx
  refine ⟨hs', hx', ?_, ?_⟩
  · change _ < lcpLinearizedGap M p π
    rw [← lcpLinearizedGap_eq_glcp, ← hneg]
    simpa [π', Fintype.card_pempty, glcpObjective, lcpPotentialPoint] using hlo
  · change lcpLinearizedGap M p π < _
    rw [← lcpLinearizedGap_eq_glcp, ← hneg]
    simpa [π', Fintype.card_pempty, glcpObjective, lcpPotentialPoint] using hhi

/-- **Proposition 9.13** of [ye1997interior]. Monotonicity of the LCP
matrix forces the projected norm to be at least one at every strict
feasible pair for the printed parameter range. -/
theorem lcpProjectedGradient_norm_ge_one_of_monotone [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p : (n → ℝ) × (n → ℝ)} {ρ : ℝ}
    (hp : p ∈ lcpPotentialInterior M q) (hM : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y))
    (hρ : (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ)) ≤ ρ) :
    1 ≤ ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ := by
  have hBAt (y : n → ℝ) : y ⬝ᵥ (((-1 : Matrix n n ℝ) * Mᵀ) *ᵥ y) ≤ 0 := by
    simp only [neg_mul, one_mul, neg_mulVec, dotProduct_neg, neg_nonpos]
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    exact hM y
  have hparameter : let N : ℝ := 2 * (Fintype.card n : ℝ) + Fintype.card PEmpty.{1}
      N + Real.sqrt N ≤ (Fintype.card n : ℝ) + ρ := by
    simp only [Fintype.card_pempty, Nat.cast_zero, add_zero]
    linarith
  exact glcpProjectedGradient_norm_ge_one_of_nonpositive
    (lcpPotentialInterior_iff_glcp.mp hp) hBAt hparameter

end Ye
