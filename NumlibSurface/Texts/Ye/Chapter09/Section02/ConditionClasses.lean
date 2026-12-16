/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionRun
import NumlibSurface.Texts.Ye.Chapter09.Section02.SmallResidual

/-!
# Ye, Section 9.2.2: LCP classes with a uniform projected-gradient bound

The sign of the gap correction for the two trial slacks distinguishes
the two certificate conditions.

## Implementation notes

* Proposition 9.16 is stated as printed. For $n \ge 1$ and a strictly feasible pair, $\pi = 0$
  is a positive-gap certificate (`Ye.zero_mem_lcpPositiveGapCertificates`), so its emptiness
  hypothesis forces the strictly feasible region to be empty and the lower bound holds
  vacuously.
-/

open Matrix WithLp

namespace Ye

variable {n : Type*} [Fintype n]

/-- **Equation (9.18)** of [ye1997interior]. A pointwise lower bound also
bounds the extended infimum defining the LCP condition number. -/
theorem lcpConditionNumber_ge_of_pointwise [DecidableEq n] {M : Matrix n n ℝ} {q : n → ℝ}
    {ρ Ψ ε b : ℝ}
    (h : ∀ p ∈ lcpPotentialInterior M q,
      b ≤ ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ ^ 2) :
    (b : EReal) ≤ lcpConditionNumber M q ρ Ψ ε := by
  apply le_sInf
  rintro _ ⟨p, hp, _, _, rfl⟩
  exact EReal.coe_le_coe (h p hp)

/-- **Proposition 9.13** of [ye1997interior]. For a nonnegative quadratic
form and the prescribed parameter, the condition number is at least one. -/
theorem proposition_9_13 [Nonempty n] [DecidableEq n] {M : Matrix n n ℝ} {q : n → ℝ}
    {ρ Ψ ε : ℝ} (hM : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y))
    (hρ : (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ)) ≤ ρ) :
    1 ≤ lcpConditionNumber M q ρ Ψ ε := by
  change ((1 : ℝ) : EReal) ≤ _
  apply lcpConditionNumber_ge_of_pointwise
  intro p hp
  have hn := lcpProjectedGradient_norm_ge_one_of_monotone hp hM hρ
  nlinarith only [hn, sq_nonneg
    (‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ - 1)]

/-- **§9.2.2** of [ye1997interior]. The set $\Sigma^+(M,q)$ of negative
corrected-gap certificates. -/
def lcpNegativeGapCertificates (M : Matrix n n ℝ) (q : n → ℝ) : Set (n → ℝ) :=
  {π | ∃ p ∈ lcpPotentialInterior M q, (∀ i, 0 < (p.1 - π) i) ∧
    (∀ i, 0 < (p.2 + Mᵀ *ᵥ π) i) ∧ p.1 ⬝ᵥ p.2 - q ⬝ᵥ π < 0}

/-- **Proposition 9.16** of [ye1997interior]. The counterpart having a
positive corrected gap. -/
def lcpPositiveGapCertificates (M : Matrix n n ℝ) (q : n → ℝ) : Set (n → ℝ) :=
  {π | ∃ p ∈ lcpPotentialInterior M q, (∀ i, 0 < (p.1 - π) i) ∧
    (∀ i, 0 < (p.2 + Mᵀ *ᵥ π) i) ∧ 0 < p.1 ⬝ᵥ p.2 - q ⬝ᵥ π}

/-- **Proposition 9.15** of [ye1997interior]. Absence of a negative
corrected-gap certificate bounds the condition number from below. -/
theorem proposition_9_15 [Nonempty n] [DecidableEq n] {M : Matrix n n ℝ} {q : n → ℝ}
    {ρ Ψ ε : ℝ} (hempty : lcpNegativeGapCertificates M q = ∅)
    (hρ : (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ)) ≤ ρ) :
    1 ≤ lcpConditionNumber M q ρ Ψ ε := by
  change ((1 : ℝ) : EReal) ≤ _
  apply lcpConditionNumber_ge_of_pointwise
  intro p hp
  let ν : ℝ := Fintype.card n + ρ
  let N : ℝ := 2 * Fintype.card n
  let Δ := p.1 ⬝ᵥ p.2
  let G := ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖
  have hN : 0 < N := by
    have hc : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    dsimp [N]
    positivity
  have hparam : N + Real.sqrt N ≤ ν := by
    change 2 * (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ)) ≤
      (Fintype.card n : ℝ) + ρ
    linarith only [hρ]
  have hν : 0 < ν := (add_pos_of_pos_of_nonneg hN (Real.sqrt_nonneg N)).trans_le hparam
  have hΔ : 0 < Δ := glcpObjective_pos (p := lcpPotentialPoint p) hp.2.1 hp.2.2
  have hG : 1 ≤ G := by
    by_contra! hsmall
    obtain ⟨hs, hx, _, hhi⟩ := lemma_9_14 hp hν hsmall
    let π := lcpPotentialMultiplier M p ρ
    have hratio : (N + Real.sqrt N) / ν ≤ 1 := (div_le_one hν).2 hparam
    have hle : (N + Real.sqrt N) / ν * Δ ≤ Δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio hΔ.le
    have hgap : lcpLinearizedGap M p π < Δ := hhi.trans_le hle
    have he : lcpLinearizedGap M p π = 2 * Δ - q ⬝ᵥ π := lcpLinearizedGap_eq hp
    have hm : π ∈ lcpNegativeGapCertificates M q :=
      ⟨p, hp, hx, hs, by linarith only [he, hgap]⟩
    simp only [hempty, Set.mem_empty_iff_false] at hm
  change 1 ≤ G ^ 2
  nlinarith only [hG, sq_nonneg (G - 1)]

/-- **Proposition 9.16** of [ye1997interior], remark. For $n \ge 1$, every strictly feasible pair
makes $\pi = 0$ a positive-gap certificate. -/
theorem zero_mem_lcpPositiveGapCertificates [Nonempty n] {M : Matrix n n ℝ} {q : n → ℝ}
    {p : (n → ℝ) × (n → ℝ)} (hp : p ∈ lcpPotentialInterior M q) :
    0 ∈ lcpPositiveGapCertificates M q := by
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · simpa using hp.2.1
  · simpa using hp.2.2
  · simpa only [dotProduct_zero, sub_zero, glcpObjective, lcpPotentialPoint] using
      glcpObjective_pos (p := lcpPotentialPoint p) hp.2.1 hp.2.2

/-- **Proposition 9.16** of [ye1997interior]. The printed emptiness
condition gives the claimed lower bound. Its condition excludes strict
feasible pairs, so the extended infimum has no finite truncation values. -/
theorem proposition_9_16 [Nonempty n] [DecidableEq n] {M : Matrix n n ℝ} {q : n → ℝ}
    {ρ Ψ ε : ℝ} (hempty : lcpPositiveGapCertificates M q = ∅)
    (_hρ : 0 < ρ) (_hρ' : ρ ≤ (Fintype.card n : ℝ) - Real.sqrt (2 * (Fintype.card n : ℝ))) :
    1 ≤ lcpConditionNumber M q ρ Ψ ε := by
  change ((1 : ℝ) : EReal) ≤ _
  apply lcpConditionNumber_ge_of_pointwise
  intro p hp
  have hc := zero_mem_lcpPositiveGapCertificates hp
  rw [hempty] at hc
  exact hc.elim

end Ye
