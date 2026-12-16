/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02.ConditionClasses
import NumlibSurface.Texts.Ye.Chapter09.Section02.PMatrixNumber

/-!
# Ye, Section 9.2.2: Classes that exclude negative corrected-gap certificates

The three matrix criteria imply the same uniform projected-gradient
bound. Exact complementarity follows from attainment after applying
the tolerance result at arbitrarily small positive tolerances.

## Deviations from the source

* **§9.2.2, solvability from $\gamma(M,q,\epsilon) > 0$** (correction). Positivity at one tolerance
  does not imply solvability, see `Ye.lcpPositiveCondition_single_tolerance_counterexample`;
  positivity is assumed at every $\epsilon > 0$. See `Ye.lcpSolution_exists_of_condition_pos`.
-/

open Matrix Set

namespace Ye

variable {n : Type*} [Fintype n]

/-- **§9.2.2** of [ye1997interior]. LCP data in the class $\mathcal G$
have a strictly feasible point and an empty negative-gap certificate set. -/
def lcpPotentialClass (n : Type*) [Fintype n] : Set (Matrix n n ℝ × (n → ℝ)) :=
  {mq | (lcpPotentialInterior mq.1 mq.2).Nonempty ∧ lcpNegativeGapCertificates mq.1 mq.2 = ∅}

/-- **§9.2.2** of [ye1997interior], family 1. A matrix with nonnegative
quadratic form excludes negative-gap certificates. -/
theorem lcpNegativeGapCertificates_eq_empty_of_monotone {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y)) : lcpNegativeGapCertificates M q = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro π ⟨p, hp, hx, hs, hneg⟩
  have hB : 0 ≤ π ⬝ᵥ (Mᵀ *ᵥ π) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    exact hM π
  have ha : p.2 = M *ᵥ p.1 + q := hp.1.1
  have hlin : π ⬝ᵥ p.2 = p.1 ⬝ᵥ (Mᵀ *ᵥ π) + q ⬝ᵥ π := by
    rw [ha, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm (Mᵀ *ᵥ π), dotProduct_comm π q]
  have hcross : 0 ≤ (p.1 - π) ⬝ᵥ (p.2 + Mᵀ *ᵥ π) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i).le (hs i).le
  simp only [sub_dotProduct, dotProduct_add, hlin] at hcross
  linarith only [hB, hcross, hneg]

/-- **§9.2.2** of [ye1997interior], family 2. A copositive matrix and
a nonnegative shift exclude negative-gap certificates. -/
theorem lcpNegativeGapCertificates_eq_empty_of_copositive {M : Matrix n n ℝ} {q : n → ℝ}
    (hM : ∀ y : n → ℝ, 0 ≤ y → 0 ≤ y ⬝ᵥ (M *ᵥ y)) (hq : 0 ≤ q) :
    lcpNegativeGapCertificates M q = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro π ⟨p, hp, hx, _, hneg⟩
  have ha : p.2 = M *ᵥ p.1 + q := hp.1.1
  have hpair : 0 ≤ q ⬝ᵥ (p.1 - π) := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq i) (hx i).le
  rw [ha, dotProduct_add, dotProduct_comm p.1 q] at hneg
  rw [dotProduct_sub] at hpair
  linarith only [hM p.1 hp.1.2.1, hpair, hneg]

/-- **§9.2.2** of [ye1997interior], family 3. A copositive inverse
and nonpositive inverse shift exclude negative-gap certificates. -/
theorem lcpNegativeGapCertificates_eq_empty_of_inv_copositive [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} (hU : IsUnit M)
    (hM : ∀ y : n → ℝ, 0 ≤ y → 0 ≤ y ⬝ᵥ (M⁻¹ *ᵥ y)) (hq : M⁻¹ *ᵥ q ≤ 0) :
    lcpNegativeGapCertificates M q = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro π ⟨p, hp, _, hs, hneg⟩
  have hu : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hU
  have ha : p.2 = M *ᵥ p.1 + q := hp.1.1
  have hx : p.1 = M⁻¹ *ᵥ (p.2 - q) := by
    rw [ha, add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have htrans : (M⁻¹ *ᵥ q) ⬝ᵥ (Mᵀ *ᵥ π) = q ⬝ᵥ π := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hpair : (M⁻¹ *ᵥ q) ⬝ᵥ (p.2 + Mᵀ *ᵥ π) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hq i) (hs i).le
  rw [hx, mulVec_sub, sub_dotProduct, dotProduct_comm (M⁻¹ *ᵥ p.2) p.2] at hneg
  rw [dotProduct_add, htrans] at hpair
  linarith only [hneg, hpair, hM p.2 hp.1.2.2]

/-- **§9.2.2** of [ye1997interior]. Failure to reach a gap tolerance in
the unit-condition budget certifies exclusion from the class. -/
theorem lcpPotentialClass_tolerance_or_nonmember [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p₀ : (n → ℝ) × (n → ℝ)} {ρ ε : ℝ}
    (hp₀ : p₀ ∈ lcpPotentialInterior M q) (hε : 0 < ε)
    (hρ : (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ)) ≤ ρ) :
    let Ψ := lpPrimalDualPotential ρ p₀.1 p₀.2
    let p := algorithm_9_2 M p₀ ρ ε
    (∃ k ≤ lcpConditionIterationBound n ρ Ψ ε 1, (p k).1 ⬝ᵥ (p k).2 < ε) ∨
      (M, q) ∉ lcpPotentialClass n := by
  let Ψ := lpPrimalDualPotential ρ p₀.1 p₀.2
  let γ := lcpConditionNumber M q ρ Ψ ε
  let p := algorithm_9_2 M p₀ ρ ε
  by_cases hG : (M, q) ∈ lcpPotentialClass n
  · left
    have hγ : 1 ≤ γ := proposition_9_15 hG.2 hρ
    have hρ₀ : 0 < ρ := by
      have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
      linarith only [hρ, hN, Real.sqrt_nonneg (2 * (Fintype.card n : ℝ))]
    obtain ⟨k, hk, _, hgap, _⟩ := theorem_9_10 hp₀ hρ₀ hε (zero_lt_one.trans_le hγ)
    have he : lcpConditionIterationBound n ρ Ψ ε γ = lcpConditionIterationBound n ρ Ψ ε 1 := by
      simp only [lcpConditionIterationBound, lcpConditionDecrement,
        min_eq_right hγ, min_self]
    exact ⟨k, he ▸ hk, hgap⟩
  · exact Or.inr hG

private theorem lcpSolution_of_glcp [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p : GlcpPotentialPoint n PEmpty.{1}}
    (hp : GlcpSolution M (-1) (0 : Matrix n PEmpty.{1} ℝ) (-q) p) :
    LinearComplementaritySolution M q p.1 p.2.1 := by
  obtain ⟨⟨ha, hx, hs, _⟩, he⟩ := hp
  rw [Matrix.neg_mulVec, one_mulVec, zero_mulVec, add_zero, ← sub_eq_add_neg] at ha
  have hh : p.2.1 - M *ᵥ p.1 = q := by
    simpa only [neg_sub, neg_neg] using congrArg Neg.neg ha
  have hcomp (i : n) : p.1 i * p.2.1 i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hx j) (hs j))).1 he i
      (Finset.mem_univ i)
  exact ⟨⟨by simpa only [add_comm] using eq_add_of_sub_eq hh, hx, hs⟩, hcomp⟩

/-- **§9.2.2** of [ye1997interior]. When the condition number is positive at every positive
tolerance, the gap minimum is zero and is attained.

**Correction.** The source asserts that every LCP with $\gamma(M,q,\epsilon) > 0$ has a solution. At
a single tolerance this is false: `Ye.lcpPositiveCondition_single_tolerance_counterexample` gives a
strictly feasible LCP with no solution whose condition number is positive at one $\epsilon > 0$. The
declaration assumes positivity at every $\epsilon > 0$. -/
theorem lcpSolution_exists_of_condition_pos [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p₀ : (n → ℝ) × (n → ℝ)} {ρ : ℝ}
    (hp₀ : p₀ ∈ lcpPotentialInterior M q) (hρ : 0 < ρ)
    (hγ : ∀ ε > 0, 0 < lcpConditionNumber M q ρ (lpPrimalDualPotential ρ p₀.1 p₀.2) ε) :
    ∃ x s, LinearComplementaritySolution M q x s := by
  obtain ⟨z, hz, hmin⟩ := exists_glcp_globalMinimizer
    ⟨_, (lcpPotentialInterior_iff_glcp.mp hp₀).1⟩
  have hzpos : 0 ≤ glcpObjective z :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz.2.1 i) (hz.2.2.1 i)
  have hz₀ : glcpObjective z = 0 := le_antisymm (by
    by_contra! hpos
    obtain ⟨k, _, hp, hgap, _⟩ := theorem_9_10 hp₀ hρ hpos (hγ _ hpos)
    have hge := isMinOn_iff.mp hmin _ (lcpPotentialInterior_iff_glcp.mp hp).1
    exact hgap.not_ge hge) hzpos
  exact ⟨z.1, z.2.1, lcpSolution_of_glcp ⟨hz, hz₀⟩⟩

/-- **§9.2.2** of [ye1997interior]. Every member of the class with an
empty negative-gap certificate set has a complementary solution. -/
theorem lcpPotentialClass_exists_solution [Nonempty n] {M : Matrix n n ℝ} {q : n → ℝ}
    (hG : (M, q) ∈ lcpPotentialClass n) : ∃ x s, LinearComplementaritySolution M q x s := by
  classical
  obtain ⟨p₀, hp₀⟩ := hG.1
  let ρ := (Fintype.card n : ℝ) + Real.sqrt (2 * (Fintype.card n : ℝ))
  have hρ : 0 < ρ := by
    have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    dsimp [ρ]
    positivity
  exact lcpSolution_exists_of_condition_pos hp₀ hρ (fun ε _ ↦ zero_lt_one.trans_le
    (proposition_9_15 (Ψ := lpPrimalDualPotential ρ p₀.1 p₀.2) (ε := ε) hG.2 le_rfl))

/-- **§9.2.2** of [ye1997interior]. A Q-matrix has a complementary
solution for every shift. -/
def IsQMatrix (M : Matrix n n ℝ) : Prop :=
  ∀ q : n → ℝ, ∃ x s, LinearComplementaritySolution M q x s

/-- **§9.2.2** of [ye1997interior]. Positive condition numbers at all positive tolerances for
strictly feasible starts for every shift imply the Q-matrix property.

**Correction.** As in `Ye.lcpSolution_exists_of_condition_pos`, positivity of $\gamma(M,q,\epsilon)$
is assumed at every $\epsilon > 0$, not at one tolerance; see
`Ye.lcpPositiveCondition_single_tolerance_counterexample`. -/
theorem isQMatrix_of_condition_pos [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ q : n → ℝ, ∃ p₀ ∈ lcpPotentialInterior M q,
      ∀ ε > 0, 0 < lcpConditionNumber M q ρ (lpPrimalDualPotential ρ p₀.1 p₀.2) ε) :
    IsQMatrix M := by
  intro q
  obtain ⟨p₀, hp₀, hγ⟩ := h q
  exact lcpSolution_exists_of_condition_pos hp₀ hρ hγ

/-- **§9.2.3** of [ye1997interior]. A matrix with nonnegative
quadratic form is row-sufficient. -/
theorem isRowSufficient_of_nonneg_quadratic {M : Matrix n n ℝ}
    (hM : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y)) : IsRowSufficient M := by
  intro y hy i
  have hq : 0 ≤ y ⬝ᵥ (Mᵀ *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    exact hM y
  have hsum : ∑ j, y j * (Mᵀ *ᵥ y) j = 0 :=
    le_antisymm (Finset.sum_nonpos fun j _ ↦ hy j) hq
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ hy j)).mp hsum i (Finset.mem_univ i)

/-- **§9.2.3** of [ye1997interior]. Every P-matrix is row-sufficient. -/
theorem IsPMatrix.isRowSufficient [DecidableEq n] {M : Matrix n n ℝ} (hM : IsPMatrix M) :
    IsRowSufficient M := by
  intro y hy i
  let : Nonempty n := ⟨i⟩
  by_cases hy₀ : y = 0
  · simp [hy₀]
  obtain ⟨j, hj⟩ := pMatrixNumber_coordinate_bound M y
  have hh : 0 < pMatrixNumber M * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ n)‖ ^ 2 :=
    mul_pos (pMatrixNumber_pos hM) (sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hy₀)))
  exact ((hh.trans_le hj).not_ge (hy j)).elim

/-- **§9.2.2** of [ye1997interior]. When the tolerance $\epsilon$ exceeds the gap bound
$\exp((\psi^0 - n\log n)/\rho)$, no strictly feasible pair in the potential sublevel has gap at
least $\epsilon$, and the condition number is $+\infty$. -/
theorem lcpConditionNumber_eq_top_of_potential_bound [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {ρ Ψ ε : ℝ} (hρ : 0 < ρ)
    (hε : Real.exp ((Ψ - (Fintype.card n : ℝ) * Real.log (Fintype.card n)) / ρ) < ε) :
    lcpConditionNumber M q ρ Ψ ε = ⊤ := by
  apply top_unique
  apply le_sInf
  rintro _ ⟨p, hp, hgap, hpot, rfl⟩
  have h := lcpPotentialGap_le hρ hp.2.1 hp.2.2 hpot
  exact (hgap.not_gt (h.trans_lt hε)).elim

end Ye
