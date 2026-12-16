/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter06.Section03.ProjectionBound
import NumlibSurface.Texts.Ye.Chapter06.Section03.ToddDegenerateModel

/-!
# Ye, Section 6.3.2: Exact projection termination for Todd's planted model

This module proves the corrected Lemma 6.21 of [ye1997interior]. For an instance of Todd's
degenerate model, substituting the value of $\xi_h^*$ from Proposition 6.20 into (6.20) gives the
cutoff
$$\theta^k \le \frac{(1-\eta)\min(1, \hat\xi)^2}{\hat\rho^2\,(1 + \sqrt n\,\|T A_Z\|)},$$
below which the projections (PP1) and (DP1) return exact optimal solutions of the LP.

## Main definitions

* `Ye.toddProjectionTolerance`: the cutoff above.

## Main results

* Lemma 6.21, `Ye.lemma_6_21`: exact termination below the corrected cutoff.
* Equation (6.28), `Ye.lemma_6_21_printed_cutoff`: exact termination below the printed cutoff when
  $\hat\xi \le n + 1$.

## Deviations from the source

* **Lemma 6.21** (correction). The printed cutoff (6.28) is proved only when $\hat\xi \le n + 1$;
  the lemma uses $\min(1, \hat\xi)$ instead. The printed proof relies on Proposition 6.20 as
  printed; no counterexample to the printed lemma is known. See `Ye.lemma_6_21`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The sharp cutoff obtained by substituting the exact normalized size
from the planted solution into (6.20). The augmented coordinate contributes
the minimum with one. -/
noncomputable def toddProjectionTolerance {I : Finset n} (P : LinearProgram m n)
    (η ξhat ρ : ℝ) (T : Matrix I m ℝ) : ℝ :=
  (1 - η) * (min 1 ξhat) ^ 2 /
    (ρ ^ 2 * (1 + Real.sqrt (Fintype.card n : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖))

/-- Substituting the planted normalization cancels the two factors of
$n+1$ in (6.20). -/
theorem homogeneousProjectionTolerance_eq_toddProjectionTolerance
    {I : Finset n} (P : LinearProgram m n) (z : HomogeneousSelfDualPoint m n)
    (η ξhat ρ : ℝ) (T : Matrix I m ℝ) (hρ : 0 < ρ)
    (hz : homogeneousTerminationSize z =
      (((Fintype.card n : ℝ) + 1) / ρ) * min 1 ξhat) :
    homogeneousProjectionTolerance P z η T = toddProjectionTolerance P η ξhat ρ T := by
  let N := (Fintype.card n : ℝ) + 1
  let L := 1 + Real.sqrt (Fintype.card n : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖
  have hN : 0 < N := by positivity
  have hL : 0 < L := zero_lt_one.trans_le
    (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  unfold homogeneousProjectionTolerance toddProjectionTolerance
  rw [hz]
  change (1 - η) * (N / ρ * min 1 ξhat) ^ 2 / (N ^ 2 * L) =
    (1 - η) * (min 1 ξhat) ^ 2 / (ρ ^ 2 * L)
  field_simp [hρ.ne', hN.ne', hL.ne']

/-- The printed cutoff (6.28) is also sufficient when the planted minimum
is at most $n+1$. The exact cutoff remains valid for larger minima. -/
theorem toddPrintedTolerance_le_toddProjectionTolerance
    {I : Finset n} (P : LinearProgram m n) (η ξhat ρ : ℝ) (T : Matrix I m ℝ)
    (hη : η ≤ 1) (hξhat₀ : 0 ≤ ξhat) (hξhat : ξhat ≤ (Fintype.card n : ℝ) + 1)
    (hρ : 0 < ρ) :
    (1 - η) * ξhat ^ 2 /
        (((Fintype.card n : ℝ) + 1) ^ 2 * ρ ^ 2 *
          (1 + Real.sqrt (Fintype.card n : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖)) ≤
      toddProjectionTolerance P η ξhat ρ T := by
  let N := (Fintype.card n : ℝ) + 1
  let L := 1 + Real.sqrt (Fintype.card n : ℝ) * ‖T * lpColumnBlock P.A Iᶜ‖
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hL : 0 < L := zero_lt_one.trans_le
    (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  have hD : 0 < ρ ^ 2 * L := mul_pos (sq_pos_of_pos hρ) hL
  have hm : ξhat ≤ N * min 1 ξhat := by
    by_cases h : ξhat ≤ 1
    · rw [min_eq_right h]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hN hξhat₀
    · simpa only [min_eq_left (le_of_not_ge h), mul_one] using hξhat
  have hsq := pow_le_pow_left₀ hξhat₀ hm 2
  change (1 - η) * ξhat ^ 2 / (N ^ 2 * ρ ^ 2 * L) ≤
    (1 - η) * (min 1 ξhat) ^ 2 / (ρ ^ 2 * L)
  rw [mul_assoc (N ^ 2), div_le_div_iff₀ (mul_pos (sq_pos_of_pos hN₀) hD) hD]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hη)) hD.le
  simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hh


variable {p z : Type*} [Fintype p] [Fintype z] [DecidableEq p] [DecidableEq z]

/-- The planted primal block consists of the first block of columns. -/
def toddPrimalSupport (p z : Type*) [Fintype p] : Finset (p ⊕ z) :=
  Finset.univ.map Function.Embedding.inl

/-- The projection test selects the planted support and returns a
strictly positive projection on both complementary blocks. -/
def ToddExactTermination (P : LinearProgram m (p ⊕ z))
    (a : HomogeneousSelfDualPoint m (p ⊕ z)) : Prop :=
  homogeneousProjectionScale a = a.tau ∧
  homogeneousProjectionSupport a = toddPrimalSupport p z ∧
  ∃ q, homogeneousTerminationProjections P a = some q ∧
    (∀ j, 0 < q.primalBlock j) ∧
    (∀ j : ↥((homogeneousProjectionSupport a)ᶜ), 0 < q.slack P a.tau j) ∧
    a.tau⁻¹ • q.primal ∈ P.primalOptimal ∧
    (a.tau⁻¹ • q.multiplier, a.tau⁻¹ • q.slack P a.tau) ∈ P.dualOptimal

variable [Nonempty (p ⊕ z)]

omit [DecidableEq p] [DecidableEq z] in
private theorem toddPlanted_scalars_pos (u : p → ℝ) (v : z → ℝ) :
    let x := toddPlantedPrimal (z := z) u
    let s := toddPlantedSlack (p := p) v
    0 ≤ toddPlantedMinimum x s ∧ 0 < toddPlantedSum x s := by
  intro x s
  have hx : 0 ≤ x := fun j ↦ by cases j <;> simp [x, toddPlantedPrimal]
  have hs : 0 ≤ s := fun j ↦ by cases j <;> simp [s, toddPlantedSlack]
  constructor
  · apply Finset.le_inf'
    exact fun i _ ↦ add_nonneg (hx i) (hs i)
  · have hone : 0 ≤ (1 : p ⊕ z → ℝ) := fun _ ↦ zero_le_one
    unfold toddPlantedSum
    linarith only [dotProduct_nonneg_of_nonneg hone hx, dotProduct_nonneg_of_nonneg hone hs]

/-- **Lemma 6.21** of [ye1997interior]. Consider an instance of Todd's degenerate model whose
planted values have nonzero coordinates, let $0 \le \eta < 1$, let $a$ be an iterate in the central
neighborhood of (HSDP) with parameter $\eta$, and let $T$ be a generalized inverse of the planted
primal block $A_P$. If
$$\theta \le \frac{(1-\eta)\min(1, \hat\xi)^2}{\hat\rho^2\,(1 + \sqrt n\,\|T A_Z\|)},$$
then the projection test selects the planted support, (PP1) and (DP1) are attained and strictly
positive on their supports, and after division by $\tau$ they give optimal solutions of (LP) and
(LD).

**Correction.** The source prints the cutoff (6.28), $(1-\eta)\hat\xi^2 / ((n+1)^2\hat\rho^2(1 +
\sqrt n\,\|\hat A_B^{-1}\hat A_Z\|))$. Its proof uses the bound $\xi_h^* \ge \hat\xi/\hat\rho$ of
Proposition 6.20, which is false in general (see `Ye.proposition_6_20_counterexample`), so the
printed proof does not establish (6.28). The printed cutoff is proved when $\hat\xi \le n + 1$ in
`Ye.lemma_6_21_printed_cutoff`. No counterexample to the printed lemma is known. -/
theorem lemma_6_21 (A : Matrix m (p ⊕ z) ℝ)
    (u : p → ℝ) (v : z → ℝ) (π : m → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    {a : HomogeneousSelfDualPoint m (p ⊕ z)} {η : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood (toddDegenerateProgram A u v π)
      (homogeneousSelfDualOffsets (toddDegenerateProgram A u v π) 1 0 1) η)
    (T : Matrix (toddPrimalSupport p z) m ℝ)
    (hT : lpColumnBlock A (toddPrimalSupport p z) * T * lpColumnBlock A (toddPrimalSupport p z) =
      lpColumnBlock A (toddPrimalSupport p z))
    (hθ : a.theta ≤ toddProjectionTolerance (toddDegenerateProgram A u v π) η
      (toddPlantedMinimum (toddPlantedPrimal u) (toddPlantedSlack v))
      (toddPlantedSum (toddPlantedPrimal u) (toddPlantedSlack v)) T) :
    ToddExactTermination (toddDegenerateProgram A u v π) a := by
  let P := toddDegenerateProgram A u v π
  let x := toddPlantedPrimal (z := z) u
  let s := toddPlantedSlack (p := p) v
  let q := toddHomogeneousPoint x s π
  let I := toddPrimalSupport p z
  obtain ⟨hq, hsize⟩ := proposition_6_20 A u v π hu hv
  have hρ := (toddPlanted_scalars_pos u v).2
  have htau : 0 < q.tau := div_pos (by positivity) hρ
  have hI : (↑I : Set (p ⊕ z)) = {j | 0 < q.x j} := by
    ext j
    change j ∈ Finset.univ.map Function.Embedding.inl ↔ 0 < q.x j
    cases j with
    | inl j =>
      have hmem : Sum.inl j ∈ Finset.univ.map (Function.Embedding.inl : p ↪ p ⊕ z) :=
        Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
      exact iff_of_true hmem (mul_pos htau (abs_pos.mpr (hu j)))
    | inr j =>
      have hmem : Sum.inr j ∉ Finset.univ.map (Function.Embedding.inl : p ↪ p ⊕ z) := by
        intro h
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
        change Sum.inl i = Sum.inr j at hi
        cases hi
      exact iff_of_false hmem (by
        change ¬0 < q.tau * 0
        rw [mul_zero]
        exact lt_irrefl 0)
  have hθ' : a.theta ≤ homogeneousProjectionTolerance P q η T := by
    rw [homogeneousProjectionTolerance_eq_toddProjectionTolerance P q η _ _ T hρ hsize]
    exact hθ
  obtain ⟨hscale, hsupp, hret⟩ := lemma_6_19 hη hη₁ ha hq htau I hI T hT hθ'
  have hsupp' : homogeneousProjectionSupport a = I := by
    ext j
    exact Set.ext_iff.mp (hsupp.trans hI.symm) j
  exact ⟨hscale, hsupp', hret⟩

/-- **Equation (6.28)** of [ye1997interior]. Under the hypotheses of Lemma 6.21 and
$\hat\xi \le n + 1$, the printed cutoff
$$\theta \le \frac{(1-\eta)\hat\xi^2}{(n+1)^2\hat\rho^2(1 + \sqrt n\,\|T A_Z\|)}$$
implies the exact termination of the projection test. -/
theorem lemma_6_21_printed_cutoff (A : Matrix m (p ⊕ z) ℝ)
    (u : p → ℝ) (v : z → ℝ) (π : m → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    {a : HomogeneousSelfDualPoint m (p ⊕ z)} {η : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1)
    (ha : a ∈ homogeneousCentralNeighborhood (toddDegenerateProgram A u v π)
      (homogeneousSelfDualOffsets (toddDegenerateProgram A u v π) 1 0 1) η)
    (T : Matrix (toddPrimalSupport p z) m ℝ)
    (hT : lpColumnBlock A (toddPrimalSupport p z) * T * lpColumnBlock A (toddPrimalSupport p z) =
      lpColumnBlock A (toddPrimalSupport p z))
    (hξ : toddPlantedMinimum (toddPlantedPrimal u) (toddPlantedSlack v) ≤
      (Fintype.card (p ⊕ z) : ℝ) + 1)
    (hθ :
      let I := toddPrimalSupport p z
      let x := toddPlantedPrimal (z := z) u
      let s := toddPlantedSlack (p := p) v
      let N := (Fintype.card (p ⊕ z) : ℝ) + 1
      let L := 1 + Real.sqrt (Fintype.card (p ⊕ z) : ℝ) * ‖T * lpColumnBlock A Iᶜ‖
      a.theta ≤ (1 - η) * (toddPlantedMinimum x s) ^ 2 / (N ^ 2 * (toddPlantedSum x s) ^ 2 * L)) :
    ToddExactTermination (toddDegenerateProgram A u v π) a := by
  obtain ⟨hξ₀, hρ⟩ := toddPlanted_scalars_pos u v
  have hcomp := toddPrintedTolerance_le_toddProjectionTolerance (toddDegenerateProgram A u v π)
    η (toddPlantedMinimum (toddPlantedPrimal u) (toddPlantedSlack v))
    (toddPlantedSum (toddPlantedPrimal u) (toddPlantedSlack v)) T hη₁.le hξ₀ hξ hρ
  have hθ' := hθ.trans hcomp
  exact lemma_6_21 A u v π hu hv hη hη₁ ha T hT hθ'

end Ye
