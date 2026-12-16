/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter10.Section05.BasisStability
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Ye, Section 10.5.2: Perturbations formed from the complementarity partition

This module proves the small-gap part of Theorem 10.3 of [ye1997interior]. From an iterate $(x^k,
y^k, s^k)$ and a guess $P^k$ of the complementarity partition, the perturbed problem (10.18) keeps
the primal coordinates and dual slacks selected by the guess, so that the truncated iterate is
strictly complementary for the perturbed data. When the guess is the strict complementarity
partition, a strictly complementary reference pair bounds the data discrepancy by a multiple of the
gap, and Exercise 10.3 shows that every optimal basis of the perturbed LP is optimal for the
original LP once the gap is small.

## Main definitions

* Equation (10.18), `Ye.basisIdentificationPerturbation`: the perturbed LP.

## Main results

* Theorem 10.3, `Ye.theorem_10_3`: optimal bases of the perturbed LP are optimal at a small gap.

## Deviations from the source

* **Theorem 10.3** (correction). The guessed partition is the strict complementarity partition
  $P^*$; for an arbitrary guess the conclusion fails. See
  `Ye.theorem_10_3_wrongPartition_counterexample`.
-/

namespace Ye

open Matrix Set LinearProgram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Equation (10.18) of [ye1997interior]. The perturbed LP keeps the same
matrix and truncates the primal and dual slack vectors using the guessed
positive primal support. -/
noncomputable def basisIdentificationPerturbation (P : LinearProgram m n) (B : Set n)
    (x : n → ℝ) (ys : (m → ℝ) × (n → ℝ)) : LinearProgram m n :=
  ⟨P.A, P.A *ᵥ B.indicator x, P.Aᵀ *ᵥ ys.1 + Bᶜ.indicator ys.2⟩

/-- At a strictly feasible iterate, the two truncated vectors with the old
dual multiplier are strictly complementary for the perturbed data. -/
theorem basisIdentificationPerturbation_strictlyComplementary (P : LinearProgram m n)
    (B : Set n) {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < ys.2 j) :
    (basisIdentificationPerturbation P B x ys).strictlyComplementary
      (B.indicator x) (ys.1, Bᶜ.indicator ys.2) := by
  classical
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ B <;> simp [hi, (hx i).le]
  · intro i
    by_cases hi : i ∈ B <;> simp [hi, (hs i).le]
  · intro i
    by_cases hi : i ∈ B <;> simp [hi]
  · intro i
    by_cases hi : i ∈ B <;> simp [hi, hx i, hs i]

/-- The gap at a feasible pair splits into its two cross products with a
strictly complementary reference pair. -/
theorem gap_eq_cross_at_strictlyComplementary {P : LinearProgram m n}
    {x x₀ : n → ℝ} {ys ys₀ : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalFeasible)
    (hy : ys ∈ P.dualFeasible) (h₀ : P.strictlyComplementary x₀ ys₀) :
    x ⬝ᵥ ys.2 = x ⬝ᵥ ys₀.2 + x₀ ⬝ᵥ ys.2 := by
  have ha := dualityGap_eq_dotProduct hx hy
  have hb := dualityGap_eq_dotProduct hx h₀.2.1
  have hc := dualityGap_eq_dotProduct h₀.1 hy
  have hopt := (objective_eq_iff_complementary h₀.1 h₀.2.1).mpr h₀.2.2.1
  unfold LinearProgram.dualityGap at ha hb hc
  linarith only [ha, hb, hc, hopt]

/-- With the correct positive primal support, the data discrepancy is
bounded by a fixed multiple of the current gap. The coordinate lower bound
is on the sums of the strictly complementary reference pair. -/
theorem basisIdentificationPerturbation_norm_le {P : LinearProgram m n}
    {x x₀ : n → ℝ} {ys ys₀ : (m → ℝ) × (n → ℝ)} (hx : x ∈ P.primalFeasible)
    (hy : ys ∈ P.dualFeasible) (h₀ : P.strictlyComplementary x₀ ys₀)
    {a : ℝ} (ha : 0 < a) (hmin : ∀ i, a ≤ x₀ i + ys₀.2 i) :
    let B := (complementarityPartition x₀ ys₀.2).1
    let Q := basisIdentificationPerturbation P B x ys
    let L : (n → ℝ) →L[ℝ] (m → ℝ) :=
      ⟨P.A.mulVecLin, P.A.mulVecLin.continuous_of_finiteDimensional⟩
    ‖Q.b - P.b‖ ≤ ‖L‖ * ((x ⬝ᵥ ys.2) / a) ∧
      ‖Q.c - P.c‖ ≤ (x ⬝ᵥ ys.2) / a := by
  classical
  let B := (complementarityPartition x₀ ys₀.2).1
  let Q := basisIdentificationPerturbation P B x ys
  let L : (n → ℝ) →L[ℝ] (m → ℝ) :=
    ⟨P.A.mulVecLin, P.A.mulVecLin.continuous_of_finiteDimensional⟩
  let G := x ⬝ᵥ ys.2
  change ‖Q.b - P.b‖ ≤ ‖L‖ * (G / a) ∧ ‖Q.c - P.c‖ ≤ G / a
  obtain ⟨hAx, hx₀⟩ := P.mem_primalFeasible.mp hx
  obtain ⟨hAy, hs₀⟩ := P.mem_dualFeasible.mp hy
  have hxstar := (P.mem_primalFeasible.mp h₀.1).2
  have hsstar := (P.mem_dualFeasible.mp h₀.2.1).2
  have hg : 0 ≤ G := dotProduct_nonneg_of_nonneg hx₀ hs₀
  have hgAdd : G = x ⬝ᵥ ys₀.2 + x₀ ⬝ᵥ ys.2 :=
    gap_eq_cross_at_strictlyComplementary hx hy h₀
  have hxprod (i : n) : x i * ys₀.2 i ≤ G := by
    have h := Finset.single_le_sum (f := fun j ↦ x j * ys₀.2 j)
      (fun j _ ↦ mul_nonneg (hx₀ j) (hsstar j)) (Finset.mem_univ i)
    exact h.trans (hgAdd ▸ le_add_of_nonneg_right (dotProduct_nonneg_of_nonneg hxstar hs₀))
  have hsprod (i : n) : x₀ i * ys.2 i ≤ G := by
    have h := Finset.single_le_sum (f := fun j ↦ x₀ j * ys.2 j)
      (fun j _ ↦ mul_nonneg (hxstar j) (hs₀ j)) (Finset.mem_univ i)
    exact h.trans (hgAdd ▸ le_add_of_nonneg_left (dotProduct_nonneg_of_nonneg hx₀ hsstar))
  have hxB : ‖Bᶜ.indicator x‖ ≤ G / a := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hg ha.le)).mpr
    intro i
    by_cases hi : i ∈ B
    · simpa [indicator_apply, hi] using div_nonneg hg ha.le
    · have hzero : x₀ i = 0 := le_antisymm (le_of_not_gt hi) (hxstar i)
      have hal : a ≤ ys₀.2 i := by simpa only [hzero, zero_add] using hmin i
      have hi' := (le_div_iff₀ ha).mpr
        ((mul_le_mul_of_nonneg_left hal (hx₀ i)).trans (hxprod i))
      simpa [indicator_apply, hi, Real.norm_eq_abs, abs_of_nonneg (hx₀ i)] using hi'
  have hsB : ‖B.indicator ys.2‖ ≤ G / a := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hg ha.le)).mpr
    intro i
    by_cases hi : i ∈ B
    · have hpos : 0 < x₀ i := hi
      have hzero : ys₀.2 i = 0 := (mul_eq_zero.mp (h₀.2.2.1 i)).resolve_left hpos.ne'
      have hal : a ≤ x₀ i := by simpa only [hzero, add_zero] using hmin i
      have hi' : ys.2 i ≤ G / a := (le_div_iff₀ ha).mpr (by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hal (hs₀ i)).trans (hsprod i))
      simpa [indicator_apply, hi, Real.norm_eq_abs, abs_of_nonneg (hs₀ i)] using hi'
    · simpa [indicator_apply, hi] using div_nonneg hg ha.le
  have hcomp (V : Set n) (u : n → ℝ) : V.indicator u - u = -Vᶜ.indicator u := by
    ext i
    by_cases hi : i ∈ V <;> simp [hi]
  have hb : Q.b - P.b = -(L (Bᶜ.indicator x)) := by
    change P.A *ᵥ B.indicator x - P.b = -(P.A *ᵥ Bᶜ.indicator x)
    rw [← hAx, ← mulVec_sub, hcomp, mulVec_neg]
  have hc : Q.c - P.c = -B.indicator ys.2 := by
    change P.Aᵀ *ᵥ ys.1 + Bᶜ.indicator ys.2 - P.c = -B.indicator ys.2
    rw [← hAy, add_sub_add_left_eq_sub, hcomp, compl_compl]
  rw [hb, hc, norm_neg, norm_neg]
  exact ⟨(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxB (norm_nonneg _)), hsB⟩

/-- **Theorem 10.3** of [ye1997interior], small-gap part. Let $(x_0, y_0, s_0)$ be a strictly
complementary solution of the LP with partition $P^*$. There is $\delta > 0$ such that for every
feasible pair $x$, $(y, s)$ with $x^T s \le \delta$, every optimal basis of the perturbed problem
(10.18) built from $(x, y, s)$ and $P^*$ is an optimal basis of the original LP.

**Correction.** The source states the conclusion for the perturbed problem built from an arbitrary
guess $P^k$ of the partition. For a wrong guess it fails at every gap: see
`Ye.theorem_10_3_wrongPartition_counterexample`. The theorem requires $P^k = P^*$, as the discussion
after the theorem in the source suggests. -/
theorem theorem_10_3 [Nonempty n] {P : LinearProgram m n} {x₀ : n → ℝ}
    {ys₀ : (m → ℝ) × (n → ℝ)} (h₀ : P.strictlyComplementary x₀ ys₀) :
    ∃ d : ℝ, 0 < d ∧ ∀ {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)},
      x ∈ P.primalFeasible → ys ∈ P.dualFeasible → x ⬝ᵥ ys.2 ≤ d → ∀ B : Set n,
        LinearProgram.IsOptimalBasis
          (basisIdentificationPerturbation P (complementarityPartition x₀ ys₀.2).1 x ys) B →
          P.IsOptimalBasis B := by
  classical
  obtain ⟨ε, hε, hstab⟩ := optimalBasis_stable_nearby P
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j ↦ x₀ j + ys₀.2 j) Finset.univ_nonempty
  let a := x₀ i + ys₀.2 i
  have ha : 0 < a := h₀.2.2.2 i
  have hmin (j : n) : a ≤ x₀ j + ys₀.2 j := hi j (Finset.mem_univ j)
  let L : (n → ℝ) →L[ℝ] (m → ℝ) :=
    ⟨P.A.mulVecLin, P.A.mulVecLin.continuous_of_finiteDimensional⟩
  let H := max 1 ‖L‖
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  let d := ε * a / (2 * H)
  have hd : 0 < d := div_pos (mul_pos hε ha) (by positivity)
  refine ⟨d, hd, fun {x ys} hx hy hg B hB ↦ ?_⟩
  let Q := basisIdentificationPerturbation P (complementarityPartition x₀ ys₀.2).1 x ys
  obtain ⟨hb, hc⟩ := basisIdentificationPerturbation_norm_le hx hy h₀ ha hmin
  have hG : 0 ≤ x ⬝ᵥ ys.2 := dotProduct_nonneg_of_nonneg (P.mem_primalFeasible.mp hx).2
    (P.mem_dualFeasible.mp hy).2
  have hproduct : H * ((x ⬝ᵥ ys.2) / a) ≤ ε / 2 := calc
    _ ≤ H * (d / a) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg ha.le) hH.le
    _ = _ := by dsimp [d]; field_simp [hH.ne', ha.ne']
  have hbound : H * ((x ⬝ᵥ ys.2) / a) < ε := hproduct.trans_lt (by linarith only [hε])
  refine hstab Q.b Q.c (hb.trans_lt ?_) (hc.trans_lt ?_) B hB
  · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hG ha.le)).trans_lt hbound
  · exact (le_mul_of_one_le_left (div_nonneg hG ha.le) (le_max_left _ _)).trans_lt hbound

end Ye
