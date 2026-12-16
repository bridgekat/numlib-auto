/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section04.Iteration

/-!
# Ye, Section 5.4: A gap envelope for the corrected Algorithm 5.2

The corrected version of Algorithm 5.2 of [ye1997interior] keeps a strengthened neighborhood in
which the gap dominates the residual factor $\theta$ times the initial gap, and uses an envelope
that holds whatever the sign of $d_x^Td_s$: the gap decreases at least by a quarter of the step and
at most by the step. This module defines the neighborhood and proves the envelope for the
half-centered Newton step.

## Main definitions

* `Ye.IsCorrectedInfeasibleState`: the strengthened neighborhood.

## Main results

* `Ye.IsCorrectedInfeasibleState.mem_neighborhood`: the strengthened neighborhood lies in
  $\mathcal{N}(\eta)$ of the source.
* `Ye.correctedInfeasibleTrial_admissible`: the two-sided gap envelope for the half-centered step.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The current complementarity gap. -/
def InfeasibleInteriorState.gap (q : InfeasibleInteriorState m n) : ℝ := q.x ⬝ᵥ q.s

/-- The primal affine residual in the original equations. -/
def InfeasibleInteriorState.primalResidual (q : InfeasibleInteriorState m n)
    (P : LinearProgram m n) : m → ℝ := P.A *ᵥ q.x - P.b

/-- The dual affine residual in the original equations. -/
def InfeasibleInteriorState.dualResidual (q : InfeasibleInteriorState m n)
    (P : LinearProgram m n) : n → ℝ := P.Aᵀ *ᵥ q.y + q.s - P.c

/-- The explicitly maintained neighborhood for the corrected Algorithm 5.2.
The gap dominates the common residual factor times the initial gap even
when an initial affine residual is zero. -/
structure IsCorrectedInfeasibleState (P : LinearProgram m n) (ρ : ℝ)
    (q : InfeasibleInteriorState m n) : Prop where
  x_pos : ∀ j, 0 < q.x j
  s_pos : ∀ j, 0 < q.s j
  theta_pos : 0 < q.theta
  theta_le_one : q.theta ≤ 1
  products : ∀ j, (1 / 2 : ℝ) * (q.gap / Fintype.card n) ≤ q.x j * q.s j
  primal_ray : q.primalResidual P =
    q.theta • (infeasibleInteriorStart (m := m) (n := n) ρ).primalResidual P
  dual_ray : q.dualResidual P =
    q.theta • (infeasibleInteriorStart (m := m) (n := n) ρ).dualResidual P
  gap_scale : q.theta * (infeasibleInteriorStart (m := m) (n := n) ρ).gap ≤ q.gap

variable [Nonempty n]

/-- The strengthened neighborhood holds at the prescribed start. -/
theorem isCorrectedInfeasibleState_start (P : LinearProgram m n) {ρ : ℝ} (hρ : 0 < ρ) :
    IsCorrectedInfeasibleState P ρ (infeasibleInteriorStart ρ) := by
  let q : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
  refine ⟨(fun _ ↦ hρ), (fun _ ↦ hρ), zero_lt_one, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
    change (1 / 2 : ℝ) * ((∑ _j : n, ρ * ρ) / Fintype.card n) ≤ ρ * ρ
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]
    exact mul_le_of_le_one_left (mul_nonneg hρ.le hρ.le) (by norm_num)
  · change q.primalResidual P = (1 : ℝ) • q.primalResidual P
    rw [one_smul]
  · change q.dualResidual P = (1 : ℝ) • q.dualResidual P
    rw [one_smul]
  · change (1 : ℝ) * q.gap ≤ q.gap
    rw [one_mul]

/-- Strict positivity of the maintained primal and slack coordinates gives
a positive complementarity gap. -/
theorem IsCorrectedInfeasibleState.gap_pos {P : LinearProgram m n} {ρ : ℝ}
    {q : InfeasibleInteriorState m n} (hq : IsCorrectedInfeasibleState P ρ q) :
    0 < q.gap :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hq.x_pos i) (hq.s_pos i)) Finset.univ_nonempty

/-- The corrected invariant implies the residual bounds in Ye's original
neighborhood, using the positive initial gap as denominator. -/
theorem IsCorrectedInfeasibleState.mem_neighborhood {P : LinearProgram m n} {ρ : ℝ}
    {q : InfeasibleInteriorState m n} (hq : IsCorrectedInfeasibleState P ρ q)
    (hρ : 0 < ρ) :
    (q.x, (q.y, q.s)) ∈ infeasibleStartingNeighborhood P (fun _ ↦ ρ) (0, fun _ ↦ ρ) (1 / 2) := by
  let q₀ : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
  have hG₀ : 0 < q₀.gap := Finset.sum_pos (fun _ _ ↦ mul_pos hρ hρ) Finset.univ_nonempty
  have ht : q.theta ≤ q.gap / q₀.gap := (le_div_iff₀ hG₀).mpr hq.gap_scale
  refine ⟨hq.x_pos, hq.s_pos, hq.products, ?_, ?_⟩
  · change ‖(WithLp.toLp 2 (q.primalResidual P) : EuclideanSpace ℝ m)‖ ≤
      q.gap / q₀.gap * ‖(WithLp.toLp 2 (q₀.primalResidual P) : EuclideanSpace ℝ m)‖
    rw [hq.primal_ray, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hq.theta_pos.le]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  · change ‖(WithLp.toLp 2 (q.dualResidual P) : EuclideanSpace ℝ n)‖ ≤
      q.gap / q₀.gap * ‖(WithLp.toLp 2 (q₀.dualResidual P) : EuclideanSpace ℝ n)‖
    rw [hq.dual_ray, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hq.theta_pos.le]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

private theorem positive_on_affine_interval {x d a : ℝ} (hx : 0 < x) (ha : 0 ≤ a)
    (h : ∀ t ∈ Icc 0 a, x + t * d ≠ 0) : 0 < x + a * d := by
  by_contra! hneg
  have hd : d < 0 := by
    by_contra! hnon
    linarith only [hneg, hx, mul_nonneg ha hnon]
  have ht : x / (-d) ∈ Icc 0 a :=
    ⟨div_nonneg hx.le (neg_nonneg.mpr hd.le),
      (div_le_iff₀ (neg_pos.mpr hd)).mpr (by linarith only [hneg])⟩
  apply h _ ht
  field_simp [hd.ne]
  ring

/-- The half-centering Newton step has a sign-independent upper gap
envelope and a lower gap envelope preserving the residual-to-gap ratio.
The whole step interval is covered by the same cross-term bounds. -/
theorem correctedInfeasibleTrial_admissible {P : LinearProgram m n} {ρ : ℝ}
    {q : InfeasibleInteriorState m n} (hq : IsCorrectedInfeasibleState P ρ q)
    {d : (n → ℝ) × ((m → ℝ) × (n → ℝ))}
    (hd : infeasibleInteriorNewtonSystem P q (1 / 2) d)
    {C α : ℝ} (hC : 0 ≤ C)
    (hlocal : ∀ j,
      |d.1 j * d.2.2 j - (1 / 2 : ℝ) * (d.1 ⬝ᵥ d.2.2) / Fintype.card n| ≤ C)
    (hcross : |d.1 ⬝ᵥ d.2.2| ≤ C)
    (_hα : 0 ≤ α) (hα₁ : α < 1) (hαC : α * C ≤ (q.gap / Fintype.card n) / 4) :
    ∀ t ∈ Icc 0 α,
      let r := infeasibleInteriorTrial q d t
      IsCorrectedInfeasibleState P ρ r ∧
        (1 - t) * q.gap ≤ r.gap ∧ r.gap ≤ (1 - t / 4) * q.gap := by
  let N := (Fintype.card n : ℝ)
  let μ := q.gap / N
  let c := d.1 ⬝ᵥ d.2.2
  let R := infeasibleInteriorTrial q d
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card n : ℝ)
    exact_mod_cast Fintype.card_pos (α := n)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hg := hq.gap_pos
  have hμ := div_pos hg hN₀
  have hμN : μ * N = q.gap := div_mul_cancel₀ _ hN₀.ne'
  have hμg : μ ≤ q.gap := by
    calc
      μ ≤ μ * N := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hN hμ.le
      _ = _ := hμN
  have hcross₁ : -C ≤ c := (abs_le.mp hcross).1
  have hcross₂ : c ≤ C := (abs_le.mp hcross).2
  have htC (t : ℝ) (ht : t ∈ Icc 0 α) : t * C ≤ μ / 4 :=
    (mul_le_mul_of_nonneg_right ht.2 hC).trans hαC
  have hqgap (t : ℝ) : (R t).gap =
      (1 - t / 2) * q.gap + t ^ 2 * c := by
    have he := infeasibleInteriorTrial_gap hd t
    change (R t).gap = (1 - t * (1 - 1 / 2)) * q.gap + t ^ 2 * c at he
    rw [he]
    ring
  have hgap (t : ℝ) (ht : t ∈ Icc 0 α) :
      (1 - t) * q.gap ≤ (R t).gap ∧ (R t).gap ≤ (1 - t / 4) * q.gap := by
    have hl := mul_le_mul_of_nonneg_left hcross₁ (sq_nonneg t)
    have hu := mul_le_mul_of_nonneg_left hcross₂ (sq_nonneg t)
    have htc : t * C ≤ q.gap / 4 := (htC t ht).trans (by linarith only [hμg])
    have htc' := mul_le_mul_of_nonneg_left htc ht.1
    have htg := mul_nonneg ht.1 hg.le
    rw [hqgap]
    exact ⟨by nlinarith only [hl, htc', htg], by nlinarith only [hu, htc']⟩
  have hprod (t : ℝ) (ht : t ∈ Icc 0 α) (j : n) :
      (1 / 2 : ℝ) * ((R t).gap / N) ≤ (R t).x j * (R t).s j := by
    have hlin := congrArg (t * ·) (hd.2.2 j)
    change t * (q.x j * d.2.2 j + q.s j * d.1 j) =
      t * ((1 / 2 : ℝ) * μ - q.x j * q.s j) at hlin
    have hold : 0 ≤ (1 - t) * (q.x j * q.s j - (1 / 2 : ℝ) * μ) :=
      mul_nonneg (sub_nonneg.mpr (ht.2.trans hα₁.le)) (sub_nonneg.mpr (hq.products j))
    have hloc : -C ≤ d.1 j * d.2.2 j - (1 / 2 : ℝ) * c / N := (abs_le.mp (hlocal j)).1
    have hloc' := mul_le_mul_of_nonneg_left hloc (sq_nonneg t)
    have htc' := mul_le_mul_of_nonneg_left (htC t ht) ht.1
    have hnew : 0 ≤ t * (μ / 4) + t ^ 2 * (d.1 j * d.2.2 j - (1 / 2 : ℝ) * c / N) := by
      nlinarith only [hloc', htc']
    have hμt : (R t).gap / N = (1 - t / 2) * μ + t ^ 2 * (c / N) := by
      rw [hqgap]
      unfold μ
      ring
    rw [hμt]
    change (1 / 2 : ℝ) * ((1 - t / 2) * μ + t ^ 2 * (c / N)) ≤
      (q.x j + t * d.1 j) * (q.s j + t * d.2.2 j)
    apply sub_nonneg.mp
    have he :
        (q.x j + t * d.1 j) * (q.s j + t * d.2.2 j) -
          (1 / 2 : ℝ) * ((1 - t / 2) * μ + t ^ 2 * (c / N)) =
          (1 - t) * (q.x j * q.s j - (1 / 2 : ℝ) * μ) +
            (t * (μ / 4) + t ^ 2 * (d.1 j * d.2.2 j - (1 / 2 : ℝ) * c / N)) := by
      simp only [div_eq_mul_inv]
      linear_combination hlin
    rw [he]
    exact add_nonneg hold hnew
  have hprodp (t : ℝ) (ht : t ∈ Icc 0 α) (j : n) : 0 < (R t).x j * (R t).s j := by
    have hgp := (mul_pos (sub_pos.mpr (ht.2.trans_lt hα₁)) hg).trans_le (hgap t ht).1
    exact (mul_pos (by norm_num : 0 < (1 / 2 : ℝ)) (div_pos hgp hN₀)).trans_le
      (hprod t ht j)
  intro t ht
  have ht₁ := ht.2.trans_lt hα₁
  have hp (j : n) : 0 < (R t).x j := by
    apply positive_on_affine_interval (hq.x_pos j) ht.1
    intro u hu he
    have h := hprodp u ⟨hu.1, hu.2.trans ht.2⟩ j
    change (R u).x j = 0 at he
    rw [he, zero_mul] at h
    exact (lt_irrefl _ h)
  have hs (j : n) : 0 < (R t).s j := by
    apply positive_on_affine_interval (hq.s_pos j) ht.1
    intro u hu he
    have h := hprodp u ⟨hu.1, hu.2.trans ht.2⟩ j
    change (R u).s j = 0 at he
    rw [he, mul_zero] at h
    exact (lt_irrefl _ h)
  obtain ⟨hpR, hsR⟩ := infeasibleInteriorTrial_residuals hd t
  have hpR' : (R t).primalResidual P = (R t).theta •
      (infeasibleInteriorStart ρ : InfeasibleInteriorState m n).primalResidual P := by
    change _ = ((1 - t) * q.theta) • _
    change (R t).primalResidual P = (1 - t) • q.primalResidual P at hpR
    rw [hpR, hq.primal_ray, smul_smul]
  have hsR' : (R t).dualResidual P = (R t).theta •
      (infeasibleInteriorStart ρ : InfeasibleInteriorState m n).dualResidual P := by
    change _ = ((1 - t) * q.theta) • _
    change (R t).dualResidual P = (1 - t) • q.dualResidual P at hsR
    rw [hsR, hq.dual_ray, smul_smul]
  have hθp : 0 < (R t).theta := mul_pos (sub_pos.mpr ht₁) hq.theta_pos
  have hθ₁ : (R t).theta ≤ 1 := (mul_le_of_le_one_left hq.theta_pos.le (sub_le_self _ ht.1)).trans
    hq.theta_le_one
  have hscale : (R t).theta * (infeasibleInteriorStart ρ : InfeasibleInteriorState m n).gap ≤
      (R t).gap := by
    change ((1 - t) * q.theta) * _ ≤ _
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hq.gap_scale (sub_nonneg.mpr ht₁.le)).trans (hgap t ht).1
  exact ⟨⟨hp, hs, hθp, hθ₁, hprod t ht, hpR', hsR', hscale⟩, hgap t ht⟩

end Ye
