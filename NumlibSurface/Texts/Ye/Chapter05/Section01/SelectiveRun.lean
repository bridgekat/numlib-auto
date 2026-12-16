/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveInverse
import NumlibSurface.Texts.Ye.Chapter05.Section01.SelectiveSearch

/-!
# Ye, Section 5.1: Algorithm 5.1

Algorithm 5.1 of [ye1997interior] is the primal potential reduction algorithm with selective
diagonal scaling: at each iteration it resets the scales that left the tolerance interval, updates
the cached inverse of $AD^2A^T$ by rank-one updates, performs the dual line search of Step 2, and
takes the fixed primal step with $\alpha = 1/4$. This module defines one iteration and the run,
proves that a nonterminating iteration decreases the potential, and bounds the total number of
rank-one updates by Lemma 5.1.

## Main definitions

* Algorithm 5.1, `Ye.IsSelectivePotentialPointStep`: one iteration on the primal–dual points.
* `Ye.rankOnePotentialRun`: the run of Algorithm 5.1 with its cached inverse.

## Main results

* `Ye.IsSelectivePotentialPointStep.decreases`: a nonterminating iteration decreases the primal–dual
  potential.
* `Ye.rankOnePotentialRun_updateCount_le`: at most $11k\sqrt n/4$ rank-one updates occur in the
  first $k$ iterations.

## Deviations from the source

* **Algorithm 5.1, Step 2** (correction). The minimizer of the dual line search need not exist; the
  step also accepts a strictly feasible dual trial within the tolerance. See
  `Ye.IsSelectivePotentialPointStep` and `Ye.selectivePotentialSearch_nonattainment`.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private abbrev l2 {ι : Type*} (u : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 u

/-- A primal-dual checkpoint after refreshing the retained scale.
The cache is the inverse of its normal matrix. -/
structure SelectivePotentialState (P : LinearProgram m n) where
  point : PrimalDualPotentialState P
  scale : n → ℝ
  inverse : Matrix m m ℝ
  scale_pos : ∀ i, 0 < scale i
  scale_retained : ∀ i, InteriorPoint.retainScale (1 / 10) (point.x i) (scale i)
  inverse_eq : inverse = (selectiveNormalMatrix P.A scale)⁻¹

private theorem retainScale_init {x : ℝ} (hx : 0 < x) :
    InteriorPoint.retainScale (1 / 10) x x := by
  rw [InteriorPoint.retainScale, div_self hx.ne', mem_Icc]
  norm_num

/-- Initialize the retained scale with the initial primal point and
factor its normal matrix once. -/
noncomputable def selectivePotentialStart {P : LinearProgram m n}
    (q : PrimalDualPotentialState P) : SelectivePotentialState P :=
  ⟨q, q.x, (selectiveNormalMatrix P.A q.x)⁻¹, q.primalInterior.2,
    fun i ↦ retainScale_init (q.primalInterior.2 i), rfl⟩

/-- The indices refreshed by the next primal state. -/
noncomputable def selectivePotentialResetIndices {P : LinearProgram m n}
    (s : SelectivePotentialState P) (next : PrimalDualPotentialState P) : Finset n :=
  open Classical in
    Finset.univ.filter fun i ↦ ¬InteriorPoint.retainScale (1 / 10) (next.x i) (s.scale i)

/-- Apply the required coordinate resets and one Sherman–Morrison update
per reset. The cache is refreshed upon entering the next checkpoint. -/
noncomputable def selectivePotentialRefresh {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (s : SelectivePotentialState P)
    (next : PrimalDualPotentialState P) : SelectivePotentialState P := by
  classical
  let J := (selectivePotentialResetIndices s next).toList
  let cache := selectiveNormalInverseUpdates P.A next.x J (s.scale, s.inverse)
  obtain ⟨hscale, hcache⟩ :=
    selectiveNormalInverseUpdates_spec P hA next.primalInterior.2 J s.scale_pos s.inverse_eq
  refine ⟨next, cache.1, cache.2, ?_, ?_, hcache⟩
  · intro j
    rw [hscale]
    split
    · exact next.primalInterior.2 j
    · exact s.scale_pos j
  · intro j
    rw [hscale]
    have hm : j ∈ J ↔ ¬InteriorPoint.retainScale (1 / 10) (next.x j) (s.scale j) := by
      simp only [J, Finset.mem_toList, selectivePotentialResetIndices, Finset.mem_filter,
        Finset.mem_univ, true_and]
    by_cases h : InteriorPoint.retainScale (1 / 10) (next.x j) (s.scale j)
    · simpa only [ite_eq_right (fun hj ↦ hm.mp hj h)] using h
    · rw [ite_eq_left (hm.mpr h)]
      exact retainScale_init (next.primalInterior.2 j)

/-- A refreshed coordinate is retained if it is within tolerance, and
otherwise equals the new primal coordinate. -/
theorem selectivePotentialRefresh_scale {P : LinearProgram m n}
    (hA : LinearIndependent ℝ P.A) (s : SelectivePotentialState P)
    (next : PrimalDualPotentialState P) (i : n) :
    (selectivePotentialRefresh hA s next).scale i =
      (open Classical in if InteriorPoint.retainScale (1 / 10) (next.x i) (s.scale i) then
        s.scale i else next.x i) := by
  classical
  have h := (selectiveNormalInverseUpdates_spec P hA next.primalInterior.2
    (selectivePotentialResetIndices s next).toList s.scale_pos s.inverse_eq).1 i
  change (selectivePotentialRefresh hA s next).scale i = _ at h
  rw [h]
  simp only [Finset.mem_toList, selectivePotentialResetIndices, Finset.mem_filter, Finset.mem_univ,
    true_and, ite_not]

/-- **Algorithm 5.1** of [ye1997interior] on the primal-dual points, using
the cached inverse. The dual search may return a tolerance point. When it
continues, the primal update uses the fixed selective quarter step.

**Correction.** Step 2 of the source takes $\bar z = \arg\min_z \psi_{n+\rho}(x^k, s(z))$ over
the strictly feasible dual trials. This minimizer need not exist:
`Ye.selectivePotentialSearch_nonattainment` gives a strictly feasible one-variable problem
whose dual line has no minimizer. The step here also accepts any strictly feasible dual
trial whose gap is at most the tolerance, and otherwise uses a minimizer, which then exists
(`Ye.exists_selectivePotentialSearch_gap_le_or_update`). -/
def IsSelectivePotentialPointStep (P : LinearProgram m n) (ε : ℝ)
    (s : SelectivePotentialState P) (next : PrimalDualPotentialState P) : Prop :=
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  let q := s.point
  (q.gap ≤ ε ∧ next = q) ∨
    (ε < q.gap ∧
      ((∃ z ∈ selectivePotentialSearchDomain P q.x s.scale s.inverse ρ,
          next.x = q.x ∧ next.ys = selectivePotentialDualTrial P q.x s.scale s.inverse z ρ ∧
            next.gap ≤ ε) ∨
        (IsSelectiveDualPotentialSearchUpdate P ρ q s.scale s.inverse next.ys ∧
          next.x = selectivePotentialPrimalStep P q.x s.scale s.inverse
            (P.dualObjective next.ys) ρ (1 / 4))))

/-- An iteration above tolerance exists after the selective refresh. -/
theorem exists_selectivePotentialPointStep {P : LinearProgram m n} [Nonempty n]
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (s : SelectivePotentialState P) :
    ∃ next, IsSelectivePotentialPointStep P ε s next := by
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  let q := s.point
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := n))
  by_cases htol : q.gap ≤ ε
  · exact ⟨q, Or.inl ⟨htol, rfl⟩⟩
  have hbefore := lt_of_not_ge htol
  rcases exists_selectivePotentialSearch_gap_le_or_update P q s.scale s.inverse hρ hε with
    ⟨z, hz, hdone⟩ | ⟨ys, hys, hbest⟩
  · let next : PrimalDualPotentialState P := ⟨q.x,
      selectivePotentialDualTrial P q.x s.scale s.inverse z ρ, q.primalInterior, hz⟩
    exact ⟨next, Or.inr ⟨hbefore, Or.inl ⟨z, hz, rfl, rfl, hdone⟩⟩⟩
  · let mid : PrimalDualPotentialState P := ⟨q.x, ys, q.primalInterior, hys⟩
    let z := P.dualObjective ys
    let u := selectivePotentialPrimalStep P q.x s.scale s.inverse z ρ (1 / 4)
    have hG := isUnit_lpScaledGram_det_of_linearIndependent P hA s.scale_pos
    have hu : u ∈ P.primalInterior :=
      (selectivePotentialPrimalStep_bounds (q := mid) s.scale_pos s.scale_retained hρ.le
        (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num) s.inverse_eq hG).1
    let next : PrimalDualPotentialState P := ⟨u, ys, hu, hys⟩
    exact ⟨next, Or.inr ⟨hbefore, Or.inr ⟨hbest, rfl⟩⟩⟩

/-- A nonterminating iteration decreases the original primal-dual potential. -/
theorem IsSelectivePotentialPointStep.decreases {P : LinearProgram m n} [Nonempty n]
    (hA : LinearIndependent ℝ P.A) {ε : ℝ}
    {s : SelectivePotentialState P} {next : PrimalDualPotentialState P}
    (h : IsSelectivePotentialPointStep P ε s next) (hnext : ε < next.gap) :
    let ρ := Real.sqrt (Fintype.card n : ℝ)
    next.potential ρ ≤ s.point.potential ρ - 9 / 250 := by
  intro ρ
  rcases h with ⟨hdone, rfl⟩ | ⟨_, ⟨z, hz, hxe, hde, htol⟩ | ⟨hdual, hprimal⟩⟩
  · exact (hnext.not_ge hdone).elim
  · exact (hnext.not_ge htol).elim
  let mid : PrimalDualPotentialState P :=
    ⟨s.point.x, next.ys, s.point.primalInterior, next.dualInterior⟩
  have hres := hdual.residual_large next.dualInterior
  have hG := isUnit_lpScaledGram_det_of_linearIndependent P hA s.scale_pos
  have hpr := selectivePotentialPrimalTrial_decreases mid s.scale_pos s.scale_retained
    s.inverse_eq hG hres
  have hx : next.x = selectivePotentialPrimalStep P mid.x s.scale s.inverse
      (P.dualObjective mid.ys) ρ (1 / 4) := hprimal
  have hpr' : next.potential ρ ≤ mid.potential ρ - 9 / 250 := by
    unfold PrimalDualPotentialState.potential
    rw [hx]
    exact hpr
  exact hpr'.trans (sub_le_sub_right hdual.potential_le.1 _)

/-- The displacement charged by the scaling lemma is at most one quarter,
including an early dual exit or a frozen terminal state. -/
theorem IsSelectivePotentialPointStep.relativeNorm_le {P : LinearProgram m n} [Nonempty n]
    (hA : LinearIndependent ℝ P.A) {ε : ℝ}
    {s : SelectivePotentialState P} {next : PrimalDualPotentialState P}
    (h : IsSelectivePotentialPointStep P ε s next) :
    ‖l2 (fun i ↦ (next.x i - s.point.x i) / s.scale i)‖ ≤ 1 / 4 := by
  let ρ := Real.sqrt (Fintype.card n : ℝ)
  rcases h with ⟨hdone, rfl⟩ | ⟨_, ⟨z, hz, hxe, hde, htol⟩ | ⟨hdual, hprimal⟩⟩
  · simp only [sub_self, zero_div, ← Pi.zero_def, WithLp.toLp_zero, norm_zero]
    norm_num
  · rw [hxe]
    simp only [sub_self, zero_div, ← Pi.zero_def, WithLp.toLp_zero, norm_zero]
    norm_num
  let mid : PrimalDualPotentialState P :=
    ⟨s.point.x, next.ys, s.point.primalInterior, next.dualInterior⟩
  have hG := isUnit_lpScaledGram_det_of_linearIndependent P hA s.scale_pos
  have hpr := selectivePotentialPrimalStep_bounds (q := mid) s.scale_pos s.scale_retained
    (ρ := ρ) (Real.sqrt_nonneg _) (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num) s.inverse_eq hG
  have hx : next.x = selectivePotentialPrimalStep P mid.x s.scale s.inverse
      (P.dualObjective mid.ys) ρ (1 / 4) := hprimal
  rw [hx]
  exact hpr.2.1

/-- The selective-scaling run from Algorithm 5.1. The initialized normal
inverse is followed only by cache updates on the reset coordinates. -/
noncomputable def rankOnePotentialRun {P : LinearProgram m n} [Nonempty n]
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) : ℕ → SelectivePotentialState P :=
  Nat.rec (selectivePotentialStart q₀) fun _ s ↦
    selectivePotentialRefresh hA s (Classical.choose (exists_selectivePotentialPointStep hA hε s))

/-- Consecutive points in the selective-scaling run follow Algorithm 5.1. -/
theorem rankOnePotentialRun_succ_step {P : LinearProgram m n} [Nonempty n]
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (k : ℕ) :
    IsSelectivePotentialPointStep P ε (rankOnePotentialRun hA hε q₀ k)
      (rankOnePotentialRun hA hε q₀ (k + 1)).point :=
  Classical.choose_spec (exists_selectivePotentialPointStep hA hε _)

/-- The refreshed scales coincide with the selective recurrence of Lemma 5.1. -/
theorem rankOnePotentialRun_scale_eq {P : LinearProgram m n} [Nonempty n]
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (k : ℕ) :
    (rankOnePotentialRun hA hε q₀ k).scale =
      selectiveDiagonalUpdate (fun j ↦ (rankOnePotentialRun hA hε q₀ j).point.x) k := by
  classical
  let q := rankOnePotentialRun hA hε q₀
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    change (selectivePotentialRefresh hA (q k) (q (k + 1)).point).scale i = _
    rw [selectivePotentialRefresh_scale]
    change (q k).scale = selectiveDiagonalUpdate (fun j ↦ (q j).point.x) k at ih
    rw [ih]
    rw [selectiveDiagonalUpdate, InteriorPoint.selectiveScale]

/-- The total number of cached rank-one updates is bounded by
$11 k\sqrt n/4$ during the first $k$ transitions. -/
theorem rankOnePotentialRun_updateCount_le {P : LinearProgram m n} [Nonempty n]
    (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (k : ℕ) :
    let q := rankOnePotentialRun hA hε q₀
    (∑ j ∈ Finset.range k, ((selectivePotentialResetIndices (q j) (q (j + 1)).point).card : ℝ)) ≤
      (11 / 4 : ℝ) * (k : ℝ) * Real.sqrt (Fintype.card n : ℝ) := by
  intro q
  let x (j : ℕ) := (q j).point.x
  have hd (j : ℕ) : (q j).scale = selectiveDiagonalUpdate x j :=
    rankOnePotentialRun_scale_eq hA hε q₀ j
  have hreset (j : ℕ) : selectivePotentialResetIndices (q j) (q (j + 1)).point =
      InteriorPoint.scalingUpdateIndices (1 / 10) x j := by
    unfold selectivePotentialResetIndices InteriorPoint.scalingUpdateIndices
    rw [hd]
    rfl
  have hb := (lemma_5_1 x (fun j i ↦ (q j).point.primalInterior.2 i)).2 k
  have hs :
      (∑ j ∈ Finset.range k,
        ‖l2 (fun i ↦ (x (j + 1) i - x j i) / selectiveDiagonalUpdate x j i)‖) ≤
      (k : ℝ) * (1 / 4) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, (1 / 4 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← hd]
        exact (rankOnePotentialRun_succ_step hA hε q₀ j).relativeNorm_le hA
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hreset]
  exact hb.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))

end Ye
