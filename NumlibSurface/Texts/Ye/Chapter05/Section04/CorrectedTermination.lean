/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedDirectionBound
import NumlibSurface.Texts.Ye.Chapter05.Section04.CorrectedRadius
import NumlibSurface.Texts.Ye.Chapter10.Section03.Convergence

/-!
# Ye, Section 5.4: Theorem 5.14

Theorem 5.14 of [ye1997interior] states that Algorithm 5.2 terminates in $O(n^2t)$ iterations, with
$t$ the logarithm of the initial gap and residuals over $\epsilon$, at an $\epsilon$-approximate
solution or with a proof that no optimal pair is bounded by $\rho$. This module proves the bound for
the corrected algorithm, which uses the non-strict radius guard, a fixed step, the corrected
envelope, and a gap threshold that controls both residuals.

## Main definitions

* `Ye.correctedInfeasibleRun`: the corrected Algorithm 5.2.

## Main results

* Theorem 5.14, `Ye.theorem_5_14_corrected`: within $\lceil 3200 n^2 t\rceil$ iterations the run
  reaches all three tolerances or certifies that no optimal pair is bounded by $\rho$.

## Deviations from the source

* **Theorem 5.14** (correction). The printed proof rests on Lemma 5.15, which fails for the printed
  envelope; the bound is proved for a corrected algorithm, and no counterexample to the printed
  theorem is known. See `Ye.theorem_5_14_corrected`.
-/

open Matrix Set

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The initial maximum of the gap and the two Euclidean affine residuals. -/
noncomputable def correctedInfeasibleInitialSize (P : LinearProgram m n) (ρ : ℝ) : ℝ :=
  let q : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
  max q.gap (max ‖(WithLp.toLp 2 (q.primalResidual P) : EuclideanSpace ℝ m)‖
    ‖(WithLp.toLp 2 (q.dualResidual P) : EuclideanSpace ℝ n)‖)

/-- A single gap threshold ensuring that the gap and both residual norms
meet the user's tolerance. -/
noncomputable def correctedInfeasibleTarget (P : LinearProgram m n) (ρ ε : ℝ) : ℝ :=
  ε * (infeasibleInteriorStart ρ : InfeasibleInteriorState m n).gap /
    correctedInfeasibleInitialSize P ρ

variable [DecidableEq m] [DecidableEq n]

/-- The corrected fixed-step Algorithm 5.2. The uniform trial size needs
only the dimension. The starting radius guard allows equality and the
gap guard uses the threshold for all three stopping tolerances. -/
noncomputable def correctedInfeasibleRun (P : LinearProgram m n) (ρ ε : ℝ) :
    ℕ → InfeasibleInteriorState m n
  | 0 => infeasibleInteriorStart ρ
  | k + 1 => by
      classical
      let q := correctedInfeasibleRun P ρ ε k
      exact if correctedInfeasibleTarget P ρ ε < q.gap ∧ correctedInfeasibleRadiusGuard ρ q
        then infeasibleInteriorTrial q (infeasibleNewtonDirection P q (1 / 2))
          (correctedInfeasibleStepSize n)
        else q

variable [Nonempty n]

/-- Every run state lies in the strengthened neighborhood. Above the
tolerance, a successful radius test guarantees the uniform contraction. -/
theorem correctedInfeasibleRun_invariant
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) {ρ ε : ℝ} (hρ : 0 < ρ)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (href : IsBoundedInfeasibleAffineReference P ρ x ys) :
    ∀ k, IsCorrectedInfeasibleState P ρ (correctedInfeasibleRun P ρ ε k) := by
  intro k
  induction k with
  | zero => exact isCorrectedInfeasibleState_start P hρ
  | succ k ih =>
    classical
    rw [correctedInfeasibleRun]
    dsimp only
    split_ifs with hg
    · exact (correctedInfeasibleStep_admissible hA hρ ih hg.2 href _
        ⟨(correctedInfeasibleStepSize_mem_Ioo (n := n)).1.le, le_rfl⟩).1
    · exact ih

omit [DecidableEq m] [DecidableEq n] in
/-- The stopping test on the current gap certifies all three tolerances. -/
theorem correctedInfeasibleRun_tolerances {P : LinearProgram m n} {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) {q : InfeasibleInteriorState m n} (hq : IsCorrectedInfeasibleState P ρ q)
    (hgap : q.gap ≤ correctedInfeasibleTarget P ρ ε) :
    q.gap ≤ ε ∧
      ‖(WithLp.toLp 2 (q.primalResidual P) : EuclideanSpace ℝ m)‖ ≤ ε ∧
      ‖(WithLp.toLp 2 (q.dualResidual P) : EuclideanSpace ℝ n)‖ ≤ ε := by
  let q₀ : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
  let R := correctedInfeasibleInitialSize P ρ
  let a := ‖(WithLp.toLp 2 (q₀.primalResidual P) : EuclideanSpace ℝ m)‖
  let b := ‖(WithLp.toLp 2 (q₀.dualResidual P) : EuclideanSpace ℝ n)‖
  have hR : q₀.gap ≤ R := le_max_left _ _
  have ha : a ≤ R := (le_max_left a b).trans (le_max_right _ _)
  have hb : b ≤ R := (le_max_right a b).trans (le_max_right _ _)
  have hgp : 0 < q₀.gap := (isCorrectedInfeasibleState_start P hρ).gap_pos
  have hRp := hgp.trans_le hR
  have hθ : q.theta ≤ ε / R := by
    have h := (hq.gap_scale.trans hgap)
    change q.theta * q₀.gap ≤ ε * q₀.gap / R at h
    rw [mul_div_right_comm] at h
    exact (mul_le_mul_iff_left₀ hgp).mp h
  have hεR : (ε / R) * R = ε := div_mul_cancel₀ _ hRp.ne'
  have hs : correctedInfeasibleTarget P ρ ε ≤ ε := by
    change ε * q₀.gap / R ≤ ε
    apply (div_le_iff₀ hRp).mpr
    exact mul_le_mul_of_nonneg_left hR hε.le
  refine ⟨hgap.trans hs, ?_, ?_⟩
  · rw [hq.primal_ray, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hq.theta_pos.le]
    exact (mul_le_mul hθ ha (norm_nonneg _) (div_nonneg hε.le hRp.le)).trans hεR.le
  · rw [hq.dual_ray, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hq.theta_pos.le]
    exact (mul_le_mul hθ hb (norm_nonneg _) (div_nonneg hε.le hRp.le)).trans hεR.le

/-- **Theorem 5.14** of [ye1997interior], with the corrected fixed-step
algorithm. The loop allows equality in the radius guard, reserves part of
the linear gap decrease for the quadratic term, and tests a gap threshold
that controls both affine residuals. In at most the displayed logarithmic
number of iterations, the run reaches all three tolerances or certifies
that no optimal primal–dual pair has primal and slack coordinates bounded
by the starting radius.

**Correction.** The printed proof of Theorem 5.14 rests on Lemma 5.15, which fails for the
printed gap envelope of Algorithm 5.2 (`Ye.lemma_5_15_counterexample`): when
$d_x^Td_s > 0$ no positive step satisfies the envelope. The printed form is not
established here, and no counterexample to Theorem 5.14 itself is known. This declaration
proves the bound for the corrected algorithm `Ye.correctedInfeasibleRun`, with the
non-strict radius guard, a fixed step of order $1/n^2$, an envelope that reserves part of
the linear decrease for the quadratic term, and a gap threshold that also controls the two
residuals. The radius $\rho$ bounds an affine reference as in (5.17), and $A$ has
independent rows. -/
theorem theorem_5_14_corrected
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε)
    {x : n → ℝ} {ys : (m → ℝ) × (n → ℝ)}
    (href : IsBoundedInfeasibleAffineReference P ρ x ys) :
    ∃ k ≤ ⌈3200 * (Fintype.card n : ℝ) ^ 2 *
        Real.log (correctedInfeasibleInitialSize P ρ / ε)⌉₊,
      let q := correctedInfeasibleRun P ρ ε k
      IsCorrectedInfeasibleState P ρ q ∧
      (∀ j < k, correctedInfeasibleTarget P ρ ε < (correctedInfeasibleRun P ρ ε j).gap ∧
        correctedInfeasibleRadiusGuard ρ (correctedInfeasibleRun P ρ ε j)) ∧
      ((q.gap ≤ ε ∧
        ‖(WithLp.toLp 2 (q.primalResidual P) : EuclideanSpace ℝ m)‖ ≤ ε ∧
        ‖(WithLp.toLp 2 (q.dualResidual P) : EuclideanSpace ℝ n)‖ ≤ ε) ∨
       (¬ correctedInfeasibleRadiusGuard ρ q) ∧
       ¬ ∃ x' ∈ P.primalOptimal, ∃ ys' ∈ P.dualOptimal,
        (∀ j, x' j ≤ ρ) ∧ (∀ j, ys'.2 j ≤ ρ)) := by
  classical
  let run := correctedInfeasibleRun P ρ ε
  let T := correctedInfeasibleTarget P ρ ε
  let R := correctedInfeasibleInitialSize P ρ
  let q₀ : InfeasibleInteriorState m n := infeasibleInteriorStart ρ
  let g (k : ℕ) := if correctedInfeasibleRadiusGuard ρ (run k) then (run k).gap else 0
  let α := correctedInfeasibleStepSize n
  let δ := α / 4
  have hr := correctedInfeasibleRun_invariant P hA (ε := ε) hρ href
  have hα := correctedInfeasibleStepSize_mem_Ioo (n := n)
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hα.1 (by norm_num), by
    change α / 4 < 1
    linarith only [hα.2]⟩
  have hq₀ : 0 < q₀.gap := (isCorrectedInfeasibleState_start P hρ).gap_pos
  have hR : 0 < R := hq₀.trans_le (le_max_left _ _)
  have hT : 0 < T := div_pos (mul_pos hε hq₀) hR
  have hinit : correctedInfeasibleRadiusGuard ρ q₀ := by
    unfold correctedInfeasibleRadiusGuard
    rw [infeasibleInteriorStart_guard_equality hρ]
    change 1 * ρ * (2 / (1 * ρ) * q₀.gap) ≤ 2 * q₀.gap
    rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos one_pos hρ).ne']
  have hg₀ : g 0 = q₀.gap := ite_eq_left hinit
  have hcont (k : ℕ) :
      T < g k ↔ T < (run k).gap ∧ correctedInfeasibleRadiusGuard ρ (run k) := by
    by_cases h : correctedInfeasibleRadiusGuard ρ (run k)
    · simp [g, h]
    · simp [g, h, not_lt_of_ge hT.le]
  have hstep : ∀ k, g (k + 1) ≤ T ∨ g (k + 1) ≤ (1 - δ) * g k := by
    intro k
    by_cases hn : correctedInfeasibleRadiusGuard ρ (run (k + 1))
    · by_cases hk : T < g k
      · right
        obtain ⟨ht, hg⟩ := (hcont k).mp hk
        have he : run (k + 1) =
            infeasibleInteriorTrial (run k) (infeasibleNewtonDirection P (run k) (1 / 2)) α := by
          unfold run
          rw [correctedInfeasibleRun, ite_eq_left ⟨ht, hg⟩]
        have hb := (correctedInfeasibleStep_admissible hA hρ (hr k) hg href α
          ⟨hα.1.le, le_rfl⟩).2.2
        simpa only [g, ite_eq_left hn, ite_eq_left hg, he] using hb
      · left
        have he : run (k + 1) = run k := by
          unfold run
          rw [correctedInfeasibleRun, ite_eq_right (mt (hcont k).mpr hk)]
        simpa only [g, he] using not_lt.mp hk
    · exact Or.inl (by simp only [g, ite_eq_right hn]; exact hT.le)
  have hex : ∃ k, g k ≤ T := by
    obtain ⟨k, _, hk⟩ := higherOrder_first_stop_of_gap_contraction hδ hT hstep
    exact ⟨k, hk⟩
  obtain ⟨j, hj, hjg⟩ := higherOrder_first_stop_of_gap_contraction hδ hT hstep
  have hlog : Real.log (g 0 / T) / δ =
      3200 * (Fintype.card n : ℝ) ^ 2 * Real.log (R / ε) := by
    have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
    rw [hg₀]
    have hq : q₀.gap / T = R / ε := by
      change q₀.gap / (ε * q₀.gap / R) = R / ε
      field_simp [hR.ne', hq₀.ne', hε.ne']
    rw [hq]
    change Real.log (R / ε) / (1 / (800 * (Fintype.card n : ℝ) ^ 2) / 4) = _
    field_simp [hN]
    ring
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  exact ⟨k, (Nat.find_min' hex hjg).trans (by simpa only [hlog] using hj), hr k,
    fun j hj ↦ (hcont j).mp (lt_of_not_ge (Nat.find_min hex hj)), by
      by_cases hg : correctedInfeasibleRadiusGuard ρ (run k)
      · left
        have hl := hk
        change g k ≤ T at hl
        rw [show g k = (run k).gap from ite_eq_left hg] at hl
        exact correctedInfeasibleRun_tolerances hρ hε (hr k) hl
      · exact Or.inr ⟨hg,
          not_bounded_optimal_pair_of_not_correctedInfeasibleRadiusGuard hρ (hr k) hg⟩⟩

end Ye
