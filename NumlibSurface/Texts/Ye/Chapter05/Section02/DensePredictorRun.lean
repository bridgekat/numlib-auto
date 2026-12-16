/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.DensePredictorCorrector
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseTermination

/-!
# Ye, Section 5.2.2: Total dense work through exact termination

Theorem 5.4 of [ye1997interior] bounds the work of the predictor–corrector algorithm with exact
termination. With a fresh dense solve at each iteration the work has order $n^{7/2}$ times the
stopping logarithm, including all failed projection tests; the $n^3$ order of the source needs the
rank-one updates of Section 5.1, as in `Ye.theorem_5_4_finite_selective_compatible_arithmetic`.

## Main results

* Theorem 5.4, `Ye.theorem_5_4_dense_arithmetic`: the counted run reaches an exact optimum with
  total work at most $760 n^{7/2}(\max(L, 0) + 1)$, where $L$ is the stopping logarithm.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Evaluate the counted exact predictor–corrector run and sum the scalar work. -/
noncomputable def lpDensePredictorCorrectorRun (A : Matrix m n ℝ) (ε : ℝ)
    (p : (n → ℝ) × ((m → ℝ) × (n → ℝ))) : ℕ →
      Option ((n → ℝ) × ((m → ℝ) × (n → ℝ))) × ℕ
  | 0 => (some p, 0)
  | k + 1 =>
    let prev := lpDensePredictorCorrectorRun A ε p k
    match prev.1 with
    | none => prev
    | some u =>
      let out := lpDensePredictorCorrectorStep A ε u
      (out.1, prev.2 + out.2)

/-- All states of the counted dense implementation equal the corresponding reference
predictor–corrector states. -/
theorem lpDensePredictorCorrectorRun_eq [Nonempty n] [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    (q₀ : PrimalDualPotentialState P) (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4)) (k : ℕ) :
    let q := predictorCorrectorRun P hA hε q₀ hq₀ k
    (lpDensePredictorCorrectorRun P.A ε (q₀.x, q₀.ys) k).1 = some (q.x, q.ys) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lpDensePredictorCorrectorRun, ih]
    exact lpDensePredictorCorrectorStep_eq hA hε (lemma_4_16 P hA hε q₀ hq₀ k)
      (predictorCorrectorRun_succ_iteration P hA hε q₀ hq₀ k)

/-- The dense run charges at most 260 cubic units per attempted predictor–corrector step. -/
theorem lpDensePredictorCorrectorRun_operations_le (A : Matrix m n ℝ) (ε : ℝ)
    (p : (n → ℝ) × ((m → ℝ) × (n → ℝ))) (k : ℕ)
    (hm : Fintype.card m ≤ Fintype.card n) (hn : 1 ≤ Fintype.card n) :
    (lpDensePredictorCorrectorRun A ε p k).2 ≤ 260 * (Fintype.card n) ^ 3 * k := by
  induction k with
  | zero => simp [lpDensePredictorCorrectorRun]
  | succ k ih =>
    rw [lpDensePredictorCorrectorRun, Nat.mul_succ]
    dsimp only
    split
    · exact ih.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add ih (lpDensePredictorCorrectorStep_operations_le A ε _ hm hn)

/-- **Theorem 5.4** of [ye1997interior], exact dense implementation at the
certified tolerance. The work includes every predictor–corrector step and all
projection tests through the first accepted optimum. The full-row-rank
optimal block permits the two normal solves in the termination test. -/
theorem theorem_5_4_dense_arithmetic {M : ℕ} [Nonempty n] [DecidableEq n]
    (P : LinearProgram (Fin M) n) (hA : LinearIndependent ℝ P.A)
    (hm : M ≤ Fintype.card n) (q₀ : PrimalDualPotentialState P)
    (hq₀ : q₀ ∈ centralNeighborhoodTwo P (1 / 4))
    {x : n → ℝ} {ys : (Fin M → ℝ) × (n → ℝ)} (h : P.strictlyComplementary x ys)
    (I : Finset n) (hI : (↑I : Set n) = {i | 0 < x i})
    (hBI : LinearIndependent ℝ (lpColumnBlock P.A I)) :
    let N : ℝ := Fintype.card n
    let b := lpProjectionCheckpointPeriod (Fintype.card n)
    let ε := lpProjectionTolerance P I (3 / (4 * N))
    let L := Real.log (q₀.gap / ε)
    let K := ⌈2 * Real.sqrt N * L⌉₊
    ∃ hε : 0 < ε,
      let q := predictorCorrectorRun P hA hε q₀ hq₀
      let run := lpDensePredictorCorrectorRun P.A ε (q₀.x, q₀.ys)
      ∃ j, j * b ≤ K + b ∧ (run (j * b)).1 = some ((q (j * b)).x, (q (j * b)).ys) ∧
        ((run (j * b)).2 : ℝ) +
          (∑ i ∈ Finset.range (j + 1), ((lpDenseTryExactTermination (q (i * b))).2 : ℝ)) ≤
            760 * N ^ 3 * Real.sqrt N * (max L 0 + 1) ∧
        ∃ p, (lpDenseTryExactTermination (q (j * b))).1 = some p ∧
          p.1 ∈ P.primalOptimal ∧ p.2 ∈ P.dualOptimal ∧ P.dualityGap p.1 p.2 = 0 ∧
          (↑I : Set n) = {i | 0 < p.1 i} ∧
          ∀ i < j, (lpDenseTryExactTermination (q (i * b))).1 = none := by
  intro N b ε L K
  obtain ⟨hε, j, hj, hprobe, p, hp, _, hsupport, hfail⟩ :=
    theorem_5_4_checkpointed_dense_projection_work P hA hm q₀ hq₀ h I hI hBI
  change j * b ≤ K + b at hj
  let q := predictorCorrectorRun P hA hε q₀ hq₀
  let run := lpDensePredictorCorrectorRun P.A ε (q₀.x, q₀.ys)
  have he := lpDensePredictorCorrectorRun_eq P hA hε q₀ hq₀ (j * b)
  have hk := lpTryExactTermination_optimal
    ((lpDenseTryExactTermination_eq (q (j * b)) h I hI hBI).symm.trans hp)
  refine ⟨hε, j, hj, he, ?_, p, hp, hk.1, hk.2.1, hk.2.2, hsupport, hfail⟩
  have hN' : 1 ≤ Fintype.card n := Fintype.card_pos
  have hN : 1 ≤ N := by
    change 1 ≤ (Fintype.card n : ℝ)
    exact_mod_cast hN'
  let r := Real.sqrt N
  let L₀ := max L 0
  have hL : 0 ≤ L₀ := le_max_right _ _
  have hr : 1 ≤ r := by simpa only [r, Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hb : (b : ℝ) ≤ r := (lpProjectionCheckpointPeriod_bounds hN').1
  have hK : (K : ℝ) ≤ 2 * r * L₀ + 1 := by
    have ht := mul_le_mul_of_nonneg_left (le_max_left L 0) (show 0 ≤ 2 * r by positivity)
    have hceil := Nat.ceil_mono ht
    exact (show (K : ℝ) ≤ (⌈2 * r * L₀⌉₊ : ℝ) by exact_mod_cast hceil).trans
      (Nat.ceil_lt_add_one (by positivity)).le
  have hj' : ((j * b : ℕ) : ℝ) ≤ (K : ℝ) + b := by exact_mod_cast hj
  have hiter : ((j * b : ℕ) : ℝ) ≤ 2 * r * (L₀ + 1) := by
    nlinarith only [hj', hK, hr, hb]
  have hrun : ((run (j * b)).2 : ℝ) ≤ 260 * N ^ 3 * ((j * b : ℕ) : ℝ) := by
    change _ ≤ 260 * (Fintype.card n : ℝ) ^ 3 * ((j * b : ℕ) : ℝ)
    exact_mod_cast lpDensePredictorCorrectorRun_operations_le P.A ε (q₀.x, q₀.ys) (j * b)
      (by simpa using hm) hN'
  have hmain := hrun.trans (mul_le_mul_of_nonneg_left hiter (show 0 ≤ 260 * N ^ 3 by positivity))
  have hchk : 4 * L₀ + 3 ≤ 4 * r * (L₀ + 1) := by
    have hn := mul_nonneg (sub_nonneg.mpr hr) hL
    nlinarith only [hr, hn]
  have hproj := hprobe.trans (mul_le_mul_of_nonneg_left hchk (show 0 ≤ 60 * N ^ 3 by positivity))
  calc
    _ ≤ (260 * N ^ 3) * (2 * r * (L₀ + 1)) + (60 * N ^ 3) * (4 * r * (L₀ + 1)) :=
      add_le_add hmain hproj
    _ = 760 * N ^ 3 * r * (L₀ + 1) := by ring

end Ye
