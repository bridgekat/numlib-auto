/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Sqrt
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonRun

/-!
# Ye, Section 5.3.2: A rational predictor fraction

The homogeneous predictor–corrector algorithm of Section 5.3.2 of [ye1997interior] with a rational
predictor fraction, computed from an integer square root, whose reciprocal is at most $4\sqrt N$.
Each step multiplies $\theta$ by one minus the fraction, which gives a square-root logarithmic
iteration count.

## Main definitions

* `Ye.homogeneousRationalPredictorFraction`: the rational predictor fraction.
* `Ye.homogeneousRationalPredictorCorrectorRun`: the run at this fraction.

## Main results

* `Ye.homogeneousRationalPredictorCorrectorRun_reaches_theta`: the run reaches a given value of
  $\theta$ within the square-root logarithmic budget.
-/

open Matrix Set

namespace Ye

/-- A rational predictor fraction given by an integer square root. -/
def homogeneousRationalPredictorFraction (N : ℕ) : ℚ :=
  1 / (2 * ((Nat.sqrt N : ℚ) + 1))

/-- The rational predictor fraction is within the safe interval and has reciprocal
at most `4√N` in positive dimension. -/
theorem homogeneousRationalPredictorFraction_spec {N : ℕ} (hN : 1 ≤ N) :
    let a : ℝ := homogeneousRationalPredictorFraction N
    0 < a ∧ a ≤ predictorCorrectorUniformStep N ∧ a⁻¹ ≤ 4 * Real.sqrt N := by
  intro a
  let s := Real.sqrt (N : ℝ)
  let q := (Nat.sqrt N : ℝ) + 1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : 1 ≤ s := by simpa only [s, Real.sqrt_one] using Real.sqrt_le_sqrt hN'
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hfloor : (Nat.sqrt N : ℝ) ≤ s := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast Nat.sqrt_le' N
  have hceil : s ≤ q := by
    apply (Real.sqrt_le_left (by positivity)).2
    have hcast : q = (Nat.succ (Nat.sqrt N) : ℝ) := by simp [q]
    rw [hcast]
    exact_mod_cast (Nat.lt_succ_sqrt' N).le
  have hq : 0 < q := by positivity
  have hu : Real.sqrt (1 + 4 * Real.sqrt 2 * (N : ℝ)) ≤ 3 * s := by
    have hs₂ : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    apply (Real.sqrt_le_left (by positivity)).2
    have hsq : s ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith only [hsq, hN', mul_le_mul_of_nonneg_right hs₂ (Nat.cast_nonneg (α := ℝ) N)]
  have ha : a = 1 / (2 * q) := by
    simp only [a, homogeneousRationalPredictorFraction, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_add, Rat.cast_natCast, q]
  refine ⟨ha.symm ▸ div_pos zero_lt_one (by positivity), ?_, ?_⟩
  · rw [ha, predictorCorrectorUniformStep]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith only [hu, hs, hceil]
  · rw [ha, inv_div, div_one]
    change 2 * ((Nat.sqrt N : ℝ) + 1) ≤ 4 * s
    linarith only [hfloor, hs]

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A homogeneous predictor with fraction `a`, followed by a full corrector. -/
def IsHomogeneousFractionPredictorCorrectorStep (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (a : ℝ) (q qNext : HomogeneousSelfDualPoint m n) : Prop :=
  ∃ d, homogeneousSelfDualNewtonSystem P o q 0 (homogeneousSelfDualMean q) d ∧
    let p := homogeneousSelfDualRay q d a
    p ∈ homogeneousCentralNeighborhood P o (1 / 2) ∧
      ∃ e, homogeneousSelfDualNewtonSystem P o p 1 (homogeneousSelfDualMean p) e ∧
        qNext = homogeneousSelfDualRay p e 1

/-- Every predictor fraction in the safe interval admits an exact homogeneous step. -/
theorem exists_homogeneousFractionPredictorCorrectorStep {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n} {a : ℝ}
    (hA : LinearIndependent ℝ P.A) (hg : o.gap ≠ 0)
    (hq : q ∈ homogeneousCentralNeighborhood P o (1 / 4))
    (ha : a ∈ Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)))) :
    ∃ next : {q' // q' ∈ homogeneousCentralNeighborhood P o (1 / 4)},
      IsHomogeneousFractionPredictorCorrectorStep P o a q next.1 := by
  obtain ⟨d, hd⟩ :=
    exists_homogeneousSelfDualNewtonDirection hA hg hq.1 0 (homogeneousSelfDualMean q)
  let p := homogeneousSelfDualRay q d a
  have hp : p ∈ homogeneousCentralNeighborhood P o (1 / 2) :=
    (homogeneousSelfDualPredictor_mem hq hd ha).1
  obtain ⟨e, he⟩ :=
    exists_homogeneousSelfDualNewtonDirection hA hg hp.1 1 (homogeneousSelfDualMean p)
  exact ⟨⟨homogeneousSelfDualRay p e 1, (homogeneousSelfDualCorrector_mem hp he).1⟩,
    d, hd, hp, e, he, rfl⟩

/-- The full corrector preserves the mean reached at the fractional predictor. -/
theorem IsHomogeneousFractionPredictorCorrectorStep.mean_eq {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q qNext : HomogeneousSelfDualPoint m n} {a : ℝ}
    (h : IsHomogeneousFractionPredictorCorrectorStep P o a q qNext)
    (hq : q ∈ homogeneousCentralNeighborhood P o (1 / 4))
    (ha : a ∈ Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)))) :
    homogeneousSelfDualMean qNext = (1 - a) * homogeneousSelfDualMean q := by
  obtain ⟨d, hd, hp, e, he, rfl⟩ := h
  exact (homogeneousSelfDualCorrector_mem hp he).2.trans
    (homogeneousSelfDualPredictor_mem hq hd ha).2

private theorem homogeneousFractionUnitGap_ne_zero (P : LinearProgram m n) :
    (homogeneousSelfDualOffsets P 1 0 1).gap ≠ 0 := by
  rw [homogeneousSelfDualOffsets_unitStart]
  change (Fintype.card n : ℝ) + 1 ≠ 0
  positivity

/-- The verified homogeneous run from the unit start at an arbitrary fixed safe fraction. -/
noncomputable def homogeneousFractionPredictorCorrectorRun (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (a : ℝ)
    (ha : a ∈ Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)))) (k : ℕ) :
    {q // q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4)} :=
  Nat.rec ⟨homogeneousSelfDualUnitStart m n, homogeneousSelfDualUnitStart_mem P _⟩
    (fun _ q ↦ Classical.choose (exists_homogeneousFractionPredictorCorrectorStep hA
      (homogeneousFractionUnitGap_ne_zero P) q.property ha)) k

/-- Each step of the parameterized run solves the predictor and corrector systems. -/
theorem homogeneousFractionPredictorCorrectorRun_step (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (a : ℝ)
    (ha : a ∈ Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)))) (k : ℕ) :
    IsHomogeneousFractionPredictorCorrectorStep P (homogeneousSelfDualOffsets P 1 0 1) a
      (homogeneousFractionPredictorCorrectorRun P hA a ha k).1
      (homogeneousFractionPredictorCorrectorRun P hA a ha (k + 1)).1 := by
  exact Classical.choose_spec (exists_homogeneousFractionPredictorCorrectorStep hA
    (homogeneousFractionUnitGap_ne_zero P)
    (homogeneousFractionPredictorCorrectorRun P hA a ha k).property ha)

/-- The artificial coordinate decays by exactly one minus the predictor fraction at each step. -/
theorem homogeneousFractionPredictorCorrectorRun_theta (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (a : ℝ)
    (ha : a ∈ Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)))) (k : ℕ) :
    (homogeneousFractionPredictorCorrectorRun P hA a ha k).1.theta = (1 - a) ^ k := by
  let q (k : ℕ) := (homogeneousFractionPredictorCorrectorRun P hA a ha k).1
  have hm (k : ℕ) : homogeneousSelfDualMean (q k) = (q k).theta := by
    have hi := (homogeneousFractionPredictorCorrectorRun P hA a ha k).property.1
    exact homogeneousSelfDualMean_eq_theta_of_unitStart
      ⟨hi.1, fun i ↦ (hi.2.1 i).le, hi.2.2.1.le, fun i ↦ (hi.2.2.2.1 i).le, hi.2.2.2.2.le⟩
  change (q k).theta = _
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := (homogeneousFractionPredictorCorrectorRun_step P hA a ha k).mean_eq
      (homogeneousFractionPredictorCorrectorRun P hA a ha k).property ha
    change homogeneousSelfDualMean (q (k + 1)) = _ * homogeneousSelfDualMean (q k) at hstep
    rw [hm, hm, ih, ← pow_succ'] at hstep
    exact hstep

/-- A fraction-times-iteration budget above the logarithmic target suffices for the
artificial coordinate. -/
theorem homogeneousFractionPredictorCorrectorRun_theta_le (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {a τ : ℝ}
    (ha : a ∈ Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))))
    (hτ : 0 < τ) (k : ℕ) (hk : Real.log (1 / τ) ≤ (k : ℝ) * a) :
    (homogeneousFractionPredictorCorrectorRun P hA a ha k).1.theta ≤ τ := by
  have ha' : 0 < 1 - a := sub_pos.mpr (ha.2.trans_lt (homogeneousPredictorUniformStep_mem n).2)
  have hl := Real.log_le_sub_one_of_pos ha'
  rw [homogeneousFractionPredictorCorrectorRun_theta]
  apply (Real.log_le_log_iff (pow_pos ha' _) hτ).1
  rw [Real.log_pow]
  rw [Real.log_div one_ne_zero hτ.ne', Real.log_one, zero_sub] at hk
  have he := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)
  linarith only [he, hk]

private theorem homogeneousRationalPredictorFraction_mem (n : Type*) [Fintype n] :
    (homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit)) : ℝ) ∈
      Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))) := by
  have hs := homogeneousRationalPredictorFraction_spec (Fintype.card_pos (α := n ⊕ Unit))
  exact ⟨hs.1.le, hs.2.1⟩

/-- The homogeneous predictor–corrector run at the safe rational fraction. -/
noncomputable def homogeneousRationalPredictorCorrectorRun (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (k : ℕ) :
    {q // q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4)} :=
  homogeneousFractionPredictorCorrectorRun P hA
    (homogeneousRationalPredictorFraction (Fintype.card (n ⊕ Unit)))
    (homogeneousRationalPredictorFraction_mem n) k

/-- The rational run reaches the prescribed artificial scale within the explicit
square-root-logarithmic budget. -/
theorem homogeneousRationalPredictorCorrectorRun_reaches_theta (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    let N := Fintype.card (n ⊕ Unit)
    let K := ⌈4 * Real.sqrt (N : ℝ) * Real.log (1 / τ)⌉₊
    (homogeneousRationalPredictorCorrectorRun P hA K).1.theta ≤ τ := by
  intro N K
  let a : ℝ := homogeneousRationalPredictorFraction N
  have hn : 1 ≤ N := Fintype.card_pos
  have hs := homogeneousRationalPredictorFraction_spec hn
  have hL : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ).2 hτ')
  apply homogeneousFractionPredictorCorrectorRun_theta_le P hA
    (homogeneousRationalPredictorFraction_mem n) hτ
  have hprod := mul_le_mul_of_nonneg_right hs.2.2 hL
  have hK : 4 * Real.sqrt (N : ℝ) * Real.log (1 / τ) ≤ (K : ℝ) := Nat.le_ceil _
  apply (div_le_iff₀ hs.1).1
  rw [div_eq_inv_mul]
  exact hprod.trans hK

end Ye
