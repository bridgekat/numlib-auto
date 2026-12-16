/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Direct.DenseNonsingularSolve
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonRun

/-!
# Ye, Section 5.3.2: Counted dense homogeneous iterations

A counted implementation of the homogeneous predictor–corrector iteration of Section 5.3.2 of
[ye1997interior]: each Newton direction costs one dense solve of the square Newton system, at most
$31$ cubic units, and the counted run agrees with the reference run.

## Main results

* `Ye.homogeneousDensePredictorCorrectorRun_eq`: the counted run agrees with the reference run.
* `Ye.homogeneousDensePredictorCorrectorRun_operations_le`: the work of the run.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private abbrev HSize (m n : Type*) := (m ⊕ Unit) ⊕ (n ⊕ Unit)

private theorem homogeneousSquareDimension_pos : 1 ≤ Fintype.card (HSize m n) :=
  Nat.one_le_of_lt Fintype.card_pos

/-- Count a homogeneous Newton direction using one nonsingular dense solve.
The preparation charge covers the diagonal, residual, and recovery of the
complementary slack coordinates. -/
noncomputable def homogeneousDenseNewtonDirection [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n)
    (q : HomogeneousSelfDualPoint m n) (γ μ : ℝ) :
    Option (HomogeneousSelfDualPoint m n) × ℕ :=
  let D := Fintype.card (HSize m n)
  let r (i : n ⊕ Unit) := γ * μ - hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i
  let rhs : HSize m n → ℝ := Sum.elim 0 (fun i ↦ r i / hsdAugmentedPrimal q i)
  let out := denseNonsingularSolve (homogeneousSelfDualNewtonMatrix P o q) rhs
  (out.1.map (homogeneousSelfDualDirectionFromSolution q r), out.2 + D ^ 2 + 12 * D)

private theorem homogeneousDenseNewtonDirection_spec [DecidableEq m] [DecidableEq n]
    {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q : HomogeneousSelfDualPoint m n} (hA : LinearIndependent ℝ P.A)
    (hg : o.gap ≠ 0) (hq : q ∈ homogeneousSelfDualInterior P o) (γ μ : ℝ) :
    ∃ d, (homogeneousDenseNewtonDirection P o q γ μ).1 = some d ∧
      homogeneousSelfDualNewtonSystem P o q γ μ d := by
  let r (i : n ⊕ Unit) := γ * μ - hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i
  let rhs : HSize m n → ℝ := Sum.elim 0 (fun i ↦ r i / hsdAugmentedPrimal q i)
  obtain ⟨z, hz, he⟩ := denseNonsingularSolve_correct
    (homogeneousSelfDualNewtonMatrix P o q) rhs (homogeneousSelfDualNewtonMatrix_injective hA hg hq)
  let d := homogeneousSelfDualDirectionFromSolution q r z
  obtain ⟨ha, hc⟩ := homogeneousSelfDualDirectionFromSolution_spec hq r z he
  refine ⟨d, ?_, ⟨ha, fun i ↦ hc (.inl i), hc (.inr ())⟩⟩
  unfold homogeneousDenseNewtonDirection
  dsimp only
  rw [show (denseNonsingularSolve (homogeneousSelfDualNewtonMatrix P o q) rhs).1 = some z from hz]
  rfl

/-- The counted direction agrees with any verified direction for the same
homogeneous Newton equations. -/
theorem homogeneousDenseNewtonDirection_eq [DecidableEq m] [DecidableEq n]
    {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q d : HomogeneousSelfDualPoint m n} {γ μ : ℝ}
    (hA : LinearIndependent ℝ P.A) (hg : o.gap ≠ 0)
    (hq : q ∈ homogeneousSelfDualInterior P o)
    (hd : homogeneousSelfDualNewtonSystem P o q γ μ d) :
    (homogeneousDenseNewtonDirection P o q γ μ).1 = some d := by
  obtain ⟨e, he, he'⟩ := homogeneousDenseNewtonDirection_spec hA hg hq γ μ
  rw [he, homogeneousSelfDualNewtonSystem_unique hA hg hq he' hd]

/-- Preparing and solving one homogeneous Newton system costs at most 31
cubic units in the augmented square dimension. -/
theorem homogeneousDenseNewtonDirection_operations_le [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n)
    (q : HomogeneousSelfDualPoint m n) (γ μ : ℝ) :
    (homogeneousDenseNewtonDirection P o q γ μ).2 ≤ 31 * (Fintype.card (HSize m n)) ^ 3 := by
  let D := Fintype.card (HSize m n)
  have hD : 1 ≤ D := homogeneousSquareDimension_pos
  have hD₂ : D ^ 2 ≤ D ^ 3 := by nlinarith only [Nat.mul_le_mul_left (D ^ 2) hD]
  have hD₁ : D ≤ D ^ 2 := by nlinarith only [Nat.mul_le_mul_left D hD]
  let r (i : n ⊕ Unit) := γ * μ - hsdAugmentedPrimal q i * homogeneousSelfDualSkewSlack q i
  let rhs : HSize m n → ℝ := Sum.elim 0 (fun i ↦ r i / hsdAugmentedPrimal q i)
  have h := denseNonsingularSolve_operations_le (homogeneousSelfDualNewtonMatrix P o q) rhs
  change (denseNonsingularSolve (homogeneousSelfDualNewtonMatrix P o q) rhs).2 +
    D ^ 2 + 12 * D ≤ _
  change _ ≤ 18 * D ^ 3 at h
  change _ ≤ 31 * D ^ 3
  linarith only [h, hD₂, hD₁]

/-- Two counted Newton solves and their affine updates implement a full
predictor–corrector iteration with the uniform predictor fraction. -/
noncomputable def homogeneousDensePredictorCorrectorStep [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n)
    (q : HomogeneousSelfDualPoint m n) : Option (HomogeneousSelfDualPoint m n) × ℕ :=
  let D := Fintype.card (HSize m n)
  let α := predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))
  let pred := homogeneousDenseNewtonDirection P o q 0 (homogeneousSelfDualMean q)
  match pred.1 with
  | none => (none, pred.2 + 32 * D)
  | some d =>
    let p := homogeneousSelfDualRay q d α
    let corr := homogeneousDenseNewtonDirection P o p 1 (homogeneousSelfDualMean p)
    (corr.1.map (fun e ↦ homogeneousSelfDualRay p e 1), pred.2 + corr.2 + 32 * D)

/-- The counted step computes the unique point specified by the homogeneous
predictor–corrector transition. -/
theorem homogeneousDensePredictorCorrectorStep_eq [DecidableEq m] [DecidableEq n]
    {P : LinearProgram m n} {o : HomogeneousSelfDualOffsets m n}
    {q qNext : HomogeneousSelfDualPoint m n} (hA : LinearIndependent ℝ P.A) (hg : o.gap ≠ 0)
    (hq : q ∈ homogeneousCentralNeighborhood P o (1 / 4))
    (hs : IsHomogeneousFixedPredictorCorrectorStep P o q qNext) :
    (homogeneousDensePredictorCorrectorStep P o q).1 = some qNext := by
  obtain ⟨d, hd, hp, e, he, rfl⟩ := hs
  unfold homogeneousDensePredictorCorrectorStep
  dsimp only
  rw [homogeneousDenseNewtonDirection_eq hA hg hq.1 hd]
  dsimp only
  rw [homogeneousDenseNewtonDirection_eq hA hg hp.1 he]
  rfl

/-- The dense step cost includes computing the gap means, the uniform
fraction, and the two ray evaluations. -/
theorem homogeneousDensePredictorCorrectorStep_operations_le [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (o : HomogeneousSelfDualOffsets m n)
    (q : HomogeneousSelfDualPoint m n) :
    (homogeneousDensePredictorCorrectorStep P o q).2 ≤ 94 * (Fintype.card (HSize m n)) ^ 3 := by
  let D := Fintype.card (HSize m n)
  have hD : 1 ≤ D := homogeneousSquareDimension_pos
  have hD' : D ≤ D ^ 3 := by
    have h₁ := Nat.mul_le_mul_left D hD
    have h₂ := Nat.mul_le_mul_left (D ^ 2) hD
    nlinarith only [h₁, h₂]
  have hp := homogeneousDenseNewtonDirection_operations_le P o q 0 (homogeneousSelfDualMean q)
  unfold homogeneousDensePredictorCorrectorStep
  dsimp only
  split
  · linarith only [hp, hD']
  · rename_i d hd
    let p := homogeneousSelfDualRay q d (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)))
    have hc := homogeneousDenseNewtonDirection_operations_le P o p 1 (homogeneousSelfDualMean p)
    change (homogeneousDenseNewtonDirection P o q 0 (homogeneousSelfDualMean q)).2 +
      (homogeneousDenseNewtonDirection P o p 1 (homogeneousSelfDualMean p)).2 + 32 * D ≤ _
    linarith only [hp, hc, hD']

/-- Iterate the counted dense step from the constant homogeneous start and
accumulate the arithmetic charge. -/
noncomputable def homogeneousDensePredictorCorrectorRun [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) : ℕ → Option (HomogeneousSelfDualPoint m n) × ℕ
  | 0 => (some (homogeneousSelfDualUnitStart m n), 0)
  | k + 1 =>
    let prev := homogeneousDensePredictorCorrectorRun P k
    match prev.1 with
    | none => prev
    | some q =>
      let step := homogeneousDensePredictorCorrectorStep P (homogeneousSelfDualOffsets P 1 0 1) q
      (step.1, prev.2 + step.2)

/-- The counted dense run agrees with the verified fixed-fraction iterates. -/
theorem homogeneousDensePredictorCorrectorRun_eq [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) (k : ℕ) :
    (homogeneousDensePredictorCorrectorRun P k).1 =
      some (homogeneousFixedPredictorCorrectorRun P hA k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [homogeneousDensePredictorCorrectorRun, ih]
    have hg : (homogeneousSelfDualOffsets P 1 0 1).gap ≠ 0 := by
      rw [homogeneousSelfDualOffsets_unitStart]
      positivity
    exact homogeneousDensePredictorCorrectorStep_eq hA hg
      (homogeneousFixedPredictorCorrectorRun P hA k).property
      (homogeneousFixedPredictorCorrectorRun_step P hA k)

/-- The run charges every dense Newton iteration, including the last one. -/
theorem homogeneousDensePredictorCorrectorRun_operations_le [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (k : ℕ) :
    (homogeneousDensePredictorCorrectorRun P k).2 ≤ 94 * (Fintype.card (HSize m n)) ^ 3 * k := by
  induction k with
  | zero => simp [homogeneousDensePredictorCorrectorRun]
  | succ k ih =>
    rw [homogeneousDensePredictorCorrectorRun, Nat.mul_succ]
    dsimp only
    split
    · exact ih.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add ih (homogeneousDensePredictorCorrectorStep_operations_le _ _ _)

/-- Full row rank bounds the augmented square dimension by twice the
number of positive primal coordinates. -/
theorem homogeneousDensePredictorCorrectorRun_operations_le_primal [DecidableEq m] [DecidableEq n]
    (P : LinearProgram m n) (hA : LinearIndependent ℝ P.A) (k : ℕ) :
    (homogeneousDensePredictorCorrectorRun P k).2 ≤ 752 * (Fintype.card n + 1) ^ 3 * k := by
  have hrow : Fintype.card m ≤ Fintype.card n := by
    simpa [Module.finrank_pi_fintype] using hA.fintype_card_le_finrank
  have hD : Fintype.card (HSize m n) ≤ 2 * (Fintype.card n + 1) := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine (homogeneousDensePredictorCorrectorRun_operations_le P k).trans ?_
  calc
    _ ≤ 94 * (2 * (Fintype.card n + 1)) ^ 3 * k := by gcongr
    _ = _ := by ring

end Ye
