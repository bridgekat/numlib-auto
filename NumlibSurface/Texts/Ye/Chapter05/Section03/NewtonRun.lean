/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.NewtonRay

/-!
# Ye, Section 5.3.2: The homogeneous predictor–corrector run

The predictor–corrector algorithm of Section 5.3.2 of [ye1997interior] applied to (HSDP) from the
start (5.11). Each iteration takes a predictor step with the uniform fraction and a full corrector,
and multiplies $\theta$ by a fixed factor less than one.

## Main definitions

* §5.3.2, `Ye.IsHomogeneousFixedPredictorCorrectorStep`: one iteration.
* `Ye.homogeneousFixedPredictorCorrectorRun`: the run from the all-ones start.

## Main results

* `Ye.homogeneousFixedPredictorCorrectorRun_theta`: $\theta$ decreases geometrically along the run.

## Deviations from the source

* **Equation (5.16)** (correction). The largest predictor step in $\mathcal{N}(2\eta)$ need not
  exist; the predictor takes a uniform fraction. See `Ye.IsHomogeneousFixedPredictorCorrectorStep`
  and `Ye.homogeneousMaxPredictorStep_counterexample`.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **§5.3.2** of [ye1997interior], the predictor–corrector iteration for (HSDP). One
iteration uses a zero-target predictor with the safe uniform fraction, followed by a full
corrector at the resulting mean.

**Correction.** Equation (5.16) of the source takes the largest step $\bar\alpha$ for which
the predicted point lies in $\mathcal{N}(2\eta)$. This maximum need not exist, since the
neighborhood requires strict positivity:
`Ye.homogeneousMaxPredictorStep_counterexample` gives a predictor ray whose admissible steps
form $[0, 1)$. The predictor here takes the uniform fraction
`Ye.predictorCorrectorUniformStep`, which is always admissible. -/
def IsHomogeneousFixedPredictorCorrectorStep (P : LinearProgram m n)
    (o : HomogeneousSelfDualOffsets m n) (q qNext : HomogeneousSelfDualPoint m n) : Prop :=
  ∃ d, homogeneousSelfDualNewtonSystem P o q 0 (homogeneousSelfDualMean q) d ∧
    let p := homogeneousSelfDualRay q d (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)))
    p ∈ homogeneousCentralNeighborhood P o (1 / 2) ∧
      ∃ e, homogeneousSelfDualNewtonSystem P o p 1 (homogeneousSelfDualMean p) e ∧
        qNext = homogeneousSelfDualRay p e 1

/-- Solving the two Newton systems produces a new quarter-neighborhood point. -/
theorem exists_homogeneousFixedPredictorCorrectorStep {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q : HomogeneousSelfDualPoint m n}
    (hA : LinearIndependent ℝ P.A) (hg : o.gap ≠ 0)
    (hq : q ∈ homogeneousCentralNeighborhood P o (1 / 4)) :
    ∃ next : {q' // q' ∈ homogeneousCentralNeighborhood P o (1 / 4)},
      IsHomogeneousFixedPredictorCorrectorStep P o q next.1 := by
  obtain ⟨d, hd⟩ :=
    exists_homogeneousSelfDualNewtonDirection hA hg hq.1 0 (homogeneousSelfDualMean q)
  let θ := predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))
  let p := homogeneousSelfDualRay q d θ
  have hθ : θ ∈ Icc 0 θ := ⟨(homogeneousPredictorUniformStep_mem n).1.le, le_rfl⟩
  have hp : p ∈ homogeneousCentralNeighborhood P o (1 / 2) :=
    (homogeneousSelfDualPredictor_mem hq hd hθ).1
  obtain ⟨e, he⟩ :=
    exists_homogeneousSelfDualNewtonDirection hA hg hp.1 1 (homogeneousSelfDualMean p)
  have hnext := (homogeneousSelfDualCorrector_mem hp he).1
  exact ⟨⟨homogeneousSelfDualRay p e 1, hnext⟩, d, hd, hp, e, he, rfl⟩

/-- One fixed-fraction iteration contracts the mean by the announced factor. -/
theorem IsHomogeneousFixedPredictorCorrectorStep.mean_eq {P : LinearProgram m n}
    {o : HomogeneousSelfDualOffsets m n} {q qNext : HomogeneousSelfDualPoint m n}
    (h : IsHomogeneousFixedPredictorCorrectorStep P o q qNext)
    (hq : q ∈ homogeneousCentralNeighborhood P o (1 / 4)) :
    homogeneousSelfDualMean qNext =
      (1 - predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))) *
        homogeneousSelfDualMean q := by
  obtain ⟨d, hd, hp, e, he, rfl⟩ := h
  have hθ : predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit)) ∈
      Icc 0 (predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))) :=
    ⟨(homogeneousPredictorUniformStep_mem n).1.le, le_rfl⟩
  exact (homogeneousSelfDualCorrector_mem hp he).2.trans
    (homogeneousSelfDualPredictor_mem hq hd hθ).2

/-- The all-ones primal and slack start in (5.11). -/
def homogeneousSelfDualUnitStart (m n : Type*) : HomogeneousSelfDualPoint m n :=
  ⟨0, 1, 1, 1, 1, 1⟩

/-- The unit start has mean one and lies in every nonnegative-radius neighborhood. -/
theorem homogeneousSelfDualUnitStart_mem (P : LinearProgram m n) (η : ℝ) :
    homogeneousSelfDualUnitStart m n ∈
      homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) η := by
  let q := homogeneousSelfDualUnitStart m n
  have hq : q ∈ homogeneousSelfDualInterior P (homogeneousSelfDualOffsets P 1 0 1) :=
    homogeneousSelfDualStart_mem_interior P 1 0 1 (fun _ ↦ one_pos) (fun _ ↦ one_pos)
  have hq' : q ∈ homogeneousSelfDualLP P (homogeneousSelfDualOffsets P 1 0 1) :=
    ⟨hq.1, fun i ↦ (hq.2.1 i).le, hq.2.2.1.le, fun i ↦ (hq.2.2.2.1 i).le, hq.2.2.2.2.le⟩
  have hm : homogeneousSelfDualMean q = 1 := homogeneousSelfDualMean_eq_theta_of_unitStart hq'
  refine ⟨hq, ?_⟩
  change (∑ _i : n, (1 * 1 - homogeneousSelfDualMean q)^2) +
    (1 * 1 - homogeneousSelfDualMean q)^2 ≤ (η * homogeneousSelfDualMean q)^2
  rw [hm]
  simp [sq_nonneg]

private theorem homogeneousSelfDualUnitGap_ne_zero (P : LinearProgram m n) :
    (homogeneousSelfDualOffsets P 1 0 1).gap ≠ 0 := by
  rw [homogeneousSelfDualOffsets_unitStart]
  change (Fintype.card n : ℝ) + 1 ≠ 0
  positivity

/-- The homogeneous predictor–corrector trajectory using the uniform
predictor fraction and the all-ones initial point. -/
noncomputable def homogeneousFixedPredictorCorrectorRun (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (k : ℕ) :
    {q // q ∈ homogeneousCentralNeighborhood P (homogeneousSelfDualOffsets P 1 0 1) (1 / 4)} :=
  Nat.rec ⟨homogeneousSelfDualUnitStart m n, homogeneousSelfDualUnitStart_mem P _⟩
    (fun _ q ↦ Classical.choose (exists_homogeneousFixedPredictorCorrectorStep hA
      (homogeneousSelfDualUnitGap_ne_zero P) q.property)) k

/-- Each successor is computed by solving the homogeneous predictor and corrector systems. -/
theorem homogeneousFixedPredictorCorrectorRun_step (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (k : ℕ) :
    IsHomogeneousFixedPredictorCorrectorStep P (homogeneousSelfDualOffsets P 1 0 1)
      (homogeneousFixedPredictorCorrectorRun P hA k).1
      (homogeneousFixedPredictorCorrectorRun P hA (k + 1)).1 := by
  exact Classical.choose_spec (exists_homogeneousFixedPredictorCorrectorStep hA
    (homogeneousSelfDualUnitGap_ne_zero P) (homogeneousFixedPredictorCorrectorRun P hA k).property)

/-- The artificial coordinate on the homogeneous trajectory follows the
geometric contraction used in the termination analysis of §6.3. -/
theorem homogeneousFixedPredictorCorrectorRun_theta (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (k : ℕ) :
    (homogeneousFixedPredictorCorrectorRun P hA k).1.theta =
      (1 - predictorCorrectorUniformStep (Fintype.card (n ⊕ Unit))) ^ k := by
  let q (k : ℕ) := (homogeneousFixedPredictorCorrectorRun P hA k).1
  have hm (k : ℕ) : homogeneousSelfDualMean (q k) = (q k).theta := by
    have hi := (homogeneousFixedPredictorCorrectorRun P hA k).property.1
    exact homogeneousSelfDualMean_eq_theta_of_unitStart
      ⟨hi.1, fun i ↦ (hi.2.1 i).le, hi.2.2.1.le, fun i ↦ (hi.2.2.2.1 i).le, hi.2.2.2.2.le⟩
  change (q k).theta = _
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := (homogeneousFixedPredictorCorrectorRun_step P hA k).mean_eq
      (homogeneousFixedPredictorCorrectorRun P hA k).property
    change homogeneousSelfDualMean (q (k + 1)) = _ * homogeneousSelfDualMean (q k) at hstep
    rw [hm, hm, ih, ← pow_succ'] at hstep
    exact hstep

end Ye
