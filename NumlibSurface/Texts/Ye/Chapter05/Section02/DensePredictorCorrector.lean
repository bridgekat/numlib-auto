/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section02.DenseNewtonDirection
import NumlibSurface.Texts.Ye.Chapter05.Section02.ExactPredictorRay

/-!
# Ye, Section 5.2.2: Counted predictor–corrector steps of Algorithm 4.5

A counted implementation of one step of the predictor–corrector algorithm (Algorithm 4.5 of
[ye1997interior]), for the operation count of Theorem 5.4. Arithmetic, scalar comparisons and square
roots count as unit operations. The two Newton directions are computed once each, and the predictor
step is found from the two exact roots of a quadratic. Each step costs at most $260n^3$ operations
and returns the reference iterate.
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private def lpDensePredictorRayPoint (p : (n → ℝ) × ((m → ℝ) × (n → ℝ)))
    (d : PrimalDualAnalyticNewtonDirections m n) (θ : ℝ) :
    (n → ℝ) × ((m → ℝ) × (n → ℝ)) :=
  (p.1 + θ • d.primal, p.2.1 + θ • d.multiplier, p.2.2 + θ • d.slack)

/-- Perform the exact greatest capped predictor and the full corrector using dense solves.
The returned cost includes status checks, scalar search and both affine updates. -/
noncomputable def lpDensePredictorCorrectorStep (A : Matrix m n ℝ) (ε : ℝ)
    (p : (n → ℝ) × ((m → ℝ) × (n → ℝ))) :
    Option ((n → ℝ) × ((m → ℝ) × (n → ℝ))) × ℕ :=
  let M := Fintype.card m
  let N := Fintype.card n
  let g := p.1 ⬝ᵥ p.2.2
  let check := 2 * N + 1
  if g ≤ ε then (some p, check) else
    let predictor := lpDenseSymmetricNewtonDirection A p.1 p.2.2 0
    match predictor.1 with
    | none => (none, check + predictor.2)
    | some d =>
      let θ := lpExactPredictorParameter p.1 p.2.2 d (1 - ε / g)
      let u := lpDensePredictorRayPoint p d θ
      let corrector := lpDenseSymmetricNewtonDirection A u.1 u.2.2
        (pathFollowingMean u.1 u.2.2)
      (corrector.1.map (fun e ↦ lpDensePredictorRayPoint u e 1),
        check + predictor.2 + corrector.2 + (100 * N + 10 * M + 64))

/-- The dense code returns the same state coordinates as Algorithm 4.5. -/
theorem lpDensePredictorCorrectorStep_eq [Nonempty n] [DecidableEq m] [DecidableEq n]
    {P : LinearProgram m n} (hA : LinearIndependent ℝ P.A) {ε : ℝ} (hε : 0 < ε)
    {q next : PrimalDualPotentialState P} (hq : q ∈ centralNeighborhoodTwo P (1 / 4))
    (h : IsPredictorCorrectorIteration P ε q next) :
    (lpDensePredictorCorrectorStep P.A ε (q.x, q.ys)).1 = some (next.x, next.ys) := by
  classical
  rcases h with ⟨hstop, hsame⟩ | ⟨hbefore, θ, hθ, p, _, hpx, hpy, hnx, hny⟩
  · subst next
    unfold lpDensePredictorCorrectorStep
    dsimp only
    rw [← q.gap_eq_dotProduct, ite_eq_left hstop]
  · have hpredictor := lpDenseSymmetricNewtonDirection_eq P.A hA q.x q.ys.2
      q.primalInterior.2 q.dualInterior.2 0
    change (lpDenseSymmetricNewtonDirection P.A q.x q.ys.2 0).1 =
      some (predictorCorrectorPredictor q) at hpredictor
    have hparameter :
        lpExactPredictorParameter q.x q.ys.2 (predictorCorrectorPredictor q) (1 - ε / q.gap) = θ :=
      (lpExactPredictorParameter_isGreatest q hA hq hε hbefore).unique hθ
    have hp : lpDensePredictorRayPoint (q.x, q.ys) (predictorCorrectorPredictor q) θ =
        (p.x, p.ys) := Prod.ext hpx.symm hpy.symm
    have hcorrector := lpDenseSymmetricNewtonDirection_eq P.A hA p.x p.ys.2
      p.primalInterior.2 p.dualInterior.2 (pathFollowingMean p.x p.ys.2)
    unfold lpDensePredictorCorrectorStep
    dsimp only
    rw [← q.gap_eq_dotProduct, ite_eq_right hbefore.not_ge, hpredictor]
    dsimp only
    rw [hparameter, hp, hcorrector]
    exact congrArg some (Prod.ext hnx.symm hny.symm)

/-- Each complete dense step, including the finished-state comparison,
costs at most 260 times the cube of the column dimension. -/
theorem lpDensePredictorCorrectorStep_operations_le (A : Matrix m n ℝ) (ε : ℝ)
    (p : (n → ℝ) × ((m → ℝ) × (n → ℝ)))
    (hm : Fintype.card m ≤ Fintype.card n) (hn : 1 ≤ Fintype.card n) :
    (lpDensePredictorCorrectorStep A ε p).2 ≤ 260 * (Fintype.card n) ^ 3 := by
  let M := Fintype.card m
  let N := Fintype.card n
  have h₁ : N ≤ N ^ 2 := by simpa only [pow_two, mul_one] using Nat.mul_le_mul_left N hn
  have h₂ : N ^ 2 ≤ N ^ 3 := by
    simpa only [pow_succ _ 2, mul_one] using Nat.mul_le_mul_left (N ^ 2) hn
  have h₃ : 1 ≤ N ^ 3 := hn.trans (h₁.trans h₂)
  have h₄ : M ≤ N ^ 3 := hm.trans (h₁.trans h₂)
  have hp := lpDenseSymmetricNewtonDirection_operations_le A p.1 p.2.2 0 hm hn
  unfold lpDensePredictorCorrectorStep
  dsimp only
  split
  · linarith only [h₁, h₂, h₃]
  · split
    · linarith only [hp, h₁, h₂, h₃]
    · let u := lpDensePredictorRayPoint p ‹PrimalDualAnalyticNewtonDirections m n›
        (lpExactPredictorParameter p.1 p.2.2 ‹PrimalDualAnalyticNewtonDirections m n›
          (1 - ε / (p.1 ⬝ᵥ p.2.2)))
      have hc := lpDenseSymmetricNewtonDirection_operations_le A u.1 u.2.2
        (pathFollowingMean u.1 u.2.2) hm hn
      change 2 * N + 1 + (lpDenseSymmetricNewtonDirection A p.1 p.2.2 0).2 +
        (lpDenseSymmetricNewtonDirection A u.1 u.2.2 (pathFollowingMean u.1 u.2.2)).2 +
        (100 * N + 10 * M + 64) ≤ 260 * N ^ 3
      linarith only [hp, hc, h₁, h₂, h₃, h₄]

end Ye
