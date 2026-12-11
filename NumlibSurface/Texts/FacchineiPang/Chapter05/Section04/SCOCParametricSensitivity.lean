/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Continuous
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCParametricBranch
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section04.SCOCParametricDerivative

/-!
# Solution and sensitivity of a convex parametric VI under SCOC
-/

open Constrained Filter InnerProductSpace Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)
local notation "Q" => E × P
local notation "V" => EuclideanSpace ℝ (Fin (n + m))
local notation "K" => parametricInequalityFeasible

/-- **Theorem 5.4.12** of [facchinei2003finite] with joint CRCQ and locally
twice continuously differentiable constraints. The frozen VI is strongly
stable, the moving VI has a locally unique piecewise C¹ solution
branch, and its right directional derivative is the unique solution of the
AVI of each extreme optimal directional multiplier. -/
theorem theorem_5_4_12_of_joint_crcq_scoc
    {g : Fin k → Q → ℝ} {F : Q → E} {x : E} {p₀ : P}
    (hcv : ∀ p j, ConvexOn ℝ univ (fun y => g j (y, p)))
    (hFc : Continuous (fun y => F (y, p₀))) (hF : ContDiffAt ℝ 1 F (x, p₀))
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0 (K g p₀) x)
    (hM : IsMFCQPoint (fun (i : Fin 0) (_ : E) => i.elim0) (fun i y => g i (y, p₀)) x)
    (hC : IsJointInequalityCRCQPoint g (x, p₀)) (hS : definition_5_4_11 g F x p₀) :
    IsVIStronglyStableSolution (K g p₀) (fun y => F (y, p₀)) x ∧
    ∃ (u : P → E) (W : Set P) (k' : ℕ) (B : Fin k' → P → E),
      IsOpen W ∧ p₀ ∈ W ∧ u p₀ = x ∧ IsPiecewiseC1WithOn u B W ∧
      (∀ᶠ p in 𝓝 p₀, IsVariationalInequalitySolution (fun y => F (y, p)) 0 0 (K g p) (u p)) ∧
      (∀ᶠ q : Q in 𝓝 (x, p₀),
        IsVariationalInequalitySolution (fun y => F (y, q.2)) 0 0 (K g q.2) q.1 ↔ q.1 = u q.2) ∧
      HasBouligandDerivativeAt u (bouligandDerivative u p₀) p₀ ∧
      ∀ dp : P,
        let I := {i | g i (x, p₀) = 0}
        let a := fun i => partialGradient (g i) (x, p₀)
        let b := fun i => fderiv ℝ (g i) (x, p₀) (0, dp)
        ∀ μ ∈ directionalCriticalMultipliers I a b (F (x, p₀)),
          μ ∈ extremePoints ℝ (inequalityMultiplierSet I a (F (x, p₀))) → ∀ y,
            IsVariationalInequalitySolution (fun z =>
              fderiv ℝ (fun q => F q + ∑ i, μ i • partialGradient (g i) q) (x, p₀) (z, dp))
              0 0 (directionalCriticalPrimalSet I a b (F (x, p₀))) y ↔
                y = bouligandDerivative u p₀ dp := by
  have hcs (p : P) (i : Fin k) : Continuous (fun y => g i (y, p)) :=
    (hcv p i).locallyLipschitz.continuous
  obtain ⟨hs, u, W, k', B, hW, hpW, hu₀, huPC, hbranch, huniq⟩ :=
    theorem_5_4_12_parametric_branch_of_joint_crcq_scoc
      (BrouwerDegree.finiteDimensional E) (BrouwerDegree.finiteDimensional V)
      hcs hcv hFc hF hg hx hM hC hS
  have hB := (huPC.hasBouligandDerivativeAt
    (J := fun i q => fderiv ℝ (B i) q) hW hpW fun i =>
      ((huPC.2 i p₀ hpW).contDiffAt (hW.mem_nhds hpW)).differentiableAt_one.hasFDerivAt).1
  have hd : ∃ d : E, ∀ i, g i (x, p₀) = 0 → ⟪partialGradient (g i) (x, p₀), d⟫ < 0 := by
    obtain ⟨_, _, d, _, hd⟩ := isMFCQPoint_iff_direction.mp hM
    exact ⟨d, fun i hi => by simpa only [partialGradient, inner_gradient_left] using hd i hi⟩
  refine ⟨hs, u, W, k', B, hW, hpW, hu₀, huPC, hbranch, huniq, hB, fun dp => ?_⟩
  have hu := theorem_5_4_12_parametric_derivative_of_joint_crcq_scoc
    (hu₀.symm ▸ hF) (fun i => hu₀.symm ▸ hg i) (hu₀.symm ▸ hd) (hu₀.symm ▸ hC)
    (hu₀.symm ▸ hS) (hB.2 dp) hbranch
  rwa [hu₀] at hu

end FacchineiPang.Chapter05
