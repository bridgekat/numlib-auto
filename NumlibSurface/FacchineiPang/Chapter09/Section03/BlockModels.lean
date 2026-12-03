/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.BlockModels

/-!
# Principal-block regularity in §9.3 of Facchinei and Pang

Source: [facchinei2003finite], Volume II, printed pp. 861–862 (PDF pp. 272–273).
-/

open Complementarity InnerProductSpace Numlib.Optimization Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- Theorem 9.3.4 with the scalar row signs made explicit. These signs
exclude the included Kanzow–Kleinmichel endpoint, which admits a counterexample. -/
theorem theorem_9_3_4_of_rowSigns {F : E → E} {x : E} {T : Pair → Set Row}
    (hsign : ∀ i J, J ∈ T (residualCoordinate F i x) →
      HasResidualRowSigns (residualCoordinate F i x) J)
    (hM : let α := Finset.univ.filter (fun i ↦ x i = 0 ∧ 0 < F x i)
          let β := Finset.univ.filter (fun i ↦ x i = 0 ∧ F x i = 0)
          let γ := Finset.univ.filter (fun i ↦ 0 < x i ∧ F x i = 0)
          (Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap).HasComplementarityBlockRegularity
            α β γ) :
    ∀ H ∈ residualNewtonModels T F x, IsUnit H :=
  fun _ hH ↦ isUnit_residualNewtonModel_of_blockRegularity hH hsign hM

/-- Theorem 9.3.5 under the scalar derivative signs used by its proof.
The included Kanzow–Kleinmichel endpoint violates these signs. -/
theorem theorem_9_3_5_of_rowSigns {F : E → E} {x : E} {ψ : Pair → ℝ}
    (hF : ContDiff ℝ 1 F) (hLip : LocallyLipschitz ψ) (hC : IsComplementarityFunction ψ)
    (hDiff : ∀ p, ψ p ≠ 0 → ContDiffAt ℝ 1 ψ p)
    (hSign : ∀ p, ψ p < 0 ↔ fischerBurmeister p.1 p.2 < 0)
    (hWeight : ∀ p J, ψ p ≠ 0 → J ∈ clarkeJacobianWithin ψ univ p → J (1, 0) < 0 ∧ J (0, 1) < 0)
    (hS : gradient (euclideanResidualMerit ψ F) x = 0) :
    IsNonlinearSolution F x ↔ IsFischerBurmeisterRegular F x :=
  isNonlinearSolution_iff_isFischerBurmeisterRegular_of_rowSigns
    (hF.differentiable one_ne_zero x) hLip hC hDiff hSign hWeight hS

end FacchineiPang.Chapter09
