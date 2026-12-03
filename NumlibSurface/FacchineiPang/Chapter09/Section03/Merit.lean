/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.General

/-!
# Squared merits of locally Lipschitz complementarity functions

Source: [facchinei2003finite], Volume II, §9.3.
-/

open Complementarity

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Proposition 9.3.2 with continuous differentiability away from the
scalar zero set. The printed hypothesis guarantees differentiability. -/
theorem proposition_9_3_2 {F : E → E} {ψ : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hψ : IsComplementarityFunction ψ ∧ LocallyLipschitz ψ)
    (h : ∀ p, ψ p ≠ 0 → ContDiffAt ℝ 1 ψ p) :
    ContDiff ℝ 1 (euclideanResidualMerit ψ F) ∧
      ∀ (x : E) (A : E →L[ℝ] E), IsClarkeResidualModel ψ F x A →
        gradient (euclideanResidualMerit ψ F) x = A.adjoint (euclideanResidual ψ F x) :=
  ⟨contDiff_euclideanResidualMerit hF hψ.2 h, fun x _ hA ↦
    gradient_euclideanResidualMerit_eq_adjoint_of_model
      (hF.differentiable one_ne_zero x) hψ.2 h hA⟩

/-- The printed condition of Proposition 9.3.2 suffices for
differentiability of the squared-residual merit. -/
theorem proposition_9_3_2_differentiable {F : E → E} {ψ : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hψ : IsComplementarityFunction ψ ∧ LocallyLipschitz ψ)
    (h : ∀ p, ¬ DifferentiableAt ℝ ψ p → ψ p = 0) :
    Differentiable ℝ (euclideanResidualMerit ψ F) :=
  differentiable_euclideanResidualMerit (hF.differentiable one_ne_zero) hψ.2
    (fun p hp ↦ by by_contra h'; exact hp (h p h'))

end FacchineiPang.Chapter09
