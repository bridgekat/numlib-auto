/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.MinQuasiRegular
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section01.MinJacobian

/-!
# Quasiregularity and nonsingularity of the minimum limiting Jacobian
-/

open Complementarity.KKT Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Definition 10.1.17** of [facchinei2003finite]. Quasiregularity means
nonsingularity of every reduced bordered Jacobian obtained by retaining the
strict slack rows and a subset of the tied rows. -/
def definition_10_1_17 (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : X) : Prop :=
  IsMinQuasiRegular (freeField F h g) (slackField g) z

/-- **Theorem 10.1.18** of [facchinei2003finite]. Quasiregularity at a triple
is equivalent to nonsingularity of every limiting minimum Jacobian there. -/
theorem theorem_10_1_18 (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X) :
    definition_10_1_17 F h g z ↔
      ∀ A ∈ limitingJacobianWithin (mixedMinResidual (freeField F h g) (slackField g)) univ z,
        IsUnit A := by
  rw [proposition_10_1_16 hF hh hg z]
  exact isMinQuasiRegular_iff_models_isUnit

end FacchineiPang.Chapter10
