/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.MinJacobian

/-!
# The limiting Jacobian of the minimum reformulation
-/

open Complementarity.KKT Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Proposition 10.1.16** of [facchinei2003finite]. The limiting Jacobian
of the minimum KKT reformulation has the ordinary free rows and an
independent choice of slack or multiplier row at the tied coordinates. -/
theorem proposition_10_1_16 (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X) :
    limitingJacobianWithin (mixedMinResidual (freeField F h g) (slackField g)) univ z =
      mixedMinJacobianModels (freeField F h g) (slackField g) z :=
  limitingJacobianWithin_mixedMinResidual_eq_models (contDiff_freeField hF hh hg)
    (contDiff_slackField fun i ↦ (hg i).of_le (by norm_num))
    (slackField_replaceMultipliers g) z

end FacchineiPang.Chapter10
