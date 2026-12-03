/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.FischerBurmeister

/-!
# The Fischer–Burmeister KKT residual and its linear derivative family
-/

open Complementarity.KKT Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Proposition 10.1.1** of [facchinei2003finite], Clarke containment.
The free rows differentiate the Lagrangian and the negated equalities.
Each remaining row uses its own pair of Fischer–Burmeister coefficients. -/
theorem proposition_10_1_1_clarke (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X) :
    clarkeJacobianWithin (fischerBurmeisterResidual F h g) univ z ⊆
      fischerBurmeisterModels (freeField F h g) (slackField g) z :=
  clarkeJacobianWithin_subset_fischerBurmeisterModels (contDiff_freeField hF hh hg)
    (contDiff_slackField fun i => (hg i).of_le (by norm_num)) (mem_univ z)

/-- **Proposition 10.1.1** of [facchinei2003finite], first-order approximation.
The full shifted-disk row family is a linear Newton approximation of the
original Fischer–Burmeister KKT residual. -/
theorem proposition_10_1_1_linear (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X) :
    Newton.IsLinearApproximationAt (fischerBurmeisterResidual F h g)
      (fischerBurmeisterModels (freeField F h g) (slackField g)) z :=
  isLinearApproximationAt_fischerBurmeisterModels (contDiff_freeField hF hh hg)
    (contDiff_slackField fun i => (hg i).of_le (by norm_num)) z

end FacchineiPang.Chapter10
