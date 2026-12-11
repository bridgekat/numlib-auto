/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.PerturbedInversion
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section01.ClarkeStability

/-!
# Strong stability from nonsingular KKT generalized Jacobians
-/

open Complementarity.KKT Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)

/-- **Corollary 10.1.6** of [facchinei2003finite], sufficiency. Nonsingular
Fischer–Burmeister Clarke Jacobians imply strong stability of the KKT
triple as a mixed complementarity solution. -/
theorem corollary_10_1_6_of_clarke_isUnit (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) (z : X)
    (hz : fischerBurmeisterResidual F h g z = 0)
    (hc : ∀ A ∈ clarkeJacobianWithin (fischerBurmeisterResidual F h g) univ z, IsUnit A) :
    IsVIStronglyStableSolution mixedComplementarityOrthant
      (mixedComplementarityField (freeField F h g) (slackField g)) z := by
  have hu := (theorem_10_1_5 hF hh hg z hz).2.mpr hc
  exact isVIStronglyStableSolution_of_fischerBurmeisterModels_isUnit
    (contDiff_freeField hF hh hg) (contDiff_slackField fun i => (hg i).of_le (by norm_num))
    z hz hu

end FacchineiPang.Chapter10
