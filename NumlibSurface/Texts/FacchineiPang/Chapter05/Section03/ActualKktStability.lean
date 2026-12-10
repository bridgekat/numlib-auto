/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.LocalExtendedStability
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.StationarityJacobian

/-!
# Strong stability of an original KKT system
-/

open Complementarity Complementarity.KKT Constrained Matrix

namespace FacchineiPang.Chapter05

variable {n e m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The sufficient condition of **Corollary 5.3.23** of [facchinei2003finite].
For a triple satisfying the original KKT equations, LICQ and positivity of
the Lagrangian derivative on the nullspace of the equality and positive
multiplier constraints yield strong stability of the KKT solution. -/
theorem corollary_5_3_23_nullspace_condition_implies_stronglyStableKKT
    {F : E → E} {h : Fin e → E → ℝ} {g : Fin m → E → ℝ} {x : E}
    {μ : Fin e → ℝ} {l : Fin m → ℝ} (hz : IsVIKKTPoint F h g x μ l)
    (hF : ContDiffAt ℝ 1 F x) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) x) (hLICQ : IsLICQPoint h g x)
    (hQ : let B := gradientRows h x
      let C := gradientRows g x
      let Q := Matrix.toEuclideanLin.symm
        (fderiv ℝ (fun y => vectorLagrangian F h g y μ l) x).toLinearMap
      ∀ v, constraintRows B C (positive (fun i => g i x) l) *ᵥ v = 0 →
        v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)) :
    IsVIStronglyStableSolution mixedComplementarityOrthant
      (mixedComplementarityField (freeField F h g) (slackField g)) (pack x μ l) := by
  obtain ⟨hG, hH⟩ := contDiffAt_fields_pack μ l hF hh hg
  apply isVIStronglyStableSolution_of_hasExtendedStrongStabilityAt hG hH
    ((fischerBurmeisterResidual_pack_eq_zero_iff F h g x μ l).mpr hz)
  rw [hasExtendedStrongStabilityAt, mixedFieldJacobian_pack μ l hF hh hg]
  have hs : (fun i : Fin m => -(slackField g (pack x μ l)) i) = fun i => g i x :=
    funext fun i => neg_neg (g i x)
  rw [hs]
  exact extendedStrongStability_of_nullspace_positive
    ((linearIndependent_constraintRows_iff_isLICQPoint hz).mpr hLICQ) hQ

end FacchineiPang.Chapter05
