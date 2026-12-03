/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.BorderedPositivity
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ClarkeStability
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.PerturbedInversion

/-!
# The KKT nullspace sufficient condition for strong stability
-/

open Complementarity Complementarity.KKT Matrix

namespace FacchineiPang.Chapter05

variable {n e m : ℕ}
local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)
local notation "U" => EuclideanSpace ℝ (Fin n ⊕ Fin e)
local notation "V" => EuclideanSpace ℝ (Fin m)

/-- The sufficient condition of **Corollary 5.3.23** of [facchinei2003finite].
The mixed field's derivative is supplied in bordered form, with Lagrangian
Jacobian Q and equality and inequality gradient blocks B and C. -/
theorem corollary_5_3_23_of_borderedJacobian {G : X → U} {H : X → V} {z : X}
    {Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin e) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hz : mixedFischerBurmeisterResidual G H z = 0)
    (hJac : mixedFieldJacobian G H z = saddleMatrix Q B C)
    (hInd : let g (i : Fin m) := -H z i
      let l (i : Fin m) := z (Sum.inr i)
      LinearIndependent ℝ (constraintRows B C (positive g l ∪ biactive g l)).row)
    (hQ : let g (i : Fin m) := -H z i
      let l (i : Fin m) := z (Sum.inr i)
      ∀ v, constraintRows B C (positive g l) *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)) :
    IsVIStronglyStableSolution mixedComplementarityOrthant (mixedComplementarityField G H) z := by
  let g (i : Fin m) := -H z i
  let l (i : Fin m) := z (Sum.inr i)
  have hESS : hasExtendedStrongStabilityAt G H z := by
    change HasExtendedStrongStability (mixedFieldJacobian G H z) (positive g l) (biactive g l) _
    rw [hJac]
    exact extendedStrongStability_of_nullspace_positive hInd hQ
  exact isVIStronglyStableSolution_of_fischerBurmeisterModels_isUnit hG hH z hz
    (fun _ hA => isUnit_model_of_extendedStrongStabilityAt hESS hA)

end FacchineiPang.Chapter05
