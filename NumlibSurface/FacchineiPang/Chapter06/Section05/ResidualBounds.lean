/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.Calculus.FDeriv.Semismooth.Basic
import Numlib.Analysis.Variational.Equation.ClarkeResidualErrorBound

/-!
# Global bounds for a semismooth residual

Proposition 6.5.5 of [facchinei2003finite] extends an existing error bound
by a Clarke adjoint condition on the remaining region.
-/

open ErrorBound Metric Set

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 6.5.5** of [facchinei2003finite]. A lower bound on some
Clarke adjoint at each point of the region extends the error bound
from its complement to all of Euclidean space. -/
theorem proposition_6_5_5 {G : E → E} (hG : ∀ x, IsSemismoothAt G x)
    (hθ : ContDiff ℝ 1 (fun x ↦ ‖G x‖ ^ 2)) (hne : (G ⁻¹' {0}).Nonempty)
    {W : Set E} {c : ℝ} (hc : 0 < c)
    (hclarke : ∀ x ∈ W, G x ≠ 0 → ∃ A ∈ clarkeJacobianWithin G univ x,
      c * ‖G x‖ ≤ ‖A.adjoint (G x)‖)
    (houtside : ∀ x ∉ W, infDist x (G ⁻¹' {0}) ≤ c⁻¹ * ‖G x‖) :
    ∀ x, infDist x (G ⁻¹' {0}) ≤ c⁻¹ * ‖G x‖ :=
  infDist_zeroSet_le_inv_mul_norm_of_clarke
    (continuous_iff_continuousAt.mpr fun x ↦
      ((hG x).1.self_of_nhds).hasBouligandDerivativeAt.continuousAt)
    hθ hne hc hclarke houtside

end FacchineiPang.Chapter06
