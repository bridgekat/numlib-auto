/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.ProductCriticalCone

/-!
# Semicopositive stability for product polyhedra
-/

open ConvexAnalysis ProductVI

namespace FacchineiPang.Chapter05

variable {ι : Type*} [Fintype ι] {n : ι → ℕ}
local notation "V" => PiLp 2 (fun i : ι => EuclideanSpace ℝ (Fin (n i)))

/-- **Proposition 5.3.15** of [facchinei2003finite]. For the finite product
of polyhedra, semicopositivity of the critical Jacobian gives stability
exactly when the critical pair has trivial homogeneous kernel. -/
theorem proposition_5_3_15 (d : BrouwerDegree V)
    {K : ∀ i, Set (EuclideanSpace ℝ (Fin (n i)))} (hK : ∀ i, Polyhedral (K i))
    {F : V → V} {a : V} (hF : Continuous F) (hFd : ContDiffAt ℝ 1 F a)
    (ha : IsVariationalInequalitySolution F 0 0 (feasible K) a)
    (hA : IsSemicopositiveOn (fderiv ℝ F a).toLinearMap (criticalConeAt (feasible K) a (-F a))) :
    IsVIStableSolution (feasible K) F a ↔
      AffineVI.IsRZero (criticalConeAt (feasible K) a (-F a)) (fderiv ℝ F a).toLinearMap :=
  isVIStableSolution_iff_isRZero_of_isSemicopositiveOn d hK hF hFd ha hA

end FacchineiPang.Chapter05
