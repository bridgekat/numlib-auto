/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ImplicitLagrangianRegularity
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section03.ImplicitLagrangian

/-!
# Regularity of stationary points of the NCP implicit Lagrangian
-/

open Complementarity Complementarity.ImplicitLagrangian

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 10.3.12** of [facchinei2003finite]. At a stationary point
of the implicit Lagrangian, the sign-translated system (10.3.18) is
consistent exactly when the point solves the NCP. -/
theorem theorem_10_3_12 {a b : ℝ} (ha : 0 < a) (hab : a < b) {F : E → E}
    (hF : ContDiff ℝ 1 F) {x : E} (hx : gradient (merit a b F) x = 0) :
    HasSignedBlockWitness a b F x ↔ IsNonlinearSolution F x :=
  (isSolution_iff_hasSignedBlockWitness ha hab (hF.differentiable one_ne_zero x) hx).symm

/-- **Theorem 10.3.15** of [facchinei2003finite]. The regularity test with
the pairing `⟪z, JF(x) y⟫` characterizes stationary NCP solutions.
An S matrix on the signed nonzero dual-partial coordinates suffices.
The gradient uses the adjoint Jacobian, giving the stated pairing in
(10.3.22) and correcting its orientation in the source proof. -/
theorem theorem_10_3_15 {a b : ℝ} (ha : 0 < a) (hab : a < b) {F : E → E}
    (hF : ContDiff ℝ 1 F) {x : E} (hx : gradient (merit a b F) x = 0) :
    let D := fderiv ℝ F x
    let v := dualGradient a b F x
    (IsNonlinearSolution F x ↔ IsRegular D v) ∧ (SignedPrincipalIsS D v → merit a b F x = 0) := by
  have hr := isSolution_iff_isRegular ha hab (hF.differentiable one_ne_zero x) hx
  exact ⟨hr, fun hs => (merit_eq_zero_iff_isSolution ha hab).mpr
    (hr.mpr (isRegular_of_signedPrincipalIsS hs))⟩

end FacchineiPang.Chapter10
