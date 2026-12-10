/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.RayJacobian
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.Differential

/-!
# The limiting Jacobian of the Fischer–Burmeister residual from a ray

Source: [facchinei2003finite], Volume II, §9.1.1.
-/

open Complementarity Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Remark 9.1.5. Any Clarke Jacobian gives the same merit gradient, and
nondegenerate coordinate pairs give a continuously differentiable residual
in a neighborhood of the point. -/
theorem remark_9_1_5 {F : E → E} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {x : E} (hx : x ∈ U) :
    (∀ H ∈ clarkeJacobianWithin (fischerBurmeisterResidual F) U x,
      ∀ H' ∈ clarkeJacobianWithin (fischerBurmeisterResidual F) U x,
        H.adjoint (fischerBurmeisterResidual F x) =
          H'.adjoint (fischerBurmeisterResidual F x)) ∧
    ((∀ i, (x i, F x i) ≠ (0 : ℝ × ℝ)) →
      ContDiffAt ℝ 1 (fischerBurmeisterResidual F) x) :=
  ⟨fun H hH H' hH' ↦ ((proposition_9_1_4_c hU hF).2 x hx H hH).symm.trans
      ((proposition_9_1_4_c hU hF).2 x hx H' hH'),
    contDiffAt_fischerBurmeisterResidual_of_nondegenerate
      ((hF x hx).contDiffAt (hU.mem_nhds hx))⟩

/-- Proposition 9.1.12. The displayed ray formula belongs to the B-subdifferential. -/
theorem proposition_9_1_12 {F : E → E} (hF : ContDiff ℝ 1 F) (x z : E)
    (hz : ∀ i, (x i, F x i) = (0 : ℝ × ℝ) → z i ≠ 0) :
    fischerBurmeisterRayJacobian F x z ∈
      limitingJacobianWithin (fischerBurmeisterResidual F) univ x :=
  fischerBurmeisterRayJacobian_mem_limitingJacobianWithin isOpen_univ (mem_univ x)
    hF.contDiffOn z hz

end FacchineiPang.Chapter09
