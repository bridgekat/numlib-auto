/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.SecondOrder
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section01.Clarke

/-!
# Second-order expansion for SC¹ functions
-/

open Filter Set Topology

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 7.4.10** of [facchinei2003finite]. The generalized Hessian
at the endpoint gives a second-order expansion for an SC¹ function, with
the gradient represented by the corresponding element of the dual space. -/
theorem proposition_7_4_10 {θ : E → ℝ} {x : E} {U : Set E}
    (h : IsSemismoothDifferentiableAt θ x) :
    ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ A ∈ clarkeJacobianWithin (fderiv ℝ θ) U y,
      ‖θ y - θ x - fderiv ℝ θ x (y - x) - (A (y - x) (y - x)) / 2‖ ≤ ε * ‖y - x‖ ^ 2 :=
  fun _ hε ↦ h.eventually_secondOrder_clarke_le hε

end FacchineiPang.Chapter07
