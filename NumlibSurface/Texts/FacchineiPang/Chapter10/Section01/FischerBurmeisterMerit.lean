/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.FischerBurmeisterMerit

/-!
# The gradient of the Fischer–Burmeister KKT merit
-/

open Complementarity.KKT Set

namespace FacchineiPang.Chapter10

variable {n e m : ℕ}
local notation "X" => EuclideanSpace ℝ ((Fin n ⊕ Fin e) ⊕ Fin m)

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : Fin e → EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Proposition 10.1.9** of [facchinei2003finite]. The merit is continuously
differentiable and its gradient is the adjoint of any Clarke Jacobian
of the residual applied to the residual value. -/
theorem proposition_10_1_9 (hF : ContDiff ℝ 1 F)
    (hh : ∀ j, ContDiff ℝ 2 (h j)) (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    ContDiff ℝ 1 (fischerBurmeisterMerit F h g) ∧
      ∀ (z : X) (H : X →L[ℝ] X),
        H ∈ clarkeJacobianWithin (fischerBurmeisterResidual F h g) univ z →
        gradient (fischerBurmeisterMerit F h g) z = H.adjoint (fischerBurmeisterResidual F h g z) :=
  ⟨contDiff_fischerBurmeisterMerit hF hh hg,
    fun _ _ ↦ gradient_fischerBurmeisterMerit_eq_adjoint_of_clarke hF hh hg⟩

end FacchineiPang.Chapter10
