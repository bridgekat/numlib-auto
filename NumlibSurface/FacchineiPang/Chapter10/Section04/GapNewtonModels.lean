/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewton

/-!
# First-order Newton models for the regularized and D-gap gradients
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter10

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The first-order gradient estimates in **Proposition 10.4.4** of
[facchinei2003finite]. The coefficient of the displacement in the
regularized gap gradient is the weight c, correcting the printed reciprocal.
The regularized model follows from the projector model and the D-gap model
is the difference of the two regularized models. -/
theorem proposition_10_4_4_first_order {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (hF : ContDiff ℝ 1 F) {x : E}
    (hx : IsVariationalInequalitySolution F 0 0 (inequalityFeasible g) x)
    (hCRCQ : IsInequalityCRCQPoint g x) :
    (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∀ᶠ y in 𝓝 x, ∀ M ∈ DGap.regularizedGradientNewtonModels hg hcv F c y,
        let V := RegularizedGap.value (inequalityFeasible g) (c • LinearMap.id) F
        ‖gradient V y + M (x - y) - gradient V x‖ ≤ ε * ‖y - x‖) ∧
    (∀ a b : ℝ, 0 < a → a < b → ∀ ε > (0 : ℝ),
      ∀ᶠ y in 𝓝 x, ∀ M ∈ DGap.gradientNewtonModels hg hcv F a b y,
        let V := DGap.value (inequalityFeasible g) LinearMap.id F a b
        ‖gradient V y + M (x - y) - gradient V x‖ ≤ ε * ‖y - x‖) :=
  ⟨fun _ hc _ hε =>
    DGap.regularizedGradientNewtonModels_eventually_first_order hg hcv hF hc hx hCRCQ hε,
    fun _ _ ha hab _ hε => DGap.gradientNewtonModels_eventually_first_order
      hg hcv hF ha hab hx hCRCQ hε⟩

end FacchineiPang.Chapter10
