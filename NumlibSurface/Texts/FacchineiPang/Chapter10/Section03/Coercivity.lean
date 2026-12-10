/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGapCoercivity
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section03.Residual

/-!
# Coercivity of D-gap merit functions
-/

open Filter Bornology Set

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 10.3.9** of [facchinei2003finite]. Power monotonicity or boundedness
of the feasible set gives coercivity of the scaled natural residual and the D-gap. -/
theorem proposition_10_3_9 {K : Set E} {F : E → E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : Continuous F)
    (h : (∃ ξ > (1 : ℝ), ∃ μ > (0 : ℝ), ∀ x z : E,
      μ * ‖x - z‖ ^ ξ ≤ inner ℝ (F x - F z) (x - z)) ∨ IsBounded K) :
    (∀ a > 0, Tendsto (DGap.residualNorm K F a) (cobounded E) atTop) ∧
      (∀ a b : ℝ, 0 < a → a < b →
        Tendsto (DGap.value K LinearMap.id F a b) (cobounded E) atTop) := by
  have hr (a : ℝ) (ha : 0 < a) : Tendsto (DGap.residualNorm K F a) (cobounded E) atTop := by
    rcases h with ⟨ξ, hξ, μ, hμ, hm⟩ | hb
    · exact DGap.tendsto_residualNorm_atTop_of_powerMonotone hne hcl hcv ha hF hξ hμ hm
    · exact DGap.tendsto_residualNorm_atTop_of_isBounded hne hcl hcv ha hb
  exact ⟨hr, fun a b ha hab => DGap.tendsto_value_atTop_of_residualNorm hne hcl hcv ha hab
    (hr b (ha.trans hab))⟩

end FacchineiPang.Chapter10
