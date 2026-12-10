/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGapErrorBound
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section03.Residual

/-!
# The D-gap error bound at a semistable solution
-/

open Filter Metric Set
open scoped Topology NNReal

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 10.3.10** of [facchinei2003finite]. At a semistable solution a local
Lipschitz condition gives the square-root D-gap bound. Continuity is explicit for the
semistability theorem used in the proof. For Hessian positivity the D-gap is assumed
SC¹ at the solution, as required by Proposition 8.3.18 of the source. -/
theorem proposition_10_3_10 {K : Set E} {F : E → E} {x₀ : E}
    (hcl : IsClosed K) (hcv : Convex ℝ K) (hF : Continuous F) (hx : IsVISemistableSolution K F x₀)
    {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} (hL : LipschitzOnWith L F (ball x₀ δ))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let θ := DGap.value K LinearMap.id F a b
    (∃ η > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ‖x - x₀‖ ≤ η * Real.sqrt (θ x)) ∧
      (IsSemismoothDifferentiableAt θ x₀ → ∀ d : E, d ≠ 0 →
        ∀ H ∈ directionalGeneralizedHessianWithin θ univ x₀ (‖d‖⁻¹ • d), 0 < H d d) :=
  ⟨DGap.eventually_norm_sub_le_mul_sqrt_value_of_semistable hcl hcv hF ha hab hx hδ hL,
    fun hS _ hd _ hH => DGap.positive_directionalGeneralizedHessian_of_semistable
      hcl hcv hF ha hab hx hδ hL hS hd hH⟩

end FacchineiPang.Chapter10
