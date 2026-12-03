/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Semismooth.DirectionalHessianCoercivity
import Numlib.Optimization.LineSearch.SemismoothArmijo
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 8.3. Full steps for SC¹ objectives
-/

open Filter Set Topology Newton

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The equivalent strong local minimality and directional Hessian
conditions in **Proposition 8.3.18(a,b)** of [facchinei2003finite]. -/
theorem proposition_8_3_18_ab {θ : E → ℝ} {a : E}
    (hθ : IsSemismoothDifferentiableAt θ a) (ha : fderiv ℝ θ a = 0) :
    (∃ c > (0 : ℝ), ∀ᶠ x in 𝓝 a, θ a + c * ‖x - a‖ ^ 2 ≤ θ x) ↔
      ∀ v : E, ‖v‖ = 1 → ∀ H ∈ directionalGeneralizedHessianWithin θ univ a v, 0 < H v v := by
  constructor
  · rintro ⟨c, hc, hg⟩ v _ H hH
    exact hc.trans_le (quadratic_growth_le_directionalGeneralizedHessian hθ ha hc hg hH)
  · exact hθ.eventually_quadraticGrowth ha

/-- **Proposition 8.3.18(b–d)** of [facchinei2003finite]. Strict positivity
of the directional generalized Hessians yields uniform quadratic descent,
which in turn gives eventual full Armijo steps. -/
theorem proposition_8_3_18 {θ : E → ℝ} {a : E} {x d : ℕ → E}
    (hθ : IsSemismoothDifferentiableAt θ a) (ha : fderiv ℝ θ a = 0)
    (hx : Tendsto x atTop (𝓝 a)) (hne : ∀ k, x k ≠ a) (hd : SuperlinearDirections x d a) :
    ((∀ v : E, ‖v‖ = 1 → ∀ H ∈ directionalGeneralizedHessianWithin θ univ a v, 0 < H v v) →
      ∃ ρ > (0 : ℝ), ∀ᶠ k in atTop, fderiv ℝ θ (x k) (d k) ≤ -ρ * ‖d k‖ ^ 2) ∧
      ((∃ ρ > (0 : ℝ), ∀ᶠ k in atTop, fderiv ℝ θ (x k) (d k) ≤ -ρ * ‖d k‖ ^ 2) →
        ∀ γ ∈ Ioo (0 : ℝ) (1 / 2), ∀ᶠ k in atTop,
          θ (x k + d k) ≤ θ (x k) + γ * fderiv ℝ θ (x k) (d k)) := by
  constructor
  · intro hp
    obtain ⟨c, hc, hg⟩ := (proposition_8_3_18_ab hθ ha).mpr hp
    exact hθ.exists_eventually_quadratic_descent ha hx hd hne hc hg
  · rintro ⟨ρ, hρ, hdec⟩ γ hγ
    exact hθ.eventually_full_armijo ha hx hd hne hρ hγ.2 hdec

end FacchineiPang.Chapter08
