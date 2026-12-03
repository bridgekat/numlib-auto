/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.DirectionRates
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 8.3. Superlinear directions and full steps
-/

open Filter Set Topology Newton

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 8.3.14** of [facchinei2003finite]. The two rate conditions
and eventual unit steps determine each other in pairs. The iterates are
distinct from the limit so the stated ratios are defined. -/
theorem proposition_8_3_14 {x d : ℕ → E} {a : E} {τ : ℕ → ℝ} {ρ : ℝ}
    (_hx : Tendsto x atTop (𝓝 a)) (hne : ∀ k, x k ≠ a) (_hd : ∀ k, d k ≠ 0)
    (hnext : ∀ k, x (k + 1) = x k + τ k • d k)
    (hτ : ∀ k, τ k ∈ Ioc (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hsteps : ∀ k, τ k = 1 ∨ τ k ≤ ρ) :
    ((∀ᶠ k in atTop, τ k = 1) → (SuperlinearDirections x d a ↔ ConvergesSuperlinearly x a)) ∧
      (SuperlinearDirections x d a → ConvergesSuperlinearly x a → ∀ᶠ k in atTop, τ k = 1) :=
  superlinearDirections_fullStep_convergence hne hnext hτ hρ.2 hsteps

end FacchineiPang.Chapter08
