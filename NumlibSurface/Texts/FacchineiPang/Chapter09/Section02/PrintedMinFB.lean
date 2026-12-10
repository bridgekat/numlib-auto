/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Optimization.LineSearch.Dini

/-!
# The min–Fischer–Burmeister line search
-/

open LineSearch

namespace FacchineiPang.Chapter09

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Step 3 of Algorithm 9.2.3. First try an exact min-residual
Newton direction. Accept the full step on sufficient Fischer–Burmeister
residual decrease, and otherwise apply the descent safeguard. -/
def IsMinFBLineSearchTrial (Rmin Rfb : E → E) (θ : E → ℝ)
    (ρ p γ : ℝ) (x : E) (H : E →L[ℝ] E) (d : E) (full : Prop) : Prop :=
  let newton (v : E) := Rmin x + H v = 0
  let passes (v : E) := ‖Rfb (x + v)‖ ≤ γ * ‖Rfb x‖
  let descent (v : E) := fderiv ℝ θ x v ≤ -ρ * ‖v‖ ^ p
  (full ∧ newton d ∧ passes d) ∨
    (¬ full ∧ (((¬ ∃ v, newton v) ∧ d = -gradient θ x) ∨
      ∃ v, newton v ∧ ¬ passes v ∧
        ((descent v ∧ d = v) ∨ (¬ descent v ∧ d = -gradient θ x))))

/-- An infinite run records the selected min-residual model and the
first acceptable dyadic step whenever the full trial fails. The
value supplied to the Armijo test is the signed directional derivative. -/
structure IsMinFBLineSearchRun (Rmin Rfb : E → E) (θ : E → ℝ)
    (T : E → Set (E →L[ℝ] E)) (ρ p γ slopeSign : ℝ)
    (x d : ℕ → E) (H : ℕ → E →L[ℝ] E) (i : ℕ → ℕ) : Prop where
  nonstationary : ∀ k, gradient θ (x k) ≠ 0
  model : ∀ k, H k ∈ T (x k)
  trial : ∀ k,
    (IsMinFBLineSearchTrial Rmin Rfb θ ρ p γ (x k) (H k) (d k) True ∧ i k = 0) ∨
      (IsMinFBLineSearchTrial Rmin Rfb θ ρ p γ (x k) (H k) (d k) False ∧
        IsDiniArmijoIndex θ γ (slopeSign * fderiv ℝ θ (x k) (d k)) (x k) (d k) (i k))
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

/-- Algorithm 9.2.3 as printed, with subtraction of the directional
derivative in the test of Step 4. -/
abbrev algorithm_9_2_3_printed (Rmin Rfb : E → E) (θ : E → ℝ)
    (T : E → Set (E →L[ℝ] E)) (ρ p γ : ℝ)
    (x d : ℕ → E) (H : ℕ → E →L[ℝ] E) (i : ℕ → ℕ) : Prop :=
  IsMinFBLineSearchRun Rmin Rfb θ T ρ p γ 1 x d H i

end FacchineiPang.Chapter09
