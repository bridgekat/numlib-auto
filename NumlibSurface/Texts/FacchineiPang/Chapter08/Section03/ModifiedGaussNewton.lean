/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.ModifiedGaussNewtonConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 8.3. Modified Gauss–Newton iteration
-/

open Filter Set Topology Constrained LineSearch

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The modified Gauss–Newton normal equation **(8.3.13)**
of [facchinei2003finite]. -/
abbrev equation_8_3_13 (G : E → E) (x d : E) : Prop :=
  IsModifiedGaussNewtonDirection G x d

/-- The forcing identity **(8.3.15)** of [facchinei2003finite]. -/
theorem equation_8_3_15 {G : E → E} {x d : E} (hG : DifferentiableAt ℝ G x)
    (h : equation_8_3_13 G x d) :
    -fderiv ℝ (halfSqNorm G) x d = ‖fderiv ℝ G x d‖ ^ 2 + ‖G x‖ * ‖d‖ ^ 2 :=
  h.forcing_eq hG

/-- **Proposition 8.3.8** of [facchinei2003finite]. Every accumulation
point of a modified Gauss–Newton run is stationary for the least-squares
objective. -/
theorem proposition_8_3_8 {G : E → E} {x d : ℕ → E} {i : ℕ → ℕ} {a : E} {γ : ℝ}
    (hG : ContDiff ℝ 1 G) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : ModifiedGaussNewtonRun G γ x d i) (ha : MapClusterPt a atTop x) :
    fderiv ℝ (halfSqNorm G) a = 0 := by
  obtain ⟨κ, hκ, hlim⟩ := ha.tendsto_subseq
  exact h.fderiv_eq_zero_of_tendsto_subseq hG hγ hκ hlim

/-- **Corollary 8.3.13** of [facchinei2003finite]. An accumulation point
with nonsingular Jacobian is a zero, and the entire modified Gauss–Newton
run converges to it. -/
theorem corollary_8_3_13 {G : E → E} {x d : ℕ → E} {i : ℕ → ℕ} {a : E} {γ : ℝ}
    (hG : ContDiff ℝ 1 G) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : ModifiedGaussNewtonRun G γ x d i) (ha : MapClusterPt a atTop x)
    (hJ : IsUnit (fderiv ℝ G a)) :
    G a = 0 ∧ Tendsto x atTop (𝓝 a) := by
  obtain ⟨κ, hκ, hlim⟩ := ha.tendsto_subseq
  exact h.tendsto_of_invertible_limit hG hγ hκ hlim hJ

end FacchineiPang.Chapter08
