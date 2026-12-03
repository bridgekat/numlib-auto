/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Optimization.Optimality.ClarkeSupport

/-!
# Section 7.1. Clarke directional derivatives and stationarity
-/

open Filter Optimization Set
open scoped Topology NNReal RealInnerProductSpace

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Definition 7.1.5** of [facchinei2003finite]. The Clarke directional
derivative is the upper limit of perturbed right difference quotients.
At points of an open domain, the perturbations are eventually in that domain. -/
noncomputable abbrev definition_7_1_5 (f : E → ℝ) (x d : E) : ℝ :=
  clarkeDerivative f x d

/-- The half-space definition of the Clarke generalized gradient in §7.1. -/
noncomputable def clarkeGeneralizedGradient (f : E → ℝ) (x : E) : Set E :=
  clarkeSubgradient f x

/-- **Proposition 7.1.6(a,b)** of [facchinei2003finite]. At a locally Lipschitz
point, the Clarke derivative is Lipschitz, positively homogeneous and
subadditive in the direction and is attained as a subgradient pairing. -/
theorem proposition_7_1_6_ab {f : E → ℝ} {U : Set E} {x : E} {L : NNReal}
    (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) :
    LipschitzWith L (definition_7_1_5 f x) ∧
    (∀ t > (0 : ℝ), ∀ d : E, definition_7_1_5 f x (t • d) = t * definition_7_1_5 f x d) ∧
    (∀ d e : E, definition_7_1_5 f x (d + e) ≤
      definition_7_1_5 f x d + definition_7_1_5 f x e) ∧
    ∀ d : E, ∃ ξ ∈ clarkeGeneralizedGradient f x,
      ⟪ξ, d⟫ = definition_7_1_5 f x d ∧
        ∀ ζ ∈ clarkeGeneralizedGradient f x, ⟪ζ, d⟫ ≤ ⟪ξ, d⟫ := by
  refine ⟨lipschitzWith_clarkeDerivative hU hL,
    fun _ ht => clarkeDerivative_pos_smul hU hL ht, clarkeDerivative_add_le hU hL, ?_⟩
  intro d
  obtain ⟨ξ, hξ, heq⟩ := exists_clarkeSubgradient_support hU hL d
  exact ⟨ξ, hξ, heq, fun ζ hζ => (hζ d).trans_eq heq.symm⟩

/-- **Proposition 7.1.6(c)** of [facchinei2003finite]. On an open domain,
the Clarke derivative is jointly upper semicontinuous. -/
theorem proposition_7_1_6_c {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hL : LocallyLipschitzOn U f) :
    UpperSemicontinuousOn (fun p : E × E => definition_7_1_5 f p.1 p.2) (U ×ˢ univ) := by
  intro p hp
  obtain ⟨K, V, hV, hK⟩ := hL hp.1
  rw [hU.nhdsWithin_eq hp.1] at hV
  simpa only [Prod.eta] using
    (upperSemicontinuousAt_clarkeDerivative (d := p.2) hV hK).upperSemicontinuousWithinAt
      (U ×ˢ univ)

/-- **Proposition 7.1.12** of [facchinei2003finite]. A locally Lipschitz
local minimizer is Clarke stationary. For a convex objective, Clarke
stationarity is equivalent to global minimization. -/
theorem proposition_7_1_12 {f : E → ℝ} {U : Set E} {x : E} {L : NNReal}
    (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith L f U) :
    (IsLocalMin f x → (0 : E) ∈ clarkeGeneralizedGradient f x) ∧
    (ConvexOn ℝ univ f → ((0 : E) ∈ clarkeGeneralizedGradient f x ↔ IsMinOn f univ x)) :=
  ⟨zero_mem_clarkeSubgradient_of_isLocalMin hU hL,
    zero_mem_clarkeSubgradient_iff_isMinOn_of_convexOn⟩

end FacchineiPang.Chapter07
