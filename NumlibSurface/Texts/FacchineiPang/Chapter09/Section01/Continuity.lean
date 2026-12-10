/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Continuity

/-!
# Uniform continuity of the Fischer–Burmeister residual and merit gradient

Source: [facchinei2003finite], Volume II, §9.1.1.
-/

open Bornology InnerProductSpace Set Complementarity Numlib.Optimization

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Lemma 9.1.8. Uniform continuity of the field passes to the residual
and controls the residual-weighted changes in the selected first coefficients.
The direct pointwise estimate also gives the second coefficient bound. -/
theorem lemma_9_1_8 {F : E → E} {xs : ℕ → E}
    (hF : UniformlyContinuousNearSet F (range xs)) :
    UniformlyContinuousNearSet (fischerBurmeisterResidual F) (range xs) ∧
      (IsBounded (fischerBurmeisterResidual F '' range xs) →
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k (y : E), dist y (xs k) ≤ δ →
        ∀ c e : Fin n → ℝ × ℝ,
        (∀ i, IsFischerBurmeisterWeights (y i, F y i) (c i)) →
        (∀ i, IsFischerBurmeisterWeights (xs k i, F (xs k) i) (e i)) →
        ‖WithLp.toLp 2 (fun i ↦ ((c i).1 - (e i).1) * fischerBurmeisterResidual F y i)‖ ≤ ε) := by
  refine ⟨uniformlyContinuousNearSet_fischerBurmeisterResidual hF, fun _ ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := fischerBurmeisterUniform_weight_difference hF ε hε
  exact ⟨δ, hδ, fun k y hxy c e hc he ↦ (h (xs k) (mem_range_self k) y hxy c e hc he).1⟩

/-- Proposition 9.1.9. A derivative uniformly continuous near the sequence
and bounded there gives a uniformly continuous merit gradient near the
sequence, provided that the merit values there are bounded. -/
theorem proposition_9_1_9 {F : E → E} {xs : ℕ → E} (hF : ContDiff ℝ 1 F)
    (hM : IsBounded (fischerBurmeisterMerit F '' range xs))
    (hD : IsBounded (fderiv ℝ F '' range xs))
    (hU : UniformlyContinuousNearSet (fderiv ℝ F) (range xs)) :
    UniformlyContinuousNearSet (gradient (fischerBurmeisterMerit F)) (range xs) :=
  (uniformlyContinuousNearSet_fderiv_fischerBurmeisterMerit hF hM hD hU).comp_lipschitzWith
    (toDual ℝ E).symm.isometry.lipschitzWith

end FacchineiPang.Chapter09
