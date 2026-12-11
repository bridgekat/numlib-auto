/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.QuadraticGradientUniformity

/-!
# The Luo–Luo active gradient estimate
-/

open ConvexAnalysis Set
open scoped BigOperators

namespace FacchineiPang.Chapter06

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- Lemma 6.8.4. Strict feasibility gives a uniform positive lower bound
for nonnegative combinations of the gradients of all active convex
quadratics, including at points outside the feasible set. -/
theorem lemma_6_8_4 (A : ι → E →L[ℝ] E) (b : ι → E) (c : ι → ℝ)
    (hA : ∀ i, (A i).IsPositive) {a : E} (ha : ∀ i, quadraticConstraint (A i) (b i) (c i) a < 0) :
    ∃ ξ > (0 : ℝ), ∀ x (lam : ι → ℝ), (∀ i, 0 ≤ lam i) →
      let g := fun i => quadraticConstraint (A i) (b i) (c i)
      let I := Finset.univ.filter (fun i => g i x = 0)
      ξ * (∑ i ∈ I, lam i) ≤ ‖∑ i ∈ I, lam i • gradient (g i) x‖ :=
  exists_lower_norm_active_quadratic_gradient_of_strict A b c hA ha

end FacchineiPang.Chapter06
