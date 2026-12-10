/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.QuadraticAbadie
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section08.MetricRegularity

/-!
# Abadie's condition for convex quadratic inequalities
-/

open ConvexAnalysis Metric Set

namespace FacchineiPang.Chapter06

/-- Theorem 6.8.5. A nonempty convex quadratic inequality system has a
global linear error bound exactly when Abadie's condition holds everywhere
on its feasible set. -/
theorem theorem_6_8_5 {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    (A : ι → E →L[ℝ] E) (b : ι → E) (c : ι → ℝ) (hA : ∀ i, (A i).IsPositive)
    (hne : (convexConstraintSet (fun i => quadraticConstraint (A i) (b i) (c i))).Nonempty) :
    let g := fun i => quadraticConstraint (A i) (b i) (c i)
    let S := convexConstraintSet g
    (∃ η > (0 : ℝ), ∀ y, infDist y S ≤ η * maxConstraintResidual g y) ↔
      ∀ x ∈ S, HasConvexAbadieCQ g x :=
  ⟨theorem_6_8_5_necessary (fun i => convexOn_quadraticConstraint (hA i) (b i) (c i)),
    exists_uniform_metric_bound_of_quadraticAbadie A b c hA hne⟩

end FacchineiPang.Chapter06
