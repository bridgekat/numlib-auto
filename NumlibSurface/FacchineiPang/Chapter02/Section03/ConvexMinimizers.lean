/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Extremum.GradientMinimizers
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gradient characterization of convex minimizers
-/

open Set

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Corollary 2.3.8** of [facchinei2003finite]. The minimizers share the gradient
at any one minimizer and belong to its supporting hyperplane. Differentiability
on the open convex domain suffices. -/
theorem corollary_2_3_8 {D K : Set E} {θ : E → ℝ} {G : E → E} {a : E}
    (ho : IsOpen D) (hθ : ConvexOn ℝ D θ) (_hcl : IsClosed K) (hK : Convex ℝ K) (hKD : K ⊆ D)
    (hG : ∀ x ∈ D, HasGradientAt θ (G x) x) (ha : a ∈ K) (haopt : IsMinOn θ K a) :
    {x ∈ K | IsMinOn θ K x} = {x ∈ K | G x = G a ∧ inner ℝ (G a) (x - a) = 0} :=
  minimizers_eq_of_hasGradientAt_convexOn ho hθ hK hKD hG ha haopt

end FacchineiPang.Chapter02
