/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.NaturalErrorBound
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section05.Semistability

/-!
# Natural residual bounds and VI semistability
-/

open Set FacchineiPang.Chapter01 FacchineiPang.Chapter05

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 6.2.1(a)** of [facchinei2003finite]. A local Lipschitzian bound
using the natural residual implies VI semistability. -/
theorem proposition_6_2_1_a {K : Set E} {F : E → E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : Continuous F) (hne : (solutionSet K F).Nonempty)
    (h : HasLocalNaturalErrorBound K F) : definition_5_5_1_semistable K F :=
  isVariationalInequalitySemistable_of_hasLocalNaturalErrorBound
    (hne.mono fun _ hx => (isVariationalInequalitySolution_zero_zero_iff.mp hx).1) hcl hK hF h

/-- **Proposition 6.2.1(b)** of [facchinei2003finite]. Semistability and a
uniform Lipschitz bound for small field increments at feasible base points
imply a local Lipschitzian bound using the natural residual. -/
theorem proposition_6_2_1_b {K : Set E} {F : E → E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (hF : Continuous F) (hne : (solutionSet K F).Nonempty) (h : definition_5_5_1_semistable K F)
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hlip : ∀ x ∈ K, ∀ y, ‖y‖ ≤ δ → ‖F (x + y) - F x‖ ≤ L * ‖y‖) :
    HasLocalNaturalErrorBound K F :=
  hasLocalNaturalErrorBound_of_isVariationalInequalitySemistable
    (hne.mono fun _ hx => (isVariationalInequalitySolution_zero_zero_iff.mp hx).1)
    hcl hK hF h hL hδ hlip

/-- The equivalence in **Corollary 6.2.2** of [facchinei2003finite]. An affine
VI on a closed convex set is semistable exactly when its natural map
gives a local Lipschitzian error bound. -/
theorem corollary_6_2_2_affine_iff {K : Set E} (hcl : IsClosed K) (hK : Convex ℝ K)
    (q : E) (M : Matrix (Fin n) (Fin n) ℝ) (hne : (solutionSet K (equation_1_1_6 q M)).Nonempty) :
    definition_5_5_1_semistable K (equation_1_1_6 q M) ↔
      HasLocalNaturalErrorBound K (equation_1_1_6 q M) := by
  let A := M.toEuclideanLin
  let L := A.toContinuousLinearMap
  have hF : Continuous (equation_1_1_6 q M) := continuous_const.add L.continuous
  refine ⟨fun h => proposition_6_2_1_b hcl hK hF hne h
    (L := ‖L‖ + 1) (δ := 1) (by positivity) zero_lt_one ?_,
    proposition_6_2_1_a hcl hK hF hne⟩
  intro x _ y _
  change ‖q + A (x + y) - (q + A x)‖ ≤ _
  rw [map_add, ← add_assoc, add_sub_cancel_left]
  exact (L.le_opNorm y).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end FacchineiPang.Chapter06
