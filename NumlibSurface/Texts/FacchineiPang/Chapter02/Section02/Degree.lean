/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Projection
import Numlib.Topology.Degree.Brouwer
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Existence from the degree of a VI residual
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter02

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 2.2.1** of [facchinei2003finite]. Nonzero degree of the natural
residual gives a VI solution in the degree domain. Nonzero degree of the
normal residual gives a solution with its normal preimage in that domain. -/
theorem theorem_2_2_1 (d : BrouwerDegree E) {K : Set E} {F : E → E}
    (hne : K.Nonempty) (hcl : IsClosed K) (hc : Convex ℝ K) :
    (∀ U, BrouwerDegree.Admissible (variationalInequalityNaturalMap K F) U 0 →
      d.value (variationalInequalityNaturalMap K F) U 0 ≠ 0 →
      ∃ x ∈ U, x ∈ solutionSet K F) ∧
    (∀ U, BrouwerDegree.Admissible (variationalInequalityNormalMap K F) U 0 →
      d.value (variationalInequalityNormalMap K F) U 0 ≠ 0 →
      ∃ x ∈ solutionSet K F, x - F x ∈ U) := by
  constructor
  · intro U had hdeg
    obtain ⟨x, hx, hzero⟩ := d.exists_preimage_of_value_ne_zero had hdeg
    exact ⟨x, hx, (isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hcl hc).mpr hzero⟩
  · intro U had hdeg
    obtain ⟨z, hz, hzero⟩ := d.exists_preimage_of_value_ne_zero had hdeg
    obtain ⟨hvi, he⟩ := (variationalInequalityNormalMap_eq_zero_iff hne hcl hc).mp hzero
    exact ⟨bestApprox K z, hvi, he ▸ hz⟩

end FacchineiPang.Chapter02
