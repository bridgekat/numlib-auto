/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTCoercivity

/-!
# Free-block coercivity of the KKT formulation
-/

open Set Bornology
open Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

variable {ι X U : Type*} [Fintype ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- The primal feasible set in Equation (11.4.20) of [facchinei2003finite]. -/
def equation_11_4_20 (g : ι → X → ℝ) (A : X →ₗ[ℝ] U) (b : U) : Set X :=
  {x | (∀ i, g i x ≤ 0) ∧ A x + b = 0}

/-- Lemma 11.4.22 of [facchinei2003finite]. Bounded nonempty primal
feasibility and independent equality gradients give free-block coercivity. -/
theorem lemma_11_4_22 {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (hF : Continuous F)
    (hgv : ∀ i, ConvexOn ℝ univ (g i)) (hgd : ∀ i, ContDiff ℝ 1 (g i))
    (hA : Function.Injective A.adjoint)
    (hK : IsBounded (equation_11_4_20 g A b)) (hne : (equation_11_4_20 g A b).Nonempty) :
    IsFreeBlockCoerciveOn (kktField F g A b) (nonnegPairs ι) := by
  have he : relaxedKKTFeasible g A b 0 0 = equation_11_4_20 g A b := by
    ext x
    simp only [relaxedKKTFeasible, equation_11_4_20, mem_ofPred_eq, Pi.zero_apply, norm_le_zero_iff]
  exact isFreeBlockCoerciveOn_kktField A b hF hgv hgd hA (he.symm ▸ hK) (he.symm ▸ hne)

end FacchineiPang.Chapter11
