/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.KKTGraph

/-!
# Co-monotonicity of the KKT map
-/

open Set
open Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

variable {ι X U : Type*} [Fintype ι]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- The implicit KKT map in Equation (11.4.19) of [facchinei2003finite]. -/
noncomputable abbrev equation_11_4_19 := @kktField

/-- Lemma 11.4.20 of [facchinei2003finite]. Convex inequalities, affine
equalities, and a monotone field give a co-monotone implicit KKT map. -/
theorem lemma_11_4_20 {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (_hF : Continuous F) (hmon : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 1 (g i)) :
    IsCoMonotoneOn (kktField F g A b) (nonnegPairs ι) :=
  isCoMonotoneOn_kktField A b hmon hg (fun i => (hd i).differentiable_one)

/-- Lemma 11.4.21 of [facchinei2003finite]. Positive inequality multipliers,
strictness in the primal direction, and full row rank of the affine
equality Jacobian give free-block injectivity. -/
theorem lemma_11_4_21 {F : X → X} {g : ι → X → ℝ}
    (A : X →ₗ[ℝ] U) (b : U) (_hF : Continuous F) (hmon : IsMonotoneOperatorOn F univ)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hd : ∀ i, ContDiff ℝ 1 (g i))
    (hstrict : IsStrictlyMonotoneOn F univ ∨ ∃ i, StrictConvexOn ℝ univ (g i))
    (hA : Function.Injective A.adjoint) :
    IsFreeBlockInjectiveOn (kktField F g A b) (positivePairs ι) :=
  isFreeBlockInjectiveOn_kktField A b hmon hg (fun i => (hd i).differentiable_one) hstrict hA

end FacchineiPang.Chapter11
