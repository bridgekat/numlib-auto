/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.InnerProductSpace.Projection.Polyhedral
import Numlib.Analysis.Matrix.ToEuclideanLin

/-!
# Piecewise affine and piecewise linear functions

Section 4.1 of [facchinei2003finite] defines piecewise affine and piecewise linear functions
by finite families of possible values at each point.
-/

namespace FacchineiPang.Chapter04

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Definition 4.1.3** of [facchinei2003finite], piecewise affine functions. A continuous
map on Euclidean space is **piecewise affine** if it selects its value at each point from some
fixed finite family of affine maps. -/
abbrev definition_4_1_3 (f : E → F) : Prop := IsPiecewiseAffine f

/-- **Definition 4.1.3** of [facchinei2003finite], piecewise linear functions. In a
**piecewise linear** function, the finitely many pieces are linear maps. -/
abbrev definition_4_1_3_linear (f : E → F) : Prop := IsPiecewiseLinear f

/-- **Proposition 4.1.4** of [facchinei2003finite]. The projector onto a nonempty polyhedron
is piecewise affine, and it is piecewise linear when the polyhedron is a cone. For a square
matrix $M$, the natural and normal maps of $(K,M)$ are both piecewise affine. -/
theorem proposition_4_1_4 {K : Set E} (hK : ConvexAnalysis.Polyhedral K) (hne : K.Nonempty)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    definition_4_1_3 (bestApprox K) ∧
      (ConvexAnalysis.PolyhedralCone K → definition_4_1_3_linear (bestApprox K)) ∧
      definition_4_1_3 (variationalInequalityNaturalMap K M.toEuclideanLin) ∧
      definition_4_1_3 (variationalInequalityNormalMap K M.toEuclideanLin) := by
  have hp := hK.isPiecewiseAffine_bestApprox hne
  let I : E →ᴬ[ℝ] E := ContinuousAffineMap.id ℝ E
  let A : E →ᴬ[ℝ] E := M.toEuclideanLin.toContinuousLinearMap.toContinuousAffineMap
  refine ⟨hp, fun hcone ↦ ?_, ?_, ?_⟩
  · exact hK.isPiecewiseLinear_bestApprox_of_isCone (fun _ ht _ h ↦ hcone.smul_mem ht.le h)
      hcone.zero_mem
  · change IsPiecewiseAffine ((I : E → E) - bestApprox K ∘ (I - A))
    exact I.isPiecewiseAffine.sub (hp.comp (I - A).isPiecewiseAffine)
  · change IsPiecewiseAffine (((A : E → E) ∘ bestApprox K) + (I : E → E) - bestApprox K)
    exact ((A.isPiecewiseAffine.comp hp).add I.isPiecewiseAffine).sub hp

end FacchineiPang.Chapter04
