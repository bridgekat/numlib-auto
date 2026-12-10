/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.StrongCoherentOrientation

/-!
# Strong coherent orientation of a parametric variational inequality
-/

open Constrained

namespace FacchineiPang.Chapter05

/-- **Definition 5.4.11** of [facchinei2003finite]. Every independent active
block supporting a multiplier has the same nonzero signed KKT determinant
sign. -/
noncomputable def definition_5_4_11 {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) : Prop :=
  HasStrongCoherentOrientation {i | g i (x, p) = 0}
    (fun i => partialGradient (g i) (x, p)) (F (x, p)) (fun ell =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (fderiv ℝ (fun y => F (y, p) + ∑ i, ell i • partialGradient (g i) (y, p)) x).toLinearMap)

end FacchineiPang.Chapter05
