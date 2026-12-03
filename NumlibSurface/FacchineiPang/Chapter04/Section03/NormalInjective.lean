/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.CoherentDegree
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.AffineNormalInjective

/-!
# Robinson's injectivity theorem for affine VI normal maps
-/

open Set ConvexAnalysis

namespace FacchineiPang.Chapter04

/-- **Theorem 4.3.1** of [facchinei2003finite]. The normal map of an affine
pair is injective if it is coherently oriented. The ambient Brouwer degree
provides the openness of the normal map. -/
theorem theorem_4_3_1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : BrouwerDegree (EuclideanSpace ℝ ι)) {K : Set (EuclideanSpace ℝ ι)}
    (hK : Polyhedral K) (hne : K.Nonempty) (M : Matrix ι ι ℝ)
    (hM : IsCoherentlyOriented (variationalInequalityNormalMap K M.toEuclideanLin)) :
    Function.Injective (variationalInequalityNormalMap K M.toEuclideanLin) :=
  AffineVI.injective_normalMap_of_isOpenMap hK hne M.toEuclideanLin (hM.isOpenMap_of_degree d)

end FacchineiPang.Chapter04
