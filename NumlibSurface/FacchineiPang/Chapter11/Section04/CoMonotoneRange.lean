/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.CoMonotoneRange

/-!
# Convexity of the positive co-monotone range
-/

open Set Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

variable {ι Z W : Type*} [Fintype ι]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Proposition 11.4.17 of [facchinei2003finite], with the openness
furnished in the text by invariance of domain as a hypothesis. -/
theorem proposition_11_4_17_of_isOpenMap {H : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × Z → W}
    (hH : ContinuousOn H (domain ι Z)) (hm : IsCoMonotoneOn H (nonnegPairs ι))
    (hc : IsFreeBlockCoerciveOn H (nonnegPairs ι))
    (ho : IsOpenMap ((interior (domain ι Z)).domRestrict (interiorMap H))) :
    Convex ℝ (positiveFieldRange H) :=
  hm.convex_positiveFieldRange_of_isOpenMap hc hH ho

end FacchineiPang.Chapter11
