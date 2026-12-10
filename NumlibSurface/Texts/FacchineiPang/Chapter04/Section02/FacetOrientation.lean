/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Analysis.Calculus.PiecewiseAffine.Facet
import Numlib.Analysis.Convex.Polyhedral.Calculus

/-!
# Facets and determinant signs

The common-facet condition is invariant under the affine pieces exactly
when the two pieces have the same orientation.
-/

open Set ConvexAnalysis

namespace FacchineiPang.Chapter04

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 4.2.4** of [facchinei2003finite]. If two nonsingular affine
pieces agree on the common facet of full-dimensional polyhedra, their
images meet in a common facet exactly when their determinant signs agree. -/
theorem lemma_4_2_4 {P Q : Set E} (hP : Polyhedral P) (hQ : Polyhedral Q)
    (hi : (interior P).Nonempty) (hj : (interior Q).Nonempty) (h : IsCommonFacet P Q)
    (f g : E ≃ᴬ[ℝ] E) (he : EqOn f g (P ∩ Q)) :
    IsCommonFacet (f '' P) (g '' Q) ↔
      0 < f.toAffineEquiv.linear.toLinearMap.det * g.toAffineEquiv.linear.toLinearMap.det :=
  h.image_pair_iff_det_pos hP.convex hQ.convex hi hj f g he

end FacchineiPang.Chapter04
