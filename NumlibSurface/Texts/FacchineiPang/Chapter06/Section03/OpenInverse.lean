/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.OpenInverse

/-!
# Open piecewise affine maps and inverse Lipschitz bounds

In Proposition 6.3.19(b) of [facchinei2003finite], the inverse fibers
are indexed by target values in $\mathbb R^m$.
-/

namespace FacchineiPang.Chapter06

/-- The equivalence of (a) and (b) in Proposition 6.3.19 of [facchinei2003finite].
Openness of a piecewise affine map is equivalent to surjectivity and the
global Lipschitz property of its inverse fibers. -/
theorem proposition_6_3_19_open_iff_lipschitz_fibers {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : IsPiecewiseAffine f) :
    IsOpenMap f ↔ Function.Surjective f ∧ HasLipschitzFibers f :=
  hf.isOpenMap_iff_surjective_and_hasLipschitzFibers

end FacchineiPang.Chapter06
