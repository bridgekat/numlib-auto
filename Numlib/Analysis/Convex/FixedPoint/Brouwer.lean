/-
Copyright (c) 2026 harfe.
MIT license, reproduced in LICENSE in this directory.
Upstream harfe/fixed-point-theorems-lean4, revision 93a3eed3364281a9dbf9652bb52356a8db65057c,
path FixedPointTheorems/brouwer.lean.
-/
module

public import Numlib.Analysis.Convex.FixedPoint.Cube
public import Numlib.Analysis.Convex.FixedPoint.ConvexHomeomorphisms
public import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Brouwer's fixed-point theorem

Every continuous self-map of a nonempty compact convex subset of a finite-dimensional real
normed space has a fixed point. The proof transfers the map to a cube by homeomorphism and
applies the cubical fixed-point theorem.

## Main results

* `Numlib.FixedPoint.brouwer_fixed_point` gives a point $x$ for which $f(x)=x$.
* `Numlib.FixedPoint.brouwer_fixedPoints_nonempty` gives nonemptiness of the fixed-point set.
-/

@[expose] public section

namespace Numlib.FixedPoint

/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


/-- Brouwer’s finite-dimensional fixed-point theorem for a nonempty,
compact, convex set. -/
theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (ContinuousMap.ofClass e).comp (f.comp (ContinuousMap.ofClass e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (ContinuousMap.ofClass e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

/-- Brouwer's fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem brouwer_fixed_point_isFixedPt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using brouwer_fixed_point s hcvx hcmpct hne f

/-- The fixed-point set of a continuous self-map on a Brouwer domain is nonempty. -/
theorem brouwer_fixedPoints_nonempty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : C(s, s)) :
    (Function.fixedPoints f).Nonempty := by
  exact brouwer_fixed_point_isFixedPt s hcvx hcmpct hne f

end Numlib.FixedPoint
