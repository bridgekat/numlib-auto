/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.Triangulation
import Numlib.Approximation.Quadrature.TriangleQuadrature

/-!
# Polynomial fields on refinements of conforming triangulations
-/

open MvPolynomial Set TopologicalSpace

local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- A degree bound for piecewise polynomials is preserved under subdivision
of the closed cells. The two affine charts compose on each fine cell. -/
theorem Triangulation.IsPiecewisePoly.of_refinement {Ω : Opens V}
    {F C : Triangulation Ω} {k : ℕ} {u : V → ℝ}
    (hu : C.IsPiecewisePoly k u)
    (hcell : ∀ i : F.elems, ∃ j : C.elems, F.closedK i ⊆ C.closedK j) :
    F.IsPiecewisePoly k u := by
  intro i
  obtain ⟨j, hij⟩ := hcell i
  obtain ⟨q, hq, hrep⟩ := hu j
  let L := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let T := F.linearPart i
  let S := (C.linearPart j).symm
  let A := L.toLinearMap.comp
    (S.toLinearEquiv.toLinearMap.comp (T.toLinearEquiv.toLinearMap.comp L.symm.toLinearMap))
  let b := L (S (i.val 0 - j.val 0))
  let p := bind₁ (Quadrature.affinePoly A b) q
  have hp : p.totalDegree ≤ k :=
    (totalDegree_bind₁_le_of_totalDegree_le_one
      (Quadrature.totalDegree_affinePoly_le A b) q).trans hq
  refine ⟨p, hp, fun x hx => ?_⟩
  rw [hrep x (hij hx)]
  let y := T.symm (x - i.val 0)
  change eval (L (S (x - j.val 0))) q = eval (L y) p
  rw [show eval (L y) p = eval (A (L y) + b) q from
    (Quadrature.eval_add_eq_eval_bind₁ A b q (L y)).symm]
  apply congrArg (fun v : Fin 2 → ℝ => eval v q)
  change L (S (x - j.val 0)) = L (S (T (L.symm (L y)))) + L (S (i.val 0 - j.val 0))
  rw [LinearEquiv.symm_apply_apply, ← map_add, ← map_add]
  dsimp only [y]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  congr 2
  abel
