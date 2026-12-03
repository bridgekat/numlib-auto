/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Convex

/-!
# Projection graph by its metric equation

The graph of the convex projector consists of feasible pairs that attain
the distance. Squaring gives the form used in subanalytic descriptions.
-/

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The graph of the projector is exactly the feasible pairs where the
squared distance attains its minimum. -/
theorem graph_bestApprox_eq_setOf_sq_dist_eq_sq_infDist {K : Set E} (hne : K.Nonempty)
    (hcl : IsClosed K) (hK : Convex ℝ K) :
    range (fun x ↦ (x, bestApprox K x)) =
      {z : E × E | z.2 ∈ K ∧ dist z.1 z.2 ^ 2 = infDist z.1 K ^ 2} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    have h := isBestApprox_bestApprox_of_isClosed hne hcl hK x
    exact ⟨h.1, by rw [dist_eq_norm, h.norm_sub_eq_infDist]⟩
  · intro hz
    have he : ‖z.1 - z.2‖ = infDist z.1 K := by
      apply (sq_eq_sq₀ (norm_nonneg _) infDist_nonneg).mp
      simpa only [dist_eq_norm] using hz.2
    have hb := (isBestApprox_iff_norm_sub_eq_infDist hz.1).mpr he
    exact ⟨z.1, Prod.ext rfl (hb.bestApprox_eq hK)⟩
