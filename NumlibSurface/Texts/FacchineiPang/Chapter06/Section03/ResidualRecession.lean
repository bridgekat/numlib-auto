/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.PolyhedralRecession
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# The recession natural map

Lemmas 6.3.13 and 6.3.14 of [facchinei2003finite] identify the recession
function of an affine VI's natural map and control its additive error.
The feasible set is nonempty so its metric projector is defined.
-/

open ConvexAnalysis Filter Set
open scoped Topology

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Lemma 6.3.13** of [facchinei2003finite]. The normalized natural map
along any affine ray converges to the homogeneous recession natural map. -/
theorem lemma_6_3_13 {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
    (M : Mat) (q x d : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • variationalInequalityNaturalMap K
      (fun y ↦ q + M.toEuclideanLin y) (x + t • d)) atTop
      (𝓝 (variationalInequalityNaturalMap (recessionCone K) M.toEuclideanLin d)) := by
  let A := M.toEuclideanLin
  have hpart := tendsto_inv_smul_bestApprox_ray hne hcl hK (x - (q + A x)) (d - A d)
  have hfirst := tendsto_inv_smul_add_smul x d
  refine (hfirst.sub hpart).congr fun t ↦ ?_
  have he : x + t • d - (q + A (x + t • d)) = x - (q + A x) + t • (d - A d) := by
    rw [map_add, map_smul, smul_sub]
    abel
  simp only [variationalInequalityNaturalMap, ← smul_sub, ← he, A]

/-- **Lemma 6.3.14** of [facchinei2003finite]. A polyhedral affine natural map
differs from its recession natural map by a bounded amount uniformly. -/
theorem lemma_6_3_14 {K : Set E} (hK : Polyhedral K) (hne : K.Nonempty) (M : Mat) (q : E) :
    ∃ D ≥ (0 : ℝ), ∀ x,
      ‖variationalInequalityNaturalMap K (fun y ↦ q + M.toEuclideanLin y) x -
        variationalInequalityNaturalMap (recessionCone K) M.toEuclideanLin x‖ ≤ D := by
  obtain ⟨D, hD, hb⟩ := hK.exists_bound_norm_bestApprox_sub_recession hne
  refine ⟨‖q‖ + D, by positivity, fun x ↦ ?_⟩
  let y := x - M.toEuclideanLin x
  have he : x - (q + M.toEuclideanLin x) = y - q := by dsimp [y]; abel
  have hshift := norm_bestApprox_sub_bestApprox_le hne hK.isClosed hK.convex (y - q) y
  rw [show y - q - y = -q by abel, norm_neg] at hshift
  rw [variationalInequalityNaturalMap, variationalInequalityNaturalMap, he]
  change ‖(x - bestApprox K (y - q)) - (x - bestApprox (recessionCone K) y)‖ ≤ _
  rw [show (x - bestApprox K (y - q)) - (x - bestApprox (recessionCone K) y) =
    -(bestApprox K (y - q) - bestApprox (recessionCone K) y) by abel, norm_neg]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (bestApprox K y) _).trans (add_le_add hshift (hb y))

end FacchineiPang.Chapter06
