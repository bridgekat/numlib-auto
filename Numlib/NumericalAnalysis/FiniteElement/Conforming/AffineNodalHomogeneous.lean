/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Assembly.AffineNodalAssembly

/-!
# Homogeneous interpolation in the free affine nodal space
-/

open Approximation MeasureTheory Set TopologicalSpace SobolevMultiIndex
open scoped ENNReal

namespace AffineNodalAssembly

noncomputable section

variable {d : ℕ}
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
variable {Ω : Opens V[d]} {I S J : Type*} [Fintype J]
  {P : AffineCellPartition Ω I S} (E : AffineNodalAssembly P J)

/-- The global interpolant depends only on the values at the physical nodes. -/
theorem interpolate_eq_of_node_eq {u v : V[d] → ℝ} (h : EqOn u v E.nodes) :
    E.interpolate u = E.interpolate v := by
  have he : (fun i => nodalInterp (E.node i) (E.shape i) u) =
      fun i => nodalInterp (E.node i) (E.shape i) v := by
    funext i x
    simp only [nodalInterp_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [h ⟨(i, j), rfl⟩]
  exact congrArg P.glue he

/-- Homogeneous nodal interpolation belongs to the free finite element space. -/
theorem interpolate_exists_mem_space [Finite I] [Finite S] (hd : 2 ≤ d)
    (u : V[d] → ℝ) (hu : EqOn u 0 (frontier (Ω : Set V[d]))) :
    ∃ w : E.space hd, fn w.val.val =ᵐ[volume.restrict (Ω : Set V[d])] E.interpolate u := by
  let a : E.freeNodes → ℝ := fun x => u x
  have ha : EqOn (E.freeData a) u E.nodes := by
    intro x hx
    by_cases h : x ∈ E.freeNodes
    · exact E.freeData_at a ⟨x, h⟩
    · have hb : x ∈ frontier (Ω : Set V[d]) := by
        by_contra hn
        exact h ⟨hx, hn⟩
      exact (E.freeData_eqOn_zero a h).trans (hu hb).symm
  refine ⟨⟨E.freeExpansion hd a, ⟨a, rfl⟩⟩, ?_⟩
  change fn (E.freeExpansion hd a).val =ᵐ[volume.restrict (Ω : Set V[d])] E.interpolate u
  rw [← E.interpolate_eq_of_node_eq ha]
  exact E.freeExpansion_ae_eq hd a

end
end AffineNodalAssembly
