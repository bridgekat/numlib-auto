/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.FiniteElement.Assembly.AffineNodalAssembly
import Numlib.NumericalAnalysis.FiniteElement.Assembly.SpatialNodalMass

/-!
# Mass estimates for conforming nodal assemblies
-/

open Approximation MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace AffineNodalAssembly

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {Ω : Opens V} {I S J : Type*} [Fintype J] [Finite I] [Finite S]
  {P : AffineCellPartition Ω I S} (E : AffineNodalAssembly P J)

/-- The mass of the assembled physical interpolant inherits the local bounds,
with coefficients summed using the volumes of the free node patches. -/
theorem squaredIntegral_bounds [Fintype E.freeNodes]
    {h η c C : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hdiam : ∀ i, Metric.diam (P.cell i : Set V) ≤ h)
    (hvol : ∀ i, η * h ^ 3 ≤ (volume (P.cell i : Set V)).toReal)
    (hloc : ∀ i (b : J → ℝ),
      c * (volume (P.cell i : Set V)).toReal * (∑ j, b j ^ 2) ≤
        (∫ x in (P.cell i : Set V), (∑ j, b j * E.shape i j x) ^ 2) ∧
      (∫ x in (P.cell i : Set V), (∑ j, b j * E.shape i j x) ^ 2) ≤
        C * (volume (P.cell i : Set V)).toReal * ∑ j, b j ^ 2)
    (a : E.freeNodes → ℝ) :
    let g := E.interpolate (E.freeData a)
    c * η * h ^ 3 * (∑ j, a j ^ 2) ≤ (∫ x in (Ω : Set V), g x ^ 2) ∧
      (∫ x in (Ω : Set V), g x ^ 2) ≤ C * (4 * Real.pi / 3) * h ^ 3 * ∑ j, a j ^ 2 := by
  intro g
  let u := E.freeData a
  have hmem : MemLp g 2 (volume.restrict (Ω : Set V)) :=
    (E.interpolate_memSobolev (by decide) u 2).memLp
  have hg : Integrable (fun x => g x ^ 2) (volume.restrict (Ω : Set V)) := by
    have he : (fun x => g x ^ 2) = g * g := by funext x; simp [pow_two]
    rw [he]
    exact hmem.integrable_mul hmem
  have hinj (i : I) : Function.Injective (E.node i) := by
    intro j k hjk
    by_contra hne
    have h0 := (E.nodal i).eval_of_ne j k hne
    rw [← hjk, (E.nodal i).eval_self] at h0
    exact one_ne_zero h0
  have hRep (i : I) :
      (∫ x in (P.cell i : Set V), g x ^ 2) =
        ∫ x in (P.cell i : Set V), (∑ j, u (E.node i j) * E.shape i j x) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (P.cell i).isOpen.measurableSet] with x hx
    change E.interpolate u x ^ 2 = _
    rw [E.interpolate_eqOn u i (subset_closure hx)]
    simp only [nodalInterp_apply, smul_eq_mul, mul_comm]
  refine P.spatialNodalMass_bounds_of_local E.node hinj E.node_mem (fun x => ?_)
    hh hc hC hdiam hvol a u g (E.freeData_at a) (E.freeData_eqOn_zero a) hg
    (fun i => ?_) (fun i => ?_)
  · obtain ⟨⟨i, j⟩, he⟩ := x.property.1
    exact ⟨i, j, he⟩
  · rw [hRep i]
    exact (hloc i (fun j => u (E.node i j))).1
  · rw [hRep i]
    exact (hloc i (fun j => u (E.node i j))).2

end AffineNodalAssembly
end
