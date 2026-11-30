/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.Domain.AffineCellPartition
import Numlib.NumericalAnalysis.FiniteElement.Assembly.NodalMassAssembly
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Nodal mass estimates on three-dimensional cell partitions
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The physical volume of a three-dimensional closed ball. -/
theorem toReal_volume_closedBall_fin_three (c : V) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall c r)).toReal = (4 * Real.pi / 3) * r ^ 3 := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- A ball contained in a physical cell gives a cubic lower volume bound. -/
theorem toReal_volume_ge_of_closedBall_subset {K : Set V} (hK : Bornology.IsBounded K)
    {c : V} {r : ℝ} (hr : 0 ≤ r) (hb : Metric.closedBall c r ⊆ K) :
    (4 * Real.pi / 3) * r ^ 3 ≤ (volume K).toReal := by
  rw [← toReal_volume_closedBall_fin_three c hr]
  exact ENNReal.toReal_mono hK.measure_lt_top.ne (measure_mono hb)

/-- A bounded cell of diameter at most $h$ lies in the closed ball of
radius $h$ about any point of its closure. -/
theorem subset_closedBall_of_mem_closure_of_diam_le {K : Set V}
    (hK : Bornology.IsBounded K) {x : V} (hx : x ∈ closure K)
    {h : ℝ} (hh : Metric.diam K ≤ h) : K ⊆ Metric.closedBall x h :=
  FiniteElement.subset_closedBall_of_mem_closure_of_diam_le hK hx hh

namespace AffineCellPartition

variable {Ω : Opens V} {I J : Type*} (M : AffineCellPartition Ω I J)

/-- The summed volume of those cells incident to a point is bounded by
the volume of the ball centered at the point with the common diameter. -/
theorem sum_incident_cell_volume_le {h : ℝ} (hh : 0 ≤ h)
    (hdiam : ∀ i, Metric.diam (M.cell i : Set V) ≤ h) (x : V)
    (s : Finset I) (hs : ∀ i ∈ s, x ∈ closure (M.cell i : Set V)) :
    ∑ i ∈ s, (volume (M.cell i : Set V)).toReal ≤ (4 * Real.pi / 3) * h ^ 3 := by
  rw [← toReal_volume_closedBall_fin_three x hh]
  exact FiniteElement.sum_incident_cell_volume_le M.cell
    (fun i => M.bounded.subset (SetLike.coe_subset_coe.2 (M.cell_le i)))
    M.cell_disjoint hdiam x s hs

end AffineCellPartition

namespace AffineCellPartition

variable {Ω : Opens V} {I J N : Type*} [Finite I] [Fintype J] [Finite N]
variable (M : AffineCellPartition Ω I N)

/-- Summing the cell mass estimates gives a cubic mass bound for every
free coefficient vector. The upper bound uses the volume of the node
patch, so a separate assumption on the number of incident cells is
unnecessary. -/
theorem spatialNodalMass_bounds_of_local
    {S : Set V} [Fintype S] (node : I → J → V)
    (hinj : ∀ i, Function.Injective (node i))
    (hn : ∀ i j, node i j ∈ closure (M.cell i : Set V))
    (hcover : ∀ x : S, ∃ i j, node i j = (x : V))
    {h η c C : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hdiam : ∀ i, Metric.diam (M.cell i : Set V) ≤ h)
    (hvol : ∀ i, η * h ^ 3 ≤ (volume (M.cell i : Set V)).toReal)
    (a : S → ℝ) (coeff u : V → ℝ) (ha : ∀ x : S, coeff x = a x)
    (hzero : EqOn coeff 0 Sᶜ)
    (hu : Integrable (fun x => u x ^ 2) (volume.restrict (Ω : Set V)))
    (hloc : ∀ i,
      c * (volume (M.cell i : Set V)).toReal * (∑ j, coeff (node i j) ^ 2) ≤
        ∫ x in (M.cell i : Set V), u x ^ 2)
    (hupper : ∀ i, (∫ x in (M.cell i : Set V), u x ^ 2) ≤
      C * (volume (M.cell i : Set V)).toReal * ∑ j, coeff (node i j) ^ 2) :
    c * η * h ^ 3 * (∑ x, a x ^ 2) ≤ (∫ x in (Ω : Set V), u x ^ 2) ∧
      (∫ x in (Ω : Set V), u x ^ 2) ≤ C * (4 * Real.pi / 3) * h ^ 3 * ∑ x, a x ^ 2 := by
  let _ := Fintype.ofFinite I
  simpa only [mul_assoc] using
    FiniteElement.nodalMass_bounds_of_local M.cell M.volume_restrict_eq_sum
      (fun i => M.bounded.subset (SetLike.coe_subset_coe.2 (M.cell_le i)))
      M.cell_disjoint node hinj hn hcover hc hC hdiam hvol
      (fun x => (toReal_volume_closedBall_fin_three x hh).le) a coeff u ha hzero hu hloc hupper

end AffineCellPartition

end
