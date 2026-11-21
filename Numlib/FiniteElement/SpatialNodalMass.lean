/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.AffineCellPartition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Nodal mass estimates on three-dimensional cell partitions -/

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
    {h : ℝ} (hh : Metric.diam K ≤ h) : K ⊆ Metric.closedBall x h := by
  intro y hy
  rw [Metric.mem_closedBall]
  have h := Metric.dist_le_diam_of_mem hK.closure (subset_closure hy) hx
  rw [Metric.diam_closure] at h
  exact h.trans hh

namespace AffineCellPartition

variable {Ω : Opens V} {I J : Type*} (M : AffineCellPartition Ω I J)

/-- The summed volume of those cells incident to a point is bounded by
the volume of the ball centered at the point with the common diameter. -/
theorem sum_incident_cell_volume_le {h : ℝ} (hh : 0 ≤ h)
    (hdiam : ∀ i, Metric.diam (M.cell i : Set V) ≤ h) (x : V)
    (s : Finset I) (hs : ∀ i ∈ s, x ∈ closure (M.cell i : Set V)) :
    ∑ i ∈ s, (volume (M.cell i : Set V)).toReal ≤ (4 * Real.pi / 3) * h ^ 3 := by
  classical
  let U := ⋃ i : s, (M.cell i.val : Set V)
  have hB : U ⊆ Metric.closedBall x h := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    have hbounded := M.bounded.subset (SetLike.coe_subset_coe.2 (M.cell_le i.val))
    exact subset_closedBall_of_mem_closure_of_diam_le hbounded
      (hs i.val i.property) (hdiam i.val) hi
  have hvol : (volume U).toReal = ∑ i ∈ s, (volume (M.cell i : Set V)).toReal := by
    have hid : Pairwise (Function.onFun Disjoint (fun i : s => (M.cell i.val : Set V))) := by
      intro i j hij
      exact M.cell_disjoint (fun he => hij (Subtype.ext he))
    rw [show U = ⋃ i : s, (M.cell i.val : Set V) from rfl,
      measure_iUnion hid (fun i => (M.cell i.val).isOpen.measurableSet), tsum_fintype,
      ENNReal.toReal_sum (fun i _ =>
        (M.bounded.subset (SetLike.coe_subset_coe.2 (M.cell_le i.val))).measure_lt_top.ne)]
    exact Finset.sum_attach s (fun i => (volume (M.cell i : Set V)).toReal)
  rw [← hvol, ← toReal_volume_closedBall_fin_three x hh]
  exact ENNReal.toReal_mono Metric.isBounded_closedBall.measure_lt_top.ne (measure_mono hB)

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
  classical
  let _ := Fintype.ofFinite I
  let w (i : I) := (volume (M.cell i : Set V)).toReal
  let incident (x : S) : Finset I := Finset.univ.filter (fun i => ∃ j, node i j = (x : V))
  let patchWeight (x : S) : ℝ := ∑ i ∈ incident x, w i
  have hEntry (i : I) (j : J) :
      coeff (node i j) ^ 2 = ∑ x : S, if node i j = (x : V) then a x ^ 2 else 0 := by
    by_cases hmem : node i j ∈ S
    · let x : S := ⟨node i j, hmem⟩
      have he (y : S) : node i j = (y : V) ↔ x = y := by
        exact ⟨fun eq => Subtype.ext eq, fun eq => congrArg Subtype.val eq⟩
      simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact congrArg (fun t : ℝ => t ^ 2) (ha x)
    · have he (x : S) : node i j ≠ (x : V) := fun hr => hmem (hr.symm ▸ x.property)
      have hz : coeff (node i j) = 0 := hzero hmem
      simp [he, hz]
  have hHit (i : I) (x : S) :
      (∑ j, if node i j = (x : V) then a x ^ 2 else 0) =
        if ∃ j, node i j = (x : V) then a x ^ 2 else 0 := by
    by_cases h : ∃ j, node i j = (x : V)
    · obtain ⟨j, hj⟩ := h
      have he (k : J) : node i k = (x : V) ↔ k = j :=
        ⟨fun hk => hinj i (hk.trans hj.symm), fun hk => hk ▸ hj⟩
      rw [ite_eq_left (show ∃ j, node i j = (x : V) from ⟨j, hj⟩)]
      simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have h' (j : J) : node i j ≠ (x : V) := fun hj => h ⟨j, hj⟩
      rw [ite_eq_right h]
      simp only [h', ite_false, Finset.sum_const_zero]
  have hWeighted :
      (∑ i, w i * ∑ j, coeff (node i j) ^ 2) = ∑ x : S, patchWeight x * a x ^ 2 := by
    calc
      _ = ∑ i, ∑ x : S, w i * (∑ j, if node i j = (x : V) then a x ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [hEntry]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ x : S, ∑ i, w i * (if ∃ j, node i j = (x : V) then a x ^ 2 else 0) := by
        rw [Finset.sum_comm]
        simp only [hHit]
      _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [mul_ite, mul_zero, patchWeight, incident, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split <;> simp
  have hpatchLower (x : S) : η * h ^ 3 ≤ patchWeight x := by
    obtain ⟨i, j, hj⟩ := hcover x
    have hmem : i ∈ incident x := Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨j, hj⟩⟩
    have hle : w i ≤ ∑ i ∈ incident x, w i :=
      Finset.single_le_sum (fun i _ => show 0 ≤ w i from ENNReal.toReal_nonneg) hmem
    exact (hvol i).trans hle
  have hpatchUpper (x : S) : patchWeight x ≤ (4 * Real.pi / 3) * h ^ 3 := by
    apply M.sum_incident_cell_volume_le hh hdiam x (incident x)
    intro i hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
    exact hj ▸ hn i j
  have hI : (∫ x in (Ω : Set V), u x ^ 2) = ∑ i, ∫ x in (M.cell i : Set V), u x ^ 2 := by
    have hint : Integrable (fun x => u x ^ 2)
        (Measure.sum fun i => volume.restrict (M.cell i : Set V)) := by
      rwa [Measure.sum_fintype, ← M.volume_restrict_eq_sum]
    rw [M.volume_restrict_eq_sum, ← Measure.sum_fintype, integral_sum_measure hint, tsum_fintype]
  have hl : c * (∑ i, w i * ∑ j, coeff (node i j) ^ 2) ≤
      ∑ i, ∫ x in (M.cell i : Set V), u x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact hloc i
  have hr : (∑ i, ∫ x in (M.cell i : Set V), u x ^ 2) ≤
      C * (∑ i, w i * ∑ j, coeff (node i j) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact hupper i
  rw [hWeighted] at hl hr
  rw [hI]
  constructor
  · refine le_trans ?_ hl
    rw [mul_assoc c η, mul_assoc c, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hpatchLower x) (sq_nonneg _)) hc
  · refine hr.trans ?_
    calc
      _ ≤ C * ∑ x, ((4 * Real.pi / 3) * h ^ 3) * a x ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hpatchUpper x) (sq_nonneg _)) hC
      _ = _ := by rw [← Finset.mul_sum]; ring

end AffineCellPartition

end
