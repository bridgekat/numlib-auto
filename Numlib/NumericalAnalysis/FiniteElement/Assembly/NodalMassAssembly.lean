/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Global mass bounds for conforming nodal data

The coefficient weight of a physical node is the sum of the volumes of its
incident cells. A cell of bounded diameter lies in the corresponding ball
around the node. Disjoint cell interiors bound the total patch weight by the
ball volume.
-/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

/-- A bounded cell of diameter at most $h$ lies in the closed ball of
radius $h$ about any point of its closure. -/
theorem FiniteElement.subset_closedBall_of_mem_closure_of_diam_le {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure K)
    {h : ℝ} (hh : Metric.diam K ≤ h) : K ⊆ Metric.closedBall x h := by
  intro y hy
  rw [Metric.mem_closedBall]
  have h := Metric.dist_le_diam_of_mem hK.closure (subset_closure hy) hx
  rw [Metric.diam_closure] at h
  exact h.trans hh

namespace FiniteElement

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- For disjoint bounded cells incident to a point, the sum of their volumes is
bounded by the volume of the ball with the common diameter. -/
theorem sum_incident_cell_volume_le {I : Type*} (cell : I → Opens E)
    (hbounded : ∀ i, Bornology.IsBounded (cell i : Set E))
    (hdisjoint : Pairwise (Function.onFun Disjoint (fun i => (cell i : Set E))))
    {h : ℝ} (hdiam : ∀ i, Metric.diam (cell i : Set E) ≤ h) (x : E)
    (s : Finset I) (hs : ∀ i ∈ s, x ∈ closure (cell i : Set E)) :
    ∑ i ∈ s, (volume (cell i : Set E)).toReal ≤ (volume (Metric.closedBall x h)).toReal := by
  classical
  let U := ⋃ i : s, (cell i.val : Set E)
  have hB : U ⊆ Metric.closedBall x h := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    exact subset_closedBall_of_mem_closure_of_diam_le (hbounded i.val)
      (hs i.val i.property) (hdiam i.val) hi
  have hvol : (volume U).toReal = ∑ i ∈ s, (volume (cell i : Set E)).toReal := by
    have hid : Pairwise (Function.onFun Disjoint (fun i : s => (cell i.val : Set E))) := by
      intro i j hij
      exact hdisjoint (fun he => hij (Subtype.ext he))
    rw [show U = ⋃ i : s, (cell i.val : Set E) from rfl,
      measure_iUnion hid (fun i => (cell i.val).isOpen.measurableSet), tsum_fintype,
      ENNReal.toReal_sum (fun i _ =>
        (hbounded i.val).measure_lt_top.ne)]
    exact Finset.sum_attach s (fun i => (volume (cell i : Set E)).toReal)
  rw [← hvol]
  exact ENNReal.toReal_mono Metric.isBounded_closedBall.measure_lt_top.ne (measure_mono hB)

/-- Reference-cell mass bounds pass to the assembled finite element. Each
coefficient is weighted by the volumes of the incident cells. -/
theorem nodalMass_bounds_of_local {Ω : Opens E} {I J : Type*} [Fintype I] [Fintype J]
    (cell : I → Opens E)
    (hmeasure : volume.restrict (Ω : Set E) = ∑ i, volume.restrict (cell i : Set E))
    (hbounded : ∀ i, Bornology.IsBounded (cell i : Set E))
    (hdisjoint : Pairwise (Function.onFun Disjoint (fun i => (cell i : Set E))))
    {S : Set E} [Fintype S] (node : I → J → E)
    (hinj : ∀ i, Function.Injective (node i))
    (hn : ∀ i j, node i j ∈ closure (cell i : Set E))
    (hcover : ∀ x : S, ∃ i j, node i j = (x : E))
    {h lower upper c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hdiam : ∀ i, Metric.diam (cell i : Set E) ≤ h)
    (hvol : ∀ i, lower ≤ (volume (cell i : Set E)).toReal)
    (hball : ∀ x : S, (volume (Metric.closedBall (x : E) h)).toReal ≤ upper)
    (a : S → ℝ) (coeff u : E → ℝ) (ha : ∀ x : S, coeff x = a x)
    (hzero : EqOn coeff 0 Sᶜ)
    (hu : Integrable (fun x => u x ^ 2) (volume.restrict (Ω : Set E)))
    (hloc : ∀ i,
      c * (volume (cell i : Set E)).toReal * (∑ j, coeff (node i j) ^ 2) ≤
        ∫ x in (cell i : Set E), u x ^ 2)
    (hupper : ∀ i, (∫ x in (cell i : Set E), u x ^ 2) ≤
      C * (volume (cell i : Set E)).toReal * ∑ j, coeff (node i j) ^ 2) :
    c * lower * (∑ x, a x ^ 2) ≤ (∫ x in (Ω : Set E), u x ^ 2) ∧
      (∫ x in (Ω : Set E), u x ^ 2) ≤ C * upper * ∑ x, a x ^ 2 := by
  classical
  let w (i : I) := (volume (cell i : Set E)).toReal
  let incident (x : S) : Finset I := Finset.univ.filter (fun i => ∃ j, node i j = (x : E))
  let patchWeight (x : S) : ℝ := ∑ i ∈ incident x, w i
  have hEntry (i : I) (j : J) :
      coeff (node i j) ^ 2 = ∑ x : S, if node i j = (x : E) then a x ^ 2 else 0 := by
    by_cases hmem : node i j ∈ S
    · let x : S := ⟨node i j, hmem⟩
      have he (y : S) : node i j = (y : E) ↔ x = y := by
        exact ⟨fun eq => Subtype.ext eq, fun eq => congrArg Subtype.val eq⟩
      simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact congrArg (fun t : ℝ => t ^ 2) (ha x)
    · have he (x : S) : node i j ≠ (x : E) := fun hr => hmem (hr.symm ▸ x.property)
      have hz : coeff (node i j) = 0 := hzero hmem
      simp [he, hz]
  have hHit (i : I) (x : S) :
      (∑ j, if node i j = (x : E) then a x ^ 2 else 0) =
        if ∃ j, node i j = (x : E) then a x ^ 2 else 0 := by
    by_cases h : ∃ j, node i j = (x : E)
    · obtain ⟨j, hj⟩ := h
      have he (k : J) : node i k = (x : E) ↔ k = j :=
        ⟨fun hk => hinj i (hk.trans hj.symm), fun hk => hk ▸ hj⟩
      rw [ite_eq_left (show ∃ j, node i j = (x : E) from ⟨j, hj⟩)]
      simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have h' (j : J) : node i j ≠ (x : E) := fun hj => h ⟨j, hj⟩
      rw [ite_eq_right h]
      simp only [h', ite_false, Finset.sum_const_zero]
  have hWeighted :
      (∑ i, w i * ∑ j, coeff (node i j) ^ 2) = ∑ x : S, patchWeight x * a x ^ 2 := by
    calc
      _ = ∑ i, ∑ x : S, w i * (∑ j, if node i j = (x : E) then a x ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [hEntry]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ x : S, ∑ i, w i * (if ∃ j, node i j = (x : E) then a x ^ 2 else 0) := by
        rw [Finset.sum_comm]
        simp only [hHit]
      _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [mul_ite, mul_zero, patchWeight, incident, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split <;> simp
  have hpatchLower (x : S) : lower ≤ patchWeight x := by
    obtain ⟨i, j, hj⟩ := hcover x
    have hmem : i ∈ incident x := Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨j, hj⟩⟩
    have hle : w i ≤ ∑ i ∈ incident x, w i :=
      Finset.single_le_sum (fun i _ => show 0 ≤ w i from ENNReal.toReal_nonneg) hmem
    exact (hvol i).trans hle
  have hpatchUpper (x : S) : patchWeight x ≤ upper := by
    refine (sum_incident_cell_volume_le cell hbounded hdisjoint hdiam x (incident x) ?_).trans
      (hball x)
    intro i hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
    exact hj ▸ hn i j
  have hI : (∫ x in (Ω : Set E), u x ^ 2) = ∑ i, ∫ x in (cell i : Set E), u x ^ 2 := by
    have hint : Integrable (fun x => u x ^ 2)
        (Measure.sum fun i => volume.restrict (cell i : Set E)) := by
      rwa [Measure.sum_fintype, ← hmeasure]
    rw [hmeasure, ← Measure.sum_fintype, integral_sum_measure hint, tsum_fintype]
  have hl : c * (∑ i, w i * ∑ j, coeff (node i j) ^ 2) ≤
      ∑ i, ∫ x in (cell i : Set E), u x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact hloc i
  have hr : (∑ i, ∫ x in (cell i : Set E), u x ^ 2) ≤
      C * (∑ i, w i * ∑ j, coeff (node i j) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact hupper i
  rw [hWeighted] at hl hr
  rw [hI]
  constructor
  · refine le_trans ?_ hl
    rw [mul_assoc c, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hpatchLower x) (sq_nonneg _)) hc
  · refine hr.trans ?_
    calc
      _ ≤ C * ∑ x, (upper) * a x ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hpatchUpper x) (sq_nonneg _)) hC
      _ = _ := by rw [← Finset.mul_sum]; ring

end FiniteElement
end
