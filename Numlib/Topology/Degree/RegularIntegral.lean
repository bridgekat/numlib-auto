/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.RegularHomotopy

/-!
# Integrals of the signed Jacobian near a regular fiber
-/

open Bornology MeasureTheory Metric Set Topology
open scoped ContDiff

namespace BrouwerDegree

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A compact regular fiber in the interior has finitely many disjoint
inverse sheets over a sufficiently small common target ball. The sign
of the derivative determinant on each sheet equals its sign at the root. -/
theorem exists_regular_fiber_sheets {g : E → E} {K : Set E} {p : E}
    (hK : IsCompact K) (hg : ContDiff ℝ 1 g)
    (hint : ∀ x ∈ K, g x = p → x ∈ interior K)
    (hreg : ∀ x ∈ K, g x = p → (fderiv ℝ g x).det ≠ 0) :
    ∃ r > (0 : ℝ), ∃ V : {x ∈ K | g x = p} → Set E,
      (∀ x, IsOpen (V x) ∧ V x ⊆ K ∧ InjOn g (V x) ∧ g '' V x = ball p r ∧
        ∀ y ∈ V x, if 0 < (fderiv ℝ g x).det then 0 < (fderiv ℝ g y).det
          else (fderiv ℝ g y).det < 0) ∧
      Pairwise (fun x y ↦ Disjoint (V x) (V y)) ∧ K ∩ g ⁻¹' ball p r = ⋃ x, V x := by
  classical
  let A : Set E := {x ∈ K | g x = p}
  have hA : A.Finite := finite_regular_fiber_inter_compact hK hg hreg
  let : Finite A := hA.to_subtype
  have hchart (x : A) : ∃ e : OpenPartialHomeomorph E E, (x : E) ∈ e.source ∧
      (e : E → E) = g := by
    have hInj : Function.Injective (fderiv ℝ g x) :=
      LinearMap.ker_eq_bot.mp (by
        by_contra hn
        exact hreg x x.2.1 x.2.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
    let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ g x).toLinearMap hInj).toContinuousLinearEquiv
    have hd : HasFDerivAt g (L : E →L[ℝ] E) x :=
      (hg.differentiable one_ne_zero x).hasFDerivAt
    exact ⟨hg.contDiffAt.toOpenPartialHomeomorph g hd one_ne_zero,
      hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd one_ne_zero, rfl⟩
  choose e hxe heg using hchart
  obtain ⟨D, hD, hd⟩ := hA.t2_separation
  let J (y : E) := (fderiv ℝ g y).det
  have hJ : Continuous J := ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by simp))
  let S (x : A) := if 0 < J x then J ⁻¹' Ioi 0 else J ⁻¹' Iio 0
  have hSo (x : A) : IsOpen (S x) := by
    by_cases hx : 0 < J x
    · simpa only [S, ite_eq_left hx] using isOpen_Ioi.preimage hJ
    · simpa only [S, ite_eq_right hx] using isOpen_Iio.preimage hJ
  have hxS (x : A) : (x : E) ∈ S x := by
    by_cases hx : 0 < J x
    · simpa only [S, ite_eq_left hx, mem_preimage, mem_Ioi] using hx
    · have hn : J x < 0 := lt_of_le_of_ne (le_of_not_gt hx) (hreg x x.2.1 x.2.2)
      simpa only [S, ite_eq_right hx, mem_preimage, mem_Iio] using hn
  let U (x : A) := D x ∩ ((e x).source ∩ (interior K ∩ S x))
  have hU (x : A) : IsOpen (U x) :=
    (hD x).2.inter ((e x).open_source.inter (isOpen_interior.inter (hSo x)))
  have hxU (x : A) : (x : E) ∈ U x :=
    ⟨(hD x).1, hxe x, hint x x.2.1 x.2.2, hxS x⟩
  have hUK (x : A) : U x ⊆ K := fun _ hy ↦ interior_subset hy.2.2.1
  have hUe (x : A) : U x ⊆ (e x).source := fun _ hy ↦ hy.2.1
  have hginj (x : A) : InjOn g (U x) := by
    rw [← heg x]
    exact (e x).injOn.mono (hUe x)
  have hgo (x : A) : IsOpen (g '' U x) := by
    rw [← heg x]
    exact ((e x).isOpen_image_iff_of_subset_source (hUe x)).mpr (hU x)
  have hpU (x : A) : p ∈ g '' U x := ⟨x, hxU x, x.2.2⟩
  let C := K \ ⋃ x, U x
  have hC : IsCompact C := hK.diff (isOpen_iUnion hU)
  have hpC : p ∉ g '' C := by
    rintro ⟨y, ⟨hyK, hy⟩, hgy⟩
    let x : A := ⟨y, hyK, hgy⟩
    exact hy (mem_iUnion.mpr ⟨x, hxU x⟩)
  let B := (g '' C)ᶜ ∩ ⋂ x, g '' U x
  have hBo : IsOpen B := (hC.image hg.continuous).isClosed.isOpen_compl.inter
    (isOpen_iInter_of_finite hgo)
  have hpB : p ∈ B := ⟨hpC, mem_iInter.mpr hpU⟩
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hBo p hpB
  let V (x : A) := U x ∩ g ⁻¹' ball p r
  refine ⟨r, hr, V, ?_, ?_, ?_⟩
  · intro x
    refine ⟨(hU x).inter (isOpen_ball.preimage hg.continuous),
      inter_subset_left.trans (hUK x), (hginj x).mono inter_subset_left, ?_, ?_⟩
    · refine subset_antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact hy.2
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := mem_iInter.mp (hrB hy).2 x
        exact ⟨z, ⟨hz, hy⟩, rfl⟩
    · intro y hy
      have hs : y ∈ S x := hy.1.2.2.2
      by_cases hx : 0 < J x
      · simpa only [S, J, ite_eq_left hx, mem_preimage, mem_Ioi] using hs
      · simpa only [S, J, ite_eq_right hx, mem_preimage, mem_Iio] using hs
  · intro x y hxy
    have hxy' : (x : E) ≠ (y : E) := fun h ↦ hxy (Subtype.ext h)
    exact (hd x.2 y.2 hxy').mono (fun _ hx ↦ hx.1.1) (fun _ hy ↦ hy.1.1)
  · ext y
    constructor
    · rintro ⟨hyK, hy⟩
      have hu : y ∈ ⋃ x, U x := by
        by_contra hn
        exact (hrB hy).1 ⟨y, ⟨hyK, hn⟩, rfl⟩
      obtain ⟨x, hx⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨x, hx, hy⟩
    · intro hy
      obtain ⟨x, hx⟩ := mem_iUnion.mp hy
      exact ⟨hUK x hx.1, hx.2⟩

/-- The signed count of an interior regular fiber is the coefficient
relating a localized test-function integral to the corresponding signed
Jacobian integral. The target ball can be chosen before the test function. -/
theorem exists_regularSignedCount_eq_integral {g : E → E} {K : Set E} {p : E}
    (hK : IsCompact K) (hg : ContDiff ℝ 1 g)
    (hint : ∀ x ∈ K, g x = p → x ∈ interior K)
    (hreg : ∀ x ∈ K, g x = p → (fderiv ℝ g x).det ≠ 0) :
    ∃ r > (0 : ℝ), ∀ w : E → ℝ, Continuous w → (∀ y ∉ ball p r, w y = 0) →
      (∫ x in K, (fderiv ℝ g x).det * w (g x)) =
        (regularSignedCount g K p : ℝ) * ∫ y, w y := by
  classical
  let A : Set E := {x ∈ K | g x = p}
  have hfin : A.Finite := finite_regular_fiber_inter_compact hK hg hreg
  let : Fintype A := hfin.fintype
  obtain ⟨r, hr, V, hV, hdis, hcover⟩ := exists_regular_fiber_sheets hK hg hint hreg
  refine ⟨r, hr, fun w hw hzero ↦ ?_⟩
  let J (x : E) := (fderiv ℝ g x).det
  let L (x : E) := J x * w (g x)
  let σ (x : A) : ℝ := if 0 < J x then 1 else -1
  let S := ⋃ x, V x
  have hJ : Continuous J := ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by simp))
  have hL : Continuous L := hJ.mul (hw.comp hg.continuous)
  have hLK : IntegrableOn L K := hL.continuousOn.integrableOn_compact hK
  have hcover' : K ∩ g ⁻¹' ball p r = S := hcover
  have hS : S ⊆ K := hcover' ▸ inter_subset_left
  have hLS : ∫ x in K, L x = ∫ x in S, L x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hS
    intro x hx
    have hn : g x ∉ ball p r := fun hxb ↦ hx.2 (hcover' ▸ ⟨hx.1, hxb⟩)
    exact mul_eq_zero_of_right _ (hzero _ hn)
  have hsheet (x : A) : ∫ y in V x, L y = σ x * ∫ y in ball p r, w y := by
    obtain ⟨ho, _, hi, he, hsgn⟩ := hV x
    have heq : EqOn L (fun y ↦ σ x * (|J y| * w (g y))) (V x) := by
      intro y hy
      have hh := hsgn y hy
      by_cases hp : 0 < J x
      · have hpos : 0 < J y := by simpa only [J, ite_eq_left hp] using hh
        simp only [L, σ, ite_eq_left hp, one_mul, abs_of_nonneg hpos.le]
      · have hneg : J y < 0 := by simpa only [J, ite_eq_right hp] using hh
        simp only [L, σ, ite_eq_right hp, abs_of_neg hneg, neg_mul, one_mul, neg_neg]
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet
      (fun y _ ↦ (hg.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt) hi w
    rw [he] at hcov
    rw [setIntegral_congr_fun ho.measurableSet heq, integral_const_mul, hcov]
    rfl
  have hsum : (∑ x : A, σ x) = (regularSignedCount g K p : ℝ) := by
    rw [regularSignedCount_eq_sum hfin, Int.cast_sum,
      Finset.sum_subtype hfin.toFinset (fun _ ↦ hfin.mem_toFinset)]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : 0 < J x <;> simp [σ, J, hx]
  have hwB : ∫ y, w y = ∫ y in ball p r, w y := by
    rw [← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
      (fun y hy ↦ hzero y hy.2)
  change (∫ x in K, L x) = _
  rw [hLS, integral_iUnion_fintype (fun x ↦ (hV x).1.measurableSet) hdis
    (fun x ↦ hLK.mono_set (hV x).2.1)]
  simp only [hsheet, ← Finset.sum_mul, hwB]
  exact congrArg (fun q : ℝ ↦ q * ∫ y in ball p r, w y) hsum

end BrouwerDegree
