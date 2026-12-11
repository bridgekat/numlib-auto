/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.LineSecant
import Numlib.Analysis.Convex.ConnectedCaratheodory
import Numlib.Analysis.Convex.IntegralFiniteDimensional

/-!
# The finite Clarke mean-value formula
-/

open Filter MeasureTheory Metric Set Topology
open scoped Interval NNReal Topology

namespace FacchineiPang.Chapter07

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 7.1.16** of [facchinei2003finite]. The vector secant is a convex
combination of at most `m` generalized Jacobians evaluated on the segment direction. -/
theorem proposition_7_1_16_at_most {G : E → F} {U : Set E} {x y : E} {K : ℝ≥0}
    (hm : 0 < m) (hU : IsOpen U) (hG : LipschitzOnWith K G U) (hxy : segment ℝ x y ⊆ U) :
    ∃ (l : ℕ), l ≤ m ∧ ∃ (z : Fin l → E) (A : Fin l → E →L[ℝ] F) (w : Fin l → ℝ),
      (∀ i, z i ∈ openSegment ℝ x y ∧ A i ∈ clarkeJacobianWithin G U (z i) ∧ 0 ≤ w i) ∧
      ∑ i, w i = 1 ∧ G y - G x = ∑ i, w i • A i (y - x) := by
  classical
  let d := y - x
  let path (t : ℝ) := x + t • d
  let f := G ∘ path
  let S := ⋃ z ∈ openSegment ℝ x y, (fun A : E →L[ℝ] F => A d) '' clarkeJacobianWithin G U z
  have hLip : LocallyLipschitzOn U G := fun _ _ => ⟨K, U, self_mem_nhdsWithin, hG⟩
  have hS : IsPreconnected S := isPreconnected_clarkeJacobianWithin_apply_union
    (convex_openSegment (𝕜 := ℝ) x y).isPreconnected (openSegment_subset_segment ℝ x y |>.trans hxy)
    hU hLip d
  have hpath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ U := hxy (by
    simpa only [path, d, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using
      lineMap_mem_segment ℝ x y ht)
  have hpath' {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : path t ∈ openSegment ℝ x y := by
    simpa only [path, d, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using
      lineMap_mem_openSegment ℝ x y ht
  have hp : LipschitzWith ‖d‖₊ path := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    change dist (x + s • d) (x + t • d) ≤ _
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, mul_comm]
    rfl
  have hf : LipschitzOnWith (K * ‖d‖₊) f (Icc 0 1) := hG.comp hp.lipschitzOnWith (fun _ => hpath)
  have hfdiff : ∀ᵐ t : ℝ, t ∈ Ioo 0 1 → DifferentiableAt ℝ f t := by
    filter_upwards [(hf.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_of_mem
      (μ := volume)] with t ht htI
    exact (ht htI).differentiableAt (isOpen_Ioo.mem_nhds htI)
  let q (i : Fin m) (t : ℝ) := f t i
  let v (t : ℝ) : F := WithLp.toLp 2 (fun i => deriv (q i) t)
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hAC (i : Fin m) : AbsolutelyContinuousOnInterval (q i) 0 1 := by
    let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i
    have hLipQ := p.lipschitzWith.comp_lipschitzOnWith hf
    rw [← uIcc_of_le zero_le_one] at hLipQ
    exact hLipQ.absolutelyContinuousOnInterval
  have hvI (i : Fin m) : Integrable (fun t => v t i) μ := (hAC i).intervalIntegrable_deriv.1
  have hvi : Integrable v μ := Integrable.of_eval_piLp hvI
  have hvS : ∀ᵐ t ∂μ, v t ∈ S := by
    rw [show μ = volume.restrict (Ioo (0 : ℝ) 1) from
      (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfdiff] with t ht hdiff
    have hd := (hdiff ht).hasDerivAt
    have he : v t = deriv f t := by
      ext i
      let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i
      exact (p.hasFDerivAt.comp_hasDerivAt t hd).deriv
    have hshift : HasDerivAt (fun s : ℝ => t + s) 1 0 :=
      (hasDerivAt_const 0 t).add (hasDerivAt_id 0) |>.congr_deriv (zero_add 1)
    have hline : HasRightLineDerivAt G (v t) (path t) d := by
      rw [he, HasRightLineDerivAt]
      have hds : HasDerivAt f (deriv f t) (t + 0) := by simpa only [add_zero] using hd
      have hh := (hds.scomp 0 hshift).hasDerivWithinAt (s := Ici 0)
      have hfun : (fun s : ℝ => G (path t + s • d)) = f ∘ (fun s : ℝ => t + s) := by
        funext s
        simp only [f, Function.comp_apply, path, add_smul, add_assoc]
      rw [hfun]
      simpa only [add_zero, one_smul] using hh
    have htSeg := hpath' ht
    exact mem_iUnion₂.mpr ⟨path t, htSeg, hasRightLineDerivAt_mem_clarkeJacobian_apply
      hU (hxy (openSegment_subset_segment ℝ _ _ htSeg)) hLip hline⟩
  have hsec : ∫ t, v t ∂μ = G y - G x := by
    ext i
    rw [eval_integral_piLp hvI]
    change (∫ t in Ioc (0 : ℝ) 1, deriv (q i) t) = (G y - G x) i
    rw [← intervalIntegral.integral_of_le zero_le_one, (hAC i).integral_deriv_eq_sub]
    have he : x + (y - x) = y := by abel
    simp only [q, f, Function.comp_apply, path, zero_smul, add_zero, one_smul, d, he,
      PiLp.sub_apply]
  have hconv := (convex_convexHull ℝ S).integral_mem_of_finiteDimensional hvi
    (hvS.mono fun _ ht => subset_convexHull ℝ S ht)
  rw [hsec] at hconv
  obtain ⟨T, hTS, hTcard, hT⟩ := exists_finset_card_le_finrank_of_mem_convexHull_of_isPreconnected
    hS hconv (by simpa using hm)
  have hmT : T.card ≤ m := by simpa using hTcard
  rw [Finset.convexHull_eq] at hT
  obtain ⟨w, hw, hsum, heq⟩ := hT
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at heq
  have hWitness (i : T) : ∃ z ∈ openSegment ℝ x y,
      ∃ A ∈ clarkeJacobianWithin G U z, A d = (i : F) := by
    obtain ⟨z, hz, A, hA, he⟩ := mem_iUnion₂.mp (hTS i.2)
    exact ⟨z, hz, A, hA, he⟩
  choose z hz A hA hEq using hWitness
  let e : T ≃ Fin T.card := (Fintype.equivFin T).trans (finCongr (Fintype.card_coe T))
  refine ⟨T.card, hmT, z ∘ e.symm, A ∘ e.symm, fun i => w (e.symm i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hz _, hA _, hw _ (e.symm i).2⟩
  · rw [e.symm.sum_comp (fun i : T => w i), Finset.sum_coe_sort T w]
    exact hsum
  · change G y - G x = ∑ i, w (e.symm i) • A (e.symm i) d
    simp_rw [hEq]
    rw [e.symm.sum_comp (fun i : T => w i • (i : F)), Finset.sum_coe_sort T (fun i => w i • i)]
    exact heq.symm

/-- The finite sum in **Proposition 7.1.16** of [facchinei2003finite] has `m`
terms after padding the convex combination with zero weights. -/
theorem proposition_7_1_16 {G : E → F} {U : Set E} {x y : E} {K : ℝ≥0}
    (hm : 0 < m) (hU : IsOpen U) (hG : LipschitzOnWith K G U) (hxy : segment ℝ x y ⊆ U) :
    ∃ (z : Fin m → E) (A : Fin m → E →L[ℝ] F) (w : Fin m → ℝ),
      (∀ i, z i ∈ openSegment ℝ x y ∧ A i ∈ clarkeJacobianWithin G U (z i) ∧ 0 ≤ w i) ∧
      ∑ i, w i = 1 ∧ G y = G x + ∑ i, w i • A i (y - x) := by
  obtain ⟨l, hl, z, A, w, hw, hsum, heq⟩ := proposition_7_1_16_at_most hm hU hG hxy
  have hlpos : 0 < l := Nat.pos_of_ne_zero fun h => by
    subst l
    simp at hsum
  let i₀ : Fin l := ⟨0, hlpos⟩
  let e : Fin m ≃ (Fin l ⊕ Fin (m - l)) :=
    (finCongr (Nat.add_sub_of_le hl)).symm.trans finSumFinEquiv.symm
  let z' : Fin l ⊕ Fin (m - l) → E := Sum.elim z (fun _ => z i₀)
  let A' : Fin l ⊕ Fin (m - l) → E →L[ℝ] F := Sum.elim A (fun _ => A i₀)
  let w' : Fin l ⊕ Fin (m - l) → ℝ := Sum.elim w (fun _ => 0)
  have hdata (i : Fin l ⊕ Fin (m - l)) : z' i ∈ openSegment ℝ x y ∧
      A' i ∈ clarkeJacobianWithin G U (z' i) ∧ 0 ≤ w' i := by
    rcases i with j | j
    · exact hw j
    · exact ⟨(hw i₀).1, (hw i₀).2.1, le_rfl⟩
  have hsum' : ∑ i, w' i = 1 := by
    rw [Fintype.sum_sum_type]
    simpa only [w', Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero] using hsum
  have heq' : G y - G x = ∑ i, w' i • A' i (y - x) := by
    rw [Fintype.sum_sum_type]
    simpa only [w', A', Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
      using heq
  refine ⟨z' ∘ e, A' ∘ e, w' ∘ e, fun i => hdata (e i), (e.sum_comp w').trans hsum', ?_⟩
  have h := heq'.trans (e.sum_comp (fun i => w' i • A' i (y - x))).symm
  exact sub_eq_iff_eq_add'.mp h

end FacchineiPang.Chapter07
