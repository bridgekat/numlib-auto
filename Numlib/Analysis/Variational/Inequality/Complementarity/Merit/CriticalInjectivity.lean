/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.CriticalCone
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Differential
import Numlib.Analysis.Variational.Inequality.Sensitivity.PolyhedralLinearization

/-!
# Critical normal-map injectivity and Fischer–Burmeister row models
-/

open ConvexAnalysis Numlib.Optimization Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}

private theorem max_zero_sub_max_neg_zero (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem min_max_zero_eq_zero_of_mul_nonpos {u v : ℝ} (h : u * v ≤ 0) :
    min (max u 0) (max v 0) = 0 := by
  by_cases hu : 0 < u
  · rw [max_eq_right (nonpos_of_mul_nonpos_right h hu), min_eq_right (le_max_right _ _)]
  · rw [max_eq_right (le_of_not_gt hu), min_eq_left (le_max_right _ _)]

/-- A direction with zero field image on the free coordinates, zero primal
component on the fixed coordinates, and nonpositive coordinate products
on the degenerate coordinates must be zero when the critical normal map
is injective. -/
theorem eq_zero_of_criticalNormalMap_injective_of_sign
    (hx : IsNonlinearSolution F x) {A : E →L[ℝ] E}
    (hI : Function.Injective (variationalInequalityNormalMap
      (criticalConeAt (nonnegOrthant ι) x (-F x)) A))
    (v : E) (hfree : ∀ i, 0 < x i → A v i = 0)
    (hfixed : ∀ i, 0 < F x i → v i = 0)
    (hdeg : ∀ i, x i = 0 → F x i = 0 → v i * A v i ≤ 0) : v = 0 := by
  let C := criticalConeAt (nonnegOrthant ι) x (-F x)
  have hbase := isNonlinearSolution_iff.mp hx
  have hK : Polyhedral (nonnegOrthant ι) := polyhedral_nonnegOrthant
  have hC : Polyhedral C := hK.criticalConeAt (mem_nonnegOrthant_iff.mpr fun i => (hbase i).1) _
  have hC0 : (0 : E) ∈ C := (mem_criticalConeAt_nonnegOrthant_iff hx).mpr (by simp)
  have hne : C.Nonempty := ⟨0, hC0⟩
  let p (w : E) : E := WithLp.toLp 2 (fun i => if F x i = 0 then max (w i) 0 else 0)
  let q (w : E) : E := WithLp.toLp 2 (fun i => if x i = 0 then max (A w i) 0 else 0)
  let y (w : E) := p w - q w
  have hP (w : E) (hs : ∀ i, x i = 0 → F x i = 0 → w i * A w i ≤ 0) :
      bestApprox C (y w) = p w := by
    have hvi : IsVariationalInequalitySolution (fun _ : E => q w) 0 0 C (p w) := by
      apply (isVariationalInequalitySolution_criticalConeAt_nonnegOrthant_iff hx).mpr
      refine ⟨fun i hi => ?_, fun i hxi hFi => ?_, fun i hi => ?_⟩
      · simp [q, hi.ne']
      · simp only [q, p, hxi, hFi, ite_true]
        rw [min_comm]
        exact min_max_zero_eq_zero_of_mul_nonpos (hs i hxi hFi)
      · simp [p, hi.ne']
    exact (sub_eq_zero.mp
      ((isVariationalInequalitySolution_iff_naturalMap_eq_zero hne hC.isClosed hC.convex).mp
        hvi)).symm
  have hpv : p v - p (-v) = v := by
    ext i
    by_cases hi : F x i = 0
    · simp only [p, PiLp.sub_apply, PiLp.neg_apply, hi, ite_true]
      exact max_zero_sub_max_neg_zero (v i)
    · have hvi := hfixed i (lt_of_le_of_ne (hbase i).2.1 (Ne.symm hi))
      simp [p, hi, hvi]
  have hqv : q v - q (-v) = A v := by
    ext i
    by_cases hi : x i = 0
    · simp only [q, PiLp.sub_apply, PiLp.neg_apply, hi, ite_true, map_neg]
      exact max_zero_sub_max_neg_zero (A v i)
    · have hvi := hfree i (lt_of_le_of_ne (hbase i).1 (Ne.symm hi))
      simp [q, hi, hvi]
  have hneg (i : ι) (hxi : x i = 0) (hFi : F x i = 0) : (-v) i * A (-v) i ≤ 0 := by
    simpa only [map_neg, PiLp.neg_apply, neg_mul_neg] using hdeg i hxi hFi
  have hN (w : E) (hs : ∀ i, x i = 0 → F x i = 0 → w i * A w i ≤ 0) :
      variationalInequalityNormalMap C A (y w) = A (p w) - q w := by
    rw [variationalInequalityNormalMap, hP w hs]
    dsimp only [y]
    abel
  have he : variationalInequalityNormalMap C A (y v) =
      variationalInequalityNormalMap C A (y (-v)) := by
    rw [hN v hdeg, hN (-v) hneg, ← sub_eq_zero, sub_sub_sub_comm, ← map_sub, hpv, hqv, sub_self]
  have hy := hI he
  have hproj := congrArg (bestApprox C) hy
  rw [hP v hdeg, hP (-v) hneg] at hproj
  exact hpv.symm.trans (sub_eq_zero.mpr hproj)

private theorem fb_row_mul_nonpos {p c : ℝ × ℝ} (hc : IsFischerBurmeisterWeights p c)
    {u v : ℝ} (he : c.1 * u + c.2 * v = 0) : u * v ≤ 0 := by
  have ha := hc.bounds.1
  have hb := hc.bounds.2.1
  have hstrict : c.1 < 0 ∨ c.2 < 0 := by
    by_contra! hn
    have h₁ : c.1 = 0 := le_antisymm ha hn.1
    have h₂ : c.2 = 0 := le_antisymm hb hn.2
    have hd := hc.1
    norm_num [h₁, h₂] at hd
  rcases hstrict with h | h
  · have hh := congrArg (fun r : ℝ => v * r) he
    have hm := mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg v)
    by_contra! hp
    nlinarith only [hh, hm, mul_neg_of_neg_of_pos h hp]
  · have hh := congrArg (fun r : ℝ => u * r) he
    have hm := mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg u)
    by_contra! hp
    nlinarith only [hh, hm, mul_neg_of_neg_of_pos h hp]

/-- An injective normal map on the orthant critical cone makes every
joint Fischer–Burmeister row model nonsingular. -/
theorem isUnit_fischerBurmeisterLinearModel_of_criticalNormalMap_injective
    (hx : IsNonlinearSolution F x) {H : E →L[ℝ] E}
    (hH : IsFischerBurmeisterLinearModel F x H)
    (hI : Function.Injective (variationalInequalityNormalMap
      (criticalConeAt (nonnegOrthant ι) x (-F x)) (fderiv ℝ F x))) : IsUnit H := by
  obtain ⟨c, hc, he⟩ := hH
  let A := fderiv ℝ F x
  have hbase := isNonlinearSolution_iff.mp hx
  have hker (v : E) (hv : H v = 0) : v = 0 := by
    have hr (i : ι) : (c i).1 * v i + (c i).2 * A v i = 0 := by
      rw [← he, hv, PiLp.zero_apply]
    have hfree (i : ι) (hi : 0 < x i) : A v i = 0 := by
      have hFi := (mul_eq_zero.mp (hbase i).2.2).resolve_left hi.ne'
      have hc' := (hc i).2 (by simp [hi.ne'])
      rw [hFi, fischerBurmeisterWeights, fischerBurmeisterRadius] at hc'
      simp only [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hi.le,
        div_self hi.ne', sub_self, zero_div, zero_sub] at hc'
      simpa only [hc', Prod.fst, Prod.snd, zero_mul, zero_add, neg_one_mul, neg_eq_zero] using hr i
    have hfixed (i : ι) (hi : 0 < F x i) : v i = 0 := by
      have hxi := (mul_eq_zero.mp (hbase i).2.2).resolve_right hi.ne'
      have hc' := (hc i).2 (by simp [hi.ne'])
      rw [hxi, fischerBurmeisterWeights, fischerBurmeisterRadius] at hc'
      simp only [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hi.le,
        div_self hi.ne', sub_self, zero_div, zero_sub] at hc'
      simpa only [hc', Prod.fst, Prod.snd, zero_mul, add_zero, neg_one_mul, neg_eq_zero] using hr i
    exact eq_zero_of_criticalNormalMap_injective_of_sign hx hI v hfree hfixed
      (fun i _ _ => fb_row_mul_nonpos (hc i) (hr i))
  have hinj : Function.Injective H := fun u v huv =>
    sub_eq_zero.mp (hker (u - v) (by rw [map_sub, huv, sub_self]))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj, H.toLinearMap.injective_iff_surjective.mp hinj⟩

end Complementarity
