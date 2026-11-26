/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodPhysicalRows
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodScaledPlate

/-! # Translated and scaled physical Taylor–Hood cell pairings -/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace MeasureTheory Polynomial Set

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Physical coordinates normalized from the lower corner of a Cartesian brick. -/
def stokesBrickUnitCoordinates (lo h : Fin 3 → ℝ) (x : V) : V :=
  WithLp.toLp 2 (fun k => (x k - lo k) / h k)

/-- Pull an interval integral back by its actual positive affine width. -/
theorem stokesBrickScaledInterval_integral (f : ℝ → ℝ) (s h : ℝ) (hh : 0 < h) :
    (∫ t in Ioo s (s + h), f ((t - s) / h)) = h * ∫ t in Ioo (0 : ℝ) 1, f t := by
  have han : (0 : ℝ) ≤ 1 := by norm_num
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_div_sub f hh.ne']
  have he : (s + h) / h - s / h = 1 := by rw [add_div, div_self hh.ne']; ring
  rw [sub_self, he, intervalIntegral.integral_of_le han, integral_Ioc_eq_integral_Ioo]
  rfl

/-- A partial derivative of a physical Q₂ shape scales inversely with the
width of its own coordinate interval. -/
theorem stokesBrickScaledQ2Shape_partial (lo h : Fin 3 → ℝ)
    (a : Fin 3 → Fin 3) (x : V) (j : Fin 3) :
    fderiv ℝ (stokesUnitBrickQ2Shape a ∘ stokesBrickUnitCoordinates lo h) x (single j 1) =
      ((stokesUnitP2Polynomial (a j)).derivative.eval ((x j - lo j) / h j) / h j) *
        ∏ i ∈ Finset.univ.erase j, (stokesUnitP2Polynomial (a i)).eval ((x i - lo i) / h i) := by
  let L (i : Fin 3) : V →L[ℝ] ℝ :=
    ((stokesUnitP2Polynomial (a i)).derivative.eval ((x i - lo i) / h i) / h i) •
      EuclideanSpace.proj i
  have hL (i : Fin 3) : HasFDerivAt
      (fun z : V => (stokesUnitP2Polynomial (a i)).eval ((z i - lo i) / h i)) (L i) x := by
    let P : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have hP := (P.hasFDerivAt (x := x)).sub_const (lo i)
    have hd := (hP.const_smul (h i)⁻¹)
    have hp := (stokesUnitP2Polynomial (a i)).hasDerivAt ((h i)⁻¹ * (x i - lo i))
    simpa [L, P, Function.comp_def, Pi.smul_apply, div_eq_inv_mul, smul_smul, mul_comm]
      using hp.comp_hasFDerivAt x hd
  have hd := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hL i)
  change HasFDerivAt (stokesUnitBrickQ2Shape a ∘ stokesBrickUnitCoordinates lo h) _ x at hd
  rw [hd.fderiv, sum_apply, Finset.sum_eq_single j]
  · simp [L, mul_comm]
  · intro i _ hi
    simp [L, hi]
  · simp

set_option maxHeartbeats 1500000 in
-- Separate the three normalized interval factors before applying the unit moments.
/-- The physical local pressure pairing on an arbitrary translated, positive-width
Cartesian brick. The result is the product of the three scaled moments divided by six. -/
theorem stokesBrickScaledCell_pairing (lo h : Fin 3 → ℝ) (hh : ∀ k, 0 < h k)
    (a : Fin 3 → Fin 3) (b : Fin 3 → Fin 2) (j : Fin 3) :
    (∫ x in (axisBox lo (lo + h) : Set V),
      fderiv ℝ (stokesUnitBrickQ2Shape a ∘ stokesBrickUnitCoordinates lo h) x (single j 1) *
        stokesUnitBrickQ1Shape b (stokesBrickUnitCoordinates lo h x)) =
      ∏ k, stokesBrickScaledAxisMoment (decide (j = k)) (h k) (a k) (b k) / 6 := by
  classical
  let g (k : Fin 3) (t : ℝ) : ℝ := (if j = k then
      (stokesUnitP2Polynomial (a k)).derivative.eval t / h k
      else (stokesUnitP2Polynomial (a k)).eval t) * (stokesUnitP1Polynomial (b k)).eval t
  let f (k : Fin 3) (t : ℝ) : ℝ := g k ((t - lo k) / h k)
  have hf (x : V) :
      fderiv ℝ (stokesUnitBrickQ2Shape a ∘ stokesBrickUnitCoordinates lo h) x (single j 1) *
          stokesUnitBrickQ1Shape b (stokesBrickUnitCoordinates lo h x) = ∏ k, f k (x k) := by
    let D (k : Fin 3) : ℝ := if j = k then
      (stokesUnitP2Polynomial (a k)).derivative.eval ((x k - lo k) / h k) / h k
      else (stokesUnitP2Polynomial (a k)).eval ((x k - lo k) / h k)
    have he : (∏ k, f k (x k)) =
        (∏ k, D k) * stokesUnitBrickQ1Shape b (stokesBrickUnitCoordinates lo h x) :=
      Finset.prod_mul_distrib
    rw [he, stokesBrickScaledQ2Shape_partial,
      ← Finset.mul_prod_erase Finset.univ D (a := j) (Finset.mem_univ j)]
    have hj : D j = (stokesUnitP2Polynomial (a j)).derivative.eval ((x j - lo j) / h j) / h j := by
      simp [D]
    rw [hj]
    congr 2
    apply Finset.prod_congr rfl
    intro k hk
    exact (ite_eq_right (Ne.symm (Finset.mem_erase.mp hk).1)).symm
  simp_rw [hf]
  rw [integral_axisBox_prod]
  apply Finset.prod_congr rfl
  intro k _
  change (∫ t in Ioo (lo k) (lo k + h k), g k ((t - lo k) / h k)) = _
  rw [stokesBrickScaledInterval_integral (g k) _ _ (hh k)]
  by_cases hk : j = k
  · simp only [hk, ite_mul, ↓reduceIte, stokesBrickScaledAxisMoment, decide_true, g]
    simp_rw [div_eq_mul_inv _ (h k), mul_right_comm _ (h k)⁻¹]
    rw [integral_mul_const, stokesUnitP2P1Derivative_integral]
    field_simp [(hh k).ne']
  · simp only [ite_mul, hk, ↓reduceIte, stokesBrickScaledAxisMoment, decide_false,
      Bool.false_eq_true, Matrix.smul_apply, smul_eq_mul, g]
    rw [stokesUnitP2P1Mass_integral]
    ring

end
end ElmanSilvesterWathen.Chapter03
