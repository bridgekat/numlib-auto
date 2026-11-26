/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodScaledCell

/-! # Exact Q₂ center moments against the four affine brick pressure modes -/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace MeasureTheory Polynomial Set

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The constant mode and the three centered coordinate modes on a unit brick. -/
def stokesBrickUnitAffineMode (d : Option (Fin 3)) (y : V) : ℝ :=
  d.elim 1 fun k => 2 * y k - 1

private theorem mode_eq_prod (d : Option (Fin 3)) (y : V) :
    stokesBrickUnitAffineMode d y = ∏ k : Fin 3, if d = some k then 2 * y k - 1 else 1 := by
  cases d with
  | none => simp [stokesBrickUnitAffineMode]
  | some a =>
    rw [Finset.prod_eq_single a]
    · simp [stokesBrickUnitAffineMode]
    · intro k _ h
      simp [Ne.symm h]
    · simp

private def centerFactor (diff : Bool) (t : ℝ) : ℝ :=
  if diff then (stokesUnitP2Polynomial 1).derivative.eval t else (stokesUnitP2Polynomial 1).eval t

private theorem centerFactor_continuous (diff : Bool) : Continuous (centerFactor diff) := by
  cases diff <;> exact Polynomial.continuous _

private theorem centerFactor_moment (diff linear : Bool) :
    (∫ t in Ioo (0 : ℝ) 1, centerFactor diff t * (if linear then 2 * t - 1 else 1)) =
      if diff then (if linear then -(4 / 3 : ℝ) else 0) else if linear then 0 else 2 / 3 := by
  let f (i : Fin 2) (t : ℝ) := centerFactor diff t * (stokesUnitP1Polynomial i).eval t
  have hf (i : Fin 2) : IntegrableOn (f i) (Ioo (0 : ℝ) 1) :=
    (((centerFactor_continuous diff).mul (Polynomial.continuous _)).continuousOn.integrableOn_Icc)
      |>.mono_set Ioo_subset_Icc_self
  have hsum (t : ℝ) : f 0 t + f 1 t = centerFactor diff t := by
    simp [f, stokesUnitP1Polynomial]
    ring
  have hdiff (t : ℝ) : f 1 t - f 0 t = centerFactor diff t * (2 * t - 1) := by
    simp [f, stokesUnitP1Polynomial]
    ring
  cases linear
  · simp only [Bool.false_eq_true, ite_false, mul_one, ← hsum]
    rw [integral_add (hf 0) (hf 1)]
    cases diff <;> simp only [f, centerFactor, Bool.false_eq_true, ite_false, ite_true,
      stokesUnitP2P1Mass_integral, stokesUnitP2P1Derivative_integral] <;>
      norm_num [stokesUnitP2P1Mass, stokesUnitP2P1Derivative]
  · simp only [ite_true, ← hdiff]
    rw [integral_sub (hf 1) (hf 0)]
    cases diff <;> simp only [f, centerFactor, Bool.false_eq_true, ite_false, ite_true,
      stokesUnitP2P1Mass_integral, stokesUnitP2P1Derivative_integral] <;>
      norm_num [stokesUnitP2P1Mass, stokesUnitP2P1Derivative]

set_option maxHeartbeats 1300000 in
-- Separate the normal derivative and the two tangential masses in physical coordinates.
/-- The center divergence test sees just the matching centered linear
pressure mode. The coefficient is minus `16 / 27` times the normal face area. -/
theorem stokesBrickCenterAffineMode_pairing (lo h : Fin 3 → ℝ) (hh : ∀ k, 0 < h k)
    (a : Fin 3) (d : Option (Fin 3)) :
    (∫ x in (axisBox lo (lo + h) : Set V),
      stokesBrickUnitAffineMode d (stokesBrickUnitCoordinates lo h x) *
        fderiv ℝ (stokesUnitBrickQ2Shape (fun _ => 1) ∘ stokesBrickUnitCoordinates lo h)
          x (single a 1)) =
      if d = some a then -(16 / 27 : ℝ) * ∏ k ∈ Finset.univ.erase a, h k else 0 := by
  classical
  let g (k : Fin 3) (t : ℝ) :=
    (if k = a then centerFactor true t / h k else centerFactor false t) *
      (if d = some k then 2 * t - 1 else 1)
  let f (k : Fin 3) (t : ℝ) := g k ((t - lo k) / h k)
  have hf (x : V) :
      stokesBrickUnitAffineMode d (stokesBrickUnitCoordinates lo h x) *
        fderiv ℝ (stokesUnitBrickQ2Shape (fun _ => 1) ∘ stokesBrickUnitCoordinates lo h)
          x (single a 1) = ∏ k, f k (x k) := by
    let D (k : Fin 3) := if k = a then centerFactor true ((x k - lo k) / h k) / h k
      else centerFactor false ((x k - lo k) / h k)
    have hD : fderiv ℝ (stokesUnitBrickQ2Shape (fun _ => 1) ∘ stokesBrickUnitCoordinates lo h)
        x (single a 1) = ∏ k, D k := by
      rw [stokesBrickScaledQ2Shape_partial,
        ← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ a)]
      simp only [D, eq_self, ite_true, centerFactor, Bool.false_eq_true, ite_false]
      congr 1
      exact Finset.prod_congr rfl fun k hk => by rw [ite_eq_right (Finset.mem_erase.mp hk).1]
    rw [mode_eq_prod, hD, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
  simp_rw [hf]
  rw [integral_axisBox_prod]
  have hn : (∫ t in Ioo (lo a) ((lo + h) a), f a t) =
      if d = some a then -(4 / 3 : ℝ) else 0 := by
    change (∫ t in Ioo (lo a) (lo a + h a), g a ((t - lo a) / h a)) = _
    rw [stokesBrickScaledInterval_integral (g a) _ _ (hh a)]
    simp only [g, eq_self, ite_true, div_eq_mul_inv _ (h a), mul_right_comm _ (h a)⁻¹,
      integral_mul_const, ← mul_assoc, mul_right_comm (h a), mul_inv_cancel₀ (hh a).ne', one_mul]
    simpa using centerFactor_moment true (decide (d = some a))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), hn]
  by_cases hd : d = some a
  · rw [ite_eq_left hd, ite_eq_left hd]
    have ht (k : Fin 3) (hk : k ∈ Finset.univ.erase a) :
        (∫ t in Ioo (lo k) ((lo + h) k), f k t) = h k * (2 / 3) := by
      change (∫ t in Ioo (lo k) (lo k + h k), g k ((t - lo k) / h k)) = _
      rw [stokesBrickScaledInterval_integral (g k) _ _ (hh k)]
      have hka := (Finset.mem_erase.mp hk).1
      congr 1
      simpa [g, hd, hka, Ne.symm hka] using centerFactor_moment false false
    rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Finset.univ.erase a).card = 2 := by simp
    rw [hcard]
    ring
  · simp [hd]

end
end ElmanSilvesterWathen.Chapter03
