/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.BrickTaylorHoodScaledCell

/-! # Cartesian Q₂ face-center shapes and their oriented physical moments -/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace MeasureTheory Polynomial Set

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The reference slot of the Q₂ center of a brick face. -/
def stokesBrickFaceQ2Slot (a : Fin 3) (upper : Bool) : Fin 3 → Fin 3 :=
  fun k => if k = a then (if upper then 2 else 0) else 1

/-- The physical box volume is the product of the three widths. -/
theorem stokesBrickAxisBox_volumeReal (lo w : Fin 3 → ℝ) (hw : ∀ k, 0 < w k) :
    volume.real (axisBox lo (lo + w) : Set V) = ∏ k, w k := by
  have hlen (k : Fin 3) : (∫ _t in Ioo (lo k) ((lo + w) k), (1 : ℝ)) = w k := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le ?_, smul_eq_mul, mul_one]
    · exact add_sub_cancel_left _ _
    · change lo k ≤ lo k + w k
      linarith only [(hw k).le]
  have he := integral_axisBox_prod lo (lo + w) (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, hlen] at he
  rwa [setIntegral_const, smul_eq_mul, mul_one] at he

private theorem unit_split (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in Ioo (0 : ℝ) 1, f t) =
      (∫ t in Ioo (0 : ℝ) 1, f t * (stokesUnitP1Polynomial 0).eval t) +
      ∫ t in Ioo (0 : ℝ) 1, f t * (stokesUnitP1Polynomial 1).eval t := by
  have hi (j : Fin 2) : IntegrableOn (fun t => f t * (stokesUnitP1Polynomial j).eval t)
      (Ioo (0 : ℝ) 1) :=
    ((hf.mul (Polynomial.continuous _)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← integral_add (hi 0) (hi 1)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp [stokesUnitP1Polynomial]; ring

private theorem midpointIntegral :
    (∫ t in Ioo (0 : ℝ) 1, (stokesUnitP2Polynomial 1).eval t) = 2 / 3 := by
  rw [unit_split _ (Polynomial.continuous _), stokesUnitP2P1Mass_integral,
    stokesUnitP2P1Mass_integral]
  norm_num [stokesUnitP2P1Mass]

private theorem endpointDerivativeIntegral (upper : Bool) :
    (∫ t in Ioo (0 : ℝ) 1, (stokesUnitP2Polynomial (if upper then 2 else 0)).derivative.eval t) =
      if upper then 1 else -1 := by
  rw [unit_split _ (Polynomial.continuous _), stokesUnitP2P1Derivative_integral,
    stokesUnitP2P1Derivative_integral]
  cases upper <;> norm_num [stokesUnitP2P1Derivative]

set_option maxHeartbeats 1500000 in
-- Separate the endpoint derivative and the two tangential midpoint integrals.
/-- The integrated normal derivative of the physical Q₂ face-center
shape is the signed four ninths of the physical face area. -/
theorem stokesBrickFaceQ2_integral_partial (lo w : Fin 3 → ℝ) (hw : ∀ k, 0 < w k)
    (a : Fin 3) (upper : Bool) :
    (∫ x in (axisBox lo (lo + w) : Set V),
      fderiv ℝ (stokesUnitBrickQ2Shape (stokesBrickFaceQ2Slot a upper) ∘
        stokesBrickUnitCoordinates lo w) x (single a 1)) =
      (if upper then (4 / 9 : ℝ) else -(4 / 9)) * ∏ k ∈ Finset.univ.erase a, w k := by
  classical
  let g (k : Fin 3) (t : ℝ) : ℝ := if k = a then
    (stokesUnitP2Polynomial (if upper then 2 else 0)).derivative.eval t / w k
    else (stokesUnitP2Polynomial 1).eval t
  let f (k : Fin 3) (t : ℝ) : ℝ := g k ((t - lo k) / w k)
  have hpoint (x : V) :
      fderiv ℝ (stokesUnitBrickQ2Shape (stokesBrickFaceQ2Slot a upper) ∘
        stokesBrickUnitCoordinates lo w) x (single a 1) = ∏ k, f k (x k) := by
    rw [stokesBrickScaledQ2Shape_partial, ← Finset.mul_prod_erase Finset.univ
      (fun k => f k (x k)) (a := a) (Finset.mem_univ a)]
    have ha : stokesBrickFaceQ2Slot a upper a = if upper then 2 else 0 := by
      simp [stokesBrickFaceQ2Slot]
    rw [ha]
    have hnormal : f a (x a) =
        (stokesUnitP2Polynomial (if upper then 2 else 0)).derivative.eval
          ((x a - lo a) / w a) / w a := by
      simp [f, g]
    rw [hnormal]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hka := (Finset.mem_erase.mp hk).1
    simp only [stokesBrickFaceQ2Slot, f, g, ite_eq_right hka]
  simp_rw [hpoint]
  rw [integral_axisBox_prod, ← Finset.mul_prod_erase Finset.univ
    (fun k => ∫ t in Ioo (lo k) ((lo + w) k), f k t) (a := a) (Finset.mem_univ a)]
  have hnorm : (∫ t in Ioo (lo a) ((lo + w) a), f a t) = if upper then 1 else -1 := by
    change (∫ t in Ioo (lo a) (lo a + w a), g a ((t - lo a) / w a)) = _
    rw [stokesBrickScaledInterval_integral _ _ _ (hw a)]
    simp only [g, ite_eq_left rfl]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, endpointDerivativeIntegral]
    field_simp [(hw a).ne']
  have htang :
      (∏ k ∈ Finset.univ.erase a, ∫ t in Ioo (lo k) ((lo + w) k), f k t) =
        ∏ k ∈ Finset.univ.erase a, w k * (2 / 3) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hka := (Finset.mem_erase.mp hk).1
    change (∫ t in Ioo (lo k) (lo k + w k), g k ((t - lo k) / w k)) = _
    rw [stokesBrickScaledInterval_integral _ _ _ (hw k)]
    simp only [g, ite_eq_right hka, midpointIntegral]
  rw [hnorm, htang, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : (Finset.univ.erase a).card = 2 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  rw [hcard]
  cases upper <;> norm_num <;> ring

end
end ElmanSilvesterWathen.Chapter03
