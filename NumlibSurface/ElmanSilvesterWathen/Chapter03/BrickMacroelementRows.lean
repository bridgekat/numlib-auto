/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Pi
import NumlibSurface.ElmanSilvesterWathen.Chapter01.BrickInterpolation

/-! # Cartesian brick midpoint divergence rows -/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set
open scoped Interval

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem axisBox_integral_prod {d : ℕ} (a b : Fin d → ℝ) (f : Fin d → ℝ → ℝ) :
    (∫ x in (axisBox a b : Set (EuclideanSpace ℝ (Fin d))), ∏ i, f i (x i)) =
      ∏ i, ∫ t in Ioo (a i) (b i), f i t := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let s : Set (Fin d → ℝ) := Set.pi Set.univ (fun i => Ioo (a i) (b i))
  have he : e ⁻¹' s = (axisBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp [s, e]
  rw [← he]
  calc
    _ = (∫ x in s, ∏ i, f i (x i)) :=
      (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
        e.measurableEmbedding (fun x => ∏ i, f i (x i)) s
    _ = _ := by
      have hm : (volume : Measure (Fin d → ℝ)) =
          Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := volume_pi
      dsimp only [s]
      rw [hm, Measure.restrict_pi_pi]
      exact integral_fintype_prod_eq_prod f

/-- The affine shape on an interval, with value one at the endpoint selected
by the octant sign. The sign is negative below the common node and positive
above it. -/
def stokesBrickLinearHat (sign h t : ℝ) : ℝ :=
  (1 + sign) / 2 - (sign / h) * t

/-- The local nodal affine shape interpolates the selected endpoint. -/
theorem stokesBrickLinearHat_endpoints {h : ℝ} (hh : 0 < h) :
    stokesBrickLinearHat 1 h 0 = 1 ∧ stokesBrickLinearHat 1 h h = 0 ∧
      stokesBrickLinearHat (-1) h 0 = 0 ∧ stokesBrickLinearHat (-1) h h = 1 := by
  simp [stokesBrickLinearHat, div_mul_cancel₀ _ hh.ne', inv_mul_cancel₀ hh.ne']

private theorem stokesBrickLinearHat_integral (sign : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t in Ioo 0 h, stokesBrickLinearHat sign h t) = h / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
  change (∫ t in (0 : ℝ)..h, (1 + sign) / 2 - (sign / h) * t) = _
  have hlin : IntervalIntegrable (fun t : ℝ => (sign / h) * t) volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hlin,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, smul_eq_mul]
  field_simp [hh.ne']
  ring

/-- On a brick with one corner at the origin, this trilinear function
represents the center-node shape of the surrounding two-by-two-by-two patch.
Each coordinate sign chooses the appropriate endpoint of the local interval. -/
def stokesBrickMacroelementCenterShape (sign h : Fin 3 → ℝ) (x : V) : ℝ :=
  ∏ i, stokesBrickLinearHat (sign i) (h i) (x i)

private theorem stokesBrickMacroelementCenterShape_partial (sign h : Fin 3 → ℝ)
    (x : V) (a : Fin 3) :
    fderiv ℝ (stokesBrickMacroelementCenterShape sign h) x (EuclideanSpace.single a 1) =
      -(sign a / h a) * ∏ j ∈ Finset.univ.erase a, stokesBrickLinearHat (sign j) (h j) (x j) := by
  let L (i : Fin 3) : V →L[ℝ] ℝ :=
    -(sign i / h i) • EuclideanSpace.proj i
  have hL (i : Fin 3) : HasFDerivAt
      (fun z : V => stokesBrickLinearHat (sign i) (h i) (z i)) (L i) x := by
    have hc : HasFDerivAt (L i) (L i) x := (L i).hasFDerivAt
    convert hc.const_add ((1 + sign i) / 2) using 1
    · funext z
      simp [stokesBrickLinearHat, L, add_comm, sub_eq_add_neg]
  have hd := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hL i)
  change HasFDerivAt (stokesBrickMacroelementCenterShape sign h) _ x at hd
  rw [hd.fderiv, sum_apply, Finset.sum_eq_single a]
  · simp [L, mul_comm]
  · intro i _ hi
    simp [L, hi]
  · simp

/-- The negative integrated derivative of the actual trilinear center-node
shape on one physical Cartesian brick is the oriented quarter face area. -/
theorem stokesBrickMacroelementCenterShape_pressureRow
    (sign h : Fin 3 → ℝ) (hh : ∀ i, 0 < h i) (a : Fin 3) :
    -(∫ x in (axisBox (fun _ => 0) h : Set V),
        fderiv ℝ (stokesBrickMacroelementCenterShape sign h) x (EuclideanSpace.single a 1)) =
      sign a * (∏ j ∈ Finset.univ.erase a, h j) / 4 := by
  let f (i : Fin 3) : ℝ → ℝ := if i = a then fun _ => -(sign a / h a)
    else stokesBrickLinearHat (sign i) (h i)
  have hf (x : V) :
      fderiv ℝ (stokesBrickMacroelementCenterShape sign h) x (EuclideanSpace.single a 1) =
        ∏ i, f i (x i) := by
    rw [stokesBrickMacroelementCenterShape_partial,
      ← Finset.mul_prod_erase Finset.univ (fun i => f i (x i)) (Finset.mem_univ a)]
    simp only [f, eq_self, ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp only [ite_eq_right (Finset.mem_erase.mp hi).1]
  simp_rw [hf]
  rw [axisBox_integral_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have h₀ : (∫ t in Ioo 0 (h a), f a t) = -sign a := by
    simp only [f, eq_self, ite_true, setIntegral_const,
      Real.volume_real_Ioo_of_le (hh a).le, sub_zero, smul_eq_mul]
    field_simp [(hh a).ne']
  have hrest :
      (∏ j ∈ Finset.univ.erase a, ∫ t in Ioo 0 (h j), f j t) =
        ∏ j ∈ Finset.univ.erase a, h j / 2 := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [f, ite_eq_right (Finset.mem_erase.mp hj).1]
    exact stokesBrickLinearHat_integral _ (hh j)
  rw [h₀, hrest, Finset.prod_div_distrib, Finset.prod_const]
  have hcard : (Finset.univ.erase a).card = 2 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  rw [hcard]
  ring

/-- The flat area measure in the two tangential coordinates of a brick face.
For an interior face orthogonal to `a`, its tangential lengths are `h (a.succAbove j)`. -/
def stokesBrickMacroelementFaceMeasure (h : Fin 3 → ℝ) (a : Fin 3) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (axisBox (fun _ => 0) (fun j => h (a.succAbove j)) :
    Set (EuclideanSpace ℝ (Fin 2)))

/-- The total face measure is the physical area, the product of the tangential lengths. -/
theorem stokesBrickMacroelementFaceMeasure_real_univ (h : Fin 3 → ℝ)
    (hh : ∀ a, 0 < h a) (a : Fin 3) :
    (stokesBrickMacroelementFaceMeasure h a).real univ = ∏ j : Fin 2, h (a.succAbove j) := by
  calc
    _ = ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂stokesBrickMacroelementFaceMeasure h a := by
      rw [integral_const, smul_eq_mul, mul_one]
    _ = _ := by
      change (∫ _x in (axisBox (fun _ => 0) (fun j => h (a.succAbove j)) :
        Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ)) = _
      have hlen (j : Fin 2) : (∫ _t in Ioo 0 (h (a.succAbove j)), (1 : ℝ)) =
          h (a.succAbove j) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (hh _).le, sub_zero, smul_eq_mul, mul_one]
      simpa only [Finset.prod_const_one, hlen] using
        (axisBox_integral_prod (fun _ : Fin 2 => 0) (fun j => h (a.succAbove j))
          (fun _ _ => 1))

end
end ElmanSilvesterWathen.Chapter03
