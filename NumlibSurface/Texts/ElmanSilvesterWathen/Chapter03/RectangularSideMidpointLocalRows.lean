/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleEdgeBubbleBounds
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleCoordinates
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.RectangleVertexPaths
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter03.RectangularDiscontinuousPressure

/-!
# Elman, Silvester and Wathen, Chapter 3: Physical normal row of a rectangular midpoint bubble

The normal derivative of the midpoint shape has a constant-pressure moment of two thirds of the
signed side length. Its scaled normal slope moment is four ninths of that length, and its tangential
slope moment vanishes. This material accompanies Chapter 3 of [elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter03

open Chapter01 EuclideanSpace MeasureTheory Set SobolevMultiIndex

noncomputable section

local notation "V" => FlowSpace 2

/-- Coordinate of the axis normal to the physical side. -/
def stokesRectSideNormalCoord : Fin 4 → Fin 2 := ![1, 0, 1, 0]

/-- Positive pressure-divergence moments of the unit midpoint test in the
normal coordinate component, for the constant and two reference slopes. -/
def stokesRectSideMidpointRow (T : PoissonRectangle) (a : Fin 4) (b : Fin 3) : ℝ :=
  if b = 0 then (2 / 3) * poissonRectangleSideNormalSign a * poissonRectangleSideLength T a
  else if b = (stokesRectSideNormalCoord a).succ then (4 / 9) * poissonRectangleSideLength T a
  else 0

private abbrev ref (T : PoissonRectangle) (x : V) := T.linearPart.symm (x - T.center)

private theorem ref_coord (T : PoissonRectangle) (x : V) (k : Fin 2) :
    ref T x k = (x k - T.center k) / (![T.width / 2, T.height / 2] : Fin 2 → ℝ) k := by
  have hpos : 0 < (![T.width / 2, T.height / 2] : Fin 2 → ℝ) k := by
    fin_cases k
    · exact div_pos T.width_pos (by norm_num)
    · exact div_pos T.height_pos (by norm_num)
  apply (eq_div_iff hpos.ne').mpr
  rw [mul_comm, ← PoissonRectangle.linearPart_apply, T.linearPart.apply_symm_apply]
  rfl

private abbrev pressureShape (T : PoissonRectangle) :=
  stokesRectPMinusOneShape (T.coordLower 0, T.coordLower 1) T.width T.height

private theorem pressureShape_eq_ref (T : PoissonRectangle) (x : V) (b : Fin 3) :
    pressureShape T b x = ![1, ref T x 0, ref T x 1] b := by
  fin_cases b
  · rfl
  · change 2 * (x 0 - (T.center 0 - T.width / 2)) / T.width - 1 = ref T x 0
    rw [ref_coord, Matrix.cons_val_zero]
    field_simp [T.width_pos.ne']
    ring
  · change 2 * (x 1 - (T.center 1 - T.height / 2)) / T.height - 1 = ref T x 1
    rw [ref_coord, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [T.height_pos.ne']
    ring

private theorem reference_linear_integral : (∫ t in Ioo (-1 : ℝ) 1, t) = 0 := by
  have h (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    norm_num
  rw [rectangleReferenceInterval_integral_eq_sub
    (show Continuous (fun t : ℝ => t) from continuous_id) h]
  norm_num

/-- Both reference-coordinate slope functions have zero integral on the
physical rectangle. Thus the constant coefficient is the cell mean. -/
theorem stokesRectPhysicalSlope_integral_zero (T : PoissonRectangle) (a : Fin 2) :
    (∫ x in (T.cell : Set V), pressureShape T a.succ x) = 0 := by
  simp only [pressureShape_eq_ref]
  fin_cases a
  · change (∫ x in (T.cell : Set V), ref T x 0) = 0
    rw [show (fun x : V => ref T x 0) = (fun x => ref T x 0 * 1) by simp,
      poissonRectangle_integral_separable T (fun t => t) (fun _ => 1)]
    simp only [reference_linear_integral, zero_mul, mul_zero]
  · change (∫ x in (T.cell : Set V), ref T x 1) = 0
    rw [show (fun x : V => ref T x 1) = (fun x => 1 * ref T x 1) by simp,
      poissonRectangle_integral_separable T (fun _ => 1) (fun t => t)]
    simp only [reference_linear_integral, mul_zero]

private def midFactor (x : ℝ) : ℝ := 1 - x ^ 2

private def endpointDeriv (σ x : ℝ) : ℝ := x + σ / 2

private theorem midFactor_hasDerivAt (x : ℝ) : HasDerivAt midFactor (-2 * x) x := by
  unfold midFactor
  convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1
  norm_num

private theorem midFactor_integral : (∫ x in Ioo (-1 : ℝ) 1, midFactor x) = 4 / 3 := by
  simpa [midFactor] using affineSideResidual_weighted_square_integral 1 0

private theorem mul_midFactor_integral :
    (∫ x in Ioo (-1 : ℝ) 1, x * midFactor x) = 0 := by
  let F (x : ℝ) := x ^ 2 / 2 - x ^ 4 / 4
  have hF (x : ℝ) : HasDerivAt F (x * midFactor x) x := by
    convert (((hasDerivAt_pow 2 x).div_const 2).sub
      ((hasDerivAt_pow 4 x).div_const 4)) using 1
    unfold midFactor
    push_cast
    ring
  rw [rectangleReferenceInterval_integral_eq_sub (by unfold midFactor; fun_prop) hF]
  norm_num [F]

private theorem endpointDeriv_integral (σ : ℝ) :
    (∫ x in Ioo (-1 : ℝ) 1, endpointDeriv σ x) = σ := by
  change (∫ x in Ioo (-1 : ℝ) 1, x + σ / 2) = σ
  rw [rectangleReferenceInterval_integral_eq_sub (by fun_prop)
    (sideBubbleEndpointFactor_hasDerivAt σ)]
  unfold sideBubbleEndpointFactor
  ring

private theorem mul_endpointDeriv_integral (σ : ℝ) :
    (∫ x in Ioo (-1 : ℝ) 1, x * endpointDeriv σ x) = 2 / 3 := by
  let F (x : ℝ) := x ^ 3 / 3 + σ * x ^ 2 / 4
  have hF (x : ℝ) : HasDerivAt F (x * endpointDeriv σ x) x := by
    convert (((hasDerivAt_pow 3 x).div_const 3).add
      (((hasDerivAt_pow 2 x).const_mul σ).div_const 4)) using 1
    unfold endpointDeriv
    push_cast
    ring
  rw [rectangleReferenceInterval_integral_eq_sub (by unfold endpointDeriv; fun_prop) hF]
  norm_num [F]

private theorem horizontal_moments (T : PoissonRectangle) (σ : ℝ) (b : Fin 3) :
    (∫ x in (T.cell : Set V), pressureShape T b x *
      ((2 / T.height) * (midFactor (ref T x 0) * endpointDeriv σ (ref T x 1)))) =
      ![(2 / 3) * σ * T.width, 0, (4 / 9) * T.width] b := by
  have h (f g : ℝ → ℝ) :
      (∫ x in (T.cell : Set V), (2 / T.height) * (f (ref T x 0) * g (ref T x 1))) =
        T.width / 2 * ((∫ t in Ioo (-1 : ℝ) 1, f t) * (∫ t in Ioo (-1 : ℝ) 1, g t)) := by
    rw [integral_const_mul, poissonRectangle_integral_separable T f g]
    field_simp [T.height_pos.ne']
    ring
  simp only [pressureShape_eq_ref]
  fin_cases b
  · change (∫ x in (T.cell : Set V), 1 *
        ((2 / T.height) * (midFactor (ref T x 0) * endpointDeriv σ (ref T x 1)))) =
        (2 / 3) * σ * T.width
    simp only [one_mul]
    rw [h midFactor (endpointDeriv σ), midFactor_integral, endpointDeriv_integral]
    ring
  · change (∫ x in (T.cell : Set V), ref T x 0 *
        ((2 / T.height) * (midFactor (ref T x 0) * endpointDeriv σ (ref T x 1)))) = 0
    calc
      _ = ∫ x in (T.cell : Set V), (2 / T.height) *
          (((ref T x 0) * midFactor (ref T x 0)) * endpointDeriv σ (ref T x 1)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = 0 := by rw [h (fun t => t * midFactor t) (endpointDeriv σ),
        mul_midFactor_integral, zero_mul, mul_zero]
  · change (∫ x in (T.cell : Set V), ref T x 1 *
        ((2 / T.height) * (midFactor (ref T x 0) * endpointDeriv σ (ref T x 1)))) = _
    calc
      _ = ∫ x in (T.cell : Set V), (2 / T.height) *
          (midFactor (ref T x 0) * (ref T x 1 * endpointDeriv σ (ref T x 1))) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = _ := by
        rw [h midFactor (fun t => t * endpointDeriv σ t), midFactor_integral,
          mul_endpointDeriv_integral]
        change T.width / 2 * (4 / 3 * (2 / 3)) = (4 / 9) * T.width
        ring

private theorem vertical_moments (T : PoissonRectangle) (σ : ℝ) (b : Fin 3) :
    (∫ x in (T.cell : Set V), pressureShape T b x *
      ((2 / T.width) * (endpointDeriv σ (ref T x 0) * midFactor (ref T x 1)))) =
      ![(2 / 3) * σ * T.height, (4 / 9) * T.height, 0] b := by
  have h (f g : ℝ → ℝ) :
      (∫ x in (T.cell : Set V), (2 / T.width) * (f (ref T x 0) * g (ref T x 1))) =
        T.height / 2 * ((∫ t in Ioo (-1 : ℝ) 1, f t) * (∫ t in Ioo (-1 : ℝ) 1, g t)) := by
    rw [integral_const_mul, poissonRectangle_integral_separable T f g]
    field_simp [T.width_pos.ne']
    ring
  simp only [pressureShape_eq_ref]
  fin_cases b
  · change (∫ x in (T.cell : Set V), 1 *
        ((2 / T.width) * (endpointDeriv σ (ref T x 0) * midFactor (ref T x 1)))) =
        (2 / 3) * σ * T.height
    simp only [one_mul]
    rw [h (endpointDeriv σ) midFactor, midFactor_integral, endpointDeriv_integral]
    ring
  · change (∫ x in (T.cell : Set V), ref T x 0 *
        ((2 / T.width) * (endpointDeriv σ (ref T x 0) * midFactor (ref T x 1)))) =
        (4 / 9) * T.height
    calc
      _ = ∫ x in (T.cell : Set V), (2 / T.width) *
          ((ref T x 0 * endpointDeriv σ (ref T x 0)) * midFactor (ref T x 1)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = _ := by
        rw [h (fun t => t * endpointDeriv σ t) midFactor, midFactor_integral,
          mul_endpointDeriv_integral]
        ring
  · change (∫ x in (T.cell : Set V), ref T x 1 *
        ((2 / T.width) * (endpointDeriv σ (ref T x 0) * midFactor (ref T x 1)))) = 0
    calc
      _ = ∫ x in (T.cell : Set V), (2 / T.width) *
          (endpointDeriv σ (ref T x 0) * (ref T x 1 * midFactor (ref T x 1))) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = _ := by rw [h (endpointDeriv σ) (fun t => t * midFactor t),
        mul_midFactor_integral, mul_zero, mul_zero]

private theorem sideBubble_factor (T : PoissonRectangle) (a : Fin 4) :
    poissonRectangleBubble T (some a) =
      if poissonRectangleSideTangent a = 0 then
        fun x => midFactor (ref T x 0) *
          sideBubbleEndpointFactor (poissonRectangleSideNormalSign a) (ref T x 1)
      else
        fun x => sideBubbleEndpointFactor (poissonRectangleSideNormalSign a) (ref T x 0) *
          midFactor (ref T x 1) := by
  funext x
  by_cases h : poissonRectangleSideTangent a = 0
  · simpa only [ite_eq_left h, poissonRectangleReferenceAffineEdgeBubble, zero_mul, add_zero,
      one_mul, mul_one, affineSideBubbleFactor, midFactor] using
      poissonRectangleReferenceAffineEdgeBubble_factor T a 1 0 x
  · simpa only [ite_eq_right h, poissonRectangleReferenceAffineEdgeBubble, zero_mul, add_zero,
      one_mul, mul_one, affineSideBubbleFactor, midFactor] using
      poissonRectangleReferenceAffineEdgeBubble_factor T a 1 0 x

/-- The normal derivative of the physical midpoint shape has the stated
constant, normal-slope, and tangential-slope pressure moments. -/
theorem stokesRectSideMidpoint_integral (T : PoissonRectangle) (a : Fin 4) (b : Fin 3) :
    (∫ x in (T.cell : Set V), pressureShape T b x * fderiv ℝ
      (poissonRectangleBubble T (some a)) x
        (EuclideanSpace.single (stokesRectSideNormalCoord a) 1)) =
      stokesRectSideMidpointRow T a b := by
  let σ := poissonRectangleSideNormalSign a
  have H (x : V) :=
    (poissonRectangle_separable_partials T midFactor (sideBubbleEndpointFactor σ)
      _ _ midFactor_hasDerivAt (sideBubbleEndpointFactor_hasDerivAt σ) x).2
  have V₁ (x : V) :=
    (poissonRectangle_separable_partials T (sideBubbleEndpointFactor σ) midFactor
      _ _ (sideBubbleEndpointFactor_hasDerivAt σ) midFactor_hasDerivAt x).1
  have hn (e : Fin 4) : stokesRectSideNormalCoord e =
      if poissonRectangleSideTangent e = 0 then 1 else 0 := by revert e; decide
  rw [sideBubble_factor, hn a]
  by_cases ha : poissonRectangleSideTangent a = 0
  · rw [ite_eq_left ha, ite_eq_left ha]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (pressureShape T b x * ·) (H x))).trans ((horizontal_moments T σ b).trans ?_)
    fin_cases a <;> fin_cases b <;> norm_num [σ, stokesRectSideMidpointRow,
      stokesRectSideNormalCoord, poissonRectangleSideLength,
      poissonRectangleSideTangent, Fin.succ] at *
  · rw [ite_eq_right ha, ite_eq_right ha]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (pressureShape T b x * ·) (V₁ x))).trans ((vertical_moments T σ b).trans ?_)
    fin_cases a <;> fin_cases b <;> norm_num [σ, stokesRectSideMidpointRow,
      stokesRectSideNormalCoord, poissonRectangleSideLength,
      poissonRectangleSideTangent, Fin.succ] at *

/-- The row holds for the weak normal derivative of any class represented
by the physical midpoint bubble almost everywhere on the cell. -/
theorem stokesRectSideMidpoint_weakRow (T : PoissonRectangle) (a : Fin 4) (b : Fin 3)
    (v : SobolevEuclidean 2 1 2 T.cell)
    (hv : fn v =ᵐ[volume.restrict (T.cell : Set V)] poissonRectangleBubble T (some a)) :
    (∫ x in (T.cell : Set V),
      stokesRectPMinusOneShape (T.coordLower 0, T.coordLower 1) T.width T.height b x *
        weakDeriv v (MultiIndexLE.single (stokesRectSideNormalCoord a)) x) =
      stokesRectSideMidpointRow T a b := by
  have hc : ContDiff ℝ 1 (poissonRectangleBubble T (some a)) :=
    (referenceTensorShape_contDiff q2Axis (poissonBubbleTensorIndex (some a)) 1).comp
      (T.linearPart.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have he := Elliptic.weakDeriv_single_ae_eq_fderiv_of_contDiffOn T.cell hc.contDiffOn hv
    (stokesRectSideNormalCoord a)
  exact (integral_congr_ae (he.mono fun _ hx => congrArg (_ * ·) hx)).trans
    (stokesRectSideMidpoint_integral T a b)

end

end ElmanSilvesterWathen.Chapter03
