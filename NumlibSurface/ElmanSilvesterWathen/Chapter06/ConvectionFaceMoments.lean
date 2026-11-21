/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularBubbleEstimator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # An affine face residual invisible to the quadratic edge test -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace ElmanSilvesterWathen.Chapter06

open Chapter01 intervalIntegral

noncomputable section

/-- A nonzero affine residual that a single quadratic edge shape fails to
detect. The cubic trace in the second pairing still vanishes at both endpoints. -/
theorem convection_oddFace_pairings :
    (∫ t in (0 : ℝ)..1, (2 * t - 1) * (4 * t * (1 - t))) = 0 ∧
    (∫ t in (0 : ℝ)..1, (2 * t - 1) * ((2 * t - 1) * (4 * t * (1 - t)))) = 2 / 15 := by
  have h₁ : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hp (k : ℕ) : IntervalIntegrable (fun t : ℝ => t ^ k) volume 0 1 :=
    (continuous_id.pow k).intervalIntegrable _ _
  have hlin : (∫ t in (0 : ℝ)..1, 4 * t) = 2 := calc
    _ = 4 * (∫ t in (0 : ℝ)..1, id t) := intervalIntegral.integral_const_mul 4 id
    _ = 2 := by
      change 4 * (∫ t in (0 : ℝ)..1, t) = 2
      rw [integral_id]
      norm_num
  constructor
  · simp_rw [show ∀ t : ℝ, (2 * t - 1) * (4 * t * (1 - t)) =
      (-8 * t ^ 3 + 12 * t ^ 2) - 4 * t by intro t; ring]
    rw [integral_sub (((hp 3).const_mul (-8)).add ((hp 2).const_mul 12)) (h₁.const_mul 4),
      integral_add ((hp 3).const_mul (-8)) ((hp 2).const_mul 12)]
    simp only [intervalIntegral.integral_const_mul, integral_pow, hlin]
    norm_num
  · simp_rw [show ∀ t : ℝ, (2 * t - 1) * ((2 * t - 1) * (4 * t * (1 - t))) =
      ((-16 * t ^ 4 + 32 * t ^ 3) - 20 * t ^ 2) + 4 * t by intro t; ring]
    have hA := ((hp 4).const_mul (-16)).add ((hp 3).const_mul 32)
    have hB := (hp 2).const_mul 20
    rw [integral_add (hA.sub hB) (h₁.const_mul 4), integral_sub hA hB,
      integral_add ((hp 4).const_mul (-16)) ((hp 3).const_mul 32)]
    simp only [intervalIntegral.integral_const_mul, integral_pow, hlin]
    norm_num

/-- In physical edge coordinates, every correction trace has zero pairing
with the affine residual $2t-1$. The arclength factor is the length of the
edge and leaves the zero pairing unchanged. -/
theorem convection_oddFace_pairs_zero_with_bubbles (T : PoissonRectangle)
    (A : Finset (Fin 4)) (b : Fin 4) (v : poissonRectangleBubbleSpace T A) :
    let edgePoint := AffineMap.lineMap (T.vertex (PoissonRectangle.edgeStart b))
      (T.vertex (PoissonRectangle.edgeEnd b))
    (∫ t in (0 : ℝ)..1, (2 * t - 1) * poissonRectangleBubbleRep T A v (edgePoint t)) = 0 := by
  intro edgePoint
  have hEdge (t : ℝ) (ht : t ∈ Icc 0 1) : edgePoint t ∈ T.edge b := by
    rw [PoissonRectangle.edge, segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  by_cases hb : b ∈ A
  · let c := (poissonRectangleBubbleCoordinates T A).symm v (some ⟨b, hb⟩)
    calc
      _ = ∫ t in (0 : ℝ)..1, c * ((2 * t - 1) * (4 * t * (1 - t))) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        change (2 * t - 1) * poissonRectangleBubbleRep T A v (edgePoint t) = _
        rw [poissonRectangleBubbleRep_on_active_side T A v hb (hEdge t ht)]
        dsimp only [edgePoint]
        rw [poissonRectangleBubble_on_side, ite_eq_left rfl]
        dsimp only [c]
        ring
      _ = 0 := by rw [intervalIntegral.integral_const_mul, convection_oddFace_pairings.1, mul_zero]
  · calc
      _ = ∫ t in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        change (2 * t - 1) * poissonRectangleBubbleRep T A v (edgePoint t) = 0
        rw [poissonRectangleBubbleRep_zero_on_excluded_side T A v hb (hEdge t ht)]
        simp
      _ = 0 := by simp

end
end ElmanSilvesterWathen.Chapter06
