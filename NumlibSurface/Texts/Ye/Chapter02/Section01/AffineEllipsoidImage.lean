/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section01

/-!
# Ye, Section 2.1: Affine images and volumes of ellipsoids

An invertible affine change of variables transports the center and linear part
of an ellipsoid. It scales the volume by the absolute determinant of its linear
part. Positivity and finiteness of the volume of the Euclidean unit ball allow
comparisons in terms of the real determinants.
This is §2.1 of [ye1997interior].
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Ye

variable {m : Type*} [Fintype m]

/-- An invertible affine map transports both the center and the linear part of an ellipsoid. -/
theorem image_affineEllipsoid (c d : EuclideanSpace ℝ m)
    (L K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    (fun x ↦ c + L x) '' affineEllipsoid d K = affineEllipsoid (c + L d) (K.trans L) := by
  rw [affineEllipsoid, image_image, affineEllipsoid]
  simp only [ContinuousLinearEquiv.trans_apply, map_add, add_assoc]

/-- An invertible affine map scales ellipsoid volume by the absolute determinant
of its linear part. -/
theorem volume_image_affineEllipsoid (c d : EuclideanSpace ℝ m)
    (L K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    volume ((fun x ↦ c + L x) '' affineEllipsoid d K) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap| *
        volume (affineEllipsoid d K) := by
  rw [image_affineEllipsoid, volume_affineEllipsoid, volume_affineEllipsoid]
  change ENNReal.ofReal |LinearMap.det
    (L.toLinearEquiv.toLinearMap.comp K.toLinearEquiv.toLinearMap)| * _ = _
  rw [LinearMap.det_comp, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

/-- The closed Euclidean unit ball is an affine ellipsoid. -/
theorem unitBall_isAffineEllipsoid :
    IsAffineEllipsoid (closedBall (0 : EuclideanSpace ℝ m) 1) := by
  refine ⟨0, ContinuousLinearEquiv.refl ℝ _, ?_⟩
  ext x
  simp [mem_affineEllipsoid, mem_closedBall, dist_zero_right]

/-- The closed Euclidean unit ball has positive finite Lebesgue volume. -/
theorem volume_unitBall_pos_lt_top :
    0 < volume (closedBall (0 : EuclideanSpace ℝ m) 1) ∧
      volume (closedBall (0 : EuclideanSpace ℝ m) 1) < ∞ := by
  obtain ⟨d, L, he⟩ := unitBall_isAffineEllipsoid (m := m)
  rw [he]
  exact convexBody_volume_pos_lt_top (affineEllipsoid_convexBody d L)

/-- An ellipsoid has at least the volume of the unit ball exactly when the absolute
determinant of its linear part is at least one. -/
theorem unitBall_volume_le_iff_det (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    volume (closedBall (0 : EuclideanSpace ℝ m) 1) ≤ volume (affineEllipsoid c L) ↔
      1 ≤ |LinearMap.det L.toLinearEquiv.toLinearMap| := by
  let V := volume (closedBall (0 : EuclideanSpace ℝ m) 1)
  have hV : 0 < V ∧ V < ∞ := volume_unitBall_pos_lt_top
  have hVr := ENNReal.toReal_pos hV.1.ne' hV.2.ne
  rw [volume_affineEllipsoid]
  change V ≤ ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap| * V ↔ _
  rw [← ENNReal.toReal_le_toReal hV.2.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV.2.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have h : 1 * V.toReal ≤ |LinearMap.det L.toLinearEquiv.toLinearMap| * V.toReal ↔
      1 ≤ |LinearMap.det L.toLinearEquiv.toLinearMap| := mul_le_mul_iff_left₀ hVr
  simpa only [one_mul] using h

/-- An ellipsoid has the volume of the unit ball exactly when the absolute determinant
of its linear part equals one. -/
theorem unitBall_volume_eq_iff_det (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    volume (closedBall (0 : EuclideanSpace ℝ m) 1) = volume (affineEllipsoid c L) ↔
      |LinearMap.det L.toLinearEquiv.toLinearMap| = 1 := by
  let V := volume (closedBall (0 : EuclideanSpace ℝ m) 1)
  have hV : 0 < V ∧ V < ∞ := volume_unitBall_pos_lt_top
  have hp := ENNReal.toReal_pos hV.1.ne' hV.2.ne
  rw [volume_affineEllipsoid]
  change V = ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap| * V ↔ _
  constructor
  · intro h
    have he := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at he
    have hmul : |LinearMap.det L.toLinearEquiv.toLinearMap| * V.toReal =
        1 * V.toReal := by rw [one_mul, ← he]
    exact mul_right_cancel₀ hp.ne' hmul
  · intro h
    rw [h, ENNReal.ofReal_one, one_mul]

/-- An ellipsoid has at most the volume of the unit ball exactly when the absolute
determinant of its linear part is at most one. -/
theorem volume_affineEllipsoid_le_unitBall_iff_det (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    volume (affineEllipsoid c L) ≤ volume (closedBall (0 : EuclideanSpace ℝ m) 1) ↔
      |LinearMap.det L.toLinearEquiv.toLinearMap| ≤ 1 := by
  let V := volume (closedBall (0 : EuclideanSpace ℝ m) 1)
  have hV : 0 < V ∧ V < ∞ := volume_unitBall_pos_lt_top
  have hp := ENNReal.toReal_pos hV.1.ne' hV.2.ne
  rw [volume_affineEllipsoid]
  change ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap| * V ≤ V ↔ _
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV.2.ne) hV.2.ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have h : |LinearMap.det L.toLinearEquiv.toLinearMap| * V.toReal ≤ 1 * V.toReal ↔
      |LinearMap.det L.toLinearEquiv.toLinearMap| ≤ 1 := mul_le_mul_iff_left₀ hp
  simpa only [one_mul] using h

end Ye
