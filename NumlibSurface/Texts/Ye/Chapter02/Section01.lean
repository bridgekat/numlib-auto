/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Ye, Section 2.1: Convex bodies and their centers

The center of gravity is the Lebesgue average of a convex body. Affine ellipsoids are
invertible affine images of the closed Euclidean unit ball. Their volume is the volume
of the unit ball scaled by the absolute determinant of the linear part.
This is §2.1 of [ye1997interior].

## Main definitions

* `Ye.convexBody` describes compact convex sets with nonempty interior.
* `Ye.centerOfGravity` is the average position vector in a body.
* `Ye.affineEllipsoid` is the ellipsoid with a given center and invertible linear part.
* `Ye.IsJohnEllipsoid` and `Ye.IsLoewnerEllipsoid` describe extremal ellipsoids by volume.

## Implementation notes

* An ellipsoid is given by its center and an invertible linear map that sends the unit ball to
  the centered ellipsoid. The quadratic form $(y-y^e)^T Q (y-y^e)$ of the source is the squared
  norm after the inverse linear map. Extremality compares ellipsoids as sets.
-/

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace Ye

variable {m : Type*} [Fintype m]

/-- **Section 2.1** of [ye1997interior]. A **convex body** is a compact convex set in
Euclidean space with nonempty interior. -/
def convexBody (Ω : Set (EuclideanSpace ℝ m)) : Prop :=
  IsCompact Ω ∧ Convex ℝ Ω ∧ (interior Ω).Nonempty

omit [Fintype m] in
/-- Compactness, convexity, and nonempty interior characterize a convex body. -/
theorem convexBody_iff {Ω : Set (EuclideanSpace ℝ m)} :
    convexBody Ω ↔ IsCompact Ω ∧ Convex ℝ Ω ∧ (interior Ω).Nonempty :=
  Iff.rfl

/-- A convex body has positive finite Lebesgue volume. -/
theorem convexBody_volume_pos_lt_top {Ω : Set (EuclideanSpace ℝ m)} (hΩ : convexBody Ω) :
    0 < volume Ω ∧ volume Ω < ∞ :=
  ⟨Measure.measure_pos_of_nonempty_interior volume hΩ.2.2, hΩ.1.measure_lt_top⟩

/-- **Section 2.1.1** of [ye1997interior]. The **center of gravity** of a convex body is
the Lebesgue integral of the position vector divided by the volume of the body. -/
noncomputable def centerOfGravity (Ω : Set (EuclideanSpace ℝ m)) : EuclideanSpace ℝ m :=
  ⨍ x in Ω, x ∂volume

/-- The center of gravity is the integral of position scaled by the reciprocal volume. -/
theorem centerOfGravity_eq (Ω : Set (EuclideanSpace ℝ m)) :
    centerOfGravity Ω = (volume.real Ω)⁻¹ • ∫ x in Ω, x ∂volume :=
  setAverage_eq volume id Ω

/-- The center of gravity belongs to its convex body. -/
theorem centerOfGravity_mem {Ω : Set (EuclideanSpace ℝ m)} (hΩ : convexBody Ω) :
    centerOfGravity Ω ∈ Ω := by
  obtain ⟨hpos, hfin⟩ := convexBody_volume_pos_lt_top hΩ
  exact hΩ.2.1.set_average_mem hΩ.1.isClosed hpos.ne' hfin.ne
    (ae_restrict_mem hΩ.1.measurableSet) (continuous_id.continuousOn.integrableOn_compact hΩ.1)

/-- **Section 2.1.2** of [ye1997interior]. The **affine ellipsoid** with center $c$ and
invertible linear part $L$ is the image of the closed Euclidean unit ball under $z ↦ c+Lz$. -/
noncomputable def affineEllipsoid (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) : Set (EuclideanSpace ℝ m) :=
  (fun z => c + L z) '' closedBall 0 1

/-- A point belongs to the ellipsoid if its inverse image lies in the closed unit ball. -/
@[simp]
theorem mem_affineEllipsoid {c x : EuclideanSpace ℝ m}
    {L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m} :
    x ∈ affineEllipsoid c L ↔ ‖L.symm (x - c)‖ ≤ 1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [add_comm c, dist_zero_right] using hz
  · intro hx
    refine ⟨L.symm (x - c), by simpa only [mem_closedBall, dist_zero_right], ?_⟩
    change c + L (L.symm (x - c)) = x
    rw [L.apply_symm_apply, add_comm, sub_add_cancel]

/-- Affine ellipsoids are convex bodies. -/
theorem affineEllipsoid_convexBody (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) : convexBody (affineEllipsoid c L) := by
  have hc : Continuous (fun z => c + L z) := continuous_const.add L.continuous
  have hopen : IsOpenMap (fun z => c + L z) := (isOpenMap_add_left c).comp L.isOpenMap
  refine ⟨(isCompact_closedBall 0 1).image hc, ?_, ?_⟩
  · have hconv := ((convex_closedBall (0 : EuclideanSpace ℝ m) 1).linear_image
          L.toLinearEquiv.toLinearMap).vadd c
    rw [affineEllipsoid, ← image_image]
    exact hconv
  · refine ⟨c, hopen.image_interior_subset _ ?_⟩
    refine ⟨0, (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall) ?_, by simp⟩
    exact mem_ball_self zero_lt_one

/-- The volume of an affine image of a compact set is multiplied by the absolute determinant
of the linear part. -/
private theorem volume_affine_image (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) {S : Set (EuclideanSpace ℝ m)}
    (hS : IsCompact S) :
    volume ((fun z => c + L z) '' S) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap| * volume S := by
  have heq : (fun z => c + L z) '' S = (fun x => -c + x) ⁻¹' (L '' S) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by simp⟩
    · rintro ⟨z, hz, heq⟩
      refine ⟨z, hz, ?_⟩
      change c + L z = x
      rw [heq]
      simp
  rw [heq, (measurePreserving_add_left volume (-c)).measure_preimage
    (hS.image L.continuous).measurableSet.nullMeasurableSet]
  exact volume.addHaar_image_continuousLinearEquiv L S

/-- An ellipsoid's volume is the unit ball volume times the absolute determinant of its
linear part. -/
theorem volume_affineEllipsoid (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    volume (affineEllipsoid c L) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap| *
        volume (closedBall (0 : EuclideanSpace ℝ m) 1) :=
  volume_affine_image c L (isCompact_closedBall 0 1)

/-- The set $E$ is an affine ellipsoid if it is the affine image of the unit ball
for some center and invertible linear part. -/
def IsAffineEllipsoid (E : Set (EuclideanSpace ℝ m)) : Prop :=
  ∃ c L, E = affineEllipsoid c L

/-- **Section 2.1.2** of [ye1997interior]. A **John ellipsoid** is an ellipsoid
contained in the body and of maximal volume among ellipsoids contained in the body. -/
def IsJohnEllipsoid (Ω E : Set (EuclideanSpace ℝ m)) : Prop :=
  IsAffineEllipsoid E ∧ E ⊆ Ω ∧
    ∀ E', IsAffineEllipsoid E' → E' ⊆ Ω → volume E' ≤ volume E

/-- **Section 2.1.2** of [ye1997interior]. A **Löwner ellipsoid** is an ellipsoid
containing the body and of minimal volume among ellipsoids containing the body. -/
def IsLoewnerEllipsoid (Ω E : Set (EuclideanSpace ℝ m)) : Prop :=
  IsAffineEllipsoid E ∧ Ω ⊆ E ∧
    ∀ E', IsAffineEllipsoid E' → Ω ⊆ E' → volume E ≤ volume E'

end Ye
