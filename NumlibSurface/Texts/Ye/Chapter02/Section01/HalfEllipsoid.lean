/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import NumlibSurface.Texts.Ye.Chapter02.Section01.HalfEllipsoidGeometry

/-!
# Ye, Section 2.1: Central sections of ellipsoids

A central half of an ellipsoid has an explicitly constructible enclosing ellipsoid
with a volume contraction that depends only on the dimension. The proof constructs
the enclosure in coordinates aligned with the cut and uses the determinant formula
for the volume under an affine change of variables.

## Main results

* `Ye.exists_affineEllipsoid_contains_centralHalf` gives an enclosing ellipsoid
  with the volume bound.
* `Ye.theorem_2_5` obtains the same bound for a minimum-volume enclosing ellipsoid
  [ye1997interior].
-/

open Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix

namespace Ye

variable {m : Type*} [Fintype m]

/-- **Section 2.1.2** of [ye1997interior], the enclosing ellipsoid for a central section.
A half of an ellipsoid cut by a hyperplane through its center admits an enclosing ellipsoid
with volume at most $\exp(-1/(2(d+1)))$ times that of the original ellipsoid, where $d$ is
the dimension. The sign of the normal selects the half. -/
theorem exists_affineEllipsoid_contains_centralHalf [Nonempty m] (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) {a : EuclideanSpace ℝ m}
    (ha : a ≠ 0) :
    ∃ (c' : EuclideanSpace ℝ m) (T : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m),
      {x ∈ affineEllipsoid c L | 0 ≤ inner ℝ a (x - c)} ⊆ affineEllipsoid c' T ∧
        volume (affineEllipsoid c' T) ≤
          ENNReal.ofReal (Real.exp (-1 / (2 * ((Fintype.card m : ℝ) + 1)))) *
            volume (affineEllipsoid c L) := by
  classical
  let b := L.toContinuousLinearMap.adjoint a
  have hbia (z : EuclideanSpace ℝ m) : inner ℝ b z = inner ℝ a (L z) :=
    L.toContinuousLinearMap.adjoint_inner_left z a
  have hb : b ≠ 0 := by
    intro h
    have hz := hbia (L.symm a)
    rw [h, inner_zero_left, L.apply_symm_apply, eq_comm, inner_self_eq_zero] at hz
    exact ha hz
  obtain ⟨i, Q, _, hcoord⟩ := exists_align_cut_normal b hb
  have hQ (z : EuclideanSpace ℝ m) : 0 ≤ inner ℝ b z ↔ 0 ≤ Q z i := by
    rw [hcoord, mul_nonneg_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hb))]
  have hex :
      ∃ (c' : EuclideanSpace ℝ m) (K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m),
        {x ∈ closedBall (0 : EuclideanSpace ℝ m) 1 | 0 ≤ x i} ⊆ affineEllipsoid c' K ∧
        |LinearMap.det K.toLinearEquiv.toLinearMap| ≤
          Real.exp (-1 / (2 * ((Fintype.card m : ℝ) + 1))) := by
    by_cases hd : 1 < Fintype.card m
    · obtain ⟨K, _, hK, hdet⟩ := exists_enclosingEllipsoid_coordinateHalfBall i hd
      exact ⟨_, K, hK, hdet⟩
    · exact exists_enclosingEllipsoid_coordinateHalfBall_oneDim i
        (le_antisymm (le_of_not_gt hd) Fintype.card_pos)
  obtain ⟨c', K, hK, hdet⟩ := hex
  let U := Q.symm.toContinuousLinearEquiv
  let T := (K.trans U).trans L
  let w := c + L (U c')
  refine ⟨w, T, ?_, ?_⟩
  · rintro x ⟨⟨z, hz, rfl⟩, hcut⟩
    have hz' : Q z ∈ closedBall (0 : EuclideanSpace ℝ m) 1 := by
      simpa only [mem_closedBall, dist_zero_right, Q.norm_map] using hz
    have hh : 0 ≤ Q z i := (hQ z).mp (by
      rw [hbia]
      simpa only [add_comm c, add_sub_cancel_right] using hcut)
    obtain ⟨y, hy, heq⟩ := hK ⟨hz', hh⟩
    refine ⟨y, hy, ?_⟩
    change c' + K y = Q z at heq
    change c + L (U c') + L (U (K y)) = c + L z
    rw [add_assoc, ← map_add, ← map_add, heq]
    simp [U]
  · have hU : |LinearMap.det U.toLinearEquiv.toLinearMap| = 1 := by
      change |LinearMap.det Q.symm.toLinearIsometry.toLinearMap| = 1
      rw [← LinearMap.normDet_eq_abs_det, LinearIsometry.normDet_eq_one]
    have hT : LinearMap.det T.toLinearEquiv.toLinearMap =
        LinearMap.det L.toLinearEquiv.toLinearMap * LinearMap.det U.toLinearEquiv.toLinearMap *
          LinearMap.det K.toLinearEquiv.toLinearMap := by
      change LinearMap.det (L.toLinearEquiv.toLinearMap.comp
        (U.toLinearEquiv.toLinearMap.comp K.toLinearEquiv.toLinearMap)) = _
      rw [LinearMap.det_comp, LinearMap.det_comp, mul_assoc]
    rw [volume_affineEllipsoid, volume_affineEllipsoid, hT, abs_mul, abs_mul, hU, mul_one,
      ENNReal.ofReal_mul (abs_nonneg _), mul_comm (ENNReal.ofReal
        |LinearMap.det L.toLinearEquiv.toLinearMap|), mul_assoc]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdet) zero_le

/-- **Theorem 2.5** of [ye1997interior]. Let $E$ be an ellipsoid of dimension $d ≥ 1$.
Suppose $S$ is a minimum-volume ellipsoid containing one half of $E$ cut by a hyperplane
through its center. Then $V(S) ≤ \exp(-1/(2(d+1))) V(E)$. The sign of the nonzero normal
selects the half. -/
theorem theorem_2_5 [Nonempty m] (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) {a : EuclideanSpace ℝ m}
    (ha : a ≠ 0) {S : Set (EuclideanSpace ℝ m)}
    (hS : IsLoewnerEllipsoid {x ∈ affineEllipsoid c L | 0 ≤ inner ℝ a (x - c)} S) :
    volume S ≤ ENNReal.ofReal (Real.exp (-1 / (2 * ((Fintype.card m : ℝ) + 1)))) *
      volume (affineEllipsoid c L) := by
  obtain ⟨c', T, hsub, hvol⟩ := exists_affineEllipsoid_contains_centralHalf c L ha
  exact (hS.2.2 _ ⟨c', T, rfl⟩ hsub).trans hvol

end Ye
