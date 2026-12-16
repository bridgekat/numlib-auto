/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import NumlibSurface.Texts.Ye.Chapter02.Section01

/-!
# Ye, Section 2.1: Existence of the maximum-volume inscribed ellipsoid

The affine maps taking the closed unit ball into a compact body form a compact
parameter set. The image of the origin bounds the centers. The images of the unit
vectors bound the operator norms. An interior ball gives a feasible map of nonzero
determinant, so an absolute-determinant maximizer defines a John ellipsoid.
This is §2.1 of [ye1997interior].

## Main results

* `Ye.isCompact_inscribedEllipsoidParameters` proves compactness of the parameter set.
* `Ye.exists_isJohnEllipsoid` gives existence for a convex body.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Ye

variable {m : Type*} [Fintype m]

/-- The affine parameters for an ellipsoid inscribed in $S$ are the pairs $(A,c)$
such that $c+Az\in S$ for every $z$ in the closed Euclidean unit ball. -/
def inscribedEllipsoidParameters (S : Set (EuclideanSpace ℝ m)) :
    Set ((EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) × EuclideanSpace ℝ m) :=
  {p | ∀ z ∈ closedBall (0 : EuclideanSpace ℝ m) 1, p.2 + p.1 z ∈ S}

/-- An affine pair is feasible exactly when its image of the unit ball lies in the set. -/
@[simp]
theorem mem_inscribedEllipsoidParameters {S : Set (EuclideanSpace ℝ m)}
    {q : (EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) × EuclideanSpace ℝ m} :
    q ∈ inscribedEllipsoidParameters S ↔
      ∀ z ∈ closedBall (0 : EuclideanSpace ℝ m) 1, q.2 + q.1 z ∈ S :=
  Iff.rfl

/-- The affine parameters for ellipsoids inscribed in a compact set form a compact set.
The image of the center and the images of the unit vectors bound the parameters. -/
theorem isCompact_inscribedEllipsoidParameters {S : Set (EuclideanSpace ℝ m)}
    (hS : IsCompact S) : IsCompact (inscribedEllipsoidParameters S) := by
  let V := EuclideanSpace ℝ m
  let P := (V →L[ℝ] V) × V
  let B := closedBall (0 : V) 1
  have hclosed : IsClosed (inscribedEllipsoidParameters S) := by
    have he : inscribedEllipsoidParameters S = ⋂ z : B, (fun q : P ↦ q.2 + q.1 z) ⁻¹' S := by
      ext q
      rw [mem_inscribedEllipsoidParameters, mem_iInter]
      exact ⟨fun h z ↦ h z.1 z.2, fun h z hz ↦ h ⟨z, hz⟩⟩
    rw [he]
    refine isClosed_iInter fun z ↦ hS.isClosed.preimage ?_
    let ev := ContinuousLinearMap.apply ℝ V (z : V)
    exact continuous_snd.add (ev.continuous.comp continuous_fst)
  obtain ⟨R, hR, hball⟩ := hS.isBounded.subset_ball_lt 0 (0 : V)
  have hnorm (x : V) (hx : x ∈ S) : ‖x‖ ≤ R := by
    have hh := hball hx
    rw [mem_ball, dist_zero_right] at hh
    exact hh.le
  have hcenter (q : P) (hq : q ∈ inscribedEllipsoidParameters S) : q.2 ∈ S := by
    simpa only [map_zero, add_zero] using hq 0 (mem_closedBall_self zero_le_one)
  have hA (q : P) (hq : q ∈ inscribedEllipsoidParameters S) : ‖q.1‖ ≤ 2 * R := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro z hz
    have hzB : z ∈ B := by simpa only [B, mem_closedBall, dist_zero_right, hz] using le_rfl
    have hzS := hq z hzB
    calc
      ‖q.1 z‖ = ‖(q.2 + q.1 z) - q.2‖ := by rw [add_comm, add_sub_cancel_right]
      _ ≤ ‖q.2 + q.1 z‖ + ‖q.2‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hnorm _ hzS) (hnorm _ (hcenter q hq))
      _ = 2 * R := (two_mul _).symm
  refine (isCompact_closedBall (0 : P) (2 * R)).of_isClosed_subset hclosed ?_
  intro q hq
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨hA q hq, (hnorm _ (hcenter q hq)).trans (by linarith)⟩

/-- Every compact set with nonempty interior contains an ellipsoid of largest volume.
This gives the existence assertion of Theorem 2.2. -/
theorem exists_isJohnEllipsoid_of_isCompact {S : Set (EuclideanSpace ℝ m)}
    (hS : IsCompact S) (hin : (interior S).Nonempty) : ∃ E, IsJohnEllipsoid S E := by
  let V := EuclideanSpace ℝ m
  let P := (V →L[ℝ] V) × V
  obtain ⟨p, hp⟩ := hin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let A₀ : V →L[ℝ] V := ρ • ContinuousLinearMap.id ℝ V
  have h₀ : (A₀, p) ∈ inscribedEllipsoidParameters S := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    apply hball
    change p + ρ • z ∈ ball p r
    rw [mem_ball, dist_eq_norm, add_comm p, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left hzn hρ.le).trans_lt (by simpa [ρ] using half_lt_self hr)
  have hd₀ : A₀.det ≠ 0 := by
    change LinearMap.det (ρ • (LinearMap.id : V →ₗ[ℝ] V)) ≠ 0
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ hρ.ne'
  let f : P → ℝ := fun q ↦ |q.1.det|
  have hf : Continuous f := (ContinuousLinearMap.continuous_det.comp continuous_fst).abs
  obtain ⟨⟨A, c⟩, hA, hmax⟩ := (isCompact_inscribedEllipsoidParameters hS).exists_isMaxOn
    ⟨(A₀, p), h₀⟩ hf.continuousOn
  have hA₀ : 0 < |A.det| := (abs_pos.mpr hd₀).trans_le (hmax h₀)
  let L := A.toContinuousLinearEquivOfDetNeZero (abs_pos.mp hA₀)
  have hsub : affineEllipsoid c L ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hA z hz
  refine ⟨affineEllipsoid c L, ⟨c, L, rfl⟩, hsub, ?_⟩
  rintro _ ⟨d, K, rfl⟩ hK
  have hk : (K.toContinuousLinearMap, d) ∈ inscribedEllipsoidParameters S := by
    intro z hz
    exact hK ⟨z, hz, rfl⟩
  have hdet : |LinearMap.det K.toLinearEquiv.toLinearMap| ≤
      |LinearMap.det L.toLinearEquiv.toLinearMap| := hmax hk
  rw [volume_affineEllipsoid, volume_affineEllipsoid]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdet) zero_le

/-- **Theorem 2.2** of [ye1997interior], existence. A compact full-dimensional convex
body contains an inscribed ellipsoid of maximum volume. -/
theorem exists_isJohnEllipsoid {S : Set (EuclideanSpace ℝ m)} (hS : convexBody S) :
    ∃ E, IsJohnEllipsoid S E :=
  exists_isJohnEllipsoid_of_isCompact hS.1 hS.2.2

end Ye
