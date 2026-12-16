/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import NumlibSurface.Texts.Ye.Chapter02.Section01.LoewnerUniqueness

/-!
# Ye, Section 2.1: Existence of the minimum-volume enclosing ellipsoid

An affine map taking a set into the unit ball bounds the volume of the corresponding
enclosing ellipsoid through the determinant of its linear part. An interior ball
bounds the inverse affine parameters. Maximizing the absolute determinant on that
compact parameter set gives an invertible maximizer and hence a minimum-volume
enclosure.
This is §2.1 of [ye1997interior].

## Main results

* `Ye.isCompact_enclosingEllipsoidParameters` proves compactness of the feasible
  inverse affine parameters.
* `Ye.exists_isLoewnerEllipsoid` proves existence for a convex body.
* `Ye.existsUnique_isLoewnerEllipsoid` combines existence with uniqueness in positive
  dimension.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Ye

variable {m : Type*} [Fintype m]

/-- The inverse affine parameters for a ball enclosure of $S$ are the pairs $(A,b)$
such that every $x\in S$ satisfies $\|Ax+b\|\leq1$. -/
def enclosingEllipsoidParameters (S : Set (EuclideanSpace ℝ m)) :
    Set (((EuclideanSpace ℝ m) →L[ℝ] EuclideanSpace ℝ m) × EuclideanSpace ℝ m) :=
  {p | ∀ x ∈ S, ‖p.1 x + p.2‖ ≤ 1}

/-- An inverse affine pair is feasible exactly when it maps the set into the unit ball. -/
@[simp]
theorem mem_enclosingEllipsoidParameters {S : Set (EuclideanSpace ℝ m)}
    {q : (EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) × EuclideanSpace ℝ m} :
    q ∈ enclosingEllipsoidParameters S ↔ ∀ x ∈ S, ‖q.1 x + q.2‖ ≤ 1 :=
  Iff.rfl

/-- The inverse affine parameters for enclosing a set with nonempty interior form
a compact set. The constraints bound both the operator norm and the translation. -/
theorem isCompact_enclosingEllipsoidParameters {S : Set (EuclideanSpace ℝ m)}
    (hin : (interior S).Nonempty) : IsCompact (enclosingEllipsoidParameters S) := by
  let P := ((EuclideanSpace ℝ m) →L[ℝ] EuclideanSpace ℝ m) × EuclideanSpace ℝ m
  have hclosed : IsClosed (enclosingEllipsoidParameters S) := by
    have he : enclosingEllipsoidParameters S =
        ⋂ x : S, {q : P | ‖q.1 x + q.2‖ ≤ 1} := by
      ext q
      rw [mem_enclosingEllipsoidParameters, mem_iInter]
      exact ⟨fun h x ↦ h x.1 x.2, fun h x hx ↦ h ⟨x, hx⟩⟩
    rw [he]
    refine isClosed_iInter fun x ↦ isClosed_le ?_ continuous_const
    let ev := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ m) (x : EuclideanSpace ℝ m)
    exact ((ev.continuous.comp continuous_fst).add continuous_snd).norm
  obtain ⟨p, hp⟩ := hin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  have hpS : p ∈ S := interior_subset hp
  have hA (q : P) (hq : q ∈ enclosingEllipsoidParameters S) : ‖q.1‖ ≤ 2 / ρ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg (by norm_num) hρ.le)
    intro v hv
    have hmem : p + ρ • v ∈ S := by
      apply hball
      rw [mem_ball, dist_eq_norm, add_comm p, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ, hv, mul_one]
      exact hρr
    have heq : ρ • q.1 v = (q.1 (p + ρ • v) + q.2) - (q.1 p + q.2) := by
      rw [map_add, map_smul]
      abel
    have ht : ‖ρ • q.1 v‖ ≤ 2 := calc
      _ = ‖(q.1 (p + ρ • v) + q.2) - (q.1 p + q.2)‖ := congrArg norm heq
      _ ≤ ‖q.1 (p + ρ • v) + q.2‖ + ‖q.1 p + q.2‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hq _ hmem) (hq p hpS)
      _ = 2 := by norm_num
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_comm] at ht
    exact (le_div_iff₀ hρ).mpr ht
  have hb (q : P) (hq : q ∈ enclosingEllipsoidParameters S) :
      ‖q.2‖ ≤ 1 + (2 / ρ) * ‖p‖ := calc
    _ = ‖(q.1 p + q.2) - q.1 p‖ := by rw [add_comm (q.1 p), add_sub_cancel_right]
    _ ≤ ‖q.1 p + q.2‖ + ‖q.1 p‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hq p hpS) (q.1.le_of_opNorm_le (hA q hq) p)
  let R := max (2 / ρ) (1 + (2 / ρ) * ‖p‖)
  refine (isCompact_closedBall (0 : P) R).of_isClosed_subset hclosed ?_
  intro q hq
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨(hA q hq).trans (le_max_left _ _), (hb q hq).trans (le_max_right _ _)⟩

/-- Every compact set with nonempty interior is contained in an affine ellipsoid
of minimum Lebesgue volume. This gives the existence assertion of Theorem 2.4. -/
theorem exists_isLoewnerEllipsoid_of_isCompact {S : Set (EuclideanSpace ℝ m)}
    (hS : IsCompact S) (hin : (interior S).Nonempty) :
    ∃ E, IsLoewnerEllipsoid S E := by
  let V := EuclideanSpace ℝ m
  let P := (V →L[ℝ] V) × V
  obtain ⟨r, hr, hball⟩ := hS.isBounded.subset_ball_lt 0 (0 : V)
  let A₀ : V →L[ℝ] V := r⁻¹ • ContinuousLinearMap.id ℝ V
  have h₀ : (A₀, 0) ∈ enclosingEllipsoidParameters S := by
    intro x hx
    have hnorm : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hball hx
    change ‖r⁻¹ • x + 0‖ ≤ 1
    rw [add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left hnorm.le (inv_nonneg.mpr hr.le)).trans_eq
      (inv_mul_cancel₀ hr.ne')
  have hd₀ : A₀.det ≠ 0 := by
    change LinearMap.det (r⁻¹ • (LinearMap.id : V →ₗ[ℝ] V)) ≠ 0
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ (inv_ne_zero hr.ne')
  let f : P → ℝ := fun q ↦ |q.1.det|
  have hf : Continuous f := (ContinuousLinearMap.continuous_det.comp continuous_fst).abs
  obtain ⟨⟨A, b⟩, hA, hmax⟩ := (isCompact_enclosingEllipsoidParameters hin).exists_isMaxOn
    ⟨(A₀, 0), h₀⟩ hf.continuousOn
  have hA₀ : 0 < |A.det| := (abs_pos.mpr hd₀).trans_le (hmax h₀)
  let J := A.toContinuousLinearEquivOfDetNeZero (abs_pos.mp hA₀)
  let c := -J.symm b
  have hJ (x : V) : J (x - c) = A x + b := by
    rw [map_sub, show J c = -b by simp [c], sub_neg_eq_add]
    rfl
  have hSsub : S ⊆ affineEllipsoid c J.symm := by
    intro x hx
    rw [mem_affineEllipsoid]
    change ‖J (x - c)‖ ≤ 1
    rw [hJ]
    exact hA x hx
  refine ⟨affineEllipsoid c J.symm, ⟨c, J.symm, rfl⟩, hSsub, ?_⟩
  rintro _ ⟨d, L, rfl⟩ hsub
  let C := L.symm.toContinuousLinearMap
  have hC : (C, -C d) ∈ enclosingEllipsoidParameters S := by
    intro x hx
    change ‖C x + -C d‖ ≤ 1
    rw [← sub_eq_add_neg, ← map_sub]
    exact mem_affineEllipsoid.mp (hsub hx)
  have hdet : |LinearMap.det L.symm.toLinearEquiv.toLinearMap| ≤
      |LinearMap.det J.toLinearEquiv.toLinearMap| := hmax hC
  have hpJ : |LinearMap.det J.symm.toLinearEquiv.toLinearMap| *
      |LinearMap.det J.toLinearEquiv.toLinearMap| = 1 := by
    rw [← abs_mul, ContinuousLinearEquiv.toLinearEquiv_symm,
      J.toLinearEquiv.det_symm_mul_det, abs_one]
  have hpL : |LinearMap.det L.toLinearEquiv.toLinearMap| *
      |LinearMap.det L.symm.toLinearEquiv.toLinearMap| = 1 := by
    rw [← abs_mul, ContinuousLinearEquiv.toLinearEquiv_symm,
      L.toLinearEquiv.det_mul_det_symm, abs_one]
  have hle : |LinearMap.det J.symm.toLinearEquiv.toLinearMap| ≤
      |LinearMap.det L.toLinearEquiv.toLinearMap| := by
    apply (mul_le_mul_iff_left₀ hA₀).mp
    calc
      _ = 1 := hpJ
      _ = _ := hpL.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
  rw [volume_affineEllipsoid, volume_affineEllipsoid]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le

/-- **Theorem 2.4** of [ye1997interior], existence. A compact full-dimensional convex
body has an enclosing ellipsoid of minimum volume. -/
theorem exists_isLoewnerEllipsoid {S : Set (EuclideanSpace ℝ m)} (hS : convexBody S) :
    ∃ E, IsLoewnerEllipsoid S E :=
  exists_isLoewnerEllipsoid_of_isCompact hS.1 hS.2.2

/-- **Theorem 2.4** of [ye1997interior], existence and uniqueness. In positive dimension,
a compact full-dimensional convex body has exactly one enclosing ellipsoid of minimum volume. -/
theorem existsUnique_isLoewnerEllipsoid [Nonempty m] {S : Set (EuclideanSpace ℝ m)}
    (hS : convexBody S) : ∃! E, IsLoewnerEllipsoid S E := by
  obtain ⟨E, hE⟩ := exists_isLoewnerEllipsoid hS
  exact ⟨E, hE, fun F hF ↦ isLoewnerEllipsoid_unique hF hE⟩

end Ye
