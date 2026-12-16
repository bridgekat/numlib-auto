/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import NumlibSurface.Texts.Ye.Chapter02.Section01.HalfEllipsoidGeometry
import NumlibSurface.Texts.Ye.Chapter02.Section01.JohnUniqueness
import NumlibSurface.Texts.Ye.Chapter02.Section01.ShallowCap

/-!
# Ye, Section 2.1: Dilation of a maximum-volume inscribed ellipsoid

Normalize the John ellipsoid to the unit ball. A point of the convex body
farther from the origin than the dimension forces the normalized supporting
normals into a shallow cap. An affine perturbation with determinant exceeding
one produces a larger ellipsoid that satisfies all the support bounds.
This is §2.1 of [ye1997interior].

## Main results

* `Ye.johnEllipsoid_subset_dilation` gives the dimension-factor inclusion.
* `Ye.theorem_2_2` combines dilation, existence, and uniqueness.
-/

open Metric Set

namespace Ye

variable {m : Type*} [Fintype m]

private theorem subset_of_unit_support_bounds {S E : Set (EuclideanSpace ℝ m)}
    (hc : Convex ℝ S) (hclosed : IsClosed S) (hzero : 0 ∈ S)
    (h : ∀ a : EuclideanSpace ℝ m, (∀ y ∈ S, inner ℝ a y ≤ 1) →
      ∀ z ∈ E, inner ℝ a z ≤ 1) : E ⊆ S := by
  intro z hz
  by_contra hzS
  obtain ⟨f, u, hf, huf⟩ := geometric_hahn_banach_closed_point hc hclosed hzS
  have hu : 0 < u := by simpa only [map_zero] using hf 0 hzero
  let a := u⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m)).symm f
  have ha (x : EuclideanSpace ℝ m) : inner ℝ a x = u⁻¹ * f x := by
    rw [show a = u⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m)).symm f from rfl,
      real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have hsup (y : EuclideanSpace ℝ m) (hy : y ∈ S) : inner ℝ a y ≤ 1 := by
    rw [ha]
    exact (mul_le_mul_of_nonneg_left (hf y hy).le (inv_nonneg.mpr hu.le)).trans_eq
      (inv_mul_cancel₀ hu.ne')
  have hsep : 1 < inner ℝ a z := by
    rw [ha, ← inv_mul_cancel₀ hu.ne']
    exact mul_lt_mul_of_pos_left huf (inv_pos.mpr hu)
  exact (not_lt_of_ge (h a hsup z hz)) hsep

private theorem subset_unitBall_card_of_unitBall_maximum [Nonempty m]
    {S : Set (EuclideanSpace ℝ m)} (hc : Convex ℝ S) (hclosed : IsClosed S)
    (hB : IsJohnEllipsoid S (closedBall 0 1)) :
    S ⊆ closedBall (0 : EuclideanSpace ℝ m) (Fintype.card m : ℝ) := by
  classical
  let V := EuclideanSpace ℝ m
  let D := (Fintype.card m : ℝ)
  have hD : 0 < D := by
    change 0 < (Fintype.card m : ℝ)
    exact_mod_cast Fintype.card_pos (α := m)
  intro x hx
  by_contra hxn
  let ρ := ‖x‖
  have hρ : D < ρ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hxn
  have hρ₀ : 0 < ρ := hD.trans hρ
  have hx₀ : x ≠ 0 := norm_pos_iff.mp hρ₀
  obtain ⟨i, Q, hQ, _⟩ := exists_align_cut_normal x hx₀
  let e := EuclideanSpace.single i (1 : ℝ)
  change Q (ρ⁻¹ • x) = e at hQ
  have hQx : Q x = ρ • e := by rw [← hQ, ← map_smul, smul_inv_smul₀ hρ₀.ne']
  let β := 1 / ρ
  have hβ₀ : 0 ≤ β := (one_div_pos.mpr hρ₀).le
  have hβ : β < 1 / D := one_div_lt_one_div_of_lt hD hρ
  let R := Q.toContinuousLinearEquiv
  let T : Set V := Q '' S
  have hRI (Y : Set V) : (fun y ↦ (0 : V) + R y) '' Y = Q '' Y := by
    change (fun y ↦ (0 : V) + Q y) '' Y = Q '' Y
    simp
  have hball : Q '' closedBall (0 : V) 1 = closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [mem_closedBall, dist_zero_right, Q.norm_map] using hz
    · intro hy
      refine ⟨Q.symm y, ?_, Q.apply_symm_apply _⟩
      simpa only [mem_closedBall, dist_zero_right, Q.symm.norm_map] using hy
  have hmax := hB.affine_image (0 : V) R
  rw [hRI, hRI, hball] at hmax
  change IsJohnEllipsoid T (closedBall 0 1) at hmax
  have hTc : Convex ℝ T := hc.linear_image Q.toLinearEquiv.toLinearMap
  have hTclosed : IsClosed T := (Q.toHomeomorph.isClosedMap _ hclosed)
  have hTzero : 0 ∈ T := hmax.2.1 (mem_closedBall_self zero_le_one)
  have hxT : Q x ∈ T := ⟨x, hx, rfl⟩
  obtain ⟨A, b, hAdet, hAsymm, _, hcap⟩ := exists_coordinateShallowCap_affinePerturbation i hβ₀ hβ
  let L := A.toContinuousLinearEquivOfDetNeZero (zero_lt_one.trans hAdet).ne'
  have hsub : affineEllipsoid b L ⊆ T := by
    apply subset_of_unit_support_bounds hTc hTclosed hTzero
    intro a hs
    have han : ‖a‖ ≤ 1 := by
      by_cases hzero : a = 0
      · simp [hzero]
      · have ha := norm_pos_iff.mpr hzero
        have hunit : ‖‖a‖⁻¹ • a‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
        have hmem : ‖a‖⁻¹ • a ∈ closedBall (0 : V) 1 := by
          rw [mem_closedBall, dist_zero_right, hunit]
        have hl := hs _ (hmax.2.1 hmem)
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
          ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hl
        exact hl
    have hai : a i ≤ β := by
      have h := hs _ hxT
      rw [hQx, real_inner_smul_right, show e = EuclideanSpace.single i (1 : ℝ) from rfl,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
        mul_comm] at h
      exact (le_div_iff₀ hρ₀).mpr h
    have hsupp := hcap a (by simpa only [mem_closedBall, dist_zero_right] using han) hai
    rintro _ ⟨z, hz, rfl⟩
    have hzn : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    change inner ℝ a (b + A z) ≤ 1
    rw [inner_add_right, ← A.adjoint_inner_left z a, hAsymm, real_inner_comm b a]
    calc
      _ ≤ inner ℝ b a + ‖A a‖ * ‖z‖ := add_le_add_right (real_inner_le_norm _ _) _
      _ ≤ inner ℝ b a + ‖A a‖ := by
        simpa only [mul_one] using add_le_add_right
          (mul_le_mul_of_nonneg_left hzn (norm_nonneg (A a))) (inner ℝ b a)
      _ ≤ 1 := by linarith only [hsupp]
  have hdet := (volume_affineEllipsoid_le_unitBall_iff_det b L).mp
    (hmax.2.2 _ ⟨b, L, rfl⟩ hsub)
  exact (not_lt_of_ge hdet) (hAdet.trans_le (le_abs_self _))

/-- **Theorem 2.2** of [ye1997interior], dilation. A convex body is contained in the
dilation of a maximum-volume inscribed ellipsoid by the ambient dimension about its center. -/
theorem johnEllipsoid_subset_dilation [Nonempty m] {S : Set (EuclideanSpace ℝ m)}
    (hS : convexBody S) {c : EuclideanSpace ℝ m}
    {L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m}
    (hE : IsJohnEllipsoid S (affineEllipsoid c L)) :
    S ⊆ (fun x ↦ c + (Fintype.card m : ℝ) • (x - c)) '' affineEllipsoid c L := by
  let V := EuclideanSpace ℝ m
  let f : V → V := fun x ↦ -(L.symm c) + L.symm x
  let g : V → V := fun x ↦ c + L x
  let T := f '' S
  let D := (Fintype.card m : ℝ)
  have hD : 0 < D := by
    change 0 < (Fintype.card m : ℝ)
    exact_mod_cast Fintype.card_pos (α := m)
  have hfg (x : V) : f (g x) = x := by simp [f, g, map_add]
  have hgf (x : V) : g (f x) = x := by simp [f, g, map_add]
  have hB : f '' affineEllipsoid c L = closedBall 0 1 := by
    change f '' (g '' closedBall 0 1) = closedBall 0 1
    rw [image_image, show (fun x ↦ f (g x)) = id from funext hfg, image_id]
  have hmax := hE.affine_image (-(L.symm c)) L.symm
  change IsJohnEllipsoid T (f '' affineEllipsoid c L) at hmax
  rw [hB] at hmax
  have hconv : Convex ℝ T := by
    change Convex ℝ ((fun x ↦ -(L.symm c) + L.symm x) '' S)
    rw [← image_image]
    exact (hS.2.1.linear_image L.symm.toLinearEquiv.toLinearMap).vadd (-(L.symm c))
  have hclosed : IsClosed T := (hS.1.image (continuous_const.add L.symm.continuous)).isClosed
  have hdil := subset_unitBall_card_of_unitBall_maximum hconv hclosed hmax
  intro x hx
  let z := D⁻¹ • f x
  have hfx : ‖f x‖ ≤ D := by
    simpa only [mem_closedBall, dist_zero_right] using hdil (show f x ∈ T from ⟨x, hx, rfl⟩)
  have hz : z ∈ closedBall (0 : V) 1 := by
    rw [mem_closedBall, dist_zero_right, show z = D⁻¹ • f x from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD)]
    exact (mul_le_mul_of_nonneg_left hfx (inv_nonneg.mpr hD.le)).trans_eq (inv_mul_cancel₀ hD.ne')
  refine ⟨g z, ⟨z, hz, rfl⟩, ?_⟩
  change c + D • (c + L z - c) = x
  rw [add_comm c (L z), add_sub_cancel_right, show z = D⁻¹ • f x from rfl,
    map_smul, smul_inv_smul₀ hD.ne']
  exact hgf x

/-- **Theorem 2.2** of [ye1997interior]. In positive dimension, every compact
full-dimensional convex body contains a unique maximum-volume inscribed ellipsoid.
Its dilation about its center by the dimension contains the body. -/
theorem theorem_2_2 [Nonempty m] {S : Set (EuclideanSpace ℝ m)} (hS : convexBody S) :
    ∃ E, IsJohnEllipsoid S E ∧
      (∀ F, IsJohnEllipsoid S F → F = E) ∧
      ∀ (c : EuclideanSpace ℝ m) (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m),
        E = affineEllipsoid c L →
          S ⊆ (fun x ↦ c + (Fintype.card m : ℝ) • (x - c)) '' E := by
  obtain ⟨E, hE, huniq⟩ := existsUnique_isJohnEllipsoid hS
  refine ⟨E, hE, huniq, ?_⟩
  intro c L he
  subst E
  exact johnEllipsoid_subset_dilation hS hE

end Ye
