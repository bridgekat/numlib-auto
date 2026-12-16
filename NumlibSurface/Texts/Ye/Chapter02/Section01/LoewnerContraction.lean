/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import NumlibSurface.Texts.Ye.Chapter02.Section01.LoewnerExistence
import NumlibSurface.Texts.Ye.Chapter02.Section01.ShallowCap

/-!
# Ye, Section 2.1: Contraction of a minimum-volume enclosing ellipsoid

A convex body contained in its minimum-volume enclosing unit ball contains
the ball scaled by the reciprocal of the dimension. A separating hyperplane
would put the body in a shallow cap. A small change of the inverse affine map
encloses that cap while strictly decreasing the ellipsoid volume.
This is §2.1 of [ye1997interior].

## Main results

* `Ye.loewnerEllipsoid_shrink_subset` proves the contraction inclusion.
* `Ye.theorem_2_4` combines contraction with existence and uniqueness.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Ye

variable {m : Type*} [Fintype m]

private theorem inverseDet_le_one_of_unitBall_minimum
    {S : Set (EuclideanSpace ℝ m)} (hE : IsLoewnerEllipsoid S (closedBall 0 1))
    (A : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m)
    (h : ∀ x ∈ S, ‖A x + b‖ ≤ 1) : |A.det| ≤ 1 := by
  by_contra! hd
  let V := EuclideanSpace ℝ m
  let J := A.toContinuousLinearEquivOfDetNeZero (abs_pos.mp (zero_lt_one.trans hd))
  let c := -J.symm b
  have hsub : S ⊆ affineEllipsoid c J.symm := by
    intro x hx
    rw [mem_affineEllipsoid]
    change ‖J (x - c)‖ ≤ 1
    rw [map_sub, show J c = -b by simp [c], sub_neg_eq_add]
    exact h x hx
  have hvol := hE.2.2 _ ⟨c, J.symm, rfl⟩ hsub
  rw [volume_affineEllipsoid] at hvol
  let B := closedBall (0 : V) 1
  have hVB : 0 < volume B := by
    have h := isOpen_ball.measure_pos (volume : Measure V)
      (show (ball (0 : V) 1).Nonempty from ⟨0, mem_ball_self zero_lt_one⟩)
    exact h.trans_le (measure_mono ball_subset_closedBall)
  have hVfin : volume B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hv := ENNReal.toReal_pos hVB.ne' hVfin
  have hreal :=
    (ENNReal.toReal_le_toReal hVfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin)).mpr hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
  have hinv : 1 ≤ |LinearMap.det J.symm.toLinearEquiv.toLinearMap| := by
    apply (mul_le_mul_iff_left₀ hv).mp
    simpa only [one_mul] using hreal
  have hmult := mul_le_mul_of_nonneg_right hinv
    (abs_nonneg (LinearMap.det J.toLinearEquiv.toLinearMap))
  rw [one_mul, ← abs_mul, ContinuousLinearEquiv.toLinearEquiv_symm,
    J.toLinearEquiv.det_symm_mul_det, abs_one] at hmult
  exact (not_lt_of_ge hmult) hd

private theorem closedBall_inv_card_subset_of_unitBall_minimum [Nonempty m]
    {S : Set (EuclideanSpace ℝ m)} (hc : Convex ℝ S) (hclosed : IsClosed S) (hn : S.Nonempty)
    (hE : IsLoewnerEllipsoid S (closedBall 0 1)) :
    closedBall (0 : EuclideanSpace ℝ m) (1 / (Fintype.card m : ℝ)) ⊆ S := by
  classical
  let V := EuclideanSpace ℝ m
  let D := (Fintype.card m : ℝ)
  have hD : 0 < D := by
    change 0 < (Fintype.card m : ℝ)
    exact_mod_cast Fintype.card_pos (α := m)
  intro x hx
  by_contra hxS
  obtain ⟨f, u, hf, hfx⟩ := geometric_hahn_banach_closed_point hc hclosed hxS
  have hf₀ : f ≠ 0 := by
    intro he
    obtain ⟨y, hy⟩ := hn
    have hh := (hf y hy).trans hfx
    exact (lt_irrefl (0 : ℝ)) (by simpa only [he, zero_apply] using hh)
  let a := (InnerProductSpace.toDual ℝ V).symm f
  have ha : a ≠ 0 := by
    intro ha₀
    apply hf₀
    apply (InnerProductSpace.toDual ℝ V).symm.injective
    simpa only [map_zero] using ha₀
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨i, Q, _, hcoord⟩ := exists_align_cut_normal a ha
  have hcoord' (y : V) : Q y i = ‖a‖⁻¹ * f y := by
    rw [hcoord]
    exact congrArg (‖a‖⁻¹ * ·) (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ))
  let β := max 0 (‖a‖⁻¹ * u)
  have hβ₀ : 0 ≤ β := le_max_left _ _
  have hxn : ‖x‖ ≤ 1 / D := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hu : ‖a‖⁻¹ * u < 1 / D := calc
    _ < ‖a‖⁻¹ * f x := mul_lt_mul_of_pos_left hfx (inv_pos.mpr ha₀)
    _ = Q x i := (hcoord' x).symm
    _ ≤ |Q x i| := le_abs_self _
    _ ≤ ‖Q x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Q x) i
    _ = ‖x‖ := Q.norm_map _
    _ ≤ _ := hxn
  have hβ : β < 1 / D := max_lt (one_div_pos.mpr hD) hu
  let R := Q.toContinuousLinearEquiv
  have hball : (fun y ↦ (0 : V) + R y) '' closedBall 0 1 = closedBall 0 1 := by
    simp only [zero_add]
    change Q '' closedBall 0 1 = closedBall 0 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [mem_closedBall, dist_zero_right, Q.norm_map] using hz
    · intro hy
      refine ⟨Q.symm y, ?_, Q.apply_symm_apply _⟩
      simpa only [mem_closedBall, dist_zero_right, Q.symm.norm_map] using hy
  have hmin := hE.affine_image (0 : V) R
  rw [hball] at hmin
  obtain ⟨A, b, hdetA, _, hcap, _⟩ := exists_coordinateShallowCap_affinePerturbation i hβ₀ hβ
  have hfit : ∀ y ∈ (fun y ↦ (0 : V) + R y) '' S, ‖A y + b‖ ≤ 1 := by
    intro y hy
    refine hcap y (hmin.2.1 hy) ?_
    obtain ⟨z, hz, rfl⟩ := hy
    have hle : Q z i ≤ β := calc
      _ = ‖a‖⁻¹ * f z := hcoord' z
      _ ≤ ‖a‖⁻¹ * u := mul_le_mul_of_nonneg_left (hf z hz).le (inv_nonneg.mpr ha₀.le)
      _ ≤ _ := le_max_right _ _
    change ((0 : V) + R z) i ≤ β
    rw [zero_add, show R z = Q z from rfl]
    exact hle
  exact (not_lt_of_ge (inverseDet_le_one_of_unitBall_minimum hmin A b hfit))
    (hdetA.trans_le (le_abs_self _))

/-- **Theorem 2.4** of [ye1997interior], contraction. Contracting a minimum-volume
enclosing ellipsoid of a convex body about its center by the reciprocal of the
dimension gives a subset of the body. -/
theorem loewnerEllipsoid_shrink_subset [Nonempty m] {S : Set (EuclideanSpace ℝ m)}
    (hS : convexBody S) {c : EuclideanSpace ℝ m}
    {L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m}
    (hE : IsLoewnerEllipsoid S (affineEllipsoid c L)) :
    (fun x ↦ c + (1 / (Fintype.card m : ℝ)) • (x - c)) '' affineEllipsoid c L ⊆ S := by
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
  have hmin := hE.affine_image (-(L.symm c)) L.symm
  change IsLoewnerEllipsoid T (f '' affineEllipsoid c L) at hmin
  rw [hB] at hmin
  have hconv : Convex ℝ T := by
    change Convex ℝ ((fun x ↦ -(L.symm c) + L.symm x) '' S)
    rw [← image_image]
    exact (hS.2.1.linear_image L.symm.toLinearEquiv.toLinearMap).vadd (-(L.symm c))
  have hclosed : IsClosed T := (hS.1.image (continuous_const.add L.symm.continuous)).isClosed
  have hnonempty : T.Nonempty := (hS.2.2.mono interior_subset).image f
  have hshrink := closedBall_inv_card_subset_of_unitBall_minimum hconv hclosed hnonempty hmin
  rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
  have hz' : (1 / D : ℝ) • z ∈ closedBall (0 : V) (1 / D) := by
    have hz₁ : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hD' : 0 ≤ (1 / D : ℝ) := (one_div_pos.mpr hD).le
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hD']
    exact (mul_le_mul_of_nonneg_left hz₁ hD').trans_eq (mul_one _)
  obtain ⟨x, hx, he⟩ := hshrink hz'
  have hEq := congrArg g he
  rw [hgf] at hEq
  have hEq' : x = c + (1 / D : ℝ) • L z := by simpa only [g, map_smul] using hEq
  have hm : c + (1 / D : ℝ) • L z ∈ S := hEq' ▸ hx
  simpa only [add_comm c (L z), add_sub_cancel_right] using hm

/-- **Theorem 2.4** of [ye1997interior]. In positive dimension, every compact
full-dimensional convex body has a unique minimum-volume enclosing ellipsoid.
Its contraction about its center by the reciprocal of the dimension is contained
in the body. -/
theorem theorem_2_4 [Nonempty m] {S : Set (EuclideanSpace ℝ m)} (hS : convexBody S) :
    ∃ E, IsLoewnerEllipsoid S E ∧
      (∀ F, IsLoewnerEllipsoid S F → F = E) ∧
      ∀ (c : EuclideanSpace ℝ m) (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m),
        E = affineEllipsoid c L →
          (fun x ↦ c + (1 / (Fintype.card m : ℝ)) • (x - c)) '' E ⊆ S := by
  obtain ⟨E, hE, huniq⟩ := existsUnique_isLoewnerEllipsoid hS
  refine ⟨E, hE, huniq, ?_⟩
  intro c L he
  subst E
  exact loewnerEllipsoid_shrink_subset hS hE

end Ye
