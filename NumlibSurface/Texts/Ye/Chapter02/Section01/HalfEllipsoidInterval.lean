/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import NumlibSurface.Texts.Ye.Chapter02.Section01

/-!
# Ye, Section 2.1: Central sections of one-dimensional ellipsoids

In dimension one, a central half is itself an ellipsoid, with its center at the
midpoint of the half interval and its radius halved. It is the unique enclosing
ellipsoid of minimum volume.
This is §2.1 of [ye1997interior].
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace Ye

variable {m : Type*} [Fintype m]

/-- **Section 2.1.2** of [ye1997interior], the one-dimensional case of the shape formula.
The central half selected by a nonzero normal is an ellipsoid with center halfway from
the original center to the selected endpoint and with half the original radius. -/
theorem halfEllipsoid_shape_oneDim (hd : Fintype.card m = 1) (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m)
    {a : EuclideanSpace ℝ m} (ha : a ≠ 0) :
    let b := L.toContinuousLinearMap.adjoint a
    let u := ‖b‖⁻¹ • b
    let K := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ m)
      (1 / 2) (by norm_num)).toContinuousLinearEquiv
    {x ∈ affineEllipsoid c L | 0 ≤ inner ℝ a (x - c)} =
      affineEllipsoid (c + (1 / 2 : ℝ) • L u) (K.trans L) := by
  classical
  let b := L.toContinuousLinearMap.adjoint a
  let u := ‖b‖⁻¹ • b
  let K := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ m)
    (1 / 2) (by norm_num)).toContinuousLinearEquiv
  have hbia (z : EuclideanSpace ℝ m) : inner ℝ b z = inner ℝ a (L z) :=
    L.toContinuousLinearMap.adjoint_inner_left z a
  have hb : b ≠ 0 := by
    intro h
    have hz := hbia (L.symm a)
    rw [h, inner_zero_left, L.apply_symm_apply, eq_comm, inner_self_eq_zero] at hz
    exact ha hz
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖b‖⁻¹ • b from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb'), inv_mul_cancel₀ hb'.ne']
  have : Nonempty m := Fintype.card_pos_iff.mp (hd.symm ▸ Nat.zero_lt_one)
  have : Subsingleton m := Fintype.card_le_one_iff_subsingleton.mp hd.le
  let i : m := Classical.arbitrary m
  have hn (x : EuclideanSpace ℝ m) : ‖x‖ = |x i| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, sq_abs]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_eq_single i _ (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    intro j _ hj
    exact (hj (Subsingleton.elim j i)).elim
  have hu_sq : (u i) ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) ((hn u).symm.trans hu)
    change |u i| ^ 2 = (1 : ℝ) ^ 2 at h
    simpa only [sq_abs, one_pow] using h
  have hinner (z : EuclideanSpace ℝ m) : inner ℝ u z = u i * z i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [Finset.sum_eq_single i _ (fun hi ↦ (hi (Finset.mem_univ i)).elim), mul_comm]
    intro j _ hj
    exact (hj (Subsingleton.elim j i)).elim
  have hu_rep (z : EuclideanSpace ℝ m) : z = inner ℝ u z • u := by
    ext j
    have hj : j = i := Subsingleton.elim j i
    subst j
    rw [hinner, PiLp.smul_apply, smul_eq_mul]
    calc
      z i = z i * (u i) ^ 2 := by rw [hu_sq, mul_one]
      _ = _ := by ring
  have hnorm (z : EuclideanSpace ℝ m) : ‖z‖ = |inner ℝ u z| := calc
    ‖z‖ = ‖inner ℝ u z • u‖ := congrArg norm (hu_rep z)
    _ = |inner ℝ u z| := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
  have hb_rep : b = ‖b‖ • u := by
    dsimp only [u]
    rw [smul_inv_smul₀ hb'.ne']
  have hscalar (z : EuclideanSpace ℝ m) : inner ℝ a (L z) = ‖b‖ * inner ℝ u z := calc
    _ = inner ℝ b z := (hbia z).symm
    _ = inner ℝ (‖b‖ • u) z := congrArg (fun p ↦ inner ℝ p z) hb_rep
    _ = _ := real_inner_smul_left _ _ _
  have hK (z : EuclideanSpace ℝ m) : K z = (1 / 2 : ℝ) • z := rfl
  have hKsymm (z : EuclideanSpace ℝ m) : K.symm z = (2 : ℝ) • z := by
    apply K.injective
    rw [K.apply_symm_apply, hK, smul_smul]
    norm_num
  ext y
  let z := L.symm (y - c)
  let t := inner ℝ u z
  change (y ∈ affineEllipsoid c L ∧ 0 ≤ inner ℝ a (y - c)) ↔
    y ∈ affineEllipsoid (c + (1 / 2 : ℝ) • L u) (K.trans L)
  have hy : L z = y - c := L.apply_symm_apply _
  have hcut : inner ℝ a (y - c) = ‖b‖ * t := hy ▸ hscalar z
  have hnext : (K.trans L).symm (y - (c + (1 / 2 : ℝ) • L u)) = (2 * t - 1) • u := by
    change K.symm (L.symm (y - (c + (1 / 2 : ℝ) • L u))) = _
    rw [hKsymm, ← sub_sub, map_sub, map_smul, L.symm_apply_apply]
    change (2 : ℝ) • (z - (1 / 2 : ℝ) • u) = _
    conv_lhs => rw [hu_rep z]
    rw [← sub_smul, smul_smul]
    congr 1
    change 2 * (t - 1 / 2) = _
    ring
  rw [mem_affineEllipsoid, mem_affineEllipsoid, hnext, hcut,
    mul_nonneg_iff_of_pos_left hb', show ‖L.symm (y - c)‖ = |t| from hnorm z,
    norm_smul, hu, mul_one, Real.norm_eq_abs, abs_le, abs_le]
  constructor
  · rintro ⟨⟨_, hupper⟩, hlower⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlower, hupper⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private theorem volume_lt_of_proper_convexBody_subset
    {S T : Set (EuclideanSpace ℝ m)} (hS : IsCompact S) (hT : convexBody T)
    (hST : S ⊆ T) (hne : S ≠ T) : volume S < volume T := by
  have hnot : ¬ interior T ⊆ S := by
    intro h
    have h' := closure_mono h
    rw [hT.2.1.closure_interior_eq_closure_of_nonempty_interior hT.2.2,
      hT.1.isClosed.closure_eq, hS.isClosed.closure_eq] at h'
    exact hne (Subset.antisymm hST h')
  obtain ⟨x, hx, hxS⟩ := Set.not_subset.mp hnot
  let U := interior T \ S
  have hU : IsOpen U := isOpen_interior.sdiff hS.isClosed
  have hv : 0 < volume U := hU.measure_pos volume ⟨x, hx, hxS⟩
  have hdisj : Disjoint S U := Set.disjoint_left.mpr fun _ hy hy' ↦ hy'.2 hy
  have hle : volume S + volume U ≤ volume T := by
    rw [← measure_union hdisj hU.measurableSet]
    exact measure_mono (union_subset hST (sdiff_subset.trans interior_subset))
  exact (ENNReal.lt_add_right hS.measure_lt_top.ne hv.ne').trans_le hle

/-- **Section 2.1.2** of [ye1997interior], the one-dimensional case. The central half
interval itself is the unique minimum-volume enclosing ellipsoid. -/
theorem existsUnique_isLoewnerEllipsoid_centralHalf_oneDim
    (hd : Fintype.card m = 1) (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m)
    {a : EuclideanSpace ℝ m} (ha : a ≠ 0) :
    let S := {x ∈ affineEllipsoid c L | 0 ≤ inner ℝ a (x - c)}
    ∃! E, IsLoewnerEllipsoid S E := by
  let S := {x ∈ affineEllipsoid c L | 0 ≤ inner ℝ a (x - c)}
  have he : IsAffineEllipsoid S := ⟨_, _, halfEllipsoid_shape_oneDim hd c L ha⟩
  refine ⟨S, ⟨he, Subset.rfl, fun _ _ hsub ↦ measure_mono hsub⟩, ?_⟩
  intro E hE
  have hScompact : IsCompact S := by
    obtain ⟨p, T, hp⟩ := he
    rw [hp]
    exact (affineEllipsoid_convexBody p T).1
  have hBody : convexBody E := by
    obtain ⟨p, T, hp⟩ := hE.1
    rw [hp]
    exact affineEllipsoid_convexBody p T
  have hvol := hE.2.2 S he Subset.rfl
  by_contra hne
  exact (not_lt_of_ge hvol)
    (volume_lt_of_proper_convexBody_subset hScompact hBody hE.2.1 (Ne.symm hne))

end Ye
