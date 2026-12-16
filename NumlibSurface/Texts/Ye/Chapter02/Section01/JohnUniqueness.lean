/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Star.Real
import Numlib.Analysis.Matrix.Function.MidpointDeterminant
import Numlib.LinearAlgebra.Matrix.Decomposition.Polar
import Numlib.LinearAlgebra.Matrix.Decomposition.QR
import NumlibSurface.Texts.Ye.Chapter02.Section01.AffineEllipsoidImage
import NumlibSurface.Texts.Ye.Chapter02.Section01.JohnExistence

/-!
# Ye, Section 2.1: Uniqueness of the maximum-volume inscribed ellipsoid

After affine normalization, the positive polar factor of a competing ellipsoid
admits a midpoint with the identity. Comparing determinants forces the competing
ellipsoid to be a translate of the unit ball. A nonzero translation gives a
larger ellipsoid inside the convex hull of the two unit balls.
This is §2.1 of [ye1997interior].

## Main results

* `Ye.IsJohnEllipsoid.affine_image` transports maximum-volume inscribed ellipsoids.
* `Ye.isJohnEllipsoid_unique` gives uniqueness as a set.
* `Ye.existsUnique_isJohnEllipsoid` combines existence and uniqueness for convex bodies.
-/

open Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix

namespace Ye

variable {m : Type*} [Fintype m]

/-- Invertible affine maps carry maximum-volume inscribed ellipsoids to maximum-volume
inscribed ellipsoids of the image set. -/
theorem IsJohnEllipsoid.affine_image {S E : Set (EuclideanSpace ℝ m)}
    (h : IsJohnEllipsoid S E) (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    IsJohnEllipsoid ((fun x ↦ c + L x) '' S) ((fun x ↦ c + L x) '' E) := by
  obtain ⟨e, T, he⟩ := h.1
  subst E
  refine ⟨⟨c + L e, T.trans L, image_affineEllipsoid c e L T⟩, image_mono h.2.1, ?_⟩
  rintro _ ⟨d, K, rfl⟩ hd
  let F : EuclideanSpace ℝ m → EuclideanSpace ℝ m := fun x ↦ c + L x
  let G : EuclideanSpace ℝ m → EuclideanSpace ℝ m := fun x ↦ -(L.symm c) + L.symm x
  let d' := -(L.symm c) + L.symm d
  let K' := K.trans L.symm
  have hG : G '' affineEllipsoid d K = affineEllipsoid d' K' :=
    image_affineEllipsoid _ d L.symm K
  have hFG (x : EuclideanSpace ℝ m) : F (G x) = x := by simp [F, G, map_add]
  have hGF (x : EuclideanSpace ℝ m) : G (F x) = x := by simp [F, G, map_add]
  have hback : F '' affineEllipsoid d' K' = affineEllipsoid d K := by
    rw [← hG, image_image, show (fun x ↦ F (G x)) = id from funext hFG, image_id]
  have hsub : affineEllipsoid d' K' ⊆ S := by
    rw [← hG]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hd hx
    change F y = x at he
    rw [← he, hGF]
    exact hy
  have hmin := h.2.2 _ ⟨d', K', rfl⟩ hsub
  rw [← hback]
  change volume (F '' affineEllipsoid d' K') ≤ volume (F '' affineEllipsoid e T)
  rw [volume_image_affineEllipsoid, volume_image_affineEllipsoid]
  exact mul_le_mul_of_nonneg_left hmin zero_le

private theorem det_id_add_rankOne_unit {a : EuclideanSpace ℝ m} (ha : ‖a‖ = 1) (δ : ℝ) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) +
      δ • InnerProductSpace.rankOne ℝ a a).det =
      1 + δ := by
  classical
  let B := (EuclideanSpace.basisFun m ℝ).toBasis
  let F := Matrix.toEuclideanLin (m := m) (n := m) (𝕜 := ℝ)
  change LinearMap.det
      ((LinearMap.id : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m) +
        δ • (InnerProductSpace.rankOne ℝ a a).toLinearMap) = _
  rw [← LinearMap.det_toMatrix B]
  have hF : F.symm = LinearMap.toMatrix B B := by
    change Matrix.toEuclideanLin.symm = LinearMap.toMatrix B B
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  rw [← hF, map_add, map_smul]
  have hI : F.symm LinearMap.id = 1 :=
    F.symm_apply_eq.mpr (Matrix.toLpLin_one (p := 2)).symm
  rw [hI]
  change (1 + δ •
    Matrix.toEuclideanLin.symm ((InnerProductSpace.rankOne ℝ a a).toLinearMap)).det = _
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne, star_trivial,
    ← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul]
  have hdot : (a : m → ℝ) ⬝ᵥ a = 1 := by
    have h := real_inner_self_eq_norm_sq a
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ha, one_pow] at h
    exact h
  rw [hdot, smul_eq_mul, mul_one]

private theorem john_unitBall_translate_center_eq_zero {S : Set (EuclideanSpace ℝ m)}
    (hc : Convex ℝ S) (hB : IsJohnEllipsoid S (closedBall 0 1))
    {d : EuclideanSpace ℝ m} (hd : closedBall d 1 ⊆ S) : d = 0 := by
  by_contra hne
  let V := EuclideanSpace ℝ m
  let ρ := ‖d‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hne
  let a := ρ⁻¹ • d
  let δ := ρ / 2
  let p := (1 / 2 : ℝ) • d
  have ha : ‖a‖ = 1 := by
    change ‖ρ⁻¹ • d‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), inv_mul_cancel₀ hρ.ne']
  have hd' : ρ • a = d := smul_inv_smul₀ hρ.ne' d
  let T := ContinuousLinearMap.id ℝ V + δ • InnerProductSpace.rankOne ℝ a a
  have hTdet : T.det = 1 + δ := det_id_add_rankOne_unit ha δ
  have hT₁ : 1 < T.det := by
    rw [hTdet]
    exact lt_add_of_pos_right _ (half_pos hρ)
  let L := T.toContinuousLinearEquivOfDetNeZero (zero_lt_one.trans hT₁).ne'
  have hsub : affineEllipsoid p L ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have hzn : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hz' : d + z ∈ closedBall d 1 := by
      rw [mem_closedBall, dist_eq_norm, add_comm d, add_sub_cancel_right]
      exact hzn
    let t := (1 + inner ℝ a z) / 2
    have hinner : |inner ℝ a z| ≤ 1 := by
      have hh := abs_real_inner_le_norm a z
      rw [ha, one_mul] at hh
      exact hh.trans hzn
    have ht₀ : 0 ≤ t := by dsimp [t]; linarith [(abs_le.mp hinner).1]
    have ht₁ : t ≤ 1 := by dsimp [t]; linarith [(abs_le.mp hinner).2]
    have he : p + L z = (1 - t) • z + t • (d + z) := by
      change p + T z = _
      change (1 / 2 : ℝ) • d + (z + δ • (inner ℝ a z • a)) = _
      rw [← hd']
      dsimp only [δ, t]
      module
    change p + L z ∈ S
    rw [he]
    exact hc (hB.2.1 hz) (hd hz') (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel _ _)
  have hv := hB.2.2 _ ⟨p, L, rfl⟩ hsub
  have hle := (volume_affineEllipsoid_le_unitBall_iff_det p L).mp hv
  exact (not_lt_of_ge hle) (hT₁.trans_le (le_abs_self _))

private theorem unitBall_eq_of_isJohnEllipsoid
    {S E : Set (EuclideanSpace ℝ m)} (hS : Convex ℝ S)
    (hB : IsJohnEllipsoid S (closedBall 0 1)) (hE : IsJohnEllipsoid S E) :
    E = closedBall 0 1 := by
  classical
  let V := EuclideanSpace ℝ m
  obtain ⟨d, L, rfl⟩ := hE.1
  let B := (EuclideanSpace.basisFun m ℝ).toBasis
  let A := L.toLinearEquiv.toLinearMap
  let M := LinearMap.toMatrix B B A
  have hA : Matrix.toEuclideanLin M = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ A
  have hvol : volume (closedBall (0 : V) 1) = volume (affineEllipsoid d L) :=
    le_antisymm (hE.2.2 _ unitBall_isAffineEllipsoid hB.2.1)
      (hB.2.2 _ ⟨d, L, rfl⟩ hE.2.1)
  have hdetM : |M.det| = 1 := by
    dsimp only [M]
    rw [LinearMap.det_toMatrix]
    exact (unitBall_volume_eq_iff_det d L).mp hvol
  obtain ⟨U, P, hpolar⟩ := Matrix.exists_isPolarDecomposition_conjTranspose M le_rfl
  have hMP : M = P * Uᴴ := hpolar.eq_mul_conjTranspose
  have hU := hpolar.mem_unitaryGroup
  have hdetU : |U.det| = 1 := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_det_of_mem_unitaryGroup hU
  have hdetP : P.det = 1 := by
    rwa [hMP, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, abs_mul, hdetU, mul_one,
      abs_of_nonneg hpolar.posSemidef.det_nonneg] at hdetM
  have hnormU (z : V) : ‖Matrix.toEuclideanLin U z‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Matrix.sum_norm_sq_mulVec_of_mem_unitaryGroup hU z.ofLp
  have hUcancel (z : V) :
      Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U z) = z := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hpolar.conjTranspose_mul_self,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hLM (z : V) : L (Matrix.toEuclideanLin U z) = Matrix.toEuclideanLin P z := by
    change A (Matrix.toEuclideanLin U z) = _
    rw [← hA, hMP, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hUcancel]
  have hPfit : ∀ z ∈ closedBall (0 : V) 1, d + Matrix.toEuclideanLin P z ∈ S := by
    intro z hz
    rw [← hLM]
    apply hE.2.1
    refine ⟨Matrix.toEuclideanLin U z, ?_, rfl⟩
    simpa only [mem_closedBall, dist_zero_right, hnormU] using hz
  let P₁ := (1 / 2 : ℝ) • (1 + P)
  let F := (Matrix.toEuclideanLin P₁).toContinuousLinearMap
  have hFdet : F.det = P₁.det := by
    change LinearMap.det (Matrix.toEuclideanLin P₁) = P₁.det
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hP₁ := Matrix.det_half_smul_one_add_ge_one hpolar.posSemidef hdetP
  have hFd : 0 < F.det := (zero_lt_one.trans_le hP₁.1).trans_eq hFdet.symm
  let Y := F.toContinuousLinearEquivOfDetNeZero hFd.ne'
  let p := (1 / 2 : ℝ) • d
  have hY (z : V) : Y z = (1 / 2 : ℝ) • (z + Matrix.toEuclideanLin P z) := by
    change Matrix.toEuclideanLin P₁ z = _
    simp only [P₁, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hsub : affineEllipsoid p Y ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have he : p + Y z =
        (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (d + Matrix.toEuclideanLin P z) := by
      rw [hY, smul_add, smul_add]
      dsimp only [p]
      abel
    change p + Y z ∈ S
    rw [he]
    exact hS (hB.2.1 hz) (hPfit z hz) (by norm_num) (by norm_num) (by norm_num)
  have hdetY := (volume_affineEllipsoid_le_unitBall_iff_det p Y).mp
    (hB.2.2 _ ⟨p, Y, rfl⟩ hsub)
  change |F.det| ≤ 1 at hdetY
  rw [hFdet, abs_of_nonneg (zero_le_one.trans hP₁.1)] at hdetY
  have hP_eq : P = 1 := hP₁.2 hdetY
  have hLinverse (z : V) : L.symm z = Matrix.toEuclideanLin U z := by
    apply L.injective
    rw [L.apply_symm_apply, hLM, hP_eq, Matrix.toLpLin_one, LinearMap.id_apply]
  have hshift : affineEllipsoid d L = closedBall d 1 := by
    ext x
    rw [mem_affineEllipsoid, hLinverse, hnormU, mem_closedBall, dist_eq_norm]
  have hd₀ : d = 0 := john_unitBall_translate_center_eq_zero (d := d) hS hB (hshift ▸ hE.2.1)
  rw [hshift, hd₀]

/-- **Theorem 2.2** of [ye1997interior], uniqueness. Two maximum-volume inscribed
ellipsoids in a convex set are equal as sets. -/
theorem isJohnEllipsoid_unique {S E F : Set (EuclideanSpace ℝ m)} (hS : Convex ℝ S)
    (hE : IsJohnEllipsoid S E) (hF : IsJohnEllipsoid S F) : E = F := by
  obtain ⟨c, L, rfl⟩ := hE.1
  let f : EuclideanSpace ℝ m → EuclideanSpace ℝ m := fun x ↦ -(L.symm c) + L.symm x
  let g : EuclideanSpace ℝ m → EuclideanSpace ℝ m := fun x ↦ c + L x
  have hfg (x : EuclideanSpace ℝ m) : f (g x) = x := by simp [f, g, map_add]
  have hgf (x : EuclideanSpace ℝ m) : g (f x) = x := by simp [f, g, map_add]
  have hEeq : f '' affineEllipsoid c L = closedBall 0 1 := by
    change f '' (g '' closedBall 0 1) = closedBall 0 1
    rw [image_image, show (fun x ↦ f (g x)) = id from funext hfg, image_id]
  have hconv : Convex ℝ (f '' S) := by
    change Convex ℝ ((fun x ↦ -(L.symm c) + L.symm x) '' S)
    rw [← image_image]
    exact (hS.linear_image L.symm.toLinearEquiv.toLinearMap).vadd (-(L.symm c))
  have hE' := hE.affine_image (-(L.symm c)) L.symm
  change IsJohnEllipsoid (f '' S) (f '' affineEllipsoid c L) at hE'
  rw [hEeq] at hE'
  have hF' := hF.affine_image (-(L.symm c)) L.symm
  have h := unitBall_eq_of_isJohnEllipsoid hconv hE' hF'
  change f '' F = closedBall 0 1 at h
  rw [← hEeq] at h
  have he := congrArg (fun W : Set (EuclideanSpace ℝ m) ↦ g '' W) h
  rw [image_image, image_image, show (fun x ↦ g (f x)) = id from funext hgf, image_id,
    image_id] at he
  exact he.symm

/-- **Theorem 2.2** of [ye1997interior], existence and uniqueness. A compact
full-dimensional convex body contains exactly one ellipsoid of maximum volume. -/
theorem existsUnique_isJohnEllipsoid {S : Set (EuclideanSpace ℝ m)} (hS : convexBody S) :
    ∃! E, IsJohnEllipsoid S E := by
  obtain ⟨E, hE⟩ := exists_isJohnEllipsoid hS
  exact ⟨E, hE, fun F hF ↦ isJohnEllipsoid_unique hS.2.1 hF hE⟩

end Ye
