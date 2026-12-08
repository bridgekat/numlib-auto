import Mathlib.Algebra.Order.Star.Real
import Numlib.Analysis.Matrix.Function.LogDet
import Numlib.LinearAlgebra.Matrix.Decomposition.Polar
import NumlibSurface.Ye.Chapter02.Section01.HalfEllipsoidInterval
import NumlibSurface.Ye.Chapter02.Section01.HalfEllipsoidShape

/-!
# Uniqueness of the minimum-volume enclosing ellipsoid

After an affine normalization, the polar decomposition of a competing ellipsoid
gives a positive semidefinite inverse linear part. Averaging this part with the
identity and comparing determinants forces the inverse linear part to be orthogonal.
The parallelogram identity then forces the centers to coincide.

## Main results

* `Ye.isLoewnerEllipsoid_unique` gives uniqueness whenever an enclosing ellipsoid
  of minimum volume exists.
* `Ye.existsUnique_isLoewnerEllipsoid_centralHalf` applies this to the exact
  enclosure of a central half.
-/

open Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix

namespace Ye

variable {m : Type*} [Fintype m]

private theorem det_half_smul_one_add_ge_one [DecidableEq m] {P : Matrix m m ℝ}
    (hP : P.PosSemidef) (hdet : P.det = 1) :
    1 ≤ (((1 / 2 : ℝ) • (1 + P)).det) ∧
      (((1 / 2 : ℝ) • (1 + P)).det ≤ 1 → P = 1) := by
  let vals := hP.1.eigenvalues
  have hprod : ∏ i, vals i = 1 := hP.1.det_eq_prod_eigenvalues.symm.trans hdet
  have hpos (i : m) : 0 < vals i := by
    refine lt_of_le_of_ne (hP.eigenvalues_nonneg i) (Ne.symm fun hz ↦ ?_)
    exact zero_ne_one ((Finset.prod_eq_zero (Finset.mem_univ i) hz).symm.trans hprod)
  have hroot : ∏ i, Real.sqrt (vals i) = 1 := by
    rw [← Real.sqrt_prod _ (fun i _ ↦ (hpos i).le), hprod, Real.sqrt_one]
  have hD : (((1 / 2 : ℝ) • (1 + P)).det) = ∏ i, ((1 + vals i) / 2) := by
    rw [Matrix.det_smul, hP.1.det_one_add_eq_prod_one_add_eigenvalues]
    rw [show (Fintype.card m) = Finset.univ.card from Finset.card_univ.symm,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ ↦ by ring)
  have havg (i : m) : 0 ≤ (1 + vals i) / 2 :=
    div_nonneg (add_nonneg zero_le_one (hpos i).le) (by norm_num)
  have hrule (i : m) : Real.sqrt (vals i) ≤ (1 + vals i) / 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (havg i)).mp
    rw [Real.sq_sqrt (hpos i).le]
    nlinarith [sq_nonneg (vals i - 1)]
  refine ⟨?_, fun hle ↦ ?_⟩
  · calc
      (1 : ℝ) = ∏ i, Real.sqrt (vals i) := hroot.symm
      _ ≤ ∏ i, (1 + vals i) / 2 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ hrule i)
      _ = _ := hD.symm
  have hv (i : m) : vals i = 1 := by
    by_contra hi
    have hlt : Real.sqrt (vals i) < (1 + vals i) / 2 := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (havg i)).mp
      rw [Real.sq_sqrt (hpos i).le]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]
    have hprod_lt := Finset.prod_lt_prod₀
      (fun j _ ↦ Real.sqrt_pos.mpr (hpos j)) (fun j _ ↦ hrule j)
      ⟨i, Finset.mem_univ i, hlt⟩
    rw [hroot, ← hD] at hprod_lt
    exact (not_lt_of_ge hle) hprod_lt
  have he : (RCLike.ofReal : ℝ → ℝ) ∘ hP.1.eigenvalues = fun _ ↦ 1 := by
    ext j
    simpa only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using hv j
  rw [hP.1.spectral_theorem, he, Matrix.diagonal_one, map_one]

private theorem unitBall_isAffineEllipsoid :
    IsAffineEllipsoid (closedBall (0 : EuclideanSpace ℝ m) 1) := by
  refine ⟨0, ContinuousLinearEquiv.refl ℝ _, ?_⟩
  ext x
  simp [mem_affineEllipsoid, mem_closedBall, dist_zero_right]

private theorem volume_unitBall_pos_lt_top :
    0 < volume (closedBall (0 : EuclideanSpace ℝ m) 1) ∧
      volume (closedBall (0 : EuclideanSpace ℝ m) 1) < ∞ := by
  obtain ⟨d, L, he⟩ := unitBall_isAffineEllipsoid (m := m)
  rw [he]
  exact convexBody_volume_pos_lt_top (affineEllipsoid_convexBody d L)

private theorem unitBall_volume_le_iff_det (c : EuclideanSpace ℝ m)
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

private theorem unitBall_volume_eq_iff_det (c : EuclideanSpace ℝ m)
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

private theorem translate_unitBall_eq_zero_of_minimal [Nonempty m]
    {C : Set (EuclideanSpace ℝ m)} (h : IsLoewnerEllipsoid C (closedBall 0 1))
    {d : EuclideanSpace ℝ m} (hd : C ⊆ closedBall d 1) : d = 0 := by
  classical
  by_contra hne
  let p := (1 / 2 : ℝ) • d
  let q := min (1 / 2 : ℝ) (‖d‖ ^ 2 / 4)
  let r := Real.sqrt (1 - q)
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hne
  have hq : 0 < q := lt_min (by norm_num) (div_pos (sq_pos_of_pos hdn) (by norm_num))
  have hq₁ : q ≤ 1 / 2 := min_le_left _ _
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr₁ : r < 1 := by
    apply (sq_lt_sq₀ hr.le zero_le_one).mp
    change (Real.sqrt (1 - q)) ^ 2 < (1 : ℝ) ^ 2
    rw [Real.sq_sqrt (by linarith)]
    linarith
  let K := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ m) r hr.ne').toContinuousLinearEquiv
  have hK (x : EuclideanSpace ℝ m) : K x = r • x := rfl
  have hKinv (x : EuclideanSpace ℝ m) : K.symm x = r⁻¹ • x := by
    apply K.injective
    rw [K.apply_symm_apply, hK, smul_inv_smul₀ hr.ne']
  have hS : C ⊆ affineEllipsoid p K := by
    intro x hx
    have hx₁ : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using h.2.1 hx
    have hx₂ : ‖x - d‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hd hx
    have hpar := parallelogram_law_with_norm ℝ (x - p) p
    have hpp : p + p = d := by
      dsimp [p]
      rw [← add_smul]
      norm_num
    rw [sub_add_cancel, sub_sub, hpp] at hpar
    have hp : ‖p‖ ^ 2 = ‖d‖ ^ 2 / 4 := by
      rw [show p = (1 / 2 : ℝ) • d from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hq₂ : q ≤ ‖d‖ ^ 2 / 4 := min_le_right _ _
    have hdist : ‖x - p‖ ≤ r := by
      apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
      change ‖x - p‖ ^ 2 ≤ (Real.sqrt (1 - q)) ^ 2
      rw [Real.sq_sqrt (by linarith)]
      rw [hp] at hpar
      nlinarith [norm_nonneg x, norm_nonneg (x - d)]
    rw [mem_affineEllipsoid, hKinv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hr.le)).trans_eq
      (inv_mul_cancel₀ hr.ne')
  have hdet : 1 ≤ |LinearMap.det K.toLinearEquiv.toLinearMap| :=
    (unitBall_volume_le_iff_det p K).mp (h.2.2 _ ⟨p, K, rfl⟩ hS)
  have hKeq : K.toLinearEquiv.toLinearMap =
      r • (LinearMap.id : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m) := by
    ext1 x
    exact hK x
  have hrpow : r ^ Module.finrank ℝ (EuclideanSpace ℝ m) < 1 :=
    pow_lt_one₀ hr.le hr₁ (by simp [Fintype.card_ne_zero])
  rw [hKeq, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_of_nonneg (by positivity)] at hdet
  exact (not_lt_of_ge hdet) hrpow

private theorem unitBall_eq_of_isLoewnerEllipsoid [Nonempty m]
    {C E : Set (EuclideanSpace ℝ m)}
    (h : IsLoewnerEllipsoid C (closedBall 0 1)) (hE : IsLoewnerEllipsoid C E) :
    E = closedBall 0 1 := by
  classical
  obtain ⟨d, L, rfl⟩ := hE.1
  let B := (EuclideanSpace.basisFun m ℝ).toBasis
  let A := L.symm.toLinearEquiv.toLinearMap
  let M := LinearMap.toMatrix B B A
  have hA : Matrix.toEuclideanLin M = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ A
  have hvol : volume (closedBall (0 : EuclideanSpace ℝ m) 1) =
      volume (affineEllipsoid d L) :=
    le_antisymm (h.2.2 _ ⟨d, L, rfl⟩ hE.2.1)
      (hE.2.2 _ unitBall_isAffineEllipsoid h.2.1)
  have hLdet := (unitBall_volume_eq_iff_det d L).mp hvol
  have hdetA : |M.det| = 1 := by
    have hh := congrArg _root_.abs L.toLinearEquiv.det_symm_mul_det
    rw [abs_mul, hLdet, mul_one, abs_one] at hh
    dsimp only [M]
    rw [LinearMap.det_toMatrix]
    exact hh
  obtain ⟨U, P, hpolar⟩ := Matrix.exists_isPolarDecomposition M le_rfl
  have hU := hpolar.mem_unitaryGroup
  have hdetU : |U.det| = 1 := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_det_of_mem_unitaryGroup hU
  have hdetP : P.det = 1 := by
    rwa [hpolar.eq_mul, Matrix.det_mul, abs_mul, hdetU, one_mul,
      abs_of_nonneg hpolar.posSemidef.det_nonneg] at hdetA
  have hnormU (x : EuclideanSpace ℝ m) : ‖Matrix.toEuclideanLin U x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Matrix.sum_norm_sq_mulVec_of_mem_unitaryGroup hU x.ofLp
  have hnormP (x : EuclideanSpace ℝ m) : ‖Matrix.toEuclideanLin P x‖ = ‖A x‖ := by
    rw [← hA, hpolar.eq_mul, Matrix.toLpLin_mul_same]
    exact (hnormU _).symm
  let P₁ := (1 / 2 : ℝ) • (1 + P)
  let F := Matrix.toEuclideanLin P₁
  have hFdet : LinearMap.det F = P₁.det := by
    dsimp only [F]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hP₁ := det_half_smul_one_add_ge_one hpolar.posSemidef hdetP
  have hFp : 0 < LinearMap.det F := (zero_lt_one.trans_le hP₁.1).trans_eq hFdet.symm
  let Y := (F.equivOfDetNeZero hFp.ne').toContinuousLinearEquiv
  let p := Y.symm ((1 / 2 : ℝ) • Matrix.toEuclideanLin P d)
  have hY (x : EuclideanSpace ℝ m) :
      Y x = (1 / 2 : ℝ) • (x + Matrix.toEuclideanLin P x) := by
    change F x = _
    simp only [F, P₁, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hsub : C ⊆ affineEllipsoid p Y.symm := by
    intro x hx
    have hx₁ : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using h.2.1 hx
    have hx₂ : ‖Matrix.toEuclideanLin P (x - d)‖ ≤ 1 := by
      rw [hnormP]
      exact mem_affineEllipsoid.mp (hE.2.1 hx)
    rw [mem_affineEllipsoid]
    change ‖Y (x - p)‖ ≤ 1
    rw [map_sub, show Y p = (1 / 2 : ℝ) • Matrix.toEuclideanLin P d from Y.apply_symm_apply _,
      hY]
    have he : (1 / 2 : ℝ) • (x + Matrix.toEuclideanLin P x) -
          (1 / 2 : ℝ) • Matrix.toEuclideanLin P d =
          (1 / 2 : ℝ) • (x + Matrix.toEuclideanLin P (x - d)) := by
      rw [← smul_sub, map_sub, add_sub_assoc]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith only [norm_add_le x (Matrix.toEuclideanLin P (x - d)), hx₁, hx₂]
  have hdetYsymm : 1 ≤ |LinearMap.det Y.symm.toLinearEquiv.toLinearMap| :=
    (unitBall_volume_le_iff_det p Y.symm).mp (h.2.2 _ ⟨p, Y.symm, rfl⟩ hsub)
  have hprod := congrArg _root_.abs Y.toLinearEquiv.det_mul_det_symm
  rw [abs_mul, abs_one] at hprod
  have hdetY : 0 ≤ LinearMap.det Y.toLinearEquiv.toLinearMap := hFp.le
  have hP₁le : P₁.det ≤ 1 := by
    rw [← hFdet]
    change LinearMap.det Y.toLinearEquiv.toLinearMap ≤ 1
    calc
      _ = |LinearMap.det Y.toLinearEquiv.toLinearMap| * 1 := by rw [mul_one, abs_of_nonneg hdetY]
      _ ≤ |LinearMap.det Y.toLinearEquiv.toLinearMap| *
          |LinearMap.det Y.symm.toLinearEquiv.toLinearMap| :=
        mul_le_mul_of_nonneg_left hdetYsymm (abs_nonneg _)
      _ = _ := hprod
  have hP_eq : P = 1 := hP₁.2 hP₁le
  have hAnorm (x : EuclideanSpace ℝ m) : ‖A x‖ = ‖x‖ := by
    rw [← hnormP, hP_eq, Matrix.toLpLin_one, LinearMap.id_apply]
  have hB : affineEllipsoid d L = closedBall d 1 := by
    ext x
    rw [mem_affineEllipsoid, mem_closedBall, dist_eq_norm]
    change ‖A (x - d)‖ ≤ 1 ↔ ‖x - d‖ ≤ 1
    rw [hAnorm]
  have hd : d = 0 := translate_unitBall_eq_zero_of_minimal (d := d) h (hB ▸ hE.2.1)
  rw [hB, hd]

/-- **Theorem 2.4** of [ye1997interior], uniqueness. If two affine ellipsoids enclosing
the same set both have minimum volume, then they are equal as sets. -/
theorem isLoewnerEllipsoid_unique [Nonempty m] {S E F : Set (EuclideanSpace ℝ m)}
    (hE : IsLoewnerEllipsoid S E) (hF : IsLoewnerEllipsoid S F) : E = F := by
  obtain ⟨c, L, rfl⟩ := hE.1
  let f : EuclideanSpace ℝ m → EuclideanSpace ℝ m := fun x ↦ -(L.symm c) + L.symm x
  let g : EuclideanSpace ℝ m → EuclideanSpace ℝ m := fun x ↦ c + L x
  have hfg (x : EuclideanSpace ℝ m) : f (g x) = x := by simp [f, g, map_add]
  have hgf (x : EuclideanSpace ℝ m) : g (f x) = x := by simp [f, g, map_add]
  have hEeq : f '' affineEllipsoid c L = closedBall 0 1 := by
    change f '' (g '' closedBall 0 1) = closedBall 0 1
    rw [image_image, show (fun x ↦ f (g x)) = id from funext hfg, image_id]
  have hE' := hE.affine_image (-(L.symm c)) L.symm
  change IsLoewnerEllipsoid (f '' S) (f '' affineEllipsoid c L) at hE'
  rw [hEeq] at hE'
  have hF' := hF.affine_image (-(L.symm c)) L.symm
  have h := unitBall_eq_of_isLoewnerEllipsoid hE' hF'
  change f '' F = closedBall 0 1 at h
  rw [← hEeq] at h
  have he := congrArg (fun W : Set (EuclideanSpace ℝ m) ↦ g '' W) h
  rw [image_image, image_image, show (fun x ↦ g (f x)) = id from funext hgf, image_id,
    image_id] at he
  exact he.symm

/-- **Section 2.1.2** of [ye1997interior], the enclosure in Theorem 2.5 is unique.
A central half selected by a nonzero normal has exactly one minimum-volume enclosing
ellipsoid. -/
theorem existsUnique_isLoewnerEllipsoid_centralHalf [Nonempty m]
    (c : EuclideanSpace ℝ m) (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m)
    {a : EuclideanSpace ℝ m} (ha : a ≠ 0) :
    ∃! E, IsLoewnerEllipsoid {x ∈ affineEllipsoid c L | 0 ≤ inner ℝ a (x - c)} E := by
  by_cases hd : 1 < Fintype.card m
  · obtain ⟨T, hmin, _⟩ := halfEllipsoid_shape hd c L ha
    exact ⟨_, hmin, fun _ hE ↦ isLoewnerEllipsoid_unique hE hmin⟩
  · have hdim : Fintype.card m = 1 := le_antisymm (le_of_not_gt hd) Fintype.card_pos
    exact existsUnique_isLoewnerEllipsoid_centralHalf_oneDim hdim c L ha

end Ye
