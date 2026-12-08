import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Numlib.LinearAlgebra.Matrix.Decomposition.QR
import NumlibSurface.Ye.Chapter02.Section01.HalfEllipsoidGeometry

/-!
# Exact minimum-volume enclosures of central halves

A finite isotropic contact measure certifies that a Euclidean ball has minimum volume
among enclosing ellipsoids. The apex and antipodal rim contacts of the normalized
central half give such a measure. Invertible affine maps transport the minimum-volume
enclosure to the original ellipsoid.

## Main results

* `Ye.isLoewnerEllipsoid_unitBall_of_isotropicContacts` gives the contact certificate.
* `Ye.exists_minimumVolume_affineHalfEllipsoid` gives the exact ellipsoid in the original
  coordinates.
-/

open Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix

namespace Ye

variable {m κ : Type*} [Fintype m] [Fintype κ]

open Classical in
private theorem weighted_affine_sq_of_isotropic {z : κ → m → ℝ} {w : κ → ℝ} {ν : ℝ}
    (hsum : ∑ r, w r = 1) (hmean : ∀ i, ∑ r, w r * z r i = 0)
    (hmoment : ∀ i j, ∑ r, w r * (z r i * z r j) = if i = j then ν else 0)
    (l : m → ℝ) (b : ℝ) :
    (∑ r, w r * (b + ∑ i, l i * z r i) ^ 2) = b ^ 2 + ν * ∑ i, l i ^ 2 := by
  classical
  let q : κ → ℝ := fun r ↦ ∑ i, l i * z r i
  have hlin : ∑ r, w r * q r = 0 := calc
    _ = ∑ r, ∑ i, l i * (w r * z r i) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [show q r = ∑ i, l i * z r i from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i, ∑ r, l i * (w r * z r i) := Finset.sum_comm
    _ = 0 := by simp_rw [← Finset.mul_sum, hmean, mul_zero, Finset.sum_const_zero]
  have hsq : ∑ r, w r * q r ^ 2 = ν * ∑ i, l i ^ 2 := calc
    _ = ∑ r, ∑ i, ∑ j, (l i * l j) * (w r * (z r i * z r j)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [show q r = ∑ i, l i * z r i from rfl, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ r, ∑ j, (l i * l j) * (w r * (z r i * z r j)) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ r, (l i * l j) * (w r * (z r i * z r j)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, (l i * l j) * (if i = j then ν else 0) := by
      simp_rw [← Finset.mul_sum, hmoment]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i _ (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      · simp only [ite_true]
        ring
      · intro j _ hj
        simp [Ne.symm hj]
  change (∑ r, w r * (b + q r) ^ 2) = b ^ 2 + ν * ∑ i, l i ^ 2
  calc
    _ = (∑ r, w r) * b ^ 2 + (2 * b) * (∑ r, w r * q r) + ∑ r, w r * q r ^ 2 := by
      conv_rhs => rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = _ := by rw [hsum, hlin, hsq, one_mul, mul_zero, add_zero]

open Classical in
private theorem norm_det_le_one_of_sum_sq_le_card
    (M : Matrix m m ℝ) (h : (∑ j, ∑ i, (M i j) ^ 2) ≤ (Fintype.card m : ℝ)) :
    |M.det| ≤ 1 := by
  classical
  let : LinearOrder m := LinearOrder.lift' (Fintype.equivFin m) (Fintype.equivFin m).injective
  let c : m → ℝ := fun j ↦ ∑ i, M i j ^ 2
  have hc (j : m) : 0 ≤ c j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdet : |@Matrix.det m (Classical.decEq m) _ ℝ _ M| ≤ ∏ j, Real.sqrt (c j) := by
    have hdec : Classical.decEq m = (inferInstance : DecidableEq m) := Subsingleton.elim _ _
    rw [hdec]
    simpa only [c, Real.norm_eq_abs, sq_abs] using Matrix.norm_det_le_prod_sqrt_sum_norm_sq M
  refine hdet.trans ?_
  by_cases hz : ∃ j, c j = 0
  · obtain ⟨j, hj⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    exact zero_le_one
  have hp (j : m) : 0 < c j := lt_of_le_of_ne (hc j) (Ne.symm fun hj ↦ hz ⟨j, hj⟩)
  have hroot (j : m) : 0 < Real.sqrt (c j) := Real.sqrt_pos.mpr (hp j)
  rw [← Real.log_le_log_iff (Finset.prod_pos (fun j _ ↦ hroot j)) zero_lt_one,
    Real.log_one, Real.log_prod (fun j _ ↦ (hroot j).ne')]
  have hle : ∑ j, Real.log (Real.sqrt (c j)) ≤ ∑ j, (c j - 1) / 2 :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [Real.log_sqrt (hc j)]
      exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (hp j)) (by norm_num)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_one] at hle
  exact hle.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num))

open Classical in
/-- An isotropic probability measure of finite support in a set contained in the Euclidean
unit ball certifies that the ball is an enclosing ellipsoid of minimum volume. -/
theorem isLoewnerEllipsoid_unitBall_of_isotropicContacts [Nonempty m]
    {C : Set (EuclideanSpace ℝ m)} (hC : C ⊆ closedBall 0 1)
    (z : κ → EuclideanSpace ℝ m) (w : κ → ℝ)
    (hz : ∀ r, z r ∈ C) (hw : ∀ r, 0 ≤ w r) (hsum : ∑ r, w r = 1)
    (hmean : ∀ i, ∑ r, w r * z r i = 0)
    (hmoment : ∀ i j, ∑ r, w r * (z r i * z r j) =
      if i = j then (Fintype.card m : ℝ)⁻¹ else 0) :
    IsLoewnerEllipsoid C (closedBall 0 1) := by
  classical
  let I := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ m)
  have hball : affineEllipsoid (0 : EuclideanSpace ℝ m) I = closedBall 0 1 := by
    ext x
    simp [I, mem_affineEllipsoid, mem_closedBall, dist_zero_right]
  refine ⟨⟨0, I, hball.symm⟩, hC, ?_⟩
  rintro _ ⟨c, L, rfl⟩ hsub
  let A := L.symm.toLinearEquiv.toLinearMap
  let b := -A c
  let B := (EuclideanSpace.basisFun m ℝ).toBasis
  let M := LinearMap.toMatrix B B A
  let D := (Fintype.card m : ℝ)
  have hD : 0 < D := by
    change 0 < (Fintype.card m : ℝ)
    exact_mod_cast Fintype.card_pos (α := m)
  have hA (x : EuclideanSpace ℝ m) : A x + b = L.symm (x - c) := by
    simp only [b, sub_eq_add_neg, map_add, map_neg, A, ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap]
  have hM : Matrix.toEuclideanLin M = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ A
  have hcoord (x : EuclideanSpace ℝ m) (i : m) :
      (A x + b) i = b i + ∑ j, M i j * x j := by
    rw [PiLp.add_apply, add_comm, ← hM, Matrix.toLpLin_apply]
    rfl
  have hweighted :
      (∑ r, w r * ‖A (z r) + b‖ ^ 2) = ‖b‖ ^ 2 + D⁻¹ * ∑ j, ∑ i, M i j ^ 2 := calc
    _ = ∑ r, ∑ i, w r * (b i + ∑ j, M i j * z r j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, hcoord, Finset.mul_sum]
    _ = ∑ i, ∑ r, w r * (b i + ∑ j, M i j * z r j) ^ 2 := Finset.sum_comm
    _ = ∑ i, ((b i) ^ 2 + D⁻¹ * ∑ j, M i j ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦
        weighted_affine_sq_of_isotropic hsum hmean hmoment (M i) (b i)
    _ = _ := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [Finset.sum_comm]
  have hle : ‖b‖ ^ 2 + D⁻¹ * ∑ j, ∑ i, M i j ^ 2 ≤ 1 := by
    rw [← hweighted, ← hsum]
    apply Finset.sum_le_sum
    intro r _
    have hr : ‖A (z r) + b‖ ≤ 1 := by
      rw [hA]
      exact mem_affineEllipsoid.mp (hsub (hz r))
    have hsquare : ‖A (z r) + b‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (A (z r) + b)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsquare (hw r)
  have hsq : ∑ j, ∑ i, M i j ^ 2 ≤ D := by
    have h := (le_add_of_nonneg_left (sq_nonneg ‖b‖)).trans hle
    rw [← div_eq_inv_mul] at h
    simpa only [one_mul] using (div_le_iff₀ hD).mp h
  have hadet : |LinearMap.det A| ≤ 1 := by
    rw [← LinearMap.det_toMatrix B]
    exact norm_det_le_one_of_sum_sq_le_card M hsq
  have hprod : |LinearMap.det A| * |LinearMap.det L.toLinearEquiv.toLinearMap| = 1 := calc
    _ = |LinearMap.det A * LinearMap.det L.toLinearEquiv.toLinearMap| := (abs_mul _ _).symm
    _ = 1 := by
      change |LinearMap.det L.toLinearEquiv.symm.toLinearMap *
          LinearMap.det L.toLinearEquiv.toLinearMap| = 1
      rw [L.toLinearEquiv.det_symm_mul_det, abs_one]
  have hL : 1 ≤ |LinearMap.det L.toLinearEquiv.toLinearMap| := calc
    _ = |LinearMap.det A| * |LinearMap.det L.toLinearEquiv.toLinearMap| := hprod.symm
    _ ≤ 1 * |LinearMap.det L.toLinearEquiv.toLinearMap| :=
      mul_le_mul_of_nonneg_right hadet (abs_nonneg _)
    _ = _ := one_mul _
  rw [← hball, volume_affineEllipsoid, volume_affineEllipsoid,
    show LinearMap.det I.toLinearEquiv.toLinearMap = 1 from LinearMap.det_id,
    abs_one, ENNReal.ofReal_one]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hL) zero_le

open Classical in
/-- The normalized apex and symmetric rim contacts of a central half-ball certify minimum
volume of the unit ball among enclosing ellipsoids. -/
theorem isLoewnerEllipsoid_unitBall_of_halfBallContacts (i : m) (hd : 1 < Fintype.card m)
    {C : Set (EuclideanSpace ℝ m)} (hC : C ⊆ closedBall 0 1)
    (ha : EuclideanSpace.single i (1 : ℝ) ∈ C)
    (hrim : ∀ j : m, j ≠ i → ∀ b : Bool,
      -(Fintype.card m : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ) +
        (if b then Real.sqrt (1 - 1 / (Fintype.card m : ℝ) ^ 2)
          else -Real.sqrt (1 - 1 / (Fintype.card m : ℝ) ^ 2)) •
          EuclideanSpace.single j (1 : ℝ) ∈ C) :
    IsLoewnerEllipsoid C (closedBall 0 1) := by
  classical
  have : Nonempty m := ⟨i⟩
  let D := (Fintype.card m : ℝ)
  let q := 1 - 1 / D ^ 2
  let p := 1 / (D + 1)
  let r := D / (2 * (D + 1) * (D - 1))
  let J := {j : m // j ≠ i}
  let e : m → EuclideanSpace ℝ m := fun j ↦ EuclideanSpace.single j 1
  let δ : m → m → ℝ := fun k j ↦ if k = j then 1 else 0
  let z : Option (J × Bool) → EuclideanSpace ℝ m
    | none => e i
    | some (j, b) => -D⁻¹ • e i + (if b then Real.sqrt q else -Real.sqrt q) • e j
  let w : Option (J × Bool) → ℝ
    | none => p
    | some _ => r
  have hD : 1 < D := by
    change 1 < (Fintype.card m : ℝ)
    exact_mod_cast hd
  have hD₀ : 0 < D := by linarith
  have hD₁ : 0 < D + 1 := by positivity
  have hD₂ : 0 < D - 1 := by linarith
  have hq : 0 < q := sub_pos.mpr <| (div_lt_iff₀ (by positivity : 0 < D ^ 2)).mpr (by nlinarith)
  have hJ : Fintype.card J = Fintype.card m - 1 := by
    change Fintype.card {j : m // ¬j = i} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hJ' : (Fintype.card J : ℝ) = D - 1 := by
    rw [hJ, Nat.cast_sub (Nat.le_of_lt hd), Nat.cast_one]
  have hcard (f : Option (J × Bool) → ℝ) :
      (∑ k, w k * f k) =
        p * f none + r * ∑ j : J, (f (some (j, true)) + f (some (j, false))) := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [w, Fintype.sum_bool, ← Finset.mul_sum]
  have he (j k : m) : e j k = δ k j := by simp [e, δ]
  have hn (k : m) : z none k = δ k i := he i k
  have hpair (j : J) (k : m) :
      z (some (j, true)) k + z (some (j, false)) k = -(2 / D) * δ k i := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he, ite_true,
      Bool.false_eq_true, ite_false]
    ring
  have hpair_sq (j : J) (k l : m) :
      z (some (j, true)) k * z (some (j, true)) l +
        z (some (j, false)) k * z (some (j, false)) l =
          (2 / D ^ 2) * (δ k i * δ l i) + (2 * q) * (δ k j * δ l j) := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he, ite_true,
      Bool.false_eq_true, ite_false]
    linear_combination (2 * δ k j * δ l j) * Real.sq_sqrt hq.le
  have hδ (k l : m) : (∑ j : J, δ k j * δ l j) = if k = l then 1 - δ k i else 0 := by
    by_cases h : k = l
    · subst l
      rw [ite_eq_left rfl]
      by_cases hk : k = i
      · subst k
        have hzero (j : J) : δ i j = 0 := by simp [δ, Ne.symm j.property]
        simp [hzero, δ]
      · let k' : J := ⟨k, hk⟩
        rw [Finset.sum_eq_single k' _ (fun h' ↦ (h' (Finset.mem_univ k')).elim)]
        · simp [δ, k', hk]
        · intro j _ hj
          have hk' : k ≠ j.1 := fun heq ↦ hj (Subtype.ext heq.symm)
          simp [δ, hk']
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hk : k = j.1
      · have hl : l ≠ j.1 := fun heq ↦ h (hk.trans heq.symm)
        simp [δ, hl]
      · simp [δ, hk]
  refine isLoewnerEllipsoid_unitBall_of_isotropicContacts hC z w ?_ ?_ ?_ ?_ ?_
  · rintro (_ | ⟨j, b⟩)
    · exact ha
    · exact hrim j j.property b
  · rintro (_ | ⟨j, b⟩)
    · exact (one_div_pos.mpr hD₁).le
    · exact (div_pos hD₀ (by positivity : 0 < 2 * (D + 1) * (D - 1))).le
  · have heq := hcard (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_add_one_eq_two, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      hJ'] at heq
    rw [heq]
    dsimp [p, r]
    field_simp
    ring
  · intro k
    have hm := hcard (fun x ↦ z x k)
    rw [hm]
    simp only [hn, hpair, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hJ']
    dsimp [p, r]
    field_simp
    ring
  · intro k l
    have hm := hcard (fun x ↦ z x k * z x l)
    rw [hm]
    simp only [hn, hpair_sq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, hJ', ← Finset.mul_sum, hδ]
    by_cases h : k = l
    · subst l
      by_cases hk : k = i
      · subst k
        simp [δ, p, r]
        field_simp
        ring
      · simp [δ, hk, p, r, q]
        field_simp
        ring
    · have hzero : δ k i * δ l i = 0 := by
        by_cases hk : k = i
        · have hl : l ≠ i := fun heq ↦ h (hk.trans heq.symm)
          simp [δ, hl]
        · simp [δ, hk]
      simp [h, hzero]

private theorem image_affineEllipsoid (c d : EuclideanSpace ℝ m)
    (L K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    (fun x ↦ c + L x) '' affineEllipsoid d K = affineEllipsoid (c + L d) (K.trans L) := by
  rw [affineEllipsoid, image_image, affineEllipsoid]
  simp only [ContinuousLinearEquiv.trans_apply, map_add, add_assoc]

private theorem volume_image_affineEllipsoid (c d : EuclideanSpace ℝ m)
    (L K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    volume ((fun x ↦ c + L x) '' affineEllipsoid d K) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap| *
        volume (affineEllipsoid d K) := by
  rw [image_affineEllipsoid, volume_affineEllipsoid, volume_affineEllipsoid]
  change ENNReal.ofReal |LinearMap.det
    (L.toLinearEquiv.toLinearMap.comp K.toLinearEquiv.toLinearMap)| * _ = _
  rw [LinearMap.det_comp, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

/-- Invertible affine maps carry minimum-volume enclosing ellipsoids to minimum-volume
enclosing ellipsoids of the image set. -/
theorem IsLoewnerEllipsoid.affine_image {S E : Set (EuclideanSpace ℝ m)}
    (h : IsLoewnerEllipsoid S E) (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m) :
    IsLoewnerEllipsoid ((fun x ↦ c + L x) '' S) ((fun x ↦ c + L x) '' E) := by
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
    rw [← hG, image_image]
    rw [show (fun x ↦ F (G x)) = id from funext hFG, image_id]
  have hsub : S ⊆ affineEllipsoid d' K' := by
    rw [← hG]
    intro x hx
    exact ⟨F x, hd ⟨x, hx, rfl⟩, hGF x⟩
  have hmin := h.2.2 _ ⟨d', K', rfl⟩ hsub
  rw [← hback]
  change volume (F '' affineEllipsoid e T) ≤ volume (F '' affineEllipsoid d' K')
  exact (volume_image_affineEllipsoid c e L T).trans_le
    ((mul_le_mul_of_nonneg_left hmin zero_le).trans_eq
      (volume_image_affineEllipsoid c d' L K').symm)

open Classical in
/-- The minimum-volume ellipsoid enclosing a coordinate half of the unit ball is shifted
by $1/(d+1)$ along the positive cut axis. Its radius is $d/(d+1)$ along that axis and
$d/\sqrt{d^2-1}$ in the orthogonal coordinates, for dimension $d>1$. -/
theorem exists_minimumVolume_coordinateHalfBallEllipsoid (i : m) (hd : 1 < Fintype.card m) :
    let D := (Fintype.card m : ℝ)
    let c : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ if j = i then 1 / (D + 1) else 0)
    let s : m → ℝ := fun j ↦ if j = i then D / (D + 1) else (Real.sqrt (1 - 1 / D ^ 2))⁻¹
    ∃ K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m,
      (∀ x j, K x j = s j * x j) ∧
        IsLoewnerEllipsoid {x ∈ closedBall 0 1 | 0 ≤ x i} (affineEllipsoid c K) := by
  classical
  let D := (Fintype.card m : ℝ)
  let u := 1 / (D + 1)
  let a := D / (D + 1)
  let q := 1 - 1 / D ^ 2
  let b := (Real.sqrt q)⁻¹
  let c : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ if j = i then u else 0)
  let s : m → ℝ := fun j ↦ if j = i then a else b
  have hD : 1 < D := by
    change 1 < (Fintype.card m : ℝ)
    exact_mod_cast hd
  have hD₀ : 0 < D := by linarith
  have hD₁ : 0 < D + 1 := by positivity
  have hq : 0 < q := sub_pos.mpr <| (div_lt_iff₀ (by positivity : 0 < D ^ 2)).mpr (by nlinarith)
  obtain ⟨K, hK, hsubset, _⟩ := exists_enclosingEllipsoid_coordinateHalfBall i hd
  change (∀ x j, K x j = s j * x j) at hK
  let S : Set (EuclideanSpace ℝ m) := {x ∈ closedBall 0 1 | 0 ≤ x i}
  let G : EuclideanSpace ℝ m → EuclideanSpace ℝ m := fun x ↦ c + K x
  let C := G ⁻¹' S
  have hC : C ⊆ closedBall 0 1 := by
    intro x hx
    obtain ⟨z, hz, heq⟩ := hsubset hx
    change c + K z = c + K x at heq
    exact K.injective (add_left_cancel heq) ▸ hz
  let e : m → EuclideanSpace ℝ m := fun j ↦ EuclideanSpace.single j 1
  have he (j k : m) : e j k = if k = j then 1 else 0 := by simp [e]
  have hc (j : m) : c j = if j = i then u else 0 := rfl
  have hG (x : EuclideanSpace ℝ m) (j : m) : G x j = c j + s j * x j := by
    simp only [G, PiLp.add_apply, hK]
  have ha' : e i ∈ C := by
    have hy : G (e i) = e i := by
      ext j
      rw [hG, hc, he]
      by_cases hj : j = i
      · simp [hj, s, u, a]
        field_simp
        ring
      · simp [hj]
    change G (e i) ∈ S
    rw [hy]
    exact ⟨by simp [e, mem_closedBall, dist_zero_right], by simp [he]⟩
  have hrim (j : m) (hj : j ≠ i) (ε : Bool) :
      -D⁻¹ • e i + (if ε then Real.sqrt q else -Real.sqrt q) • e j ∈ C := by
    let U : EuclideanSpace ℝ m := -D⁻¹ • e i +
      (if ε then Real.sqrt q else -Real.sqrt q) • e j
    let σ : ℝ := if ε then 1 else -1
    have hy : G U = EuclideanSpace.single j σ := by
      ext k
      rw [hG, hc]
      simp only [U, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he, PiLp.single_apply]
      by_cases hki : k = i
      · subst k
        simp [Ne.symm hj, s, u, a]
        field_simp
        ring
      · by_cases hkj : k = j
        · subst k
          cases ε <;> simp [hj, σ, s, b, (Real.sqrt_pos.mpr hq).ne']
        · simp [hki, hkj]
    change G U ∈ S
    rw [hy]
    refine ⟨?_, by simp [Ne.symm hj]⟩
    cases ε <;> simp [mem_closedBall, dist_zero_right, σ, PiLp.norm_single]
  have hcert : IsLoewnerEllipsoid C (closedBall 0 1) :=
    isLoewnerEllipsoid_unitBall_of_halfBallContacts i hd hC ha' hrim
  have htransport := hcert.affine_image c K
  change IsLoewnerEllipsoid (G '' C) (affineEllipsoid c K) at htransport
  have hS : G '' C = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hx : G (K.symm (y - c)) = y := by simp [G, add_comm c]
      exact ⟨K.symm (y - c), by change G (K.symm (y - c)) ∈ S; rw [hx]; exact hy, hx⟩
  rw [hS] at htransport
  exact ⟨K, hK, htransport⟩

open Classical in
/-- **Section 2.1.2** of [ye1997interior], the exact enclosing ellipsoid of a central half.
Let $D>1$ be the dimension, and let $E$ be the affine ellipsoid with center $c$ and linear
part $L$. For the half selected by a nonzero normal $a$, set $u=L^Ta/\|L^Ta\|$. Choose an
orthogonal change of coordinates $Q$ sending $u$ to the $i$-th unit vector. An enclosing
ellipsoid of minimum volume has center $c+(Lu)/(D+1)$ and linear part $LQ^{-1}K$, where
$K$ scales coordinate $i$ by $D/(D+1)$ and the other coordinates by $D/\sqrt{D^2-1}$. -/
theorem exists_minimumVolume_affineHalfEllipsoid (hd : 1 < Fintype.card m)
    (c : EuclideanSpace ℝ m) (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m)
    {a : EuclideanSpace ℝ m} (ha : a ≠ 0) :
    let D := (Fintype.card m : ℝ)
    let b := L.toContinuousLinearMap.adjoint a
    let u := ‖b‖⁻¹ • b
    ∃ (i : m) (Q : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m)
        (K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m),
      Q u = EuclideanSpace.single i (1 : ℝ) ∧
        (∀ x j, K x j =
          (if j = i then D / (D + 1) else (Real.sqrt (1 - 1 / D ^ 2))⁻¹) * x j) ∧
        IsLoewnerEllipsoid {x ∈ affineEllipsoid c L | 0 ≤ inner ℝ a (x - c)}
          (affineEllipsoid (c + (1 / (D + 1)) • L u)
            (K.trans (Q.symm.toContinuousLinearEquiv.trans L))) := by
  classical
  let D := (Fintype.card m : ℝ)
  let b := L.toContinuousLinearMap.adjoint a
  let u := ‖b‖⁻¹ • b
  have hbia (z : EuclideanSpace ℝ m) : inner ℝ b z = inner ℝ a (L z) :=
    L.toContinuousLinearMap.adjoint_inner_left z a
  have hb : b ≠ 0 := by
    intro h
    have hz := hbia (L.symm a)
    rw [h, inner_zero_left, L.apply_symm_apply, eq_comm, inner_self_eq_zero] at hz
    exact ha hz
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have : Nonempty m := Fintype.card_pos_iff.mp (zero_lt_one.trans hd)
  obtain ⟨i, Q, hQ, hcoord'⟩ := exists_align_cut_normal b hb
  let e := EuclideanSpace.single i (1 : ℝ)
  change Q u = e at hQ
  let R := Q.symm.toContinuousLinearEquiv.trans L
  let S : Set (EuclideanSpace ℝ m) := {x ∈ closedBall 0 1 | 0 ≤ x i}
  let c' : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ if j = i then 1 / (D + 1) else 0)
  obtain ⟨K, hK, hmin⟩ := exists_minimumVolume_coordinateHalfBallEllipsoid i hd
  change IsLoewnerEllipsoid S (affineEllipsoid c' K) at hmin
  have hcoord (z : EuclideanSpace ℝ m) : Q z i = ‖b‖⁻¹ * inner ℝ a (L z) :=
    (hcoord' z).trans (congrArg (‖b‖⁻¹ * ·) (hbia z))
  have hhalf : (fun x ↦ c + R x) '' S =
      {x ∈ affineEllipsoid c L | 0 ≤ inner ℝ a (x - c)} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : Q.symm z ∈ closedBall (0 : EuclideanSpace ℝ m) 1 := by
        simpa only [mem_closedBall, dist_zero_right, Q.symm.norm_map] using hz.1
      refine ⟨⟨Q.symm z, hz', rfl⟩, ?_⟩
      have hs := hcoord (Q.symm z)
      rw [Q.apply_symm_apply] at hs
      have hz₂ : 0 ≤ inner ℝ a (L (Q.symm z)) :=
        (mul_nonneg_iff_of_pos_left (inv_pos.mpr hb')).mp (hs ▸ hz.2)
      change 0 ≤ inner ℝ a (c + L (Q.symm z) - c)
      simpa only [add_comm c, add_sub_cancel_right] using hz₂
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      have hz' : Q z ∈ closedBall (0 : EuclideanSpace ℝ m) 1 := by
        simpa only [mem_closedBall, dist_zero_right, Q.norm_map] using hz
      have hy' : 0 ≤ inner ℝ a (L z) := by
        simpa only [add_comm c, add_sub_cancel_right] using hy
      have hnonneg : 0 ≤ Q z i := by rw [hcoord]; positivity
      exact ⟨Q z, ⟨hz', hnonneg⟩, by simp [R]⟩
  have hc' : c' = (1 / (D + 1)) • e := by
    ext j
    change (if j = i then 1 / (D + 1) else 0) = ((1 / (D + 1)) • e) j
    simp only [PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply]
    split_ifs <;> simp
  have hcenter : c + R c' = c + (1 / (D + 1)) • L u := by
    rw [hc', map_smul, ← hQ]
    simp [R]
  have hres := hmin.affine_image c R
  rw [hhalf, image_affineEllipsoid, hcenter] at hres
  exact ⟨i, Q, K, hQ, hK, hres⟩

open Classical in
/-- The shape operator of the enclosing ellipsoid is a rank-one modification of that of
the original ellipsoid. Here the shape operator of the linear part $T$ is $TT^T$. -/
theorem affineHalfEllipsoid_shapeOperator
    (hd : 1 < Fintype.card m) (i : m) (u : EuclideanSpace ℝ m)
    (L K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m)
    (Q : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m)
    (hQ : Q u = EuclideanSpace.single i (1 : ℝ))
    (hK : ∀ x j, K x j =
      (if j = i then (Fintype.card m : ℝ) / ((Fintype.card m : ℝ) + 1)
       else (Real.sqrt (1 - 1 / (Fintype.card m : ℝ) ^ 2))⁻¹) * x j) :
    let D := (Fintype.card m : ℝ)
    let T := (K.trans (Q.symm.toContinuousLinearEquiv.trans L)).toContinuousLinearMap
    let Lc := L.toContinuousLinearMap
    T.comp T.adjoint = (D ^ 2 / (D ^ 2 - 1)) •
      (Lc.comp Lc.adjoint - (2 / (D + 1)) • InnerProductSpace.rankOne ℝ (L u) (L u)) := by
  classical
  let D := (Fintype.card m : ℝ)
  let q := 1 - 1 / D ^ 2
  let β := D ^ 2 / (D ^ 2 - 1)
  let γ := 2 / (D + 1)
  let s : m → ℝ := fun j ↦ if j = i then D / (D + 1) else (Real.sqrt q)⁻¹
  let e := EuclideanSpace.single i (1 : ℝ)
  change Q u = e at hQ
  let Lc := L.toContinuousLinearMap
  let Kc := K.toContinuousLinearMap
  let Qc : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m := Q
  let R : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m := Q.symm
  have hD : 1 < D := by
    change 1 < (Fintype.card m : ℝ)
    exact_mod_cast hd
  have hD₀ : 0 < D := by linarith
  have hD₁ : 0 < D + 1 := by positivity
  have hD₂ : 0 < D ^ 2 - 1 := by nlinarith
  have hq : 0 < q := sub_pos.mpr <| (div_lt_iff₀ (by positivity : 0 < D ^ 2)).mpr (by nlinarith)
  have hK' (x : EuclideanSpace ℝ m) (j : m) : Kc x j = s j * x j := hK x j
  have hKsa : Kc.adjoint = Kc := by
    ext1 x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, hK']
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hKsq (x : EuclideanSpace ℝ m) : Kc (Kc x) = β • (x - γ • (inner ℝ e x • e)) := by
    ext j
    simp only [hK', PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e, PiLp.single_apply,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    by_cases hj : j = i
    · subst j
      simp [s, β, γ]
      field_simp
      ring
    · simp only [s, ite_eq_right hj, mul_zero, sub_zero, β]
      rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hq.le]
      dsimp only [q]
      field_simp
  have hR : R.adjoint = Qc := Q.symm.adjoint_eq_symm
  have hRq (x : EuclideanSpace ℝ m) : R (Qc x) = x := Q.symm_apply_apply x
  have hRe : R e = u := by
    change Q.symm e = u
    rw [← hQ, Q.symm_apply_apply]
  have hinner (x : EuclideanSpace ℝ m) : inner ℝ e (Qc (Lc.adjoint x)) = inner ℝ (L u) x := by
    change inner ℝ e (Q (Lc.adjoint x)) = inner ℝ (Lc u) x
    rw [← hQ, Q.inner_map_map, Lc.adjoint_inner_right]
  change (Lc.comp (R.comp Kc)).comp (Lc.comp (R.comp Kc)).adjoint =
    β • (Lc.comp Lc.adjoint - γ • InnerProductSpace.rankOne ℝ (L u) (L u))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hR, hKsa]
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    InnerProductSpace.rankOne_apply, hKsq, map_smul, map_sub, hRq, hRe, hinner]
  rfl

/-- **Section 2.1.2** of [ye1997interior], the exact shape formula after Theorem 2.5.
Let $\Sigma=LL^T$ be the shape matrix of an ellipsoid centered at $c$ in dimension $D>1$.
For its central half in the direction of a nonzero normal $a$, the minimum-volume
enclosing ellipsoid has center
$c+\Sigma a/((D+1)\sqrt{a^T\Sigma a})$ and shape matrix
$\frac{D^2}{D^2-1}(\Sigma-\frac{2}{D+1}\frac{\Sigma a a^T\Sigma}{a^T\Sigma a})$.

**Correction.** The printed update is for the shape matrix, whose inverse is the
matrix of the defining quadratic form. Use the negative normal for the other half. -/
theorem halfEllipsoid_shape
    (hd : 1 < Fintype.card m) (c : EuclideanSpace ℝ m)
    (L : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m)
    {a : EuclideanSpace ℝ m} (ha : a ≠ 0) :
    let D := (Fintype.card m : ℝ)
    let Lc := L.toContinuousLinearMap
    let shape := Lc.comp Lc.adjoint
    let p := shape a
    let t := inner ℝ a p
    ∃ T : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m,
      IsLoewnerEllipsoid {x ∈ affineEllipsoid c L | 0 ≤ inner ℝ a (x - c)}
        (affineEllipsoid (c + (1 / (D + 1)) • (Real.sqrt t)⁻¹ • p) T) ∧
      T.toContinuousLinearMap.comp T.toContinuousLinearMap.adjoint =
        (D ^ 2 / (D ^ 2 - 1)) •
          (shape - (2 / (D + 1) / t) • InnerProductSpace.rankOne ℝ p p) := by
  classical
  let D := (Fintype.card m : ℝ)
  let Lc := L.toContinuousLinearMap
  let shape := Lc.comp Lc.adjoint
  let p := shape a
  let t := inner ℝ a p
  let b := Lc.adjoint a
  let u := ‖b‖⁻¹ • b
  obtain ⟨i, Q, K, hQ, hK, hE⟩ := exists_minimumVolume_affineHalfEllipsoid hd c L ha
  let T := K.trans (Q.symm.toContinuousLinearEquiv.trans L)
  have ht : t = ‖b‖ ^ 2 := by
    change inner ℝ a (Lc b) = ‖b‖ ^ 2
    rw [← Lc.adjoint_inner_left b a, real_inner_self_eq_norm_sq]
  have hsqrt : Real.sqrt t = ‖b‖ := by rw [ht, Real.sqrt_sq (norm_nonneg b)]
  have hLu : L u = ‖b‖⁻¹ • p := by
    change L (‖b‖⁻¹ • b) = ‖b‖⁻¹ • L b
    exact map_smul L _ _
  have hR : InnerProductSpace.rankOne ℝ (L u) (L u) =
      t⁻¹ • InnerProductSpace.rankOne ℝ p p := by
    rw [hLu, ht]
    ext1 x
    simp only [InnerProductSpace.rankOne_apply, real_inner_smul_left, smul_smul,
      smul_apply, ← inv_pow]
    congr 1
    ring
  change IsLoewnerEllipsoid _ (affineEllipsoid (c + (1 / (D + 1)) • L u) T) at hE
  refine ⟨T, ?_, ?_⟩
  · change IsLoewnerEllipsoid _
      (affineEllipsoid (c + (1 / (D + 1)) • (Real.sqrt t)⁻¹ • p) T)
    simpa only [hLu, hsqrt] using hE
  · have hshape := affineHalfEllipsoid_shapeOperator hd i u L K Q hQ hK
    change T.toContinuousLinearMap.comp T.toContinuousLinearMap.adjoint =
      (D ^ 2 / (D ^ 2 - 1)) • (shape - (2 / (D + 1) / t) • InnerProductSpace.rankOne ℝ p p)
    simpa only [hR, smul_smul, div_eq_mul_inv] using hshape

end Ye
