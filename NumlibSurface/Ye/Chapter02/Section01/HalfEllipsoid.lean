import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import NumlibSurface.Ye.Chapter02.Section01

/-!
# Central sections of ellipsoids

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

private theorem halfEllipsoid_ratio (d : ℕ) (hd : 1 < d) :
    let D := (d : ℝ)
    let a := D / (D + 1)
    let q := 1 - 1 / D ^ 2
    a * ((Real.sqrt q)⁻¹) ^ (d - 1) ≤ Real.exp (-1 / (2 * (D + 1))) := by
  let D := (d : ℝ)
  let a := D / (D + 1)
  let q := 1 - 1 / D ^ 2
  have hD : 1 < D := by
    change 1 < (d : ℝ)
    exact_mod_cast hd
  have hD₀ : 0 < D := by linarith
  have hD₁ : 0 < D + 1 := by positivity
  have hD₂ : 0 < D ^ 2 - 1 := by nlinarith
  have ha : 0 < a := div_pos hD₀ hD₁
  have hq : 0 < q := sub_pos.mpr <| (div_lt_iff₀ (by positivity : 0 < D ^ 2)).mpr (by linarith)
  have hroot : 0 < (Real.sqrt q)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hq)
  have hla : Real.log a ≤ -1 / (D + 1) := by
    have h := Real.log_le_sub_one_of_pos ha
    convert h using 1
    dsimp [a]
    field_simp
    ring
  have hlq : -Real.log q ≤ 1 / (D ^ 2 - 1) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at h
    convert h using 1
    dsimp [q]
    field_simp
    ring
  change a * ((Real.sqrt q)⁻¹) ^ (d - 1) ≤ Real.exp (-1 / (2 * (D + 1)))
  rw [← Real.log_le_log_iff (mul_pos ha (pow_pos hroot _)) (Real.exp_pos _),
    Real.log_mul ha.ne' (pow_ne_zero _ hroot.ne'), Real.log_pow, Real.log_inv,
    Real.log_sqrt hq.le, Real.log_exp, Nat.cast_sub (Nat.le_of_lt hd), Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_left hlq (show 0 ≤ (D - 1) / 2 by linarith)
  have heq : (D - 1) / 2 * (1 / (D ^ 2 - 1)) = 1 / (2 * (D + 1)) := by
    field_simp
    ring
  rw [heq] at hmul
  let t := 1 / (2 * (D + 1))
  have htwo : -1 / (D + 1) = -2 * t := by
    dsimp [t]
    field_simp
  have hmul' : (D - 1) * -(Real.log q / 2) ≤ t := by
    convert hmul using 1
    ring
  change Real.log a + (D - 1) * -(Real.log q / 2) ≤ -1 / (2 * (D + 1))
  rw [neg_div]
  calc
    Real.log a + (D - 1) * -(Real.log q / 2) ≤ -2 * t + t :=
      add_le_add (hla.trans_eq htwo) hmul'
    _ = -t := by ring

variable {m : Type*} [Fintype m]

private theorem exists_diagonal_affineLinearPart (d : m → ℝ) (hd : ∀ i, d i ≠ 0) :
    ∃ K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m,
      (∀ x i, K x i = d i * x i) ∧
        LinearMap.det K.toLinearEquiv.toLinearMap = ∏ i, d i := by
  classical
  let T := Matrix.toEuclideanLin (Matrix.diagonal d)
  have hdet : LinearMap.det T = ∏ i, d i := by
    dsimp only [T]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun m ℝ).toBasis,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, Matrix.det_diagonal]
  have hne : LinearMap.det T ≠ 0 := hdet.symm ▸ Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hd i)
  let K := (T.equivOfDetNeZero hne).toContinuousLinearEquiv
  refine ⟨K, ?_, hdet⟩
  intro x i
  change T x i = d i * x i
  simp [T, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private theorem exists_ellipsoid_coordinate_halfBall_largeDim
    (i : m) (hd : 1 < Fintype.card m) :
    ∃ (c : EuclideanSpace ℝ m) (K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m),
      {x ∈ closedBall (0 : EuclideanSpace ℝ m) 1 | 0 ≤ x i} ⊆ affineEllipsoid c K ∧
        |LinearMap.det K.toLinearEquiv.toLinearMap| ≤
          Real.exp (-1 / (2 * ((Fintype.card m : ℝ) + 1))) := by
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
  have ha : 0 < a := div_pos hD₀ hD₁
  have hq : 0 < q := sub_pos.mpr <| (div_lt_iff₀ (by positivity : 0 < D ^ 2)).mpr (by nlinarith)
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hq)
  have hb2 : b ^ 2 = q⁻¹ := by dsimp [b]; rw [inv_pow, Real.sq_sqrt hq.le]
  have hs (j : m) : 0 < s j := by
    dsimp only [s]
    split_ifs <;> assumption
  obtain ⟨K, hK, hdet⟩ := exists_diagonal_affineLinearPart s fun j ↦ (hs j).ne'
  have hprod : ∏ j, s j = a * b ^ (Fintype.card m - 1) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
    have hh : ∏ j ∈ Finset.univ.erase i, s j = ∏ _j ∈ Finset.univ.erase i, b := by
      apply Finset.prod_congr rfl
      intro j hj
      exact ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [hh, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    simp [s]
  refine ⟨c, K, ?_, ?_⟩
  · intro x hx
    let t := x i
    let R := ∑ j ∈ Finset.univ.erase i, (x j) ^ 2
    have ht₀ : 0 ≤ t := hx.2
    have hxnorm : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have ht₁ : t ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le x i).trans hxnorm)
    have hR : R ≤ 1 - t ^ 2 := by
      have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsq
      change R + t ^ 2 ≤ 1 at hsq
      linarith
    have hKi (j : m) : K.symm (x - c) j = (x j - c j) / s j := by
      have he := hK (K.symm (x - c)) j
      rw [K.apply_symm_apply] at he
      exact (eq_div_iff (hs j).ne').mpr (by simpa [PiLp.sub_apply, mul_comm] using he.symm)
    have hnorm : ‖K.symm (x - c)‖ ^ 2 = ((t - u) / a) ^ 2 + q * R := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, hKi]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
      have hsum : (∑ j ∈ Finset.univ.erase i, ((x j - c j) / s j) ^ 2) = q * R := by
        rw [show R = ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 from rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp [c, s, Finset.ne_of_mem_erase hj, div_pow, hb2, mul_comm]
      rw [hsum]
      simp [c, s, t]
    have heq : ((t - u) / a) ^ 2 + q * (1 - t ^ 2) =
        1 + (2 * (D + 1) / D ^ 2) * (t * (t - 1)) := by
      dsimp [u, a, q]
      field_simp
      ring
    have hmain : ‖K.symm (x - c)‖ ^ 2 ≤ 1 := calc
      ‖K.symm (x - c)‖ ^ 2 = ((t - u) / a) ^ 2 + q * R := hnorm
      _ ≤ ((t - u) / a) ^ 2 + q * (1 - t ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hR hq.le) _
      _ ≤ 1 := by
        rw [heq]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos ht₀ (sub_nonpos.mpr ht₁)))
    exact mem_affineEllipsoid.mpr (by nlinarith [norm_nonneg (K.symm (x - c))])
  · rw [hdet, hprod, abs_of_pos (mul_pos ha (pow_pos hb _))]
    exact halfEllipsoid_ratio (Fintype.card m) hd

private theorem exists_ellipsoid_coordinate_halfBall_oneDim
    (i : m) (hd : Fintype.card m = 1) :
    ∃ (c : EuclideanSpace ℝ m) (K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m),
      {x ∈ closedBall (0 : EuclideanSpace ℝ m) 1 | 0 ≤ x i} ⊆ affineEllipsoid c K ∧
        |LinearMap.det K.toLinearEquiv.toLinearMap| ≤
          Real.exp (-1 / (2 * ((Fintype.card m : ℝ) + 1))) := by
  classical
  have : Subsingleton m := Fintype.card_le_one_iff_subsingleton.mp hd.le
  let c : EuclideanSpace ℝ m := WithLp.toLp 2 (fun _ ↦ 1 / 2)
  obtain ⟨K, hK, hdet⟩ := exists_diagonal_affineLinearPart (fun _ : m ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num)
  refine ⟨c, K, ?_, ?_⟩
  · intro x hx
    have hxnorm : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have hxi : x i ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le x i).trans hxnorm)
    have hxlo : 0 ≤ x i := hx.2
    have hKi : K.symm (x - c) i = 2 * x i - 1 := by
      have he := hK (K.symm (x - c)) i
      rw [K.apply_symm_apply] at he
      change x i - 1 / 2 = 1 / 2 * K.symm (x - c) i at he
      linarith
    have hnorm : ‖K.symm (x - c)‖ ^ 2 = (2 * x i - 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_eq_single i _ (fun hi ↦ (hi (Finset.mem_univ i)).elim), hKi]
      intro j _ hj
      exact (hj (Subsingleton.elim j i)).elim
    have habs : |2 * x i - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    apply mem_affineEllipsoid.mpr
    have hsquare : (2 * x i - 1) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (2 * x i - 1), abs_nonneg (2 * x i - 1)]
    nlinarith [norm_nonneg (K.symm (x - c))]
  · rw [hdet, Finset.prod_const, Finset.card_univ, hd]
    norm_num
    exact (by norm_num : (1 / 2 : ℝ) ≤ -(1 / 4 : ℝ) + 1).trans
      (Real.add_one_le_exp (-(1 / 4 : ℝ)))

private theorem exists_coordinate_isometry [Nonempty m] (a : EuclideanSpace ℝ m) (ha : a ≠ 0) :
    ∃ (i : m) (Q : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m),
      ∀ z, 0 ≤ inner ℝ a z ↔ 0 ≤ Q z i := by
  classical
  let i : m := Classical.arbitrary m
  let e := EuclideanSpace.single i (1 : ℝ)
  let u := ‖a‖⁻¹ • a
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have he : ‖e‖ = 1 := by simp [e]
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖a‖⁻¹ • a from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha'), inv_mul_cancel₀ ha'.ne']
  let Q : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m :=
    (ℝ ∙ (u - e))ᗮ.reflection
  have hQ : Q u = e := Submodule.reflection_sub (hu.trans he.symm)
  refine ⟨i, Q, fun z ↦ ?_⟩
  have hcoord : Q z i = ‖a‖⁻¹ * inner ℝ a z := calc
    Q z i = inner ℝ e (Q z) := by simp [e, EuclideanSpace.inner_single_left]
    _ = inner ℝ u z := by rw [← hQ, Q.inner_map_map]
    _ = _ := real_inner_smul_left _ _ _
  rw [hcoord, mul_nonneg_iff_of_pos_left (inv_pos.mpr ha')]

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
  obtain ⟨i, Q, hQ⟩ := exists_coordinate_isometry b hb
  have hex :
      ∃ (c' : EuclideanSpace ℝ m) (K : EuclideanSpace ℝ m ≃L[ℝ] EuclideanSpace ℝ m),
        {x ∈ closedBall (0 : EuclideanSpace ℝ m) 1 | 0 ≤ x i} ⊆ affineEllipsoid c' K ∧
        |LinearMap.det K.toLinearEquiv.toLinearMap| ≤
          Real.exp (-1 / (2 * ((Fintype.card m : ℝ) + 1))) := by
    by_cases hd : 1 < Fintype.card m
    · exact exists_ellipsoid_coordinate_halfBall_largeDim i hd
    · exact exists_ellipsoid_coordinate_halfBall_oneDim i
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
