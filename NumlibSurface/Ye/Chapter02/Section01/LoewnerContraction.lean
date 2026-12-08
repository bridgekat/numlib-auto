import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.Separation
import NumlibSurface.Ye.Chapter02.Section01.LoewnerExistence

/-!
# Contraction of a minimum-volume enclosing ellipsoid

A convex body contained in its minimum-volume enclosing unit ball contains
the ball scaled by the reciprocal of the dimension. A separating hyperplane
would put the body in a shallow cap. A small change of the inverse affine map
encloses that cap while strictly decreasing the ellipsoid volume.

## Main results

* `Ye.loewnerEllipsoid_shrink_subset` proves the contraction inclusion.
* `Ye.theorem_2_4` combines contraction with existence and uniqueness.
-/

open Filter Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix Topology

namespace Ye

private theorem small_positive_det_axis_update {d : ℕ} (hd : 0 < d)
    {γ ε : ℝ} (hγ : γ < 1 / (d : ℝ)) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, 1 < (1 + t * (1 - γ)) * (1 - t * γ) ^ (d - 1) := by
  let k := d - 1
  let f : ℝ → ℝ := fun t ↦ (1 + t * (1 - γ)) * (1 - t * γ) ^ k
  have h₁ : HasDerivAt (fun t : ℝ ↦ 1 + t * (1 - γ)) (1 - γ) 0 := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (1 - γ)).const_add 1)
  have h₂ : HasDerivAt (fun t : ℝ ↦ 1 - t * γ) (-γ) 0 := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const γ).const_sub 1)
  have hkc : (k : ℝ) = (d : ℝ) - 1 := by
    change ((d - 1 : ℕ) : ℝ) = _
    rw [Nat.cast_sub (Nat.succ_le_of_lt hd), Nat.cast_one]
  have hderiv : HasDerivAt f (1 - (d : ℝ) * γ) 0 := by
    convert h₁.mul (h₂.pow k) using 1
    simp only [Pi.pow_apply, zero_mul, add_zero, one_pow, mul_one, sub_zero, one_mul, hkc]
    ring
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < 1 - (d : ℝ) * γ := by
    rwa [sub_pos, mul_comm, ← lt_div_iff₀ hd']
  have hs := hderiv.tendsto_slope_zero_right.eventually_const_lt hpos
  have htε : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 ε ∧ 1 < f t := by
    filter_upwards [hs, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)), htε] with t hh ht hlt
    have ht' : 0 < t := ht
    have hzero : f 0 = 1 := by simp [f]
    simp only [zero_add, smul_eq_mul, hzero] at hh
    exact ⟨⟨ht', hlt⟩, sub_pos.mp (pos_of_mul_pos_right hh (inv_nonneg.mpr ht'.le))⟩
  exact he.exists

variable {m : Type*} [Fintype m]

private theorem coordinateShallowCap_inverseAffine (i : m) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1 / (Fintype.card m : ℝ)) :
    ∃ (A : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (b : EuclideanSpace ℝ m),
      1 < A.det ∧
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ m) 1, x i ≤ β → ‖A x + b‖ ≤ 1 := by
  classical
  let V := EuclideanSpace ℝ m
  let d := Fintype.card m
  let D := (d : ℝ)
  have : Nonempty m := ⟨i⟩
  have hd : 0 < d := Fintype.card_pos
  have hD : 0 < D := by
    change 0 < (d : ℝ)
    exact_mod_cast hd
  have hD₁ : 1 ≤ D := by
    change 1 ≤ (d : ℝ)
    exact_mod_cast hd
  have hβ₁ : β < 1 := hβ.trans_le ((div_le_iff₀ hD).mpr (by simpa using hD₁))
  let γ := (β + 1 / D) / 2
  let η := γ - β
  have hγ : 0 < γ := div_pos (add_pos_of_nonneg_of_pos hβ₀ (one_div_pos.mpr hD)) (by norm_num)
  change β < 1 / D at hβ
  have hγD : γ < 1 / D := by
    dsimp [γ]
    linarith only [hβ]
  have hη : 0 < η := by
    dsimp [η, γ]
    linarith only [hβ]
  let e := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let g : V := (1 - β) • e
  let M := 2 + γ
  have hM : 0 < M := by positivity
  let ε := min (1 / (2 * γ)) (η / M ^ 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨t, ht, hdet⟩ := small_positive_det_axis_update hd hγD hε
  have ht₀ : 0 < t := ht.1
  have hsmall₁ : 0 ≤ 1 - 2 * t * γ := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * γ)).mp (ht.2.trans_le (min_le_left _ _))
    nlinarith
  have hsmall₂ : t * M ^ 2 ≤ η :=
    (lt_div_iff₀ (by positivity : 0 < M ^ 2)).mp (ht.2.trans_le (min_le_right _ _)) |>.le
  let s : m → ℝ := fun j ↦ if j = i then 1 + t * (1 - γ) else 1 - t * γ
  let A := (Matrix.toEuclideanLin (Matrix.diagonal s)).toContinuousLinearMap
  let b := t • g
  have hAdet : A.det = (1 + t * (1 - γ)) * (1 - t * γ) ^ (d - 1) := by
    change LinearMap.det (Matrix.toEuclideanLin (Matrix.diagonal s)) = _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_diagonal,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
    have hs : ∏ j ∈ Finset.univ.erase i, s j = ∏ _j ∈ Finset.univ.erase i, (1 - t * γ) :=
      Finset.prod_congr rfl fun _ hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [hs, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    simp [s, d]
  have hAx (x : V) (j : m) : A x j = s j * x j := by
    change (Matrix.toEuclideanLin (Matrix.diagonal s)) x j = _
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal]
  have hformula (x : V) : A x + b = x + t • (x i • e - γ • x + g) := by
    apply PiLp.ext
    intro j
    change A x j + t * g j = x j + t * (x i * e j - γ * x j + g j)
    rw [hAx]
    simp only [s, e, PiLp.single_apply]
    by_cases hj : j = i
    · subst j
      simp only [eq_self, ite_true, mul_one]
      ring
    · simp only [ite_eq_right hj, mul_zero]
      ring
  refine ⟨A, b, by rw [hAdet]; exact hdet, ?_⟩
  intro x hx hxi
  let v := x i • e - γ • x + g
  have hxn : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hxi_abs : |x i| ≤ 1 := (PiLp.norm_apply_le x i).trans hxn
  have hxi_lo : -1 ≤ x i := (abs_le.mp hxi_abs).1
  have hinner : inner ℝ x v ≤ β - γ * ‖x‖ ^ 2 := calc
    _ = (x i) ^ 2 - γ * ‖x‖ ^ 2 + (1 - β) * x i := by
      simp only [v, g, inner_add_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, e, EuclideanSpace.inner_single_right, one_mul,
        starRingEnd_apply, star_trivial]
      ring
    _ ≤ _ := by
      have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x i + 1 by linarith)
        (sub_nonpos.mpr hxi)
      nlinarith only [hh]
  have hv : ‖v‖ ≤ M := calc
    _ ≤ ‖x i • e - γ • x‖ + ‖g‖ := norm_add_le _ _
    _ ≤ ‖x i • e‖ + ‖γ • x‖ + ‖g‖ := add_le_add_left (norm_sub_le _ _) _
    _ = |x i| + γ * ‖x‖ + (1 - β) := by
      simp only [norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_pos hγ, g,
        abs_of_pos (sub_pos.mpr hβ₁)]
    _ ≤ M := by
      have h := mul_le_mul_of_nonneg_left hxn hγ.le
      dsimp [M]
      linarith
  have hvsq : ‖v‖ ^ 2 ≤ M ^ 2 := (sq_le_sq₀ (norm_nonneg _) hM.le).mpr hv
  have hxnsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hsquare : ‖A x + b‖ ^ 2 ≤ 1 := calc
    _ = ‖x‖ ^ 2 + (2 * t) * inner ℝ x v + t ^ 2 * ‖v‖ ^ 2 := by
      rw [hformula, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht₀, mul_pow]
      ring
    _ ≤ ‖x‖ ^ 2 + (2 * t) * (β - γ * ‖x‖ ^ 2) + t ^ 2 * M ^ 2 :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hinner (by positivity)) _)
        (mul_le_mul_of_nonneg_left hvsq (sq_nonneg _))
    _ = (1 - 2 * t * γ) * ‖x‖ ^ 2 + 2 * t * β + t ^ 2 * M ^ 2 := by ring
    _ ≤ (1 - 2 * t * γ) * 1 + 2 * t * β + t ^ 2 * M ^ 2 :=
      add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hxnsq hsmall₁) _) _
    _ ≤ 1 := by
      have htη := mul_le_mul_of_nonneg_left hsmall₂ ht₀.le
      dsimp [η] at htη
      nlinarith only [htη, mul_nonneg ht₀.le hη.le]
  nlinarith [norm_nonneg (A x + b)]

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
  obtain ⟨A, b, hdetA, hcap⟩ := coordinateShallowCap_inverseAffine i hβ₀ hβ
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
