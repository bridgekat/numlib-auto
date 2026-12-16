/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import NumlibSurface.Texts.Ye.Chapter02.Section01
import NumlibSurface.Texts.Ye.Chapter02.Section02

/-!
# Ye, Section 2.2.2: Coordinate-aligned ellipsoids of slack vectors

Diagonal scaling gives the ellipsoid volume formula. Center stationarity
bounds the normalized slack norm of every feasible point.
This is §2.2.2 of [ye1997interior].
-/

namespace Ye

open Matrix MeasureTheory Metric Set
open scoped ENNReal

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Euclidean volume of the coordinate-aligned unit ellipsoid of a slack vector. -/
noncomputable def coordinateSlackEllipsoidVolume (s : n → ℝ) : ℝ≥0∞ :=
  volume ((fun z : EuclideanSpace ℝ n ↦ WithLp.ofLp z) ⁻¹' coordinateSlackEllipsoid s 1)

/-- **§2.2.2** of [ye1997interior]. The ellipsoid at a positive slack vector has volume
$\pi_n \prod_j s_j$, where $\pi_n$ is the Euclidean unit-ball volume. -/
theorem coordinateSlackEllipsoid_volume (s : n → ℝ) (hs : ∀ j, 0 < s j) :
    coordinateSlackEllipsoidVolume s =
      ENNReal.ofReal (slackProduct s) * volume (closedBall (0 : EuclideanSpace ℝ n) 1) := by
  classical
  let D := diagonal s
  have hd : D.det = slackProduct s := det_diagonal
  have hdpos : 0 < slackProduct s := Finset.prod_pos fun j _ ↦ hs j
  have hD : IsUnit D := (isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (hd ▸ hdpos.ne'))
  let L : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
    (LinearEquiv.ofBijective D.toEuclideanLin ⟨
      fun x y h ↦ calc
        x = toEuclideanLin D⁻¹ (toEuclideanLin D x) :=
          (toEuclideanLin_nonsing_inv_mul_apply hD x).symm
        _ = toEuclideanLin D⁻¹ (toEuclideanLin D y) := congrArg (toEuclideanLin D⁻¹) h
        _ = y := toEuclideanLin_nonsing_inv_mul_apply hD y,
      fun x ↦ ⟨toEuclideanLin D⁻¹ x,
        toEuclideanLin_mul_nonsing_inv_apply hD x⟩⟩).toContinuousLinearEquiv
  let c : EuclideanSpace ℝ n := WithLp.toLp 2 s
  have heq : (fun z : EuclideanSpace ℝ n ↦ WithLp.ofLp z) ⁻¹' coordinateSlackEllipsoid s 1 =
      affineEllipsoid c L := by
    ext x
    rw [mem_affineEllipsoid]
    let u : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (x j - s j) / s j)
    change ‖u‖ ≤ 1 ↔ ‖L.symm (x - c)‖ ≤ 1
    have hLu : L u = x - c := by
      change D.toEuclideanLin u = x - c
      rw [toEuclideanLin_apply]
      ext j
      change (diagonal s *ᵥ fun k ↦ (x k - s k) / s k) j = x j - s j
      rw [mulVec_diagonal]
      exact mul_div_cancel₀ _ (hs j).ne'
    rw [← hLu, L.symm_apply_apply]
  have hdet : LinearMap.det L.toLinearEquiv.toLinearMap = D.det := by
    change D.toEuclideanLin.det = D.det
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  rw [coordinateSlackEllipsoidVolume, heq, volume_affineEllipsoid, hdet, hd, abs_of_pos hdpos]

/-- The unit ellipsoid of a positive slack vector lies in the nonnegative orthant. -/
theorem coordinateSlackEllipsoid_subset_orthant {s : n → ℝ} (hs : ∀ j, 0 < s j) :
    coordinateSlackEllipsoid s 1 ⊆ Optimization.nonnegativeOrthant n := by
  intro t ht j _
  change 0 ≤ t j
  let d : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (t j - s j) / s j)
  have hd : ‖d‖ ≤ 1 := ht
  have hj : |(t j - s j) / s j| ≤ 1 := (PiLp.norm_apply_le d j).trans hd
  have h := (le_div_iff₀ (hs j)).mp (abs_le.mp hj).1
  linarith

private theorem normalizedSlack_sum_at_analyticCenter {A : Matrix m n ℝ} {c : n → ℝ}
    {y z : m → ℝ} (hy : IsDualAnalyticCenter A c y) :
    ∑ j, polytopeSlack A c z j / polytopeSlack A c y j = (Fintype.card n : ℝ) := by
  let x : n → ℝ := fun j ↦ (polytopeSlack A c y j)⁻¹
  let d := Aᵀ *ᵥ (z - y)
  have hx : A *ᵥ x = 0 := (isDualAnalyticCenter_iff_mulVec_inv_eq_zero hy.positive_slack).mp hy
  have hdx : d ⬝ᵥ x = 0 := by
    dsimp only [d]
    rw [mulVec_transpose, ← dotProduct_mulVec, hx, dotProduct_zero]
  have hsl (j : n) : polytopeSlack A c z j / polytopeSlack A c y j = 1 - d j * x j := by
    have hden : c j - (Aᵀ *ᵥ y) j ≠ 0 := (hy.positive_slack j).ne'
    simp only [polytopeSlack, d, x, mulVec_sub, Pi.sub_apply]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hsl j), Finset.sum_sub_distrib]
  change (∑ j : n, (1 : ℝ)) - d ⬝ᵥ x = _
  simp [hdx]

/-- The ellipsoid at the analytic center, with radius scaled by the dimension,
contains the slack polytope. This conclusion also holds in dimension zero. -/
theorem slackPolytope_subset_ellipsoid_at_analyticCenter {A : Matrix m n ℝ} {c : n → ℝ}
    {y : m → ℝ} (hy : IsDualAnalyticCenter A c y) :
    slackPolytope A c ⊆ coordinateSlackEllipsoid (polytopeSlack A c y) (Fintype.card n) := by
  rintro t ⟨⟨z, rfl⟩, ht⟩
  let N : ℝ := Fintype.card n
  let u : n → ℝ := fun j ↦ polytopeSlack A c z j / polytopeSlack A c y j
  have hu (j : n) : 0 ≤ u j := div_nonneg (ht j (mem_univ j)) (hy.positive_slack j).le
  have hsum : ∑ j, u j = N := normalizedSlack_sum_at_analyticCenter hy
  change ‖(WithLp.toLp 2 (fun j ↦ (polytopeSlack A c z j - polytopeSlack A c y j) /
    polytopeSlack A c y j) : EuclideanSpace ℝ n)‖ ≤ N
  simp only [sub_div, div_self (hy.positive_slack _).ne']
  change ‖(WithLp.toLp 2 (fun j ↦ u j - 1) : EuclideanSpace ℝ n)‖ ≤ N
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  have heq (j : n) : (u j - 1) ^ 2 = u j ^ 2 - 2 * u j + 1 := by ring
  simp only [Real.norm_eq_abs, sq_abs, heq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsq : ∑ j, u j ^ 2 ≤ N ^ 2 := by
    rw [← hsum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ ↦ hu j)
  linarith only [hsq, Nat.cast_nonneg (α := ℝ) (Fintype.card n)]

/-- **Theorem 2.6** of [ye1997interior]. Among positive feasible slack vectors, the analytic
center gives the unique largest coordinate ellipsoid. Intersecting its unit ellipsoid with the
slack affine space gives a subset of the slack polytope, and the ellipsoid scaled by the dimension
contains the slack polytope after the same intersection. -/
theorem theorem_2_6 {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    (hy : IsDualAnalyticCenter A c y) :
    let s := polytopeSlack A c y
    (∀ t ∈ slackPolytope A c, (∀ j, 0 < t j) →
      coordinateSlackEllipsoidVolume t ≤ coordinateSlackEllipsoidVolume s ∧
        (coordinateSlackEllipsoidVolume t = coordinateSlackEllipsoidVolume s → t = s)) ∧
    coordinateSlackEllipsoid s 1 ∩ slackAffineSet A c ⊆ slackPolytope A c ∧
    slackPolytope A c ⊆ coordinateSlackEllipsoid s (Fintype.card n) ∩ slackAffineSet A c := by
  let s := polytopeSlack A c y
  refine ⟨?_, ?_, ?_⟩
  · rintro t ⟨⟨z, rfl⟩, _⟩ ht
    by_cases he : polytopeSlack A c z = s
    · exact ⟨le_of_eq (congrArg coordinateSlackEllipsoidVolume he), fun _ ↦ he⟩
    · have hs : ∀ j, 0 < s j := hy.positive_slack
      have hlt := Real.sum_log_sub_sum_log_lt_sum_div_sub_one hs ht he
      have hsum : ∑ j, (polytopeSlack A c z j / s j - 1) = 0 := by
        rw [Finset.sum_sub_distrib, normalizedSlack_sum_at_analyticCenter hy]
        simp
      rw [hsum] at hlt
      have hprod : slackProduct (polytopeSlack A c z) < slackProduct s := by
        rw [← exp_dualAnalyticPotential ht, ← exp_dualAnalyticPotential hs]
        exact Real.exp_lt_exp.mpr (sub_neg.mp hlt)
      have hv : coordinateSlackEllipsoidVolume (polytopeSlack A c z) <
          coordinateSlackEllipsoidVolume s := by
        rw [coordinateSlackEllipsoid_volume _ ht, coordinateSlackEllipsoid_volume _ hs]
        have hball :=
          measure_closedBall_pos (volume : Measure (EuclideanSpace ℝ n)) 0 zero_lt_one
        have hsprod : 0 < slackProduct s := Finset.prod_pos fun j _ ↦ hs j
        have hcmp : ENNReal.ofReal (slackProduct (polytopeSlack A c z)) <
            ENNReal.ofReal (slackProduct s) := (ENNReal.ofReal_lt_ofReal_iff hsprod).mpr hprod
        simpa only [mul_comm (volume (closedBall (0 : EuclideanSpace ℝ n) 1))] using
          ENNReal.mul_lt_mul_right hball.ne' measure_closedBall_lt_top.ne hcmp
      exact ⟨hv.le, fun h ↦ (hv.ne h).elim⟩
  · rintro t ⟨ht, hA⟩
    exact ⟨hA, coordinateSlackEllipsoid_subset_orthant hy.positive_slack ht⟩
  · intro t ht
    exact ⟨slackPolytope_subset_ellipsoid_at_analyticCenter hy ht, ht.1⟩

end Ye
