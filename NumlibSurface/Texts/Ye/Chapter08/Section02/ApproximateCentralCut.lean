/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter02.Section02.AnalyticCentralCut
import NumlibSurface.Texts.Ye.Chapter03.Section01.RelativeErrors

/-!
# Ye, Section 8.2.1: Max-potential reduction

Lemma 8.3 of [ye1997interior] quantifies the potential drop when the cut is
through an approximate analytic center. We bound the displacement from the
exact center using the paired complementarity proximity.
-/

open Matrix Set
open scoped Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem slack_displacement_le_twice_proximity {A : Matrix m n ℝ}
    {c x : n → ℝ} {y ya : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) (hya : IsDualAnalyticCenter A c ya)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 4)
    (hprox : primalDualCenterProximity x (polytopeSlack A c y) ≤ η) :
    ‖(WithLp.toLp 2 (fun i ↦ polytopeSlack A c y i / polytopeSlack A c ya i - 1) :
      EuclideanSpace ℝ n)‖ ≤ 2 * η := by
  let s := polytopeSlack A c y
  let sa := polytopeSlack A c ya
  let e : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ sa i / s i - 1)
  let d : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ s i / sa i - 1)
  have hη₂ : η < 1 := by linarith only [hη₁]
  have hrel := (dualAnalyticCenter_relative_errors hx hy hya (hprox.trans_lt hη₂)).1
  let p := primalDualCenterProximity x s
  have hpη : p ≤ η := hprox
  have hp₁ : 0 < 1 - p := sub_pos.mpr (hpη.trans_lt hη₂)
  have hden : 0 < 1 - η := sub_pos.mpr hη₂
  have hre : ‖e‖ ≤ η / (1 - η) := calc
    ‖e‖ ≤ p / (1 - p) := hrel
    _ ≤ η / (1 - p) := div_le_div_of_nonneg_right hpη hp₁.le
    _ ≤ η / (1 - η) := div_le_div_of_nonneg_left hη₀ hden (by linarith only [hpη])
  have hb (i : n) : 1 ≤ (sa i / s i) * (2 * (1 - η)) := by
    have hi := PiLp.norm_apply_le e i
    change |sa i / s i - 1| ≤ ‖e‖ at hi
    have habs := (abs_le.mp (hi.trans hre)).1
    have hlow : 1 - η / (1 - η) ≤ sa i / s i := by linarith only [habs]
    have hm := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 2 * (1 - η) by positivity)
    have he : (1 - η / (1 - η)) * (2 * (1 - η)) = 2 * (1 - 2 * η) := by
      field_simp [hden.ne']
      ring
    rw [he] at hm
    linarith only [hm, hη₁]
  have hdn : ‖d‖ ≤ ‖(2 * (1 - η)) • e‖ := by
    apply PiLp.norm_le_norm_of_forall_norm_le
    intro i
    change |s i / sa i - 1| ≤ |(2 * (1 - η)) * (sa i / s i - 1)|
    have hs : 0 < s i := hy i
    have hsa : 0 < sa i := hya.positive_slack i
    have he : s i / sa i - 1 = -(sa i / s i - 1) / (sa i / s i) := by
      field_simp [hs.ne', hsa.ne']
      ring
    rw [he, abs_div, abs_neg, abs_of_pos (div_pos hsa hs), abs_mul,
      abs_of_pos (by positivity : 0 < 2 * (1 - η))]
    apply (div_le_iff₀ (div_pos hsa hs)).mpr
    rw [mul_right_comm, mul_comm (2 * (1 - η))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb i) (abs_nonneg (sa i / s i - 1))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * (1 - η))] at hdn
  have hm := mul_le_mul_of_nonneg_left hre (show 0 ≤ 2 * (1 - η) by positivity)
  have he : (2 * (1 - η)) * (η / (1 - η)) = 2 * η := by
    field_simp [hden.ne']
  exact hdn.trans (hm.trans_eq he)

/-- The decrease constant for a cut through an approximate analytic center. -/
noncomputable def approximateCentralCutLoss (η : ℝ) : ℝ :=
  -Real.log 4 - (8 * η - 3) / (2 * (1 - η) ^ 2)

/-- The central cut loss is positive for proximity at most $1/100$. -/
theorem approximateCentralCutLoss_pos {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 100) :
    0 < approximateCentralCutLoss η := by
  have ha : 0 < 1 - η := by linarith only [hη₁]
  have hd : 0 < 2 * (1 - η) ^ 2 := by positivity
  have hsq : (1 - η) ^ 2 ≤ 1 :=
    (sq_le_sq₀ ha.le zero_le_one).mpr (sub_le_self _ hη₀) |>.trans_eq (one_pow 2)
  have hb : (8 * η - 3) / (2 * (1 - η) ^ 2) ≤ -(73 / 50) := by
    apply (div_le_iff₀ hd).mpr
    linarith only [hη₁, hsq]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [approximateCentralCutLoss, h4]
  linarith only [Real.log_two_lt_d9, hb]

private theorem approximate_cut_log_profile {r η : ℝ} (hr : 0 ≤ r)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 100) (hp : 0 < r + 2 * η) :
    Real.log (r + 2 * η) + Real.log (1 + r) - r ≤ -approximateCentralCutLoss η := by
  have hlog (u : ℝ) (hu : 0 < u) : Real.log u ≤ Real.log 2 + u / 2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu (by norm_num : 0 < (2 : ℝ)))
    rw [Real.log_div hu.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
    linarith only [h]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have ha : 0 < 1 - η := by linarith only [hη₁]
  have hd : 0 < 2 * (1 - η) ^ 2 := by positivity
  have hsq : (1 - η) ^ 2 ≤ 1 :=
    (sq_le_sq₀ ha.le zero_le_one).mpr (sub_le_self _ hη₀) |>.trans_eq (one_pow 2)
  have hη : η - 3 / 2 ≤ (8 * η - 3) / (2 * (1 - η) ^ 2) := by
    apply (le_div_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * η by positivity)
    nlinarith only [h, sq_nonneg η]
  rw [approximateCentralCutLoss, h4]
  linarith only [hlog _ hp, hlog _ (show 0 < 1 + r by positivity), hη]

/-- **Lemma 8.3** of [ye1997interior]. The logarithmic potential after a cut
through an approximate analytic center is bounded by the old maximum
potential plus the log radius at the exact center minus the stated loss. -/
theorem lemma_8_3 [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective Aᵀ.mulVec) {c x : n → ℝ}
    {y ya z : m → ℝ} (hx : x ∈ primalAnalyticCone A)
    (hy : y ∈ strictAnalyticPolytope A c) (hya : IsDualAnalyticCenter A c ya)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 100)
    (hprox : primalDualCenterProximity x (polytopeSlack A c y) ≤ η) (a : m → ℝ)
    (hz : z ∈ strictAnalyticPolytope (Matrix.fromCols A (Matrix.replicateCol Unit a))
      (centralCutRightHandSide c (Matrix.replicateCol Unit a) y)) :
    dualAnalyticPotential (polytopeSlack (Matrix.fromCols A (Matrix.replicateCol Unit a))
        (centralCutRightHandSide c (Matrix.replicateCol Unit a) y) z) ≤
      dualAnalyticPotential (polytopeSlack A c ya) +
        Real.log (cutRadius A (polytopeSlack A c ya) a) - approximateCentralCutLoss η := by
  let s := polytopeSlack A c y
  let sa := polytopeSlack A c ya
  let t := polytopeSlack A c z
  let g := a ⬝ᵥ (y - z)
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ t i / sa i - 1)
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ s i / sa i - 1)
  let r := ‖u‖
  let ρ := cutRadius A sa a
  have hsa : ∀ i, 0 < sa i := hya.positive_slack
  have htp (i : n) : 0 < t i := by
    simpa only [t, polytopeSlack_centralCut_inl] using
      (mem_strictAnalyticPolytope.mp hz) (.inl i)
  have hcol : (Matrix.replicateCol Unit a).col () = a := rfl
  have hg : 0 < g := by
    simpa only [g, polytopeSlack_centralCut_inr, hcol] using
      (mem_strictAnalyticPolytope.mp hz) (.inr ())
  have hv : ‖v‖ ≤ 2 * η :=
    slack_displacement_le_twice_proximity hx hy hya hη₀
      (hη₁.trans (by norm_num)) hprox
  have hvec : (WithLp.toLp 2 (fun i ↦ (Aᵀ *ᵥ (y - z)) i / sa i) : EuclideanSpace ℝ n) =
      u - v := by
    ext i
    change (Aᵀ *ᵥ (y - z)) i / sa i = (t i / sa i - 1) - (s i / sa i - 1)
    rw [slackRatio_sub_one hya, slackRatio_sub_one hya, ← sub_div, ← Pi.sub_apply, ← mulVec_sub]
    congr 2
    abel
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hcut : g ≤ ρ * (r + 2 * η) := by
    have h := abs_dotProduct_le_cutRadius_mul hA (fun i ↦ (hsa i).ne') a (y - z)
    rw [hvec] at h
    exact (le_abs_self g).trans (h.trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le u v).trans (add_le_add_right hv r)) hρ))
  have hr : 0 < r + 2 * η := pos_of_mul_pos_right (hg.trans_le hcut) hρ
  have hρpos : 0 < ρ := pos_of_mul_pos_left (hg.trans_le hcut) hr.le
  have hnew := Real.log_le_log hg hcut
  rw [Real.log_mul hρpos.ne' hr.ne'] at hnew
  have hold : (∑ i, Real.log (t i)) - ∑ i, Real.log (sa i) ≤ Real.log (1 + r) - r := by
    have h := Real.sum_log_le_log_one_add_norm_sub_norm (fun i ↦ t i / sa i)
      (fun i ↦ div_pos (htp i) (hsa i)) (normalizedSlacks_sum_sub_eq_zero (z := z) hya)
    rw [← Finset.sum_sub_distrib]
    simpa only [Real.log_div (htp _).ne' (hsa _).ne'] using h
  have hsplit :
      dualAnalyticPotential (polytopeSlack (Matrix.fromCols A (Matrix.replicateCol Unit a))
          (centralCutRightHandSide c (Matrix.replicateCol Unit a) y) z) =
        (∑ i, Real.log (t i)) + Real.log g := by
    rw [dualAnalyticPotential, Fintype.sum_sum_type]
    simp only [polytopeSlack_centralCut_inl, polytopeSlack_centralCut_inr]
    congr 1
    change (∑ j : Unit, Real.log ((Matrix.replicateCol Unit a).col j ⬝ᵥ (y - z))) = Real.log g
    rw [Fintype.sum_unique, show (default : Unit) = () from rfl, hcol]
  rw [hsplit, dualAnalyticPotential]
  linarith only [hnew, hold, approximate_cut_log_profile (norm_nonneg u) hη₀ hη₁ hr]

end Ye
