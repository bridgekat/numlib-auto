/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Projection.Convex
import Numlib.Analysis.Normed.Module.ErrorBound

/-!
# Global bounds for convex residuals and convex sublevels
-/

open Bornology Metric Set

namespace ErrorBound

/-- A convex residual with a bound on a positive sublevel has a global bound
with the same linear-plus-power expression. -/
theorem global_of_small_residual_of_convexOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {r : E → ℝ} (hne : X.Nonempty) (hcl : IsClosed X)
    (hr : IsResidual r X) (hcv : ConvexOn ℝ univ r)
    {c ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 ≤ γ)
    (hloc : ∀ x, r x ≤ ε → infDist x X ≤ c * (r x + r x ^ γ)) :
    ∃ C > (0 : ℝ), ∀ x, infDist x X ≤ C * (r x + r x ^ γ) := by
  have hX : X = {x ∈ (univ : Set E) | r x ≤ (0 : ℝ)} := by
    ext x
    exact ⟨fun hx => ⟨mem_univ _, ((hr.2 x).mpr hx).le⟩,
      fun hx => (hr.2 x).mp (hx.2.antisymm (hr.1 x))⟩
  have hXc : Convex ℝ X := hX.symm ▸ hcv.convex_le 0
  let L := c * (ε + ε ^ γ)
  let C := max c (L / ε)
  have hC : c ≤ C := le_max_left _ _
  have hCpos : 0 < C := hc.trans_le hC
  refine ⟨C, hCpos, fun x => ?_⟩
  by_cases hx : r x ≤ ε
  · exact (hloc x hx).trans (mul_le_mul_of_nonneg_right hC
      (add_nonneg (hr.1 x) (Real.rpow_nonneg (hr.1 x) _)))
  have hεx := lt_of_not_ge hx
  have hrpos := hε.trans hεx
  let w := bestApprox X x
  let t := ε / r x
  have ht0 : 0 < t := div_pos hε hrpos
  have ht1 : t < 1 := (div_lt_one hrpos).mpr hεx
  let y := (1 - t) • w + t • x
  have hwy : y - w = t • (x - w) := by dsimp only [y]; module
  have hw : w ∈ X := bestApprox_mem hne hcl hXc x
  have hrw := (hr.2 w).mpr hw
  have htw : t * r x = ε := div_mul_cancel₀ _ hrpos.ne'
  have hy : r y ≤ ε := by
    have hh := hcv.2 (mem_univ w) (mem_univ x) (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 t)
    simpa only [y, hrw, smul_eq_mul, mul_zero, zero_add, htw] using hh
  have hP : bestApprox X y = w := by
    refine (bestApprox_eq_iff hne hcl hXc).mpr ⟨hw, fun z hz => ?_⟩
    rw [hwy, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ht0.le (inner_sub_bestApprox_le_zero hne hcl hXc x z hz)
  have hxD : ‖x - w‖ = infDist x X :=
    (isBestApprox_bestApprox_of_isClosed hne hcl hXc x).norm_sub_eq_infDist
  have hyD : ‖y - w‖ = infDist y X := hP ▸
    (isBestApprox_bestApprox_of_isClosed hne hcl hXc y).norm_sub_eq_infDist
  have hscale : infDist y X = t * infDist x X := by
    rw [← hyD, hwy, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hxD]
  have hyL : infDist y X ≤ L := (hloc y hy).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add hy (Real.rpow_le_rpow (hr.1 y) hy hγ)) hc.le)
  have hxL : infDist x X ≤ (L / ε) * r x := by
    apply (mul_le_mul_iff_of_pos_left hε).mp
    calc
      ε * infDist x X = r x * infDist y X := by rw [hscale, ← mul_assoc, mul_comm (r x), htw]
      _ ≤ r x * L := mul_le_mul_of_nonneg_left hyL (hr.1 x)
      _ = ε * (L / ε * r x) := by field_simp
  exact hxL.trans ((mul_le_mul_of_nonneg_right
    (le_max_right c (L / ε)) (hr.1 x)).trans
      (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg (hr.1 x) _)) hCpos.le))

section Slater

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {a x : E}

private theorem exists_sublevel_point_of_exists_neg (hg : ConvexOn ℝ univ g)
    (ha : g a < 0) (hx : 0 < g x) :
    ∃ y, g y ≤ 0 ∧ dist x y ≤ (g x / (-g a)) * ‖x - a‖ ∧
      dist x y = (g x / (-g a)) * ‖y - a‖ := by
  let t := g x / (g x - g a)
  let y := (1 - t) • x + t • a
  have hden : 0 < g x - g a := sub_pos.mpr (ha.trans hx)
  have ht : 0 < t := div_pos hx hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith only [ha])
  have htUpper : t ≤ g x / (-g a) :=
    div_le_div_of_nonneg_left hx.le (neg_pos.mpr ha) (by linarith only [hx])
  have hzero : (1 - t) * g x + t * g a = 0 := by
    dsimp only [t]
    field_simp
    ring
  have hy : g y ≤ 0 := by
    have hh := hg.2 (mem_univ x) (mem_univ a) (sub_nonneg.mpr ht1.le) ht.le (sub_add_cancel 1 t)
    exact hh.trans_eq hzero
  have hxy : dist x y = t * ‖x - a‖ := by
    rw [dist_eq_norm, show x - y = t • (x - a) by dsimp only [y]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hya : ‖y - a‖ = (1 - t) * ‖x - a‖ := by
    rw [show y - a = (1 - t) • (x - a) by dsimp only [y]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht1)]
  refine ⟨y, hy, hxy.trans_le (mul_le_mul_of_nonneg_right htUpper (norm_nonneg _)), ?_⟩
  have he : g x / (-g a) * (1 - t) = t := by
    apply (mul_right_cancel₀ (neg_ne_zero.mpr ha.ne))
    field_simp [ha.ne]
    linarith only [hzero]
  rw [hxy, hya, ← mul_assoc, he]

/-- A convex inequality with a strict feasible point has a weighted global
Lipschitzian error bound using its positive part. -/
theorem weighted_of_convexOn_of_exists_neg (hg : ConvexOn ℝ univ g) (ha : g a < 0) :
    ∃ C > (0 : ℝ), ∀ x, infDist x {y | g y ≤ 0} ≤ C * (1 + ‖x‖) * max (g x) 0 := by
  let C := (1 + ‖a‖) / (-g a)
  have hC : 0 < C := div_pos (by positivity) (neg_pos.mpr ha)
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : g x ≤ 0
  · rw [infDist_zero_of_mem hx, max_eq_right hx, mul_zero]
  · have hx' := lt_of_not_ge hx
    obtain ⟨y, hy, hxy, -⟩ := exists_sublevel_point_of_exists_neg hg ha hx'
    rw [max_eq_left hx'.le]
    calc
      infDist x {y | g y ≤ 0} ≤ dist x y := infDist_le_dist_of_mem hy
      _ ≤ (g x / (-g a)) * ‖x - a‖ := hxy
      _ ≤ (g x / (-g a)) * ((1 + ‖a‖) * (1 + ‖x‖)) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
          nlinarith only [mul_nonneg (norm_nonneg a) (norm_nonneg x)]))
          (div_nonneg hx'.le (neg_pos.mpr ha).le)
      _ = C * (1 + ‖x‖) * g x := by dsimp only [C]; ring

/-- Boundedness of the feasible sublevel removes the norm weight from the
convex error bound furnished by a strict feasible point. -/
theorem global_of_convexOn_of_exists_neg_of_isBounded (hg : ConvexOn ℝ univ g) (ha : g a < 0)
    (hb : IsBounded {y | g y ≤ 0}) :
    ∃ C > (0 : ℝ), ∀ x, infDist x {y | g y ≤ 0} ≤ C * max (g x) 0 := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall a
  let C := max R 1 / (-g a)
  have hC : 0 < C := div_pos (zero_lt_one.trans_le (le_max_right R 1)) (neg_pos.mpr ha)
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : g x ≤ 0
  · rw [infDist_zero_of_mem hx, max_eq_right hx, mul_zero]
  · have hx' := lt_of_not_ge hx
    obtain ⟨y, hy, -, hxy⟩ := exists_sublevel_point_of_exists_neg hg ha hx'
    have hyR := (mem_closedBall_iff_norm.mp (hR hy)).trans (le_max_left R 1)
    rw [max_eq_left hx'.le]
    calc
      infDist x {y | g y ≤ 0} ≤ dist x y := infDist_le_dist_of_mem hy
      _ = (g x / (-g a)) * ‖y - a‖ := hxy
      _ ≤ (g x / (-g a)) * max R 1 := mul_le_mul_of_nonneg_left hyR
        (div_nonneg hx'.le (neg_pos.mpr ha).le)
      _ = C * g x := by dsimp only [C]; ring

end Slater

end ErrorBound
