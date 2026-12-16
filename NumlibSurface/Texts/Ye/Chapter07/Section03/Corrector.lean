/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.InteriorPoint.DirectionBounds
import NumlibSurface.Texts.Ye.Chapter07.Section03.Predictor

/-!
# Ye, Section 7.3.1: Predictor products and the full corrector for the monotone LCP

For the monotone LCP of [ye1997interior], the product $D_xd_s$ of a Newton direction has
nonnegative sum, and Lemmas 4.14 and 4.15 carry over. This bounds the predictor product and
shows that one full corrector step restores the smaller neighborhood.

## Main results

* Equations (7.15)–(7.16), `Ye.lcpPredictor_product_bounds`: the raw predictor product is at
  most $\sqrt2\,n\mu/4$.
* Equation (7.15), `Ye.lcpCorrector_product_bounds`: the corrector product is at most
  $\eta\mu$.
* Equations (7.13)–(7.15), `Ye.lcpCorrector_fullStep`: the full corrector is strictly feasible
  and returns to the smaller neighborhood.
-/

open Matrix Set
open scoped BigOperators Matrix

namespace Ye

private theorem monotone_product_norm_le {ι : Type*} [Fintype ι] {u v r : ι → ℝ}
    (h : ∀ i, u i + v i = r i) (hmono : 0 ≤ ∑ i, u i * v i) :
    ‖WithLp.toLp 2 (fun i ↦ u i * v i)‖ ≤ Real.sqrt 2 / 4 * ‖WithLp.toLp 2 r‖ ^ 2 := by
  let z := Real.sqrt (∑ i, u i * v i)
  let U : ι ⊕ Unit → ℝ := Sum.elim u (fun _ ↦ z)
  let V : ι ⊕ Unit → ℝ := Sum.elim v (fun _ ↦ -z)
  let R : ι ⊕ Unit → ℝ := Sum.elim r 0
  have hsum (i : ι ⊕ Unit) : U i + V i = R i := by
    cases i with
    | inl j => exact h j
    | inr j => exact add_neg_cancel _
  have hzero : ∑ i, U i * V i = 0 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, U, V, Sum.elim_inl, Sum.elim_inr,
      mul_neg, ← pow_two, z, Real.sq_sqrt hmono, add_neg_cancel]
  have hnorm : ‖WithLp.toLp 2 R‖ ^ 2 = ‖WithLp.toLp 2 r‖ ^ 2 := by
    rw [show R = Sum.elim r (0 : Unit → ℝ) from rfl, EuclideanSpace.norm_toLp_sumElim_sq,
      WithLp.toLp_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  have hbound := (InteriorPoint.orthogonal_mul_bounds U V R hsum hzero).1
  rw [hnorm] at hbound
  exact (PiLp.norm_toLp_comp_le 2 Sum.inl_injective (fun i ↦ U i * V i)).trans hbound

variable {n : Type*} [Fintype n]

/-- The quadratic product of a monotone Newton direction is controlled by the
squared norm of its scaled linearized residual. -/
theorem IsLCPNewtonDirection.product_bounds {M : Matrix n n ℝ} {x s : n → ℝ} {t : ℝ}
    {d : PrimalDualAnalyticNewtonDirections PEmpty n} (hd : IsLCPNewtonDirection M x s t d)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) :
    let E := ‖WithLp.toLp 2 (InteriorPoint.scaledResidual t (fun i ↦ x i * s i))‖ ^ 2
    d.primal ⬝ᵥ d.slack ≤ E / 4 ∧
      ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖ ≤ Real.sqrt 2 / 4 * E := by
  let z : n → ℝ := fun i ↦ x i * s i
  let u : n → ℝ := fun i ↦ (s i * d.primal i) / Real.sqrt (z i)
  let v : n → ℝ := fun i ↦ (x i * d.slack i) / Real.sqrt (z i)
  let r := InteriorPoint.scaledResidual t z
  have hz (i : n) : 0 < z i := mul_pos (hx i) (hs i)
  have hsqrt (i : n) : 0 < Real.sqrt (z i) := Real.sqrt_pos.mpr (hz i)
  have hu (i : n) : u i + v i = r i := by
    dsimp only [u, v, r, InteriorPoint.scaledResidual]
    rw [← add_div, hd.complementarity i]
  have hv (i : n) : u i * v i = d.primal i * d.slack i := by
    dsimp only [u, v]
    rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (hz i).le]
    apply (div_eq_iff (hz i).ne').mpr
    dsimp only [z]
    ring
  have hm : 0 ≤ ∑ i, u i * v i := by simp only [hv]; exact hd.dot_nonneg hM
  refine ⟨?_, ?_⟩
  · change (∑ i, d.primal i * d.slack i) ≤ ‖WithLp.toLp 2 r‖ ^ 2 / 4
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← hv, ← hu]
    nlinarith only [sq_nonneg (u i - v i)]
  · simpa only [hv] using monotone_product_norm_le hu hm

variable [Nonempty n]

omit [Nonempty n] in
/-- **Equations (7.15)–(7.16)** of [ye1997interior], the predictor bounds.
The raw quadratic product is at most $\sqrt 2\,n\mu/4$. -/
theorem lcpPredictor_product_bounds {M : Matrix n n ℝ} {q : n → ℝ} (a : LCPPathFollowingState M q)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {d : PrimalDualAnalyticNewtonDirections PEmpty n}
    (hd : IsLCPNewtonDirection M a.x a.s 0 d) :
    d.primal ⬝ᵥ d.slack ≤ a.gap / 4 ∧
      ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖ ≤ Real.sqrt 2 / 4 * a.gap := by
  have hE : ‖WithLp.toLp 2 (InteriorPoint.scaledResidual 0 (fun i ↦ a.x i * a.s i))‖ ^ 2 =
      a.gap := by
    rw [InteriorPoint.scaledResidual_norm_sq _ _ (fun i ↦ mul_nonneg
      (a.primal_pos i).le (a.slack_pos i).le)]
    unfold LCPPathFollowingState.gap dotProduct
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zero_sub, neg_sq, pow_two, mul_div_cancel_right₀ _ (mul_ne_zero
      (a.primal_pos i).ne' (a.slack_pos i).ne')]
  simpa only [hE] using hd.product_bounds hM a.primal_pos a.slack_pos

/-- **Equation (7.15)** of [ye1997interior], the corrector bounds. The
corrector's product norm is at most $\eta\mu$ for an input in the
expanded neighborhood. -/
theorem lcpCorrector_product_bounds {M : Matrix n n ℝ} {q : n → ℝ} (a : LCPPathFollowingState M q)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {d : PrimalDualAnalyticNewtonDirections PEmpty n}
    (hd : IsLCPNewtonDirection M a.x a.s a.mean d) {η τ : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hτ : 0 < τ) (hτ₁ : τ ≤ η)
    (ha : a ∈ lcpCentralNeighborhoodTwo (η + τ)) :
    d.primal ⬝ᵥ d.slack ≤ a.mean / 8 ∧
      ‖WithLp.toLp 2 (fun i ↦ d.primal i * d.slack i)‖ ≤ η * a.mean := by
  let ρ := η + τ
  let z : n → ℝ := fun i ↦ a.x i * a.s i
  let E := ‖WithLp.toLp 2 (InteriorPoint.scaledResidual a.mean z)‖ ^ 2
  have hρ : 0 < ρ := add_pos hη hτ
  have hρ₁ : ρ < 1 := by dsimp only [ρ]; linarith only [hη₁, hτ₁]
  have he : E ≤ ρ ^ 2 * a.mean / (1 - ρ) :=
    InteriorPoint.scaledResidual_narrow z hρ hρ₁ a.mean_pos
      (fun i ↦ mul_pos (a.primal_pos i) (a.slack_pos i)) ha
  have hE : E ≤ 2 * η * a.mean := by
    apply he.trans
    apply (div_le_iff₀ (sub_pos.mpr hρ₁)).mpr
    have ht : ρ ≤ 2 * η := by dsimp only [ρ]; linarith only [hτ₁]
    have hhh : 2 * η ≤ 1 - ρ := by dsimp only [ρ]; linarith only [hη₁, hτ₁]
    have hz : ρ ^ 2 ≤ 2 * η * (1 - ρ) := (pow_le_pow_left₀ hρ.le ht 2).trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hhh (by positivity))
    have hzμ := mul_le_mul_of_nonneg_right hz a.mean_pos.le
    nlinarith only [hzμ]
  obtain ⟨hterm, hnorm⟩ := hd.product_bounds hM a.primal_pos a.slack_pos
  refine ⟨hterm.trans ?_, hnorm.trans ?_⟩
  · change E / 4 ≤ a.mean / 8
    have hh := mul_le_mul_of_nonneg_right hη₁ a.mean_pos.le
    linarith only [hE, hh]
  · change Real.sqrt 2 / 4 * E ≤ η * a.mean
    have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc
      _ ≤ (2 / 4) * E := mul_le_mul_of_nonneg_right (by linarith only [h2]) (sq_nonneg _)
      _ ≤ _ := by linarith only [hE]

private theorem linear_endpoint_pos {v w : ℝ → ℝ} (hc : Continuous v) (h0 : 0 < v 0)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < v t * w t) : 0 < v 1 := by
  by_contra! h
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show 0 ∈ Icc (v 1) (v 0) from ⟨h, h0.le⟩)
  have hp := hpos t ht
  rw [he, zero_mul] at hp
  exact (lt_irrefl 0) hp

/-- **Equations (7.13)–(7.15)** of [ye1997interior]. The full corrector
is strictly feasible and restores the smaller neighborhood, with the precise
quadratic change of the mean. -/
theorem lcpCorrector_fullStep {M : Matrix n n ℝ} {q : n → ℝ} (a : LCPPathFollowingState M q)
    (hM : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w) {d : PrimalDualAnalyticNewtonDirections PEmpty n}
    (hd : IsLCPNewtonDirection M a.x a.s a.mean d) {η τ : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1 / 4) (hτ : 0 < τ) (hτ₁ : τ ≤ η)
    (ha : a ∈ lcpCentralNeighborhoodTwo (η + τ)) :
    ∃ b : LCPPathFollowingState M q,
      b.x = (lcpNewtonRay a.x a.s d 1).1 ∧ b.s = (lcpNewtonRay a.x a.s d 1).2 ∧
      b ∈ lcpCentralNeighborhoodTwo η ∧
      b.gap = a.gap + d.primal ⬝ᵥ d.slack ∧
      b.gap ≤ (1 + 1 / (8 * (Fintype.card n : ℝ))) * a.gap := by
  let u := lcpNewtonRay a.x a.s d
  let ρ := η + τ
  obtain ⟨hcross, hR⟩ := lcpCorrector_product_bounds a hM hd hη hη₁ hτ hτ₁ ha
  have hρ : 0 ≤ ρ := add_nonneg hη.le hτ.le
  have hρ₁ : ρ < 1 := by dsimp only [ρ]; linarith only [hη₁, hτ₁]
  have hμd : 0 ≤ pathFollowingMean d.primal d.slack :=
    div_nonneg (hd.dot_nonneg hM) (by positivity)
  have hm (t : ℝ) : pathFollowingMean (u t).1 (u t).2 =
      a.mean + t ^ 2 * pathFollowingMean d.primal d.slack := by
    have he := (hd.mean_residual t).1
    change pathFollowingMean (u t).1 (u t).2 =
      (1 - t) * a.mean + t * a.mean + t ^ 2 * pathFollowingMean d.primal d.slack at he
    rw [he]
    ring
  have hmle (t : ℝ) : a.mean ≤ pathFollowingMean (u t).1 (u t).2 := by
    rw [hm]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) hμd)
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖WithLp.toLp 2 (pathFollowingResidual (u t).1 (u t).2)‖ ≤
        ρ * pathFollowingMean (u t).1 (u t).2 := by
    have hsq : t ^ 2 ≤ t := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hnorm := (hd.residual_norm_le ht.2).trans (add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t)))
    have hbound : (1 - t) * (ρ * a.mean) + t ^ 2 * (η * a.mean) ≤ ρ * a.mean := by
      calc
        _ ≤ (1 - t) * (ρ * a.mean) + t * (ρ * a.mean) := by
          have hηρ : η ≤ ρ := le_add_of_nonneg_right hτ.le
          exact add_le_add le_rfl (mul_le_mul hsq
            (mul_le_mul_of_nonneg_right hηρ a.mean_pos.le)
            (mul_nonneg hη.le a.mean_pos.le) ht.1)
        _ = _ := by ring
    exact (hnorm.trans hbound).trans (mul_le_mul_of_nonneg_left (hmle t) hρ)
  have hprod (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : n) : 0 < (u t).1 i * (u t).2 i := by
    have hrel := (PiLp.norm_apply_le
      (WithLp.toLp 2 (pathFollowingResidual (u t).1 (u t).2)) i).trans (hseg t ht)
    change |(u t).1 i * (u t).2 i - pathFollowingMean (u t).1 (u t).2| ≤
      ρ * pathFollowingMean (u t).1 (u t).2 at hrel
    have h := mul_pos (sub_pos.mpr hρ₁) (a.mean_pos.trans_le (hmle t))
    linarith only [(abs_le.mp hrel).1, h]
  have hxc (i : n) : Continuous (fun t ↦ (u t).1 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hsc (i : n) : Continuous (fun t ↦ (u t).2 i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hx (i : n) : 0 < (u 1).1 i :=
    linear_endpoint_pos (hxc i)
      (by simpa only [u, lcpNewtonRay, zero_smul, add_zero] using a.primal_pos i)
      (fun t ht ↦ hprod t ht i)
  have hs (i : n) : 0 < (u 1).2 i :=
    linear_endpoint_pos (hsc i)
      (by simpa only [u, lcpNewtonRay, zero_smul, add_zero] using a.slack_pos i)
      (fun t ht ↦ by rw [mul_comm]; exact hprod t ht i)
  let b : LCPPathFollowingState M q := ⟨(u 1).1, (u 1).2, hd.ray_affine a 1, hx, hs⟩
  refine ⟨b, rfl, rfl, ?_, ?_, ?_⟩
  · have hh := hd.residual_norm_le (θ := 1) le_rfl
    simp only [sub_self, zero_mul, one_pow, one_mul, zero_add] at hh
    exact (hh.trans hR).trans (mul_le_mul_of_nonneg_left (hmle 1) hη.le)
  · rw [b.gap_eq_card_mul_mean, a.gap_eq_card_mul_mean]
    have hh := hm 1
    simp only [one_pow, one_mul] at hh
    change b.mean = a.mean + pathFollowingMean d.primal d.slack at hh
    rw [hh, mul_add]
    have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
    unfold pathFollowingMean
    rw [mul_div_cancel₀ _ hN]
  · have hh : b.gap = a.gap + d.primal ⬝ᵥ d.slack := by
      rw [b.gap_eq_card_mul_mean, a.gap_eq_card_mul_mean]
      have hm' : b.mean = a.mean + pathFollowingMean d.primal d.slack := by
        simpa only [LCPPathFollowingState.mean, b, one_pow, one_mul] using hm 1
      rw [hm', mul_add, pathFollowingMean, mul_div_cancel₀ _ (by positivity)]
    rw [hh]
    have hN : (Fintype.card n : ℝ) ≠ 0 := by positivity
    have e : (1 + 1 / (8 * (Fintype.card n : ℝ))) * a.gap = a.gap + a.mean / 8 := by
      rw [a.gap_eq_card_mul_mean]
      field_simp
    rw [e]
    exact add_le_add le_rfl hcross

end Ye
