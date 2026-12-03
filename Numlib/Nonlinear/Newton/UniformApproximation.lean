/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.Model
import Numlib.ThirdParty.FixedPoint.Brouwer

/-!
# Uniform nonsingular Newton approximations
-/

open Filter Metric Set Topology
open scoped NNReal

namespace Newton

variable {E : Type*} [NormedAddCommGroup E]
variable {G : E → E} {A : E → Set (E → E)} {Ω : Set E}

/-- A nonsingular uniform Newton approximation has one choice of inner
radius, inverse bound, and remainder modulus valid at every base point. -/
def UniformNonsingularApproximationOn (G : E → E) (A : E → Set (E → E)) (Ω : Set E) : Prop :=
  ∃ ρ > (0 : ℝ), ∃ K : ℝ≥0, 0 < K ∧ ∃ Δ : ℝ → ℝ,
    (∀ t > 0, 0 ≤ Δ t) ∧ Tendsto Δ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ x ∈ Ω, (A x).Nonempty ∧ ∀ M ∈ A x,
      M 0 = 0 ∧ HasModelChart M ρ K ∧
      ∀ y ∈ Ω, ‖G x + M (y - x) - G y‖ ≤ Δ ‖y - x‖ * ‖y - x‖

/-- A strong uniform approximation replaces the first-order remainder
modulus with a single quadratic bound. -/
def UniformNonsingularStrongApproximationOn
    (G : E → E) (A : E → Set (E → E)) (Ω : Set E) : Prop :=
  ∃ ρ > (0 : ℝ), ∃ K : ℝ≥0, 0 < K ∧ ∃ C > (0 : ℝ),
    ∀ x ∈ Ω, (A x).Nonempty ∧ ∀ M ∈ A x,
      M 0 = 0 ∧ HasModelChart M ρ K ∧
      ∀ y ∈ Ω, ‖G x + M (y - x) - G y‖ ≤ C * ‖y - x‖ ^ 2

/-- A common quadratic bound supplies a uniform first-order remainder
modulus without changing the model charts. -/
theorem UniformNonsingularStrongApproximationOn.uniformNonsingularApproximationOn
    (h : UniformNonsingularStrongApproximationOn G A Ω) :
    UniformNonsingularApproximationOn G A Ω := by
  obtain ⟨ρ, hρ, K, hK, C, hC, h⟩ := h
  refine ⟨ρ, hρ, K, hK, fun t ↦ C * t, fun t ht ↦ mul_nonneg hC.le ht.le, ?_, ?_⟩
  · have hlim : Tendsto (fun t : ℝ ↦ C * t) (𝓝 0) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).continuousAt
    simpa only [mul_zero] using hlim.mono_left nhdsWithin_le_nhds
  · intro x hx
    refine ⟨(h x hx).1, fun M hM ↦ ?_⟩
    obtain ⟨h0, hMchart, hstep⟩ := (h x hx).2 M hM
    exact ⟨h0, hMchart, fun y hy ↦ by simpa only [pow_two, mul_assoc] using hstep y hy⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 900000 in
-- Brouwer's theorem is applied to the model inverse of the residual correction.
private theorem ball_subset_image_of_model_remainder (hG : Continuous G)
    {x : E} {M : E → E} {ρ r : ℝ} {K : ℝ≥0} (hM : HasModelChart M ρ K)
    (hM0 : M 0 = 0) (hr : 0 < r) (hrρ : r < ρ)
    (hrem : ∀ d ∈ closedBall (0 : E) r,
      ‖G (x + d) - G x - M d‖ ≤ (1 / (2 * max 1 (K : ℝ))) * ‖d‖) :
    ball (G x) (r / (2 * max 1 (K : ℝ))) ⊆ G '' ball x r := by
  let L := max 1 (K : ℝ)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let Q := ball (0 : E) ρ
  let C := closedBall (0 : E) r
  obtain ⟨U, V, -, -, hU, hV, hBij, ⟨K', hLip⟩, hAnti⟩ := hM
  have hCU : C ⊆ U := (closedBall_subset_ball hrρ).trans hU
  have h0U : (0 : E) ∈ U := hU (mem_ball_self (hr.trans hrρ))
  choose inv hinv hMinv using fun q : Q ↦ hBij.surjOn (hV q.property)
  have hinvCont : Continuous inv := by
    apply (LipschitzWith.of_dist_le_mul (K := K) fun q q' ↦ ?_).continuous
    have hh := hAnti.le_mul_dist ⟨inv q, hinv q⟩ ⟨inv q', hinv q'⟩
    simpa only [Subtype.dist_eq, hMinv] using hh
  have hInvBound (q : Q) : ‖inv q‖ ≤ (K : ℝ) * ‖(q : E)‖ := by
    simpa only [Subtype.dist_eq, dist_zero_right, hMinv, hM0] using
      hAnti.le_mul_dist ⟨inv q, hinv q⟩ ⟨0, h0U⟩
  intro y hy
  let e (d : C) := y - G (x + (d : E)) + M d
  have he (d : C) : ‖e d‖ < r / L := by
    have hd : ‖(d : E)‖ ≤ r := mem_closedBall_zero_iff.mp d.property
    have hrem' := (hrem d d.property).trans
      (mul_le_mul_of_nonneg_left hd (div_nonneg zero_le_one (mul_pos zero_lt_two hL).le))
    have hy' : ‖y - G x‖ < r / (2 * L) := by simpa only [mem_ball, dist_eq_norm] using hy
    calc
      ‖e d‖ = ‖(y - G x) - (G (x + d) - G x - M d)‖ := by congr 1; dsimp only [e]; abel
      _ ≤ ‖y - G x‖ + ‖G (x + d) - G x - M d‖ := norm_sub_le _ _
      _ < r / (2 * L) + 1 / (2 * L) * r := add_lt_add_of_lt_of_le hy' hrem'
      _ = r / L := by ring
  have heQ (d : C) : e d ∈ Q :=
    mem_ball_zero_iff.mpr ((he d).trans_le ((div_le_self hr.le hL1).trans hrρ.le))
  let W (d : C) := inv ⟨e d, heQ d⟩
  have hW (d : C) : ‖W d‖ < r := by
    refine (hInvBound _).trans_lt ?_
    have hKL : (K : ℝ) ≤ L := le_max_right _ _
    exact (mul_le_mul_of_nonneg_right hKL (norm_nonneg _)).trans_lt
      (by simpa only [mul_comm L, div_mul_cancel₀ _ hL.ne'] using mul_lt_mul_of_pos_left (he d) hL)
  have heCont : Continuous e :=
    (continuous_const.sub (hG.comp (continuous_const.add continuous_subtype_val))).add
      (continuousOn_iff_continuous_domRestrict.mp (hLip.continuousOn.mono hCU))
  have hWCont : Continuous W := hinvCont.comp (heCont.subtype_mk heQ)
  have hWC (d : C) : W d ∈ C := mem_closedBall_zero_iff.mpr (hW d).le
  let f : C(C, C) := ⟨fun d ↦ ⟨W d, hWC d⟩, hWCont.subtype_mk hWC⟩
  obtain ⟨d, hd⟩ := Numlib.FixedPoint.brouwer_fixed_point C (convex_closedBall _ _)
    (isCompact_closedBall _ _) ⟨0, mem_closedBall_self hr.le⟩ f
  have hd' : W d = d := congrArg Subtype.val hd
  have heq : M (W d) = e d := hMinv ⟨e d, heQ d⟩
  rw [hd'] at heq
  refine ⟨x + d, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hd' ▸ hW d
  · change M d = y - G (x + d) + M d at heq
    have hzero : y - G (x + d) = 0 := add_right_cancel
      (show y - G (x + d) + M d = 0 + M d by simpa only [zero_add] using heq.symm)
    exact (sub_eq_zero.mp hzero).symm

set_option maxHeartbeats 900000 in
-- The same remainder tolerance works at every base point.
/-- Uniform approximation gives a uniform local inverse estimate and
a fixed-radius ball in the image of each sufficiently small source ball. -/
theorem UniformNonsingularApproximationOn.uniform_local_inverse
    (h : UniformNonsingularApproximationOn G A (univ : Set E)) (hG : Continuous G) :
    ∃ r > (0 : ℝ), ∃ L > (0 : ℝ),
      (∀ x y, dist x y < 4 * r → dist x y ≤ L * dist (G x) (G y)) ∧
      ∀ x, ball (G x) (r / L) ⊆ G '' ball x r := by
  obtain ⟨ρ, hρ, K, _, Δ, _, hΔ, h⟩ := h
  let L := max 1 (K : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hK : (K : ℝ) ≤ L := le_max_right _ _
  have hsmall := hΔ.eventually (gt_mem_nhds (div_pos one_pos (mul_pos zero_lt_two hL)))
  obtain ⟨ε, hε, hΔε⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  let δ := min ρ ε
  have hδ : 0 < δ := lt_min hρ hε
  let r := δ / 4
  have hr : 0 < r := div_pos hδ (by norm_num)
  have hrδ : r < δ := div_lt_self hδ (by norm_num)
  have hrρ : r < ρ := hrδ.trans_le (min_le_left _ _)
  have hαL : L * (1 / (2 * L)) = 1 / 2 := by field_simp
  have hErr {x y : E} {M : E → E} (hM0 : M 0 = 0)
      (hstep : ∀ z ∈ (univ : Set E), ‖G x + M (z - x) - G z‖ ≤ Δ ‖z - x‖ * ‖z - x‖)
      (hy : ‖y - x‖ ≤ δ) : ‖G x + M (y - x) - G y‖ ≤ (1 / (2 * L)) * ‖y - x‖ := by
    by_cases he : y = x
    · simp [he, hM0]
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hh : Δ ‖y - x‖ < 1 / (2 * L) := hΔε
      ⟨hpos, hy.trans (min_le_right _ _)⟩
    exact (hstep y (mem_univ _)).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))
  refine ⟨r, hr, 2 * L, mul_pos zero_lt_two hL, ?_, ?_⟩
  · intro x y hd
    obtain ⟨M, hM⟩ := (h x (mem_univ _)).1
    obtain ⟨hM0, hMchart, hstep⟩ := (h x (mem_univ _)).2 M hM
    have hxd : ‖y - x‖ < δ := by
      have h' : dist x y < δ := by
        rw [show δ = 4 * r by dsimp only [r]; ring]
        exact hd
      simpa only [dist_eq_norm, norm_sub_rev x y] using h'
    have hEst := hErr hM0 hstep hxd.le
    have hb := hMchart.norm_sub_le (d := y - x) (e := 0)
      (mem_ball_zero_iff.mpr (hxd.trans_le (min_le_left _ _))) (mem_ball_self hρ)
    rw [sub_zero, hM0, sub_zero] at hb
    have hMnorm : ‖M (y - x)‖ ≤ ‖G x + M (y - x) - G y‖ + ‖G y - G x‖ := by
      calc
        ‖M (y - x)‖ = ‖(G x + M (y - x) - G y) + (G y - G x)‖ := by
          congr 1
          abel
        _ ≤ _ := norm_add_le _ _
    have hh := hb.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    have hf := (hMnorm.trans (add_le_add hEst le_rfl))
    have hg := hh.trans (mul_le_mul_of_nonneg_left hf hL.le)
    rw [mul_add, ← mul_assoc, hαL] at hg
    rw [dist_comm x y, dist_comm (G x) (G y), dist_eq_norm, dist_eq_norm]
    linarith only [hg]
  · intro x
    obtain ⟨M, hM⟩ := (h x (mem_univ _)).1
    obtain ⟨hM0, hMchart, hstep⟩ := (h x (mem_univ _)).2 M hM
    apply ball_subset_image_of_model_remainder hG hMchart hM0 hr hrρ
    intro d hd
    have hd' := mem_closedBall_zero_iff.mp hd
    have hd'' : ‖x + d - x‖ ≤ δ := by
      rw [add_sub_cancel_left]
      exact hd'.trans hrδ.le
    have h' := hErr hM0 hstep (y := x + d) hd''
    rw [add_sub_cancel_left] at h'
    rw [show G (x + d) - G x - M d = -(G x + M d - G (x + d)) by abel, norm_neg]
    exact h'

end Newton
