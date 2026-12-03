/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.Model

/-!
# Uniform remainder tolerances for Newton models
-/

open Filter Metric Set Topology

namespace Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {G : E → F} {A : E → Set (E → F)} {a : E}

/-- Every positive tolerance eventually bounds the normalized model errors. -/
theorem ApproximationAt.eventually_norm_remainder_le (h : ApproximationAt G A a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, ‖G x + M (a - x) - G a‖ ≤ ε * ‖x - a‖ := by
  obtain ⟨Δ, hcont, hzero, _, hbound⟩ := h
  have hΔ : Tendsto (fun x ↦ Δ ‖x - a‖) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun x : E ↦ ‖x - a‖) := (continuous_id.sub continuous_const).norm
    have he : Tendsto (fun x : E ↦ ‖x - a‖) (𝓝 a) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hc.continuousAt (x := a)).tendsto
    have hh := hcont.tendsto.comp he
    rw [hzero] at hh
    exact hh.congr fun _ ↦ rfl
  filter_upwards [hbound, hΔ.eventually (gt_mem_nhds hε)] with x hx hxΔ
  intro M hM
  exact (hx.2 M hM).2.trans (mul_le_mul_of_nonneg_right hxΔ.le (norm_nonneg _))

/-- The uniform first-order remainder criterion yields a modulus
continuous at zero. -/
theorem approximationAt_of_eventually_norm_remainder_le
    (hne : ∀ᶠ x in 𝓝 a, (A x).Nonempty)
    (hz : ∀ᶠ x in 𝓝 a, ∀ M ∈ A x, M 0 = 0)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ x in 𝓝 a,
      ∀ M ∈ A x, ‖G x + M (a - x) - G a‖ ≤ ε * ‖x - a‖) :
    ApproximationAt G A a := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h 1 zero_lt_one)
  let err (x : E) (M : E → F) := ‖G x + M (a - x) - G a‖ / ‖x - a‖
  let S (t : ℝ) := insert 0 {s : ℝ | ∃ x ∈ ball a r, x ≠ a ∧ ‖x - a‖ ≤ |t| ∧
    ∃ M ∈ A x, s = err x M}
  let Δ (t : ℝ) := sSup (S t)
  have h0 (t : ℝ) : 0 ∈ S t := mem_insert _ _
  have hB (t : ℝ) : BddAbove (S t) := by
    refine ⟨1, ?_⟩
    rintro v (rfl | ⟨x, hx, hxa, _, M, hM, rfl⟩)
    · norm_num
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxa))).mpr (hball x hx M hM)
  have hnonneg (t : ℝ) : 0 ≤ Δ t := le_csSup (hB t) (h0 t)
  have hΔ0 : Δ 0 = 0 := by
    apply le_antisymm ?_ (hnonneg 0)
    refine csSup_le ⟨0, h0 0⟩ ?_
    rintro v (rfl | ⟨x, hx, hxa, hxt, M, hM, rfl⟩)
    · exact le_rfl
    · have hh : x = a := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hxt))
      exact (hxa hh).elim
  have hΔ : ContinuousAt Δ 0 := by
    change Tendsto Δ (𝓝 0) (𝓝 (Δ 0))
    rw [hΔ0, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.mp (h (ε / 2) (half_pos hε))
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < δ := by simpa [mem_ball, Real.dist_eq] using ht
    have htop : Δ t ≤ ε / 2 := by
      refine csSup_le ⟨0, h0 t⟩ ?_
      rintro v (rfl | ⟨x, _, hxa, hxt, M, hM, rfl⟩)
      · exact (half_pos hε).le
      · have hxδ : x ∈ ball a δ := by
          rw [mem_ball, dist_eq_norm]
          exact hxt.trans_lt ht'
        exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxa))).mpr
          (hδball x hxδ M hM)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t)]
    exact htop.trans_lt (half_lt_self hε)
  refine ⟨Δ, hΔ, hΔ0, hnonneg, ?_⟩
  filter_upwards [hne, hz, ball_mem_nhds a hr] with x hx hzero hxr
  refine ⟨hx, fun M hM ↦ ⟨hzero M hM, ?_⟩⟩
  obtain rfl | hxa := eq_or_ne x a
  · simp [hzero M hM]
  have hmem : err x M ∈ S ‖x - a‖ :=
    Or.inr ⟨x, hxr, hxa, le_abs_self _, M, hM, rfl⟩
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxa))).mp (le_csSup (hB _) hmem)

end Newton
