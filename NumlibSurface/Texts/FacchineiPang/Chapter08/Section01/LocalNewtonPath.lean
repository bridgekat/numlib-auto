/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.DampedPath
import Numlib.Topology.LocalHomeomorphism

/-!
# The local Newton path and its residual decrease
-/

open Metric Newton Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter08

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 700000 in
-- The trial solution is converted to a single Lipschitz path on the closed interval.
/-- **Lemma 8.1.7** of [facchinei2003finite] on an initial closed
interval. With a first-order remainder for the selected model itself,
the local lift satisfies the residual decrease at every point of the
shortened interval. -/
theorem lemma_8_1_7_local {G M : E → E} {Ω : Set E} {x : E} {ρ γ : ℝ} {K : NNReal}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hG : G x ≠ 0)
    (hρ : 0 < ρ) (hchart : HasModelChart M ρ K) (hM : M 0 = 0)
    (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hrem : ∀ ε > (0 : ℝ), ∃ u > (0 : ℝ), ∀ d ∈ closedBall (0 : E) u,
      ‖G x + M d - G (x + d)‖ ≤ ε * ‖d‖) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∃! p : Icc (0 : ℝ) b → E,
      (∃ L : NNReal, LipschitzWith L p) ∧
      (∀ t : Icc (0 : ℝ) b, (t : ℝ) = 0 → p t = x) ∧
      ∀ t, p t ∈ Ω ∧ p t - x ∈ ball 0 ρ ∧
        G x + M (p t - x) = (1 - (t : ℝ)) • G x ∧
        IsLocalHomeomorphAtOn Ω (fun y => G x + M (y - x)) (p t) ∧
        ‖G (p t)‖ ≤ (1 - γ * (t : ℝ)) * ‖G x‖ := by
  let L := max 1 (K : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨u, hu, herror⟩ := hrem _ (div_pos (sub_pos.mpr hγ.2) hL)
  obtain ⟨v, hv, hvΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  let r := min u (min v ρ)
  have hr : 0 < r := lt_min hu (lt_min hv hρ)
  have hru : r ≤ u := min_le_left _ _
  have hrv : r ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  let b := dampedChartCutoff r K (G x)
  have hb : b ∈ Ioc (0 : ℝ) 1 := dampedChartCutoff_mem_Ioc hr hG
  let I := Icc (0 : ℝ) b
  have hsmall (t : I) : (t : ℝ) * ‖G x‖ ≤ r / (2 * L) := by
    have hNorm : 0 < ‖G x‖ := norm_pos_iff.mpr hG
    have hbound : (t : ℝ) ≤ r / (2 * L * ‖G x‖) :=
      t.property.2.trans (min_le_left _ _)
    calc
      _ ≤ (r / (2 * L * ‖G x‖)) * ‖G x‖ := mul_le_mul_of_nonneg_right hbound hNorm.le
      _ = _ := by field_simp
  have htest (t : I) : ∃ d, IsDampedChartTrial G M ρ γ x d t :=
    exists_dampedChartTrial_of_small hρ hchart hM hγ
      ⟨t.property.1, t.property.2.trans hb.2⟩ hr hrρ (hsmall t)
      (fun d hd => herror d (mem_closedBall_zero_iff.mpr (hd.trans hru)))
  choose d hd using htest
  let p (t : I) := x + d t
  have hd0 (t : I) : ‖d t‖ ≤ (K : ℝ) * ((t : ℝ) * ‖G x‖) := by
    have h := hchart.norm_sub_le (hd t).1 (mem_ball_self hρ)
    rw [sub_zero, hM, sub_zero, (hd t).2.1, norm_neg, norm_smul,
      Real.norm_of_nonneg t.property.1] at h
    exact h
  have hdr (t : I) : ‖d t‖ ≤ r / 2 := by
    have h := (hd0 t).trans (mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ L from le_max_right _ _)
      (mul_nonneg t.property.1 (norm_nonneg _)))
    have h' := mul_le_mul_of_nonneg_left (hsmall t) hL.le
    have hEq : L * (r / (2 * L)) = r / 2 := by field_simp
    exact h.trans (h'.trans_eq hEq)
  have hpΩ (t : I) : p t ∈ Ω := by
    apply hvΩ
    rw [mem_ball, dist_eq_norm, show p t - x = d t by dsimp [p]; abel]
    exact (hdr t).trans_lt ((half_lt_self hr).trans_le hrv)
  have hpBall (t : I) : p t - x ∈ ball 0 ρ := by
    rw [show p t - x = d t by dsimp [p]; abel]
    exact (hd t).1
  have hpL : LipschitzWith (K * ‖G x‖₊) p := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    have h := hchart.norm_sub_le (hd t).1 (hd s).1
    have hq : -((t : ℝ) • G x) - -((s : ℝ) • G x) = ((s : ℝ) - (t : ℝ)) • G x := by
      rw [sub_smul]
      abel
    rw [(hd t).2.1, (hd s).2.1, hq, norm_smul, Real.norm_eq_abs,
      abs_sub_comm (s : ℝ) (t : ℝ)] at h
    rw [show dist (p t) (p s) = ‖d t - d s‖ by dsimp only [p]; rw [dist_add_left, dist_eq_norm],
      Subtype.dist_eq, Real.dist_eq, NNReal.coe_mul, coe_nnnorm]
    exact h.trans_eq (by ring)
  have hp0 (t : I) (ht : (t : ℝ) = 0) : p t = x := by
    have h := hd0 t
    rw [ht, zero_mul, mul_zero, norm_le_zero_iff] at h
    simp [p, h]
  have hpEq (t : I) : G x + M (p t - x) = (1 - (t : ℝ)) • G x := by
    rw [show p t - x = d t by dsimp [p]; abel, (hd t).2.1, sub_smul, one_smul]
    abel
  have hlocal (t : I) :
      IsLocalHomeomorphAtOn Ω (fun y => G x + M (y - x)) (p t) := by
    obtain ⟨U, _, hUo, _, hU, _, hbij, ⟨_, hLip⟩, _⟩ := hchart
    let S := Ω ∩ (fun y : E => y - x) ⁻¹' U
    have hshift : Continuous (fun y : E => y - x) := continuous_id.sub continuous_const
    have hSo : IsOpen S := hΩ.inter (hUo.preimage hshift)
    have hSp : p t ∈ S := ⟨hpΩ t, hU (hpBall t)⟩
    have hcont : ContinuousOn (fun y => G x + M (y - x)) S :=
      continuousOn_const.add
        (hLip.continuousOn.comp hshift.continuousOn (fun _ hy => hy.2))
    have hInj : InjOn (fun y => G x + M (y - x)) S := by
      intro a ha z hz he
      exact sub_left_inj.mp (hbij.injOn ha.2 hz.2 (add_left_cancel he))
    obtain ⟨W, hWS, hWo, hpW, hW⟩ :=
      isLocalHomeomorphAtOn_of_continuousOn_injOn hSo hcont hInj hSp
    exact ⟨W, hWS.trans inter_subset_left, hWo, hpW, hW⟩
  refine ⟨b, hb, p, ⟨⟨_, hpL⟩, hp0, fun t =>
    ⟨hpΩ t, hpBall t, hpEq t, hlocal t, (hd t).2.2⟩⟩, ?_⟩
  intro q hq
  funext t
  have hm : M (q t - x) = M (p t - x) :=
    add_left_cancel (((hq.2.2 t).2.2.1).trans (hpEq t).symm)
  have hh := hchart.norm_sub_le (hq.2.2 t).2.1 (hpBall t)
  rw [hm, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_sub_sub_cancel_right] at hh
  exact sub_eq_zero.mp hh

end FacchineiPang.Chapter08
