/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.DirectionRates
import Numlib.Nonlinear.Newton.ModelConvergence
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section02.Model

/-!
# Section 8.3. Superlinear directions and residual decrease
-/

open Filter Metric Set Topology Newton
open scoped NNReal

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 8.3.16** of [facchinei2003finite]. Nonsingular Newton
approximation gives a local linear residual bound. With that bound,
superlinear full trial directions reduce the residual by every fixed
positive factor eventually. -/
theorem proposition_8_3_16 {G : E → E} {a : E} {x d : ℕ → E}
    (hG : LocallyLipschitz G) (ha : G a = 0) (hx : Tendsto x atTop (𝓝 a))
    (hne : ∀ k, G (x k) ≠ 0) (hd : SuperlinearDirections x d a) :
    ((∃ (A : E → Set (E → E)) (ρ : ℝ) (K : ℝ≥0),
        FacchineiPang.Chapter07.definition_7_2_2_nonsingular G A a ρ K) →
      ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y ∈ ball a δ, c * ‖y - a‖ ≤ ‖G y‖) ∧
    ((∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y ∈ ball a δ, c * ‖y - a‖ ≤ ‖G y‖) →
      ∀ c' > (0 : ℝ), ∀ᶠ k in atTop, ‖G (x k + d k)‖ ≤ c' * ‖G (x k)‖) := by
  constructor
  · rintro ⟨A, ρ, K, hA, hρ, hK, hN⟩
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hmodel : ∀ᶠ y in 𝓝 a, ∃ M ∈ A y, ∀ v ∈ ball (0 : E) ρ,
        (K : ℝ)⁻¹ * ‖v‖ ≤ ‖M v‖ := by
      filter_upwards [hA.2.eventually_small one_pos, hN] with y hy hn
      obtain ⟨M, hM⟩ := hy.1
      refine ⟨M, hM, fun v hv ↦ ?_⟩
      have hnorm := (hn M hM).norm_sub_le hv (mem_ball_self hρ)
      rw [sub_zero, (hy.2 M hM).1, sub_zero] at hnorm
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hK').mpr (by rwa [mul_comm])
    have hb := hA.2.eventually_norm_sub_le_mul_norm ha (inv_pos.mpr hK')
      (ball_mem_nhds (0 : E) hρ) hmodel
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hb
    refine ⟨((2 : ℝ) / (K : ℝ)⁻¹)⁻¹, inv_pos.mpr (div_pos two_pos (inv_pos.mpr hK')),
      δ, hδ, fun y hy ↦ ?_⟩
    rw [← div_eq_inv_mul]
    have hyb : ‖y - a‖ ≤ (2 / (K : ℝ)⁻¹) * ‖G y‖ := hball hy
    exact (div_le_iff₀ (div_pos two_pos (inv_pos.mpr hK'))).mpr
      (by simpa only [mul_comm] using hyb)
  · rintro ⟨c, hc, δ, hδ, hb⟩ c' hc'
    have hxne (k : ℕ) : x k ≠ a := fun he ↦ hne k (he.symm ▸ ha)
    have htrial := hd.tendsto_trial hx (Eventually.of_forall hxne)
    obtain ⟨L, U, hU, hLip⟩ := hG a
    have hupper := Newton.eventually_norm_le_of_lipschitzOnWith ha hU hLip
    have hratio : Tendsto (fun k ↦ (L : ℝ) *
        (‖x k + d k - a‖ / ‖x k - a‖)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hd.const_mul (L : ℝ)
    filter_upwards [htrial.eventually hupper, hx.eventually (ball_mem_nhds a hδ),
      hratio.eventually (gt_mem_nhds (mul_pos hc' hc))] with k htop hbase hsmall
    have hk := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hxne k))
    calc
      ‖G (x k + d k)‖ ≤ (L : ℝ) * ‖x k + d k - a‖ := htop
      _ = (L : ℝ) * (‖x k + d k - a‖ / ‖x k - a‖) * ‖x k - a‖ := by
        rw [mul_assoc, div_mul_cancel₀ _ hk]
      _ ≤ (c' * c) * ‖x k - a‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)
      _ ≤ c' * ‖G (x k)‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb _ hbase) hc'.le

end FacchineiPang.Chapter08
