/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.SequentialRegularity
import NumlibSurface.FacchineiPang.Chapter09.Section01.Algorithm

/-!
# Merit convergence under asymptotic Fischer–Burmeister regularity

Source: [facchinei2003finite], Volume II, Theorem 9.1.19, printed pages 817–818.
-/

open Bornology Complementarity Filter LineSearch Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Theorem 9.1.19 under asymptotic FB regularity on the subsequence's
image. The source proof applies sequential regularity after an extra
subsequence extraction, which this hypothesis supplies. -/
theorem theorem_9_1_19_of_asymptoticallyRegular {F : E → E}
    {T : E → Set (E →L[ℝ] E)} {ρ p γ : ℝ}
    {x d : ℕ → E} {H : ℕ → E →L[ℝ] E} {i : ℕ → ℕ}
    (hF : ContDiff ℝ 1 F) (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : algorithm_9_1_10 F T ρ p γ x d H i) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (hU : UniformlyContinuousNearSet (fderiv ℝ F) (range (x ∘ κ)))
    (hJ : IsBounded (fderiv ℝ F '' range (x ∘ κ)))
    (hH : ∀ k, IsFischerBurmeisterDiagonalModel F (x (κ k)) (H (κ k)))
    (hR : IsFischerBurmeisterAsymptoticallyRegularOn F (range (x ∘ κ))) :
    Tendsto (fun k ↦ fischerBurmeisterMerit F (x (κ k))) atTop (𝓝 0) := by
  have hg := h.tendsto_gradient_of_uniformlyContinuous_fderiv hF hρ hp hγ hκ hU hJ hH
  let r (k : ℕ) := fischerBurmeisterResidual F (x (κ k))
  have hr : Tendsto r atTop (𝓝 0) := by
    by_contra hn
    rw [Metric.tendsto_nhds] at hn
    push Not at hn
    obtain ⟨ε, hε, hf⟩ := hn
    obtain ⟨φ, hφ, hφr⟩ := exists_seq_forall_of_frequently hf
    have hlo (k : ℕ) : ε ≤ ‖(1 : ℝ) • r (φ k)‖ := by
      simpa only [one_smul, dist_zero_right] using hφr k
    have hb (k : ℕ) : ‖(1 : ℝ) • r (φ k)‖ ≤ fischerBurmeisterMerit F (x 0) + 1 := by
      rw [one_smul]
      have hm := h.antitone_merit hF hρ hγ.1.le (Nat.zero_le (κ (φ k)))
      change ‖r (φ k)‖ ^ 2 / 2 ≤ fischerBurmeisterMerit F (x 0) at hm
      nlinarith only [hm, sq_nonneg (‖r (φ k)‖ - 1)]
    exact not_tendsto_scaledGradient_zero_of_asymptoticallyRegularOn hR
      (hF.differentiable one_ne_zero) (x := fun k ↦ x (κ (φ k)))
      (s := fun _ ↦ 1) (fun k ↦ mem_range_self (φ k)) (fun _ ↦ zero_lt_one)
      hε hlo hb (by simpa only [Function.comp_def, one_smul] using hg.comp hφ)
  simpa only [r, fischerBurmeisterMerit, norm_zero, zero_pow two_ne_zero, zero_div] using
    (hr.norm.pow 2).div_const 2

end FacchineiPang.Chapter09
