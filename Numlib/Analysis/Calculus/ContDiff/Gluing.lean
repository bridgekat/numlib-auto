/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Upstreaming candidate: general material with no numerical-analysis-specific content, written
to Mathlib conventions with a view to contributing it to Mathlib.
Natural home: `Mathlib.Analysis.Calculus.ContDiff.Deriv`, beside the one-variable `ContDiff`
lemmas.
Keep it free of dependencies on the rest of `Numlib` other than other upstreaming candidates.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Gluing $C^n$ functions along a hypersurface

The truncated power $t \mapsto \max(t, 0)^{n+1}$ is a real function of class $C^n$. It gives a
simple criterion for a piecewise function to be of class $C^n$. Let $E$ be a real normed space,
let $s, L, Q : E \to \mathbb{R}$ be of class $C^n$ near $x_0$, and let $f$ agree with $L$ where
$s \le 0$ and with $L + s^{n+1} Q$ where $s \ge 0$, near $x_0$. Then
$$f = L + \max(s, 0)^{n+1} Q$$
near $x_0$, so $f$ is of class $C^n$ at $x_0$. In applications $L$ and $R = L + s^{n+1} Q$ are
the two pieces of $f$, extended across the seam $\{s = 0\}$, and the hypothesis is that their
difference $R - L$ vanishes to order $n + 1$ on the seam, in the factored form $s^{n+1} Q$.

## Main results

* `hasDerivAt_max_zero_pow`: the derivative of $t \mapsto \max(t, 0)^{n+2}$ is
  $(n + 2) \max(t, 0)^{n+1}$.
* `contDiff_max_zero_pow`: $t \mapsto \max(t, 0)^{n+1}$ is of class $C^n$.
* `contDiffAt_of_eventually_eq_add_pow_mul`: the gluing criterion above.
-/

open Filter Set
open scoped Topology ContDiff

/-- The derivative of the truncated power: $\frac{d}{dt} \max(t, 0)^{n+2} = (n + 2)
\max(t, 0)^{n+1}$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_max_zero_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max t 0 ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * max x 0 ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have he : (fun t : ℝ ↦ max t 0 ^ (n + 2)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h] with t ht
      rw [max_eq_right ht.le, zero_pow (by omega)]
    simpa only [max_eq_right h.le, zero_pow (Nat.succ_ne_zero n), mul_zero] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
  · simp only [max_self, zero_pow (Nat.succ_ne_zero n), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : Continuous (fun t : ℝ ↦ max t 0 ^ (n + 1)) := by fun_prop
    have hl₀ : Tendsto (fun t : ℝ ↦ max t 0 ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [max_self, zero_pow (Nat.succ_ne_zero n)] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hl₀.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : t ≠ 0 := ht
    rw [slope_def_field, max_self, zero_pow (Nat.succ_ne_zero _), sub_zero, sub_zero]
    rcases lt_or_gt_of_ne ht₀ with ht₁ | ht₁
    · rw [max_eq_right ht₁.le, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _),
        zero_div]
    · rw [max_eq_left ht₁.le, pow_succ t (n + 1), mul_div_cancel_right₀ _ ht₀]
  · have he : (fun t : ℝ ↦ max t 0 ^ (n + 2)) =ᶠ[𝓝 x] fun t ↦ t ^ (n + 2) := by
      filter_upwards [lt_mem_nhds h] with t ht
      rw [max_eq_left ht.le]
    have hd := hasDerivAt_pow (n + 2) x
    rw [show n + 2 - 1 = n + 1 from rfl] at hd
    simpa only [max_eq_left h.le] using hd.congr_of_eventuallyEq he

/-- The truncated power $t \mapsto \max(t, 0)^{n+1}$ is a real function of class $C^n$. -/
theorem contDiff_max_zero_pow (n : ℕ) : ContDiff ℝ n (fun t : ℝ ↦ max t 0 ^ (n + 1)) := by
  induction n with
  | zero => exact contDiff_zero.2 (by fun_prop)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_max_zero_pow n x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t : ℝ ↦ max t 0 ^ (n + 1 + 1)) =
        fun x ↦ ((n + 2 : ℕ) : ℝ) * max x 0 ^ (n + 1) from
      funext fun x ↦ (hasDerivAt_max_zero_pow n x).deriv]
    exact contDiff_const.mul ih

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gluing along a hypersurface.** Let $s, L, Q : E \to \mathbb{R}$ be of class $C^n$ at
$x_0$. If near $x_0$ a function $f$ equals $L$ where $s \le 0$ and equals $L + s^{n+1} Q$ where
$s \ge 0$, then $f$ is of class $C^n$ at $x_0$. -/
theorem contDiffAt_of_eventually_eq_add_pow_mul {n : ℕ} {f L Q s : E → ℝ} {x₀ : E}
    (hs : ContDiffAt ℝ n s x₀) (hL : ContDiffAt ℝ n L x₀) (hQ : ContDiffAt ℝ n Q x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, s x ≤ 0 → f x = L x)
    (hge : ∀ᶠ x in 𝓝 x₀, 0 ≤ s x → f x = L x + s x ^ (n + 1) * Q x) :
    ContDiffAt ℝ n f x₀ := by
  have he : f =ᶠ[𝓝 x₀] fun x ↦ L x + max (s x) 0 ^ (n + 1) * Q x := by
    filter_upwards [hle, hge] with x h₁ h₂
    rcases le_total (s x) 0 with h | h
    · rw [h₁ h, max_eq_right h, zero_pow (Nat.succ_ne_zero n), zero_mul, add_zero]
    · rw [h₂ h, max_eq_left h]
  exact (hL.add ((((contDiff_max_zero_pow n).contDiffAt).comp x₀ hs).mul hQ)).congr_of_eventuallyEq
    he
