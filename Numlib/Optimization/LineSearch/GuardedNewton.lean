/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.SafeguardedArmijo

/-!
# Safeguarded Newton directions in a dyadic Armijo search
-/

open Bornology Filter InnerProductSpace Metric Set Topology

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {M : E → Set (E →L[ℝ] E)} {ρ p γ : ℝ}
  {x d : ℕ → E} {i κ : ℕ → ℕ} {y : E}

/-- The slope safeguard for a proposed Newton direction. -/
def satisfiesNewtonDescent (f : E → ℝ) (ρ p : ℝ) (y v : E) : Prop :=
  ρ * ‖v‖ ^ p ≤ -fderiv ℝ f y v

/-- An infinite Newton line search chooses a linear model and a solution of its
linearized equation. The gradient direction is used when the model equation
has no solution or the chosen direction fails the slope safeguard. -/
structure GuardedNewtonArmijoRun (f : E → ℝ) (M : E → Set (E →L[ℝ] E)) (ρ p γ : ℝ)
    (x d : ℕ → E) (i : ℕ → ℕ) : Prop where
  nonstationary : ∀ k, gradient f (x k) ≠ 0
  direction : ∀ k, ∃ H ∈ M (x k),
    ((¬ ∃ v, gradient f (x k) + H v = 0) ∧ d k = -gradient f (x k)) ∨
      (∃ v, gradient f (x k) + H v = 0 ∧
        ((satisfiesNewtonDescent f ρ p (x k) v ∧ d k = v) ∨
         (¬ satisfiesNewtonDescent f ρ p (x k) v ∧ d k = -gradient f (x k))))
  leastIndex : ∀ k, IsDiniArmijoIndex f γ (-fderiv ℝ f (x k) (d k)) (x k) (d k) (i k)
  next : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k

private theorem GuardedNewtonArmijoRun.direction_cases
    (h : GuardedNewtonArmijoRun f M ρ p γ x d i) (k : ℕ) :
    d k = -gradient f (x k) ∨
      ∃ H ∈ M (x k), gradient f (x k) + H (d k) = 0 ∧
        satisfiesNewtonDescent f ρ p (x k) (d k) := by
  obtain ⟨H, hH, ⟨_, he⟩ | ⟨v, hv, ⟨hs, he⟩ | ⟨_, he⟩⟩⟩ := h.direction k
  · exact Or.inl he
  · exact Or.inr ⟨H, hH, he.symm ▸ hv, he.symm ▸ hs⟩
  · exact Or.inl he

/-- Newton directions define a safeguarded Armijo run, since an accepted Newton
direction cannot be zero at a nonstationary point. -/
theorem GuardedNewtonArmijoRun.safeguarded
    (h : GuardedNewtonArmijoRun f M ρ p γ x d i) : SafeguardedArmijoRun f ρ p γ x d i := by
  refine ⟨h.nonstationary, fun k => ?_, h.leastIndex, h.next⟩
  rcases h.direction_cases k with hg | ⟨H, _, hv, hd⟩
  · exact Or.inl hg
  · refine Or.inr ⟨fun hz => h.nonstationary k ?_, hd⟩
    rwa [hz, map_zero, add_zero] at hv

private theorem continuous_gradient_of_contDiff_one (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

variable [FiniteDimensional ℝ E]

/-- On every convergent subsequence of a smooth safeguarded Newton run, the
directions tend to zero. -/
theorem GuardedNewtonArmijoRun.tendsto_direction_of_tendsto_subseq
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiff ℝ 1 f) (h : GuardedNewtonArmijoRun f M ρ p γ x d i)
    (hκ : StrictMono κ) (hy : Tendsto (x ∘ κ) atTop (𝓝 y)) :
    Tendsto (d ∘ κ) atTop (𝓝 0) :=
  h.safeguarded.tendsto_direction_of_tendsto_subseq hρ hp hγ hf hκ hy

/-- A subsequential limit is stationary if the models are bounded near the
subsequence. -/
theorem GuardedNewtonArmijoRun.gradient_eq_zero_of_tendsto_subseq
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiff ℝ 1 f) (h : GuardedNewtonArmijoRun f M ρ p γ x d i)
    (hκ : StrictMono κ) (hy : Tendsto (x ∘ κ) atTop (𝓝 y))
    {C : ℝ} (hC : ∀ᶠ k in atTop, ∀ H ∈ M (x (κ k)), ‖H‖ ≤ C) :
    gradient f y = 0 := by
  have hD := h.tendsto_direction_of_tendsto_subseq hρ hp hγ hf hκ hy
  have hG := (continuous_gradient_of_contDiff_one hf).continuousAt.tendsto.comp hy
  have hzero : Tendsto (fun k => gradient f (x (κ k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k => max 1 C * ‖d (κ k)‖) ?_ ?_
    · filter_upwards [hC] with k hk
      rcases h.direction_cases (κ k) with hg | ⟨H, hH, he, _⟩
      · have hn : ‖gradient f (x (κ k))‖ = ‖d (κ k)‖ := by rw [hg, norm_neg]
        rw [hn]
        exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
      · have he' : gradient f (x (κ k)) = -(H (d (κ k))) := by
          rw [← add_sub_cancel_right (gradient f (x (κ k))) (H (d (κ k))), he, zero_sub]
        rw [he', norm_neg]
        exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((hk H hH).trans (le_max_right _ _)) (norm_nonneg _))
    · simpa only [Function.comp_apply, norm_zero, mul_zero] using hD.norm.const_mul (max 1 C)
  exact tendsto_nhds_unique hG hzero

/-- An isolated subsequential limit attracts the whole sequence. Otherwise
there are arbitrarily late exits from a small ball, and the last iterates
before such exits have a subsequential limit on its boundary. -/
theorem GuardedNewtonArmijoRun.tendsto_of_isolated_subseqLimit
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiff ℝ 1 f) (h : GuardedNewtonArmijoRun f M ρ p γ x d i)
    (hκ : StrictMono κ) (hy : Tendsto (x ∘ κ) atTop (𝓝 y))
    (hIso : ∃ r > 0, ∀ z, dist z y < r →
      (∃ η : ℕ → ℕ, StrictMono η ∧ Tendsto (x ∘ η) atTop (𝓝 z)) → z = y) :
    Tendsto x atTop (𝓝 y) :=
  h.safeguarded.tendsto_of_isolated_subseqLimit hρ hp hγ hf hκ hy hIso

end LineSearch
