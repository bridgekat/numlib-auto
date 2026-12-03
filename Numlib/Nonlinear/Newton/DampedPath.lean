/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.UniformApproximation
import Numlib.Optimization.LineSearch.Dini
import Numlib.Topology.MetricSpace.LinearRate
import Numlib.Nonlinear.Order

/-!
# The path Newton method on a model chart

The path is confined to the Newton chart. Its trial steps can be
described by the unique nearby solutions of the scaled model equation.
-/

open Filter LineSearch Metric Set Topology
open scoped NNReal

namespace Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G M : E → E} {A : E → Set (E → E)} {x d : E}
variable {ρ γ t : ℝ} {K : ℝ≥0}

/-- A damped trial satisfies the exact scaled model equation in the chart
and the residual decrease required by the line search. -/
def IsDampedChartTrial (G M : E → E) (ρ γ : ℝ) (x d : E) (t : ℝ) : Prop :=
  d ∈ ball 0 ρ ∧ M d = -(t • G x) ∧
    ‖G (x + d)‖ ≤ (1 - γ * t) * ‖G x‖

/-- The trial interval from the chart radius and inverse bound has an
endpoint at which both the residual and direction remain strictly inside
their respective chart neighborhoods when the residual is nonzero. -/
noncomputable def dampedChartCutoff (ρ : ℝ) (K : ℝ≥0) (b : E) : ℝ :=
  min (ρ / (2 * max 1 (K : ℝ) * ‖b‖)) 1

/-- A chart-based path Newton step uses the first acceptable dyadic trial
in the prescribed interval and leaves a zero fixed. -/
def IsDampedChartStep (G : E → E) (A : E → Set (E → E)) (ρ : ℝ) (K : ℝ≥0)
    (γ : ℝ) (x y : E) : Prop :=
  (G x = 0 → y = x) ∧ (G x ≠ 0 → ∃ M ∈ A x, ∃ i, ∃ d,
    (let τ := dampedChartCutoff ρ K (G x)
     IsLeast {j | ∃ v, IsDampedChartTrial G M ρ γ x v (dyadicStep j * τ)} i ∧
       IsDampedChartTrial G M ρ γ x d (dyadicStep i * τ)) ∧ y = x + d)

/-- A path Newton trajectory follows the chart step at every iterate. -/
def IsDampedChartRun (G : E → E) (A : E → Set (E → E)) (ρ : ℝ) (K : ℝ≥0)
    (γ : ℝ) (u : ℕ → E) : Prop :=
  ∀ k, IsDampedChartStep G A ρ K γ (u k) (u (k + 1))

/-- Sufficiently small scaled residuals give accepted Newton chart trials. -/
theorem exists_dampedChartTrial_of_small (hρ : 0 < ρ) (hchart : HasModelChart M ρ K)
    (hM : M 0 = 0) (hγ : γ ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hsmall : t * ‖G x‖ ≤ r / (2 * max 1 (K : ℝ)))
    (herror : ∀ d, ‖d‖ ≤ r →
      ‖G x + M d - G (x + d)‖ ≤ ((1 - γ) / max 1 (K : ℝ)) * ‖d‖) :
    ∃ d, IsDampedChartTrial G M ρ γ x d t := by
  let L := max 1 (K : ℝ)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hKL : (K : ℝ) ≤ L := le_max_right _ _
  have hq : ‖-(t • G x)‖ = t * ‖G x‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
  have hLq : L * ‖-(t • G x)‖ ≤ r / 2 := by
    rw [hq]
    have hrat := (le_div_iff₀ (mul_pos zero_lt_two hL)).mp hsmall
    linarith only [hrat]
  have hq' : ‖-(t • G x)‖ < ρ :=
    (le_mul_of_one_le_left (norm_nonneg _) hL1).trans_lt
      (hLq.trans_lt ((half_lt_self hr).trans_le hrρ))
  have hKq : (K : ℝ) * ‖-(t • G x)‖ < ρ :=
    (mul_le_mul_of_nonneg_right hKL (norm_nonneg _)).trans_lt
      (hLq.trans_lt ((half_lt_self hr).trans_le hrρ))
  obtain ⟨d, ⟨hd, hMd⟩, -⟩ := hchart.existsUnique_of_norm_lt hM hρ le_rfl hq' hKq
  have hd' : ‖d‖ ≤ L * (t * ‖G x‖) := by
    have hb := hchart.norm_sub_le hd (mem_ball_self hρ)
    rw [sub_zero, hM, sub_zero, hMd, hq] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hKL (mul_nonneg ht.1 (norm_nonneg _)))
  have hdr : ‖d‖ ≤ r :=
    (hd'.trans (by simpa only [hq] using hLq)).trans (half_lt_self hr).le
  have hcoef : 0 ≤ (1 - γ) / L := div_nonneg (sub_nonneg.mpr hγ.2.le) hL.le
  have he := (herror d hdr).trans (mul_le_mul_of_nonneg_left hd' hcoef)
  have hscale : (1 - γ) / L * (L * (t * ‖G x‖)) = (1 - γ) * (t * ‖G x‖) := by
    field_simp
  rw [hscale] at he
  have hg : ‖G x + M d‖ = (1 - t) * ‖G x‖ := by
    rw [hMd, show G x + -(t • G x) = (1 - t) • G x by rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  refine ⟨d, hd, hMd, ?_⟩
  calc
    ‖G (x + d)‖ = ‖(G x + M d) - (G x + M d - G (x + d))‖ := by
      congr 1
      abel
    _ ≤ ‖G x + M d‖ + ‖G x + M d - G (x + d)‖ := norm_sub_le _ _
    _ ≤ (1 - t) * ‖G x‖ + (1 - γ) * (t * ‖G x‖) := by rw [hg]; exact add_le_add le_rfl he
    _ = (1 - γ * t) * ‖G x‖ := by ring

omit [NormedSpace ℝ E] in
/-- With a nonzero residual, the cutoff is positive and at most one. -/
theorem dampedChartCutoff_mem_Ioc (hρ : 0 < ρ) {b : E} (hb : b ≠ 0) :
    dampedChartCutoff ρ K b ∈ Ioc (0 : ℝ) 1 :=
  ⟨lt_min (div_pos hρ (by have := norm_pos_iff.mpr hb; positivity)) one_pos, min_le_right _ _⟩

end Newton
