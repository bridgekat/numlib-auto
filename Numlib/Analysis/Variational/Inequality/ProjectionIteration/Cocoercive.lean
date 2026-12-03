/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Topology.MetricSpace.Fejer

/-!
# Iteration with cocoercive correction fields
-/

open Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F : E → E} {ρ : ℝ}

/-- A positive cocoercivity modulus gives a Lipschitz bound with the
reciprocal modulus. -/
theorem IsCocoerciveOnWith.norm_sub_le_div_mul_norm_sub
    (hF : IsCocoerciveOnWith F K ρ) (hρ : 0 < ρ) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) :
    ‖F x - F y‖ ≤ (1 / ρ) * ‖x - y‖ := by
  by_cases he : F x = F y
  · rw [he, sub_self, norm_zero]
    positivity
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hi := (hF hx hy).trans (real_inner_le_norm (F x - F y) (x - y))
  have hp : ρ * ‖F x - F y‖ ≤ ‖x - y‖ :=
    (mul_le_mul_iff_of_pos_left hpos).mp (by nlinarith only [hi])
  rw [one_div_mul_eq_div, le_div_iff₀ hρ, mul_comm]
  exact hp

/-- A uniformly cocoercive sequence of correction fields gives a convergent
iteration when the fields have a common nonempty zero set and their norms
at each point outside the set are bounded below by a positive constant. -/
theorem exists_tendsto_mem_of_cocoerciveIteration [FiniteDimensional ℝ E]
    {S : Set E} (hK : IsClosed K) (hSK : S ⊆ K) (hne : S.Nonempty)
    {G : ℕ → E → E} (hρ : 1 / 2 < ρ) (hG : ∀ k, IsCocoerciveOnWith (G k) K ρ)
    (hzero : ∀ k, ∀ a ∈ S, G k a = 0)
    (hgap : ∀ a ∈ K, a ∉ S → ∃ b > (0 : ℝ), ∀ k, b ≤ ‖G k a‖)
    {x : ℕ → E} (hx : ∀ k, x k ∈ K) (hstep : ∀ k, x (k + 1) = x k - G k (x k)) :
    ∃ a ∈ S, Tendsto x atTop (𝓝 a) := by
  let b := 2 * ρ - 1
  have hb : 0 < b := by dsimp only [b]; linarith only [hρ]
  have hρ0 : 0 < ρ := by linarith only [hρ]
  have hdescent (a : E) (ha : a ∈ S) (k : ℕ) :
      ‖x (k + 1) - a‖ ^ 2 ≤ ‖x k - a‖ ^ 2 - b * ‖G k (x k)‖ ^ 2 := by
    have hmono := hG k (hx k) (hSK ha)
    rw [hzero k a ha, sub_zero] at hmono
    rw [hstep, show x k - G k (x k) - a = (x k - a) - G k (x k) by abel,
      norm_sub_sq_real, real_inner_comm]
    dsimp only [b]
    linarith only [hmono]
  have hFejer (a : E) (ha : a ∈ S) : Antitone (fun k => dist (x k) a) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hdescent a ha k).trans (sub_le_self _ (mul_nonneg hb.le (sq_nonneg _))))
  obtain ⟨a, ha⟩ := hne
  let D (k : ℕ) := ‖x k - a‖ ^ 2
  have hDb : BddBelow (range D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact sq_nonneg _
  have hres := tendsto_zero_of_le_sub_sq hb hDb
    (fun k => norm_nonneg (G k (x k))) (hdescent a ha)
  refine tendsto_mem_of_dist_antitone_of_subseq_mem ⟨a, ha⟩ hFejer ?_
  intro p φ hφ hp
  have hpK : p ∈ K := hK.mem_of_tendsto hp (Eventually.of_forall fun k => hx (φ k))
  by_contra hpS
  obtain ⟨gap, hgap0, hgap⟩ := hgap p hpK hpS
  have hnorm : Tendsto (fun k => ‖x (φ k) - p‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hp
  have hupper : Tendsto (fun k => ‖G (φ k) (x (φ k))‖ + (1 / ρ) * ‖x (φ k) - p‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using (hres.comp hφ.tendsto_atTop).add
      (hnorm.const_mul (1 / ρ))
  have hbound (k : ℕ) : gap ≤ ‖G (φ k) (x (φ k))‖ + (1 / ρ) * ‖x (φ k) - p‖ := by
    calc
      gap ≤ ‖G (φ k) p‖ := hgap (φ k)
      _ ≤ ‖G (φ k) (x (φ k))‖ + ‖G (φ k) (x (φ k)) - G (φ k) p‖ := by
        rw [norm_sub_rev]
        exact norm_le_norm_add_norm_sub' _ _
      _ ≤ _ := add_le_add le_rfl
        ((hG (φ k)).norm_sub_le_div_mul_norm_sub hρ0 (hx (φ k)) hpK)
  exact hgap0.not_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds hupper (Eventually.of_forall hbound))
