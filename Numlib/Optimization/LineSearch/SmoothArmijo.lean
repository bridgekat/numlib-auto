/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Numlib.Analysis.Calculus.FDeriv.PiecewiseSmooth
import Numlib.Analysis.Calculus.FDeriv.UniformNear
import Numlib.Optimization.LineSearch.Dini

/-!
# Smooth objectives in dyadic Armijo search
-/

open Bornology Filter Metric Optimization Set Topology

/-- A continuous function on a proper metric space is uniformly continuous
near any bounded set of centers. -/
theorem Continuous.uniformlyContinuousNearSet_of_isBounded
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S : Set X} (hf : Continuous f) (hS : IsBounded S) :
    UniformlyContinuousNearSet f S := by
  rcases S.eq_empty_or_nonempty with h | ⟨x₀, _⟩
  · subst S
    exact fun ε hε ↦ ⟨ε, hε, by simp⟩
  obtain ⟨R, hR⟩ := hS.subset_closedBall x₀
  have hu := (isCompact_closedBall x₀ (R + 1)).uniformContinuousOn_of_continuous hf.continuousOn
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.mp hu ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx y hy ↦ ?_⟩
  have hxR : dist x x₀ ≤ R := hR hx
  have hyR : y ∈ closedBall x₀ (R + 1) := by
    change dist y x₀ ≤ R + 1
    linarith [dist_triangle y x x₀, hy.trans (min_le_right _ _)]
  exact h y hyR x (mem_closedBall.mpr (by linarith)) (hy.trans (min_le_left _ _))

namespace LineSearch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x d : ℕ → E} {i κ : ℕ → ℕ} {γ : ℝ}

/-- Uniform continuity of the derivative near the subsequence and bounded
directions imply the smooth specialization of condition (LS). -/
theorem UniformlyContinuousNearSet.diniLineSearchCondition (hf : Differentiable ℝ f)
    (hU : UniformlyContinuousNearSet (fderiv ℝ f) (range (x ∘ κ)))
    (hD : IsBounded (range (d ∘ κ))) :
    DiniLineSearchCondition f (fun y v ↦ -fderiv ℝ f y v) x d κ := by
  intro t ht htlim
  obtain ⟨M, hM, hMD⟩ := hD.exists_pos_norm_le
  have hm (k : ℕ) : ‖d (κ k)‖ ≤ M := hMD _ (mem_range_self k)
  have hmvt (k : ℕ) :
      ∃ c ∈ Ioo 0 (t k),
        fderiv ℝ f (x (κ k) + c • d (κ k)) (d (κ k)) =
          (f (x (κ k) + t k • d (κ k)) - f (x (κ k))) / t k := by
    let g (s : ℝ) := f (x (κ k) + s • d (κ k))
    have hg (s : ℝ) : HasDerivAt g
        (fderiv ℝ f (x (κ k) + s • d (κ k)) (d (κ k))) s := by
      refine (hf _).hasFDerivAt.comp_hasDerivAt s ?_
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id s).smul_const (d (κ k))).const_add (x (κ k)))
    have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
    simpa only [g, zero_smul, add_zero, sub_zero] using
      exists_hasDerivAt_eq_slope g (fun s ↦ fderiv ℝ f (x (κ k) + s • d (κ k)) (d (κ k)))
        (ht k) hgc.continuousOn (fun s _ ↦ hg s)
  choose c hc hEq using hmvt
  let Q (k : ℕ) :=
    (f (x (κ k) + t k • d (κ k)) - f (x (κ k)) + t k * -fderiv ℝ f (x (κ k)) (d (κ k))) / t k
  have hq (k : ℕ) : Q k =
      (fderiv ℝ f (x (κ k) + c k • d (κ k)) - fderiv ℝ f (x (κ k))) (d (κ k)) := by
    rw [sub_apply, hEq]
    dsimp [Q]
    field_simp [(ht k).ne']
    ring
  have hQ : Tendsto Q atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hU (ε / (2 * M)) (div_pos hε (by positivity))
    have hsmall : Tendsto (fun k ↦ t k * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using htlim.mul_const M
    filter_upwards [hsmall.eventually (gt_mem_nhds hδ)] with k hk
    have hd : dist (x (κ k) + c k • d (κ k)) (x (κ k)) ≤ δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hc k).1]
      exact (mul_le_mul (hc k).2.le (hm k) (norm_nonneg _) (ht k).le).trans hk.le
    have hQk := h (x (κ k)) (mem_range_self k) _ hd
    rw [dist_eq_norm] at hQk ⊢
    rw [sub_zero, hq]
    refine lt_of_le_of_lt ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hQk (hm k) (norm_nonneg _) (by positivity))) ?_
    have heq : ε / (2 * M) * M = ε / 2 := by field_simp
    rw [heq]
    linarith
  have hQE : Tendsto (fun k ↦ (Q k : EReal)) atTop (𝓝 0) := by
    have hC : ContinuousAt (fun s : ℝ ↦ (s : EReal)) 0 := continuous_coe_real_ereal.continuousAt
    have h := hC.tendsto.comp hQ
    rw [EReal.coe_zero] at h
    exact h.congr fun _ ↦ rfl
  exact hQE.limsup_eq.le

/-- In a smooth dyadic Armijo run the directional slopes tend to zero on
every subsequence with bounded directions and uniformly continuous derivative
near its centers. -/
theorem tendsto_forcing_of_smoothArmijo (hf : Differentiable ℝ f)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hκ : StrictMono κ)
    (hdesc : ∀ k, fderiv ℝ f (x k) (d k) < 0)
    (hidx : ∀ k, IsDiniArmijoIndex f γ (-fderiv ℝ f (x k) (d k)) (x k) (d k) (i k))
    (hnext : ∀ k, x (k + 1) = x k + dyadicStep (i k) • d k)
    (hb : BddBelow (range (f ∘ (x ∘ κ))))
    (hU : UniformlyContinuousNearSet (fderiv ℝ f) (range (x ∘ κ)))
    (hD : IsBounded (range (d ∘ κ))) :
    Tendsto (fun k ↦ -fderiv ℝ f (x (κ k)) (d (κ k))) atTop (𝓝 0) := by
  let Ξ (y : E) := {v | fderiv ℝ f y v < 0}
  have h : DiniArmijoRun f univ Ξ (fun y v ↦ -fderiv ℝ f y v) γ x d i :=
    ⟨fun _ ↦ mem_univ _, fun k hstat ↦ ?_, hdesc, hidx, hnext⟩
  · exact h.tendsto_forcing_of_limsup hγ (fun k ↦ neg_pos.mpr (hdesc k)) hκ hb
      (UniformlyContinuousNearSet.diniLineSearchCondition hf hU hD)
  · have hn := hstat.2 (d k) (by rw [posTangentConeAt_univ]; trivial)
    rw [upperDiniDerivative_eq_of_hasRightLineDerivAt ((hf _).hasFDerivAt.hasRightLineDerivAt _)]
      at hn
    exact (hdesc k).not_ge (EReal.coe_nonneg.mp hn)

end LineSearch
