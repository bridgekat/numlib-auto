/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Topology
import Numlib.Analysis.Analytic.RegularLine

/-!
# Simultaneously regular lines for finite families of analytic germs
-/

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of two nonzero real analytic germs is a nonzero germ. -/
theorem AnalyticAt.mul_not_eventuallyEq_zero {f g : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hf0 : ¬ f =ᶠ[𝓝 x] 0) (hg0 : ¬ g =ᶠ[𝓝 x] 0) :
    ¬ (f * g) =ᶠ[𝓝 x] 0 := by
  intro he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and he)
  have hgn : AnalyticOnNhd ℝ g (ball x r) := fun z hz => (hball hz).1
  have hfan : ∀ᶠ z in 𝓝 x, AnalyticAt ℝ f z := hf.eventually_analyticAt
  have hball' : ∃ s > 0, ball x s ⊆ ball x r ∧ AnalyticOnNhd ℝ f (ball x s) := by
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (hfan.and (ball_mem_nhds x hr))
    exact ⟨s, hs, fun z hz => (hsub hz).2, fun z hz => (hsub hz).1⟩
  obtain ⟨s, hs, hsub, hfa⟩ := hball'
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ ball x s, f y ≠ 0 := by
    by_contra! hz
    exact hf0 (Filter.Eventually.mono (ball_mem_nhds x hs) hz)
  have hgy : g =ᶠ[𝓝 y] 0 := by
    filter_upwards [(hfa y hy).continuousAt.eventually_ne hy0,
      isOpen_ball.mem_nhds (hsub hy)] with z hz hzball
    exact (mul_eq_zero.mp ((hball hzball).2)).resolve_left hz
  have hgz := hgn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected (hsub hy) hgy
  exact hg0 (Filter.Eventually.mono (ball_mem_nhds x hr) hgz)

private theorem analyticAt_finset_prod_nonzero {ι : Type*} {f : ι → E → ℝ}
    {x : E} {s : Finset ι} (ha : ∀ i ∈ s, AnalyticAt ℝ (f i) x)
    (h₀ : ∀ i ∈ s, ¬ f i =ᶠ[𝓝 x] 0) :
    AnalyticAt ℝ (∏ i ∈ s, f i) x ∧ ¬ (∏ i ∈ s, f i) =ᶠ[𝓝 x] 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨analyticAt_const, fun h => one_ne_zero (h.eq_of_nhds : (1 : ℝ) = 0)⟩
  | insert i s hi ih =>
    have hRest := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => h₀ j (Finset.mem_insert_of_mem hj))
    have hia := ha i (Finset.mem_insert_self i s)
    have hi₀ := h₀ i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi]
    exact ⟨hia.mul hRest.1, hia.mul_not_eventuallyEq_zero hRest.1 hi₀ hRest.2⟩

/-- A finite family of nonzero analytic germs has a common nonzero line
on which every germ restricts to one of finite analytic order. -/
theorem AnalyticAt.exists_line_finite_orders [Nontrivial E] {ι : Type*} {f : ι → E → ℝ}
    {x : E} {s : Finset ι} (ha : ∀ i ∈ s, AnalyticAt ℝ (f i) x)
    (h₀ : ∀ i ∈ s, ¬ f i =ᶠ[𝓝 x] 0) :
    ∃ v : E, v ≠ 0 ∧ ∀ i ∈ s, analyticOrderAt (fun t : ℝ => f i (x + t • v)) 0 ≠ ⊤ := by
  let G : E → ℝ := ∏ i ∈ s, f i
  obtain ⟨hGa, hG0⟩ := analyticAt_finset_prod_nonzero ha h₀
  have hline : ∃ v : E, v ≠ 0 ∧ ¬ (fun t : ℝ => G (x + t • v)) =ᶠ[𝓝 0] 0 := by
    by_cases he : G x = 0
    · obtain ⟨v, hv, d, hd⟩ := hGa.exists_line_analyticOrderAt_eq_nat hG0 he
      exact ⟨v, hv, fun h => ENat.top_ne_natCast d ((analyticOrderAt_eq_top.mpr h).symm.trans hd)⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact ⟨v, hv, fun h => he (by simpa using h.eq_of_nhds)⟩
  obtain ⟨v, hv, hne⟩ := hline
  refine ⟨v, hv, fun i hi htop => hne ?_⟩
  filter_upwards [analyticOrderAt_eq_top.mp htop] with t ht
  change G (x + t • v) = 0
  simp only [G, Finset.prod_apply]
  exact Finset.prod_eq_zero hi ht
