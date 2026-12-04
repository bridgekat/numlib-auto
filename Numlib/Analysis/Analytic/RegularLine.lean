/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Order

/-!
# Regular lines of a nonzero real analytic germ
-/

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If every restriction of an analytic germ to a line through its center is locally zero,
then the original germ is locally zero. -/
theorem AnalyticAt.eventuallyEq_zero_of_lines {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x)
    (h : ∀ v : E, (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] 0) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨p, hp⟩ := hf
  have hTranslate : HasFPowerSeriesAt (fun y : E => f (x + y)) p 0 := by
    obtain ⟨r, hr⟩ := hp
    refine ⟨r, hr.r_le, hr.r_pos, ?_⟩
    intro y hy
    exact (zero_add y).symm ▸ hr.hasSum hy
  have hDiag (v : E) (n : ℕ) : p n (fun _ => v) = 0 := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hAt : HasFPowerSeriesAt (fun y : E => f (x + y)) p (L (0 : ℝ)) := by
      simpa only [map_zero] using hTranslate
    have hpL := hAt.compContinuousLinearMap
    have hL : (fun y : E => f (x + y)) ∘ L =ᶠ[𝓝 (0 : ℝ)] 0 := h v
    have he := hpL.eq_zero_of_eventually hL
    have h1 := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q n (fun _ => 1)) he
    change ((p.compContinuousLinearMap L) n) (fun _ => 1) = (0 : ℝ) at h1
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply] at h1
    simpa [Function.comp_def, L] using h1
  filter_upwards [hp.eventually_hasSum_sub] with y hy
  change f y = 0
  exact hy.unique (by simp only [hDiag]; exact hasSum_zero)

/-- A nonzero analytic germ has finite analytic order on some nonzero line. -/
theorem AnalyticAt.exists_line_analyticOrderAt_eq_nat {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (h : ¬ f =ᶠ[𝓝 x] 0) (hzero : f x = 0) :
    ∃ v : E, v ≠ 0 ∧ ∃ n : ℕ, analyticOrderAt (fun t : ℝ => f (x + t • v)) 0 = n := by
  classical
  have hex : ∃ v : E, ¬ (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] 0 := by
    by_contra! hz
    exact h (hf.eventuallyEq_zero_of_lines hz)
  obtain ⟨v, hv⟩ := hex
  have hv' : v ≠ 0 := by
    rintro rfl
    exact hv (Filter.Eventually.of_forall (fun t => by simp [hzero]))
  have hfin : analyticOrderAt (fun t : ℝ => f (x + t • v)) 0 ≠ ⊤ := by
    intro ht
    exact hv (analyticOrderAt_eq_top.mp ht)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  exact ⟨v, hv', n, hn.symm⟩
