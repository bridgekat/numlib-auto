/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.IntermediateValue
import Numlib.Analysis.Analytic.PowerComparison

/-!
# Power comparison from a planar lower envelope
-/

open Metric Set Topology

variable {E : Type*} [TopologicalSpace E]

/-- The fiber minima of $|f|$ when the value of $|g|$ is fixed. -/
def powerComparisonLowerEnvelope (S : Set E) (f g : E → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ x ∈ S, |g x| = p.1 ∧ |f x| = p.2 ∧
    ∀ y ∈ S, |g y| = p.1 → p.2 ≤ |f y|}

variable [T2Space E] {S : Set E} {f g : E → ℝ}

/-- Each nonempty fiber in compact continuous data has an attained minimum. -/
theorem exists_mem_powerComparisonLowerEnvelope (hS : IsCompact S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) {x : E} (hx : x ∈ S) :
    ∃ v, (|g x|, v) ∈ powerComparisonLowerEnvelope S f g := by
  let F := S ∩ (fun y ↦ |g y|) ⁻¹' {|g x|}
  have hFc : IsClosed F := hg.abs.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton
  have hFS : F ⊆ S := inter_subset_left
  have hF : IsCompact F := hS.of_isClosed_subset hFc hFS
  obtain ⟨y, hy, hmin⟩ := hF.exists_isMinOn ⟨x, hx, mem_singleton _⟩ (hf.abs.mono hFS)
  exact ⟨|f y|, y, hy.1, hy.2, rfl, fun z hz hz' ↦ hmin ⟨hz, hz'⟩⟩

private theorem compact_power_comparison_of_small (hS : IsCompact S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (hz : ∀ x ∈ S, f x = 0 → g x = 0)
    {n : ℕ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hsmall : ∀ x ∈ S, |g x| < δ → c * |g x| ^ n ≤ |f x|) :
    ∃ ρ > (0 : ℝ), ∀ x ∈ S, ρ * |g x| ^ n ≤ |f x| := by
  let T := S ∩ (fun x ↦ |g x|) ⁻¹' Ici δ
  have hTS : T ⊆ S := inter_subset_left
  have hT : IsCompact T := hS.of_isClosed_subset
    (hg.abs.preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici) hTS
  have hpos (x : E) (hx : x ∈ T) : 0 < |f x| := by
    refine abs_pos.mpr fun h ↦ ?_
    have hg0 := hz x hx.1 h
    have hle : δ ≤ |g x| := hx.2
    rw [hg0, abs_zero] at hle
    exact hδ.not_ge hle
  have hmin : ∃ m > (0 : ℝ), ∀ x ∈ T, m ≤ |f x| := by
    rcases T.eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, fun _ hx ↦ (he ▸ hx).elim⟩
    · obtain ⟨x, hx, hm⟩ := hT.exists_isMinOn hn (hf.abs.mono hTS)
      exact ⟨|f x|, hpos x hx, fun y hy ↦ hm hy⟩
  obtain ⟨m, hm, hmin⟩ := hmin
  obtain ⟨B, hB⟩ := (hS.image_of_continuousOn (hg.abs.pow n)).bddAbove
  let M := max 1 B
  have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
  refine ⟨min c (m / M), lt_min hc (div_pos hm hM), fun x hx ↦ ?_⟩
  by_cases h : |g x| < δ
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (abs_nonneg _) _)).trans
      (hsmall x hx h)
  · have hgM : |g x| ^ n ≤ M :=
      (hB (mem_image_of_mem (fun x ↦ |g x| ^ n) hx)).trans (le_max_right _ _)
    calc
      _ ≤ (m / M) * |g x| ^ n :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (abs_nonneg _) _)
      _ ≤ (m / M) * M := mul_le_mul_of_nonneg_left hgM (div_nonneg hm.le hM.le)
      _ = m := div_mul_cancel₀ _ hM.ne'
      _ ≤ |f x| := hmin x ⟨hx, le_of_not_gt h⟩

/-- Compact power comparison follows from a single analytic arc in the
positive planar lower envelope if it accumulates at the origin. The first
coordinate of the arc fills a whole interval of small magnitudes. -/
theorem exists_compact_power_comparison_of_lowerEnvelope_analyticCurve
    (hS : IsCompact S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hz : ∀ x ∈ S, f x = 0 → g x = 0)
    (hcurve : (0, 0) ∈ closure {p : ℝ × ℝ | p ∈ powerComparisonLowerEnvelope S f g ∧ 0 < p.1} →
      ∃ ε > (0 : ℝ), ∃ σ τ : ℝ → ℝ,
        AnalyticOnNhd ℝ σ (Icc 0 ε) ∧ AnalyticOnNhd ℝ τ (Icc 0 ε) ∧ σ 0 = 0 ∧ τ 0 = 0 ∧
        ∀ t ∈ Ioc 0 ε, (σ t, τ t) ∈ powerComparisonLowerEnvelope S f g ∧ 0 < σ t) :
    ∃ ρ > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, ρ * |g x| ^ n ≤ |f x| := by
  let A := {p : ℝ × ℝ | p ∈ powerComparisonLowerEnvelope S f g ∧ 0 < p.1}
  by_cases hcl : (0, 0) ∈ closure A
  · obtain ⟨ε, hε, σ, τ, hσ, hτ, hσ₀, hτ₀, hArc⟩ := hcurve hcl
    have hzero (t : ℝ) (ht : t ∈ Icc 0 ε) : τ t = 0 → σ t = 0 := by
      intro htzero
      rcases ht.1.eq_or_lt with ht₀ | htpos
      · rwa [← ht₀]
      · obtain ⟨⟨y, hy, hσy, hτy, -⟩, hsp⟩ := hArc t ⟨htpos, ht.2⟩
        have hfy : f y = 0 := abs_eq_zero.mp (hτy.trans htzero)
        rw [hz y hy hfy, abs_zero] at hσy
        exact hσy.symm
    obtain ⟨c, hc, n, hn, hcomp⟩ :=
      exists_compact_power_comparison_of_analyticOnNhd_real isCompact_Icc hτ hσ hzero
    have hδε : 0 < σ ε := (hArc ε ⟨hε, le_rfl⟩).2
    have hsmall (x : E) (hx : x ∈ S) (h : |g x| < σ ε) : c * |g x| ^ n ≤ |f x| := by
      by_cases hx0 : |g x| = 0
      · simp only [hx0, zero_pow hn.ne', mul_zero, abs_nonneg]
      · have hxpos : 0 < |g x| := lt_of_le_of_ne (abs_nonneg _) (fun he ↦ hx0 he.symm)
        have hxI : |g x| ∈ Icc (σ 0) (σ ε) := ⟨by rw [hσ₀]; exact hxpos.le, h.le⟩
        obtain ⟨t, ht, hσt⟩ :=
          (intermediate_value_Icc hε.le hσ.continuousOn) hxI
        have htpos : 0 < t := lt_of_le_of_ne ht.1 (fun he ↦ hx0 (by
          rw [← hσt, ← he, hσ₀]))
        obtain ⟨⟨y, hy, hgy, hfy, hmin⟩, hst⟩ := hArc t ⟨htpos, ht.2⟩
        have hc' := hcomp t ht
        change |f y| = τ t at hfy
        rw [abs_of_pos hst, hσt, ← hfy, abs_abs] at hc'
        exact hc'.trans (by rw [hfy]; exact hmin x hx hσt.symm)
    obtain ⟨ρ, hρ, hh⟩ := compact_power_comparison_of_small hS hf hg hz hc hδε hsmall
    exact ⟨ρ, hρ, n, hn, hh⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (isClosed_closure.isOpen_compl.mem_nhds hcl)
    have hsmall (x : E) (hx : x ∈ S) (h : |g x| < δ) : |g x| ≤ |f x| := by
      by_cases hzero : |g x| = 0
      · exact hzero.symm ▸ abs_nonneg _
      · obtain ⟨v, hv⟩ := exists_mem_powerComparisonLowerEnvelope hS hf hg hx
        have hvA : (|g x|, v) ∈ A :=
          ⟨hv, lt_of_le_of_ne (abs_nonneg _) (fun he ↦ hzero he.symm)⟩
        obtain ⟨y, hy, hgy, hfy, hmin⟩ := hv
        change |f y| = v at hfy
        have hvnonneg : 0 ≤ v := by rw [← hfy]; exact abs_nonneg _
        have h₁ : δ ≤ v := by
          by_contra! hvδ
          have hvb : (|g x|, v) ∈ ball ((0, 0) : ℝ × ℝ) δ := by
            rw [mem_ball]
            change max (dist |g x| 0) (dist v 0) < δ
            rw [Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_abs, abs_of_nonneg hvnonneg]
            exact max_lt h hvδ
          exact hball hvb (subset_closure hvA)
        exact h.le.trans (h₁.trans (hmin x hx rfl))
    obtain ⟨ρ, hρ, hh⟩ := compact_power_comparison_of_small hS hf hg hz one_pos hδ
      (n := 1) (fun x hx h ↦ by simpa only [one_mul, pow_one] using hsmall x hx h)
    exact ⟨ρ, hρ, 1, Nat.one_pos, hh⟩
