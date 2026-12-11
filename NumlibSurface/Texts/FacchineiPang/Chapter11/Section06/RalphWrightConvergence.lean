/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section06.RalphWrightAlgorithm

/-!
# Convergence of corrected Ralph–Wright runs
-/

open Set Filter Bornology Metric Complementarity Complementarity.InteriorPoint
open scoped Topology

namespace FacchineiPang.Chapter11

variable {ι Z : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "V" => EuclideanSpace ℝ ι
local notation "W" => WithLp 2 (V × Z)
local notation "P" => V × V × Z
local notation "D" => domain ι Z

omit [FiniteDimensional ℝ Z] in
private theorem ralphWright_average_nonincreasing {s : RalphWrightParameters} {H : P → W}
    {p q : P} {t u : ℕ} (hp : InCentralNeighborhood H (s.centrality t) (s.residualFactor t) p)
    (h : ralphWrightStep s H p q t u) :
    averageComplementarity q ≤ averageComplementarity p := by
  obtain ⟨d, τ, _, _, h | h⟩ := h
  · rw [h.2.1]
    exact h.1.trans (mul_le_of_le_one_left (averageComplementarity_pos hp.1).le s.γfast_range.2.le)
  · obtain ⟨_, _, v, j, _, hj, rfl⟩ := h
    have hdec := hj.1.2
    change averageComplementarity (p + (s.ρ ^ j) • v) ≤
      (1 - s.ρ ^ j * s.γsafe * (1 - s.σsafe)) * averageComplementarity p at hdec
    apply hdec.trans
    refine mul_le_of_le_one_left (averageComplementarity_pos hp.1).le (sub_le_self _ ?_)
    exact mul_nonneg (mul_nonneg (pow_nonneg s.ρ_range.1.le _) s.γsafe_range.1.le)
      (sub_nonneg.mpr (s.σsafe_range.2.le.trans (by norm_num)))

set_option maxHeartbeats 1050000 in
-- Pass the central inequalities and uniform accepted-step decrease to a subsequence.
/-- Theorem 11.6.4 of [facchinei2003finite] for the corrected
Ralph–Wright run. Every accumulation point solves the mixed
complementarity problem, and bounded initial levels bound the iterates. -/
theorem theorem_11_6_4 {s : RalphWrightParameters} {H : P → W}
    (hH : ContinuousOn H D) (hHd : ContDiffOn ℝ 1 H (interior D))
    (hP : ∀ p, InCentralNeighborhood H s.δmin s.residualMaximum p →
      IsMixedPZero (firstBlock (fderiv ℝ H p).toLinearMap)
        (secondBlock (fderiv ℝ H p).toLinearMap) (freeBlock (fderiv ℝ H p).toLinearMap))
    {p : ℕ → P} (hAlg : algorithm_11_6_3 s H p) :
    (∀ q : P, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (p ∘ φ) atTop (𝓝 q) →
      q ∈ D ∧ coordProduct q.1 q.2.1 = 0 ∧ H q = 0) ∧
    (IsBounded {q : P | InCentralNeighborhood H s.δmin s.residualMaximum q ∧
        (∑ j, q.1 j * q.2.1 j) ≤ ∑ j, (p 0).1 j * (p 0).2.1 j} → IsBounded (range p)) := by
  obtain ⟨t, _, hstep, hcentral⟩ := algorithm_11_6_3_inCentralNeighborhood hAlg
  let μ (k : ℕ) := averageComplementarity (p k)
  have hμ₀ (k : ℕ) : 0 < μ k := averageComplementarity_pos (hcentral k).1
  have hanti : Antitone μ :=
    antitone_nat_of_succ_le (fun k => ralphWright_average_nonincreasing (hcentral k) (hstep k))
  have hΩ (k : ℕ) : InCentralNeighborhood H s.δmin s.residualMaximum (p k) :=
    ⟨(hcentral k).1, fun j => (mul_le_mul_of_nonneg_right (s.centrality_bounds _).1
      (hμ₀ k).le).trans ((hcentral k).2.1 j),
      (hcentral k).2.2.trans (mul_le_mul_of_nonneg_right (s.residualFactor_bounds _).2 (hμ₀ k).le)⟩
  refine ⟨?_, ?_⟩
  · intro q φ hφ hlim
    have hD : q ∈ D := isClosed_domain.mem_of_tendsto hlim
      (Eventually.of_forall (fun k => interior_subset (hcentral (φ k)).1))
    have hμq : Tendsto (fun k => μ (φ k)) atTop (𝓝 (averageComplementarity q)) :=
      (continuous_averageComplementarity.tendsto q).comp hlim
    have hHq : Tendsto (fun k => H (p (φ k))) atTop (𝓝 (H q)) :=
      (show Tendsto H (𝓝[D] q) (𝓝 (H q)) from hH q hD).comp (tendsto_nhdsWithin_iff.mpr
        ⟨hlim, Eventually.of_forall (fun k => interior_subset (hcentral (φ k)).1)⟩)
    have hR : ‖H q‖ ≤ s.residualMaximum * averageComplementarity q :=
      le_of_tendsto_of_tendsto' hHq.norm (hμq.const_mul _) (fun k => (hΩ (φ k)).2.2)
    have hC (j : ι) : s.δmin * averageComplementarity q ≤ q.1 j * q.2.1 j := by
      have hcoord : Continuous (fun p : P => p.1 j * p.2.1 j) := by fun_prop
      exact le_of_tendsto_of_tendsto' (hμq.const_mul _) ((hcoord.tendsto q).comp hlim)
        (fun k => (hΩ (φ k)).2.1 j)
    have hμzero : averageComplementarity q = 0 := by
      by_contra hne
      have hpos : 0 < averageComplementarity q :=
        (ge_of_tendsto' hμq fun k => (hμ₀ (φ k)).le).lt_of_ne (Ne.symm hne)
      have hqI : q ∈ interior D := by
        apply (interiorMap_mem_interior_target_iff (H := H) hD).mp
        apply mem_interior_target_iff.mpr
        exact fun j => (mul_pos s.δmin_pos hpos).trans_le (hC j)
      have hqΩ : InCentralNeighborhood H s.δmin s.residualMaximum q := ⟨hqI, hC, hR⟩
      have hqHd := (hHd.contDiffAt (isOpen_interior.mem_nhds hqI)).differentiableAt_one
      obtain ⟨A, hA⟩ := exists_equiv_fderiv_interiorMap_of_mixedPZero hqI hqHd (hP _ hqΩ)
      have hs : s.σsafe ∈ Ioo (0 : ℝ) 1 :=
        ⟨s.σsafe_range.1, s.σsafe_range.2.trans (by norm_num)⟩
      obtain ⟨N, hNo, hqN, b, hb, htest⟩ := lemma_11_6_1_of_uniform_margins
        hHd hqI A hA hs s.γsafe_range (s.δmax_lt_half.trans (by norm_num)) s.ηmin_pos
      have hρ : Tendsto (fun j : ℕ => s.ρ ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (by simpa only [Real.norm_eq_abs, abs_of_pos s.ρ_range.1] using s.ρ_range.2)
      obtain ⟨j₀, hj₀⟩ := (hρ.eventually (ge_mem_nhds hb.1)).exists
      let c := min (1 - s.γfast) (s.ρ ^ j₀ * s.γsafe * (1 - s.σsafe))
      have hc : 0 < c := lt_min (sub_pos.mpr s.γfast_range.2)
        (mul_pos (mul_pos (pow_pos s.ρ_range.1 _) s.γsafe_range.1) (sub_pos.mpr hs.2))
      have hdecrease : ∀ᶠ k in atTop, μ (φ k + 1) ≤ (1 - c) * μ (φ k) := by
        filter_upwards [hlim.eventually (hNo.mem_nhds hqN)] with k hk
        obtain ⟨d, τ, _, _, h | h⟩ := hstep (φ k)
        · rw [show μ (φ k + 1) = averageComplementarity (p (φ k + 1)) from rfl, h.2.1]
          have hγ : s.γfast ≤ 1 - c := by
            have hc' : c ≤ 1 - s.γfast := min_le_left _ _
            linarith only [hc']
          exact h.1.trans (mul_le_mul_of_nonneg_right hγ (hμ₀ (φ k)).le)
        · obtain ⟨_, _, v, j, hv, hj, he⟩ := h
          have hj' : ralphWrightSafeAccepts s H (p (φ k)) v (t (φ k)) j₀ :=
            htest (p (φ k)) hk (s.δmin_pos.le.trans (s.centrality_bounds _).1)
              (s.centrality_bounds _).2 (s.residualFactor_bounds _).1 (hcentral (φ k)) v hv
              _ ⟨pow_nonneg s.ρ_range.1.le _, hj₀⟩
          have hle : j ≤ j₀ := hj.2 hj'
          have hτρ : s.ρ ^ j₀ ≤ s.ρ ^ j :=
            pow_le_pow_of_le_one s.ρ_range.1.le s.ρ_range.2.le hle
          have hmul := mul_le_mul_of_nonneg_right hτρ s.γsafe_range.1.le
          have hcoef : c ≤ s.ρ ^ j * s.γsafe * (1 - s.σsafe) :=
            (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hmul (sub_nonneg.mpr hs.2.le))
          have hdec := hj.1.2
          change averageComplementarity (p (φ k) + (s.ρ ^ j) • v) ≤
            (1 - s.ρ ^ j * s.γsafe * (1 - s.σsafe)) * μ (φ k) at hdec
          change averageComplementarity (p (φ k + 1)) ≤ _
          rw [he]
          exact hdec.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hcoef _) (hμ₀ (φ k)).le)
      have hd₀ : Tendsto μ atTop (𝓝 (⨅ k, μ k)) :=
        tendsto_atTop_ciInf hanti ⟨0, fun x hx => by
          obtain ⟨k, hk⟩ := hx
          rw [← hk]
          exact (hμ₀ k).le⟩
      have heq : (⨅ k, μ k) = averageComplementarity q :=
        tendsto_nhds_unique (hd₀.comp hφ.tendsto_atTop) hμq
      have hshift : Tendsto (fun k => μ (φ k + 1)) atTop (𝓝 (averageComplementarity q)) := by
        rw [← heq]
        exact hd₀.comp (tendsto_atTop_mono (fun k => Nat.le_succ (φ k)) hφ.tendsto_atTop)
      have hbad := le_of_tendsto_of_tendsto hshift (hμq.const_mul (1 - c)) hdecrease
      have hmarg := mul_pos hc hpos
      nlinarith only [hbad, hmarg]
    refine ⟨hD, ?_, norm_le_zero_iff.mp (by simpa only [hμzero, mul_zero] using hR)⟩
    have hsum : ∑ i, q.1 i * q.2.1 i = 0 := by
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact (div_eq_zero_iff.mp hμzero).resolve_right hcard
    have hn (i : ι) : 0 ≤ q.1 i * q.2.1 i := mul_nonneg (hD.1 i) (hD.2.1 i)
    ext i
    exact le_antisymm ((Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans_eq hsum)
      (hn i)
  · intro hb
    apply hb.subset
    rintro _ ⟨k, rfl⟩
    refine ⟨hΩ k, ?_⟩
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp
      (hanti (Nat.zero_le k))

end FacchineiPang.Chapter11
