/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Set.Simplicial
import Numlib.Analysis.InnerProductSpace.PositiveCombination

/-!
# Uniform domination for positive operator mixtures
-/

open Filter InnerProductSpace Set Topology
open scoped BigOperators

namespace ContinuousLinearMap

private theorem exists_seq_normalized_mixture {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (A : ι → H →L[ℝ] H)
    (h : ¬ ∃ C > (0 : ℝ), ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∀ x,
      ‖fun i => w i • A i x‖ ≤ C * ‖∑ i, w i • A i x‖) :
    ∃ (w : ℕ → ι → ℝ) (x : ℕ → H),
      (∀ n, (∀ i, 0 ≤ w n i) ∧ ∑ i, w n i = 1) ∧
      (∀ n, ‖fun i => w n i • A i (x n)‖ = 1) ∧
      Tendsto (fun n => ∑ i, w n i • A i (x n)) atTop (𝓝 0) := by
  classical
  push Not at h
  have hn (n : ℕ) : ∃ (w : ι → ℝ) (x : H), ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ∧
      ‖fun i => w i • A i x‖ = 1 ∧ ‖∑ i, w i • A i x‖ ≤ 1 / (n + 1 : ℝ) := by
    let c : ℝ := n + 1
    have hc : 0 < c := by dsimp [c]; positivity
    obtain ⟨w, hw, x, hx⟩ := h c hc
    let t := ∑ i, w i
    let P := ‖fun i => w i • A i x‖
    have hP : 0 < P := (mul_nonneg hc.le (norm_nonneg _)).trans_lt hx
    have ht : 0 < t := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => hw _) ?_
      intro he
      have hwz (i : ι) : w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp he.symm i (Finset.mem_univ i)
      have hp0 : (fun i => w i • A i x) = 0 := by
        funext i
        simp [hwz]
      have hz : P = 0 := by simp [P, hp0]
      exact hP.ne' hz
    let v (i : ι) := w i / t
    let y := (t / P) • x
    have he (i : ι) : v i • A i y = P⁻¹ • (w i • A i x) := by
      dsimp only [v, y]
      rw [map_smul, smul_smul, smul_smul]
      congr 1
      field_simp
    have hePi : (fun i => v i • A i y) = P⁻¹ • (fun i => w i • A i x) := funext he
    have heSum : (∑ i, v i • A i y) = P⁻¹ • (∑ i, w i • A i x) := by
      simp only [he, Finset.smul_sum]
    refine ⟨v, y, ⟨fun i => div_nonneg (hw i) ht.le, ?_⟩, ?_, ?_⟩
    · simp only [v, ← Finset.sum_div]
      change t / t = 1
      exact div_self ht.ne'
    · rw [hePi, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP)]
      exact inv_mul_cancel₀ hP.ne'
    · rw [heSum, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP), ← div_eq_inv_mul]
      apply (div_le_iff₀ hP).mpr
      change ‖∑ i, w i • A i x‖ ≤ 1 / c * P
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hx.le)
  choose w x hprob hnorm hsum using hn
  exact ⟨w, x, hprob, hnorm, squeeze_zero_norm hsum tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- A scalar sequence tending to zero times an eventually bounded vector
sequence tends to zero. -/
theorem _root_.Filter.Tendsto.smul_zero_of_norm_eventually_le {H α : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : Filter α}
    {a : α → ℝ} {z : α → H} {M : ℝ}
    (ha : Tendsto a l (𝓝 0)) (hz : ∀ᶠ n in l, ‖z n‖ ≤ M) :
    Tendsto (fun n => a n • z n) l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n => ‖a n‖ * M) ?_ ?_
  · filter_upwards [hz] with n hn
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  · simpa only [norm_zero, zero_mul] using ha.norm.mul_const M

universe u v

private theorem weighted_apply_bound_induction (m : ℕ) :
    ∀ (H : Type u) (ι : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [FiniteDimensional ℝ H] [Fintype ι], Fintype.card ι = m →
      ∀ (A : ι → H →L[ℝ] H), (∀ i, (A i).IsPositive) →
      ∃ C > (0 : ℝ), ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∀ x,
        ‖fun i => w i • A i x‖ ≤ C * ‖∑ i, w i • A i x‖ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    classical
    intro H ι _ _ _ _ hcard A hA
    by_contra hno
    obtain ⟨w₀, x₀, hw₀, hn₀, hv₀⟩ := exists_seq_normalized_mixture A hno
    obtain ⟨wlim, hprob, φ, hφ, hwlim⟩ :=
      (ConvexAnalysis.isCompact_stdSimplexSet ι).isSeqCompact hw₀
    let w := w₀ ∘ φ
    let x := x₀ ∘ φ
    have hw (n : ℕ) : ∀ i, 0 ≤ w n i := (hw₀ (φ n)).1
    have hn (n : ℕ) : ‖fun i => w n i • A i (x n)‖ = 1 := hn₀ (φ n)
    have hv : Tendsto (fun n => ∑ i, w n i • A i (x n)) atTop (𝓝 0) :=
      hv₀.comp hφ.tendsto_atTop
    let I := {i : ι // 0 < wlim i}
    let J := {i : ι // ¬ 0 < wlim i}
    have hsome : ∃ i, 0 < wlim i := by
      by_contra! h
      have hz (i : ι) : wlim i = 0 := le_antisymm (h i) (hprob.1 i)
      have he := hprob.2
      simp only [hz, Finset.sum_const_zero, zero_ne_one] at he
    obtain ⟨i₀, hi₀⟩ := hsome
    let : Nonempty I := ⟨⟨i₀, hi₀⟩⟩
    have hcardJ : Fintype.card J < m :=
      hcard ▸ Fintype.card_subtype_lt (not_not.mpr hi₀)
    let t := Finset.univ.inf' (Finset.univ_nonempty (α := I)) fun i => wlim i.1
    let η := t / 2
    have ht : 0 < t := by
      dsimp only [t]
      rw [Finset.lt_inf'_iff]
      exact fun i _ => i.2
    have hη : 0 < η := half_pos ht
    have hwI : ∀ᶠ n in atTop, ∀ i : I, η ≤ w n i.1 := by
      apply Filter.eventually_all.mpr
      intro i
      have hi : η < wlim i.1 := (half_lt_self ht).trans_le (Finset.inf'_le _ (Finset.mem_univ i))
      have hlim : Tendsto (fun n => w n i.1) atTop (𝓝 (wlim i.1)) :=
        tendsto_pi_nhds.mp hwlim i.1
      exact (hlim.eventually (lt_mem_nhds hi)).mono fun _ h => h.le
    have hwJ (j : J) : Tendsto (fun n => w n j.1) atTop (𝓝 0) := by
      have he : wlim j.1 = 0 := le_antisymm (le_of_not_gt j.2) (hprob.1 _)
      simpa only [he] using (tendsto_pi_nhds.mp hwlim j.1)
    have hnI : ∀ᶠ n in atTop, ‖fun i : I => A i.1 (x n)‖ ≤ η⁻¹ := by
      filter_upwards [hwI] with n hpos
      apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hη.le)).mpr
      intro i
      have hb := norm_le_pi_norm (fun k => w n k • A k (x n)) i.1
      rw [hn n, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n _)] at hb
      rw [← one_div]
      exact (le_div_iff₀ hη).mpr (by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (hpos i) (norm_nonneg _)).trans hb)
    obtain ⟨M, hM, hR⟩ := exists_norm_le_of_same_apply_family (fun i : I => A i.1)
    choose y hyA hy using fun n => hR (x n)
    have hyB : ∀ᶠ n in atTop, ‖y n‖ ≤ M * η⁻¹ :=
      hnI.mono fun n hn' => (hy n).trans (mul_le_mul_of_nonneg_left hn' hM.le)
    let K : Submodule ℝ H := ⨅ i : I, (A i.1).ker
    have hKA (z : K) (i : I) : A i.1 (z : H) = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf (fun i : I => (A i.1).ker)).mp z.2 i)
    let z (n : ℕ) : K := ⟨x n - y n, by
      apply (Submodule.mem_iInf (fun i : I => (A i.1).ker)).mpr
      intro i
      exact LinearMap.mem_ker.mpr (by simp [hyA n i])⟩
    let P := K.orthogonalProjectionOnto
    have hPA (i : I) (u : H) : P (A i.1 u) = 0 := by
      apply K.orthogonalProjectionOnto_eq_zero_iff.mpr
      apply (K.mem_orthogonal' _).mpr
      intro d hd
      rw [(hA i.1).inner_left_eq_inner_right, hKA ⟨d, hd⟩ i, inner_zero_right]
    let B (j : J) := (_root_.compression (A j.1).toLinearMap K).toContinuousLinearMap
    have hB (j : J) : (B j).IsPositive := (hA j.1).compression K
    have hyJ (j : J) : Tendsto (fun n => w n j.1 • A j.1 (y n)) atTop (𝓝 0) :=
      (hwJ j).smul_zero_of_norm_eventually_le
        (hyB.mono fun n hy' => ((A j.1).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hy' (norm_nonneg _)))
    have hsplit (n : ℕ) :
        (∑ i : I, w n i.1 • A i.1 (x n)) + (∑ j : J, w n j.1 • A j.1 (x n)) =
          ∑ i, w n i • A i (x n) :=
      by simpa only [I, J] using
        Fintype.sum_subtype_add_sum_subtype (fun i => 0 < wlim i)
          (fun i => w n i • A i (x n))
    have hproj (n : ℕ) : P (∑ i, w n i • A i (x n)) =
        (∑ j : J, w n j.1 • B j (z n)) + (∑ j : J, P (w n j.1 • A j.1 (y n))) := by
      rw [← hsplit n, map_add, map_sum, Finset.sum_eq_zero (fun i _ => by simp [map_smul, hPA]),
        zero_add, map_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have he : B j (z n) = P (A j.1 (x n - y n)) := rfl
      rw [he, map_sub, map_sub, map_smul, map_smul, smul_sub, sub_add_cancel]
    have hprojlim : Tendsto (fun n => P (∑ i, w n i • A i (x n))) atTop (𝓝 0) := by
      change Tendsto (P ∘ fun n => ∑ i, w n i • A i (x n)) atTop (𝓝 (0 : K))
      rw [← P.map_zero]
      exact (P.continuous.tendsto 0).comp hv
    have hyProj (j : J) : Tendsto (fun n => P (w n j.1 • A j.1 (y n))) atTop (𝓝 0) := by
      change Tendsto (P ∘ fun n => w n j.1 • A j.1 (y n)) atTop (𝓝 (0 : K))
      rw [← P.map_zero]
      exact (P.continuous.tendsto 0).comp (hyJ j)
    have hypsum : Tendsto (fun n => ∑ j : J, P (w n j.1 • A j.1 (y n))) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hyProj j)
    have hBsum : Tendsto (fun n => ∑ j : J, w n j.1 • B j (z n)) atTop (𝓝 0) := by
      have h := hprojlim.sub hypsum
      rw [sub_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      rw [hproj n, add_sub_cancel_right]
    obtain ⟨C, hC, hC'⟩ := ih (Fintype.card J) hcardJ K J rfl B hB
    have hBz (j : J) : Tendsto (fun n => w n j.1 • B j (z n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => C * ‖∑ j : J, w n j.1 • B j (z n)‖)
        (fun n => ?_) (by simpa only [norm_zero, mul_zero] using hBsum.norm.const_mul C)
      exact (norm_le_pi_norm (fun j : J => w n j.1 • B j (z n)) j).trans
        (hC' (fun j => w n j.1) (fun j => hw n j.1) (z n))
    have hAz (j : J) : Tendsto (fun n => w n j.1 • A j.1 (z n : H)) atTop (𝓝 0) := by
      obtain ⟨L, hL, hL'⟩ := (hA j.1).exists_norm_apply_le_mul_norm_compression K
      refine squeeze_zero_norm (a := fun n => L * ‖w n j.1 • B j (z n)‖)
        (fun n => ?_) (by simpa only [norm_zero, mul_zero] using (hBz j).norm.const_mul L)
      rw [norm_smul, norm_smul, mul_left_comm L]
      exact mul_le_mul_of_nonneg_left (hL' (z n)) (norm_nonneg _)
    have hxJ (j : J) : Tendsto (fun n => w n j.1 • A j.1 (x n)) atTop (𝓝 0) := by
      have h := (hAz j).add (hyJ j)
      rw [add_zero] at h
      exact h.congr' (Eventually.of_forall (fun n => by simp [z, smul_sub, sub_add_cancel]))
    have hsumJ : Tendsto (fun n => ∑ j : J, w n j.1 • A j.1 (x n)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hxJ j)
    have hsumI : Tendsto (fun n => ∑ i : I, w n i.1 • A i.1 (x n)) atTop (𝓝 0) := by
      have h := hv.sub hsumJ
      rw [sub_zero] at h
      exact h.congr' (Eventually.of_forall (fun n => by rw [← hsplit n, add_sub_cancel_right]))
    obtain ⟨D, hD, hD'⟩ := exists_norm_sum_smul_lower_of_positive (fun i : I => A i.1)
      (fun i => hA i.1) hη
    have hxI (i : I) : Tendsto (fun n => A i.1 (x n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n => D⁻¹ * ‖∑ i : I, w n i.1 • A i.1 (x n)‖)
        ?_ (by simpa only [norm_zero, mul_zero] using hsumI.norm.const_mul D⁻¹)
      filter_upwards [hwI] with n hn'
      apply (norm_le_pi_norm (fun i : I => A i.1 (x n)) i).trans
      apply (le_inv_mul_iff₀ hD).mpr
      exact hD' (fun i : I => w n i.1) hn' (x n)
    have hzero : Tendsto (fun n => fun i => w n i • A i (x n)) atTop (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      by_cases hi : 0 < wlim i
      · simpa only [Pi.zero_apply, smul_zero] using
          (tendsto_pi_nhds.mp hwlim i).smul (hxI ⟨i, hi⟩)
      · exact hxJ ⟨i, hi⟩
    have hzero' : Tendsto (fun n => ‖fun i => w n i • A i (x n)‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hzero.norm
    have hone : Tendsto (fun n => ‖fun i => w n i • A i (x n)‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hn n).symm)
    exact zero_ne_one (tendsto_nhds_unique hzero' hone)

/-- For a fixed finite family of positive operators, the norm of the sum
of any nonnegative weighted images controls the supremum norm of the
individual weighted images, uniformly over all weights and inputs. -/
theorem exists_norm_weighted_apply_le_mul_norm_sum_of_positive {H : Type u} {ι : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype ι]
    (A : ι → H →L[ℝ] H) (hA : ∀ i, (A i).IsPositive) :
    ∃ C > (0 : ℝ), ∀ (w : ι → ℝ), (∀ i, 0 ≤ w i) → ∀ x,
      ‖fun i => w i • A i x‖ ≤ C * ‖∑ i, w i • A i x‖ :=
  weighted_apply_bound_induction (Fintype.card ι) H ι rfl A hA

/-- When a nonnegative combination of compressed positive operators tends to
zero, each original weighted image of the same subspace vector tends to zero. -/
theorem tendsto_weighted_apply_zero_of_compression_sum {H : Type*} {ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype ι]
    (A : ι → H →L[ℝ] H) (hA : ∀ i, (A i).IsPositive) (K : Submodule ℝ H)
    {w : ℕ → ι → ℝ} (hw : ∀ n i, 0 ≤ w n i) {z : ℕ → K}
    (h : Tendsto (fun n => ∑ i, w n i • _root_.compression (A i).toLinearMap K (z n)) atTop (𝓝 0))
    (i : ι) : Tendsto (fun n => w n i • A i (z n : H)) atTop (𝓝 0) := by
  let B (j : ι) := (_root_.compression (A j).toLinearMap K).toContinuousLinearMap
  obtain ⟨C, hC, hC'⟩ := exists_norm_weighted_apply_le_mul_norm_sum_of_positive B
    (fun j => (hA j).compression K)
  have hB : Tendsto (fun n => w n i • B i (z n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C * ‖∑ j, w n j • B j (z n)‖) (fun n => ?_) ?_
    · exact (norm_le_pi_norm (fun j => w n j • B j (z n)) i).trans (hC' (w n) (hw n) (z n))
    · have h' : Tendsto (fun n => ∑ j, w n j • B j (z n)) atTop (𝓝 0) := h
      simpa only [norm_zero, mul_zero] using h'.norm.const_mul C
  obtain ⟨D, _, hD⟩ := (hA i).exists_norm_apply_le_mul_norm_compression K
  refine squeeze_zero_norm (a := fun n => D * ‖w n i • B i (z n)‖) (fun n => ?_) ?_
  · rw [norm_smul, norm_smul, mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hD (z n)) (norm_nonneg _)
  · simpa only [norm_zero, mul_zero] using hB.norm.const_mul D

end ContinuousLinearMap
