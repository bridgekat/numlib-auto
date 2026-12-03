/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.ForwardBackward
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Proximal
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Strong
import Numlib.Topology.MetricSpace.LinearRate

/-!
# Linear rates for exact forward–backward and proximal iteration
-/

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : SetRel E E} {B : E → E}

/-- In an exact forward–backward run, strong monotonicity of either
component gives an R-linear rate to a zero. -/
theorem isRLinearConvergence_forwardBackward
    {c : ℕ → ℝ} {x w : ℕ → E} {σ m M : ℝ} {a : E}
    (h : IsInexactForwardBackwardRun A B c 0 x w)
    (hA : IsMonotoneRel (innerₗ E) A)
    (hB : IsCocoerciveOnWith B (Prod.fst '' (A : Set (E × E))) σ)
    (hm : 0 < m) (hM : M < 2 * σ) (hc : ∀ k, c k ∈ Icc m M)
    (hs : (∃ μ > 0, IsStronglyMonotoneRelWith A μ) ∨
      IsStronglyMonotoneOn B (Prod.fst '' (A : Set (E × E))))
    (ha : (a, 0) ∈ addOperatorRel A B) : IsRLinearConvergence x a := by
  have haA := mem_addOperatorRel_zero_iff.mp ha
  have haD : a ∈ Prod.fst '' (A : Set (E × E)) := ⟨(a, -B a), haA, rfl⟩
  have hc0 (k : ℕ) : 0 < c k := hm.trans_le (hc k).1
  have hstep (k : ℕ) : x (k + 1) = w k :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (h.error_le k) (norm_nonneg _)))
  have haRes (k : ℕ) : (a - c k • B a, a) ∈ resolventRel A (c k) :=
    ⟨-B a, haA, by rw [smul_neg, sub_eq_add_neg]⟩
  let δ := m * (2 * σ - M)
  have hδ : 0 < δ := mul_pos hm (sub_pos.mpr hM)
  let d (k : ℕ) := (x k - c k • B (x k)) - (a - c k • B a)
  have hdsq (k : ℕ) : ‖d k‖ ^ 2 ≤ ‖x k - a‖ ^ 2 - δ * ‖B (x k) - B a‖ ^ 2 := by
    have hδc : δ ≤ c k * (2 * σ - c k) := mul_le_mul (hc k).1
      (sub_le_sub_left (hc k).2 _) (sub_nonneg.mpr hM.le) (hc0 k).le
    refine (sq_norm_forward_sub_le hB (hc0 k).le (h.feasible k) haD).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hδc (sq_nonneg ‖B (x k) - B a‖)]
  rcases hs with ⟨μ, hμ, hStrong⟩ | ⟨_, μ, hμ, hStrong⟩
  · let q := 1 / (1 + m * μ)
    have hq : q ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by dsimp [q]; positivity, ?_⟩
      unfold q
      exact (div_lt_one (by positivity)).mpr (by linarith only [mul_pos hm hμ])
    refine isRLinearConvergence_of_dist_succ_le hq fun k => ?_
    simp only [dist_eq_norm, hstep]
    have hnorm : ‖d k‖ ≤ ‖x k - a‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      exact (hdsq k).trans (sub_le_self _ (mul_nonneg hδ.le (sq_nonneg _)))
    refine (hStrong.norm_sub_le_of_resolventRel hμ.le (hc0 k)
      (h.resolvent_mem k) (haRes k)).trans ?_
    apply mul_le_mul _ hnorm (norm_nonneg _) hq.1.le
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc k).1 hμ.le))
  · let s := max (1 / 2 : ℝ) (1 - δ * μ ^ 2)
    have hs0 : 0 < s := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
    have hs1 : s < 1 := max_lt (by norm_num)
      (sub_lt_self _ (mul_pos hδ (sq_pos_of_pos hμ)))
    let q := Real.sqrt s
    have hq0 : 0 < q := Real.sqrt_pos.mpr hs0
    have hq2 : q ^ 2 = s := Real.sq_sqrt hs0.le
    have hq1 : q < 1 := by nlinarith only [hq2, hs1]
    refine isRLinearConvergence_of_dist_succ_le ⟨hq0, hq1⟩ fun k => ?_
    simp only [dist_eq_norm, hstep]
    have hfirm := (isMonotoneRel_iff_isFirmlyNonexpansiveRel_resolventRel (hc0 k)).mp hA
    have hnorm : ‖w k - a‖ ≤ ‖d k‖ :=
      hfirm.isNonexpansiveRel _ (h.resolvent_mem k) _ (haRes k)
    have hstrong := hStrong (h.feasible k) haD
    rw [Real.rpow_two] at hstrong
    have hpair := hstrong.trans (real_inner_le_norm (B (x k) - B a) (x k - a))
    have hBnorm : μ * ‖x k - a‖ ≤ ‖B (x k) - B a‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (x k - a)) with hz | hp
      · rw [← hz, mul_zero]
        exact norm_nonneg _
      · apply (mul_le_mul_iff_left₀ hp).mp
        nlinarith only [hpair]
    have hBsquare := (sq_le_sq₀ (mul_nonneg hμ.le (norm_nonneg _)) (norm_nonneg _)).mpr hBnorm
    have hmul := mul_le_mul_of_nonneg_left hBsquare hδ.le
    have hsnorm : ‖d k‖ ^ 2 ≤ (1 - δ * μ ^ 2) * ‖x k - a‖ ^ 2 := by
      nlinarith only [hdsq k, hmul]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq0.le (norm_nonneg _))).mp
    calc
      ‖w k - a‖ ^ 2 ≤ ‖d k‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
      _ ≤ (1 - δ * μ ^ 2) * ‖x k - a‖ ^ 2 := hsnorm
      _ ≤ s * ‖x k - a‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ = (q * ‖x k - a‖) ^ 2 := by rw [mul_pow, hq2]

/-- Exact proximal iteration with a uniform positive lower step bound
converges to a zero. Under strong monotonicity it converges R-linearly. -/
theorem tendsto_proximal_and_rate [FiniteDimensional ℝ E]
    {c : ℕ → ℝ} {x : ℕ → E} {m : ℝ} (hA : IsMaximalMonotoneRel (innerₗ E) A)
    (hm : 0 < m) (hc : ∀ k, m ≤ c k) (hne : {a | (a, 0) ∈ A}.Nonempty)
    (hstep : ∀ k, (x k, x (k + 1)) ∈ resolventRel A (c k)) :
    ∃ a, (a, 0) ∈ A ∧ Tendsto x atTop (𝓝 a) ∧
      ((∃ μ > 0, IsStronglyMonotoneRelWith A μ) → IsRLinearConvergence x a) := by
  have h : IsInexactProximalIteration A c 1 0 x (fun k => x (k + 1)) (fun k => x (k + 1)) :=
    fun k => ⟨hstep k, by simp, by simp⟩
  obtain ⟨a, ha, hlim⟩ := h.tendsto_mem_zero hA hm one_pos (by norm_num : (1 : ℝ) < 2)
    hc (by simp) summable_zero (by simp) hne
  refine ⟨a, ha, hlim, ?_⟩
  rintro ⟨μ, hμ, hStrong⟩
  let q := 1 / (1 + m * μ)
  have hq : q ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp [q]; positivity, ?_⟩
    unfold q
    exact (div_lt_one (by positivity)).mpr (by linarith only [mul_pos hm hμ])
  refine isRLinearConvergence_of_dist_succ_le hq fun k => ?_
  simp only [dist_eq_norm]
  have haRes : (a, a) ∈ resolventRel A (c k) := ⟨0, ha, by simp⟩
  have hR := hStrong.norm_sub_le_of_resolventRel hμ.le (hm.trans_le (hc k)) (hstep k) haRes
  exact hR.trans (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc k) hμ.le))) (norm_nonneg _))

end ConvexAnalysis
