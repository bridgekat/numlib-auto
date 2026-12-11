/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Order.SummableDescent
import Numlib.Analysis.Variational.Inequality.Monotonicity
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.LinearPenalty
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.LinearConstraints

/-!
# Convergence of the linearly constrained proximal method

The natural control distance is the squared norm after applying the
constraint operator. Injectivity allows this control to be transferred
to the primal variable.
-/

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι]

local notation "Y" => EuclideanSpace ℝ ι

omit [CompleteSpace E] in
/-- The inverse of an injective finite-dimensional constraint map
controls the original norm by the norm of its image. -/
theorem linearVI_norm_le (A : E →L[ℝ] Y) (hA : Function.Injective A) :
    ∃ C > (0 : ℝ), ∀ x, ‖x‖ ≤ C * ‖A x‖ := by
  let e := (LinearEquiv.ofInjective A.toLinearMap hA).toContinuousLinearEquiv
  refine ⟨‖e.symm.toContinuousLinearMap‖ + 1, by positivity, fun x => ?_⟩
  have h := e.symm.toContinuousLinearMap.le_opNorm (e x)
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
  change ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖A x‖ at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem sq_image_eq_slack (A : E →L[ℝ] Y) (b : Y) (x y : E) :
    ‖A (x - y)‖ ^ 2 = ∑ i, (linearSlack A b y i - linearSlack A b x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [linearSlack, map_sub, PiLp.sub_apply]
  ring

omit [FiniteDimensional ℝ E] in
private theorem linearPenalty_descent (A : E →L[ℝ] Y) (b : Y) {x y a : E}
    (hx : x ∈ linearVIStrictRegion A b) (hy : y ∈ linearVIStrictRegion A b)
    (ha : a ∈ linearVIRegion A b) :
    3 / 2 * ‖A (x - a)‖ ^ 2 - 3 / 2 * ‖A (y - a)‖ ^ 2 +
      1 / 2 * ‖A (x - y)‖ ^ 2 ≤ inner ℝ (linearPenaltyGradient A b x y) (x - a) := by
  rw [linearPenaltyGradient_inner, sq_image_eq_slack A b x a, sq_image_eq_slack A b y a,
    ← mul_sub, ← Finset.sum_sub_distrib, sq_image_eq_slack A b x y, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hh := (lemma_12_7_17 _ _ _ (hy i) (hx i) (ha i)).2
  have he : (linearSlack A b y i - linearSlack A b x i) ^ 2 =
      (linearSlack A b x i - linearSlack A b y i) ^ 2 := by ring
  simpa only [he, linearPenaltySlope] using hh

set_option maxHeartbeats 3000000 in
-- The descent and cluster-point arguments use different scalar estimates.
/-- Theorem 12.7.18 of [facchinei2003finite]. Under the two summable
error criteria an admissible PALCVI trajectory converges to a solution. -/
theorem theorem_12_7_18 (A : E →L[ℝ] Y) (b : Y) (hA : Function.Injective A)
    {F : E → E} (hF : ContinuousOn F (linearVIRegion A b))
    (hmon : IsMonotoneOperatorOn F (linearVIRegion A b))
    {c ε : ℕ → ℝ} {x : ℕ → E} (h : algorithm_12_7_15 A b F c ε x)
    {cmin : ℝ} (hcmin : 0 < cmin) (hc : ∀ k, cmin ≤ c k)
    (hen : Summable (fun k => ‖linearProximalError A b F c x k‖))
    (hex : Summable (fun k => inner ℝ (linearProximalError A b F c x k) (x (k + 1))))
    (hne : ∃ a, IsVariationalInequalitySolution F 0 0 (linearVIRegion A b) a) :
    ∃ a, IsVariationalInequalitySolution F 0 0 (linearVIRegion A b) a ∧
      Tendsto x atTop (𝓝 a) := by
  let K := linearVIRegion A b
  let e := linearProximalError A b F c x
  let D (a : E) (k : ℕ) := 3 / 2 * ‖A (x k - a)‖ ^ 2
  let d (k : ℕ) := ‖A (x (k + 1) - x k)‖
  let η (a : E) (k : ℕ) := inner ℝ (e k) (x (k + 1) - a)
  have hx (k : ℕ) : x k ∈ K := fun i => (h.1 k i).le
  have herr (a : E) : Summable (η a) := by
    have hs : Summable (fun k => inner ℝ (e k) a) :=
      (hen.mul_right ‖a‖).of_norm_bounded fun k => by
        simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (e k) a
    simpa only [η, inner_sub_right] using hex.sub hs
  have hnD (a : E) (k : ℕ) : 0 ≤ D a k := by dsimp only [D]; positivity
  have hstep {a : E} (ha : IsVariationalInequalitySolution F 0 0 K a) (k : ℕ) :
      D a (k + 1) + 1 / 2 * (d k) ^ 2 ≤ D a k + η a k := by
    obtain ⟨haK, hvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp ha
    have hcmp := isMonotoneOperatorOn_iff.mp hmon (hx (k + 1)) haK
    rw [inner_sub_left, sub_nonneg] at hcmp
    have hmono := mul_nonneg (h.2.1 k).1.le ((hvi _ (hx (k + 1))).trans hcmp)
    have hdescent := linearPenalty_descent A b (h.1 (k + 1)) (h.1 k) haK
    dsimp only [η, e, D, d, linearProximalError]
    rw [inner_add_left, real_inner_smul_left]
    linarith only [hdescent, hmono]
  have hlim (a : E) (ha : IsVariationalInequalitySolution F 0 0 K a) :
      ∃ l, Tendsto (D a) atTop (𝓝 l) := by
    refine exists_tendsto_of_nonneg_of_le_add_summable (hnD a) (fun k => ?_) (herr a)
    linarith only [hstep ha k, sq_nonneg (d k)]
  obtain ⟨a, ha⟩ := hne
  obtain ⟨l, hl⟩ := hlim a ha
  obtain ⟨C, hC, hnorm⟩ := linearVI_norm_le A hA
  obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto _ hl).exists_norm_le
  let S := |R| + 1
  have hS : 0 < S := by dsimp only [S]; positivity
  have hxR (k : ℕ) : x k ∈ closedBall a (C * S) := by
    have hbound : D a k ≤ R := (le_abs_self _).trans (hR _ (mem_range_self k))
    have hsq : ‖A (x k - a)‖ ≤ S := by
      apply (sq_le_sq₀ (norm_nonneg _) hS.le).mp
      change 3 / 2 * ‖A (x k - a)‖ ^ 2 ≤ R at hbound
      dsimp only [S]
      nlinarith only [hbound, le_abs_self R, abs_nonneg R, sq_nonneg |R|,
        sq_nonneg ‖A (x k - a)‖]
    rw [mem_closedBall, dist_eq_norm]
    exact (hnorm _).trans (mul_le_mul_of_nonneg_left hsq hC.le)
  have hd : Tendsto (fun k => (d k) ^ 2) atTop (𝓝 0) := by
    have hl' : Tendsto (fun k => D a (k + 1)) atTop (𝓝 l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    have hlim := (((hl.sub hl').add (herr a).tendsto_atTop_zero).const_mul 2)
    rw [sub_self, add_zero, mul_zero] at hlim
    refine squeeze_zero (fun k => sq_nonneg (d k)) (fun k => ?_) hlim
    linarith only [hstep ha k]
  have hdn : Tendsto d atTop (𝓝 0) := by
    have he := (Real.continuous_sqrt.tendsto 0).comp hd
    change Tendsto (fun k => Real.sqrt ((d k) ^ 2)) atTop (𝓝 (Real.sqrt 0)) at he
    have heq (k : ℕ) : Real.sqrt ((d k) ^ 2) = d k := Real.sqrt_sq (norm_nonneg _)
    simpa only [Real.sqrt_zero, heq] using he
  have hdx : Tendsto (fun k => x (k + 1) - x k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he := hdn.const_mul C
    rw [mul_zero] at he
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => hnorm (x (k + 1) - x k)) he
  obtain ⟨p, _, ψ, hψ, hp⟩ := (isCompact_closedBall a _).tendsto_subseq hxR
  have hpK : p ∈ K := (isClosed_linearVIRegion A b).mem_of_tendsto hp
    (Eventually.of_forall fun n => hx (ψ n))
  have hpnext : Tendsto (fun n => x (ψ n + 1)) atTop (𝓝 p) := by
    have hr := (hdx.comp hψ.tendsto_atTop).add hp
    rw [zero_add] at hr
    exact hr.congr fun k => sub_add_cancel (x (ψ k + 1)) (x (ψ k))
  have hFnext : Tendsto (fun k => F (x (ψ k + 1))) atTop (𝓝 (F p)) :=
    (hF p hpK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hpnext, Eventually.of_forall fun k => hx (ψ k + 1)⟩)
  have hen' : Tendsto e atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hen.tendsto_atTop_zero
  have hpSol : IsVariationalInequalitySolution F 0 0 K p := by
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hpK, fun y hy => ?_⟩
    let w (k : ℕ) := inner ℝ (F (x (ψ k + 1))) (y - x (ψ k + 1))
    let q (i : ι) (k : ℕ) := (linearSlack A b (x (ψ k)) i - linearSlack A b (x (ψ k + 1)) i) *
      (3 * linearSlack A b y i - 2 * linearSlack A b (x (ψ k + 1)) i -
        linearSlack A b (x (ψ k)) i)
    have hqlim (i : ι) : Tendsto (q i) atTop (𝓝 0) := by
      have hcont : Continuous (fun x : E => linearSlack A b x i) :=
        (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp (continuous_const.sub A.continuous)
      have hl := (hcont.tendsto p).comp hp
      have hn := (hcont.tendsto p).comp hpnext
      have he := (hl.sub hn).mul (((tendsto_const_nhds
        (x := 3 * linearSlack A b y i)).sub (hn.const_mul 2)).sub hl)
      simpa only [q, sub_self, zero_mul, Function.comp_apply] using he
    let err (k : ℕ) := inner ℝ (e (ψ k)) (y - x (ψ k + 1)) + ∑ i, q i k
    have hErr : Tendsto err atTop (𝓝 0) := by
      have hsum : Tendsto (fun k => ∑ i, q i k) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ (fun i _ => hqlim i)
      have he := ((hen'.comp hψ.tendsto_atTop).inner (hpnext.const_sub y)).add hsum
      simpa only [err, Function.comp_def, inner_zero_left, zero_add] using he
    have hlow (k : ℕ) : err k ≤ c (ψ k) * w k := by
      have hsum : (∑ i, q i k) ≤
          inner ℝ (linearPenaltyGradient A b (x (ψ k + 1)) (x (ψ k))) (x (ψ k + 1) - y) := by
        rw [linearPenaltyGradient_inner]
        exact Finset.sum_le_sum fun i _ =>
          (lemma_12_7_17 _ _ _ (h.1 (ψ k) i) (h.1 (ψ k + 1) i) (hy i)).1
      have heq : inner ℝ (e (ψ k)) (y - x (ψ k + 1)) =
          c (ψ k) * w k -
            inner ℝ (linearPenaltyGradient A b (x (ψ k + 1)) (x (ψ k))) (x (ψ k + 1) - y) := by
        dsimp only [e, w, linearProximalError]
        rw [inner_add_left, real_inner_smul_left,
          ← neg_sub (x (ψ k + 1)) y, inner_neg_right, inner_neg_right]
        ring
      dsimp only [err]
      rw [heq]
      linarith only [hsum]
    have hwlim : Tendsto w atTop (𝓝 (inner ℝ (F p) (y - p))) :=
      hFnext.inner (hpnext.const_sub y)
    by_contra hn
    have hn' := lt_of_not_ge hn
    let m := inner ℝ (F p) (y - p) / 2
    have hm₀ : m < 0 := by dsimp only [m]; linarith only [hn']
    have hm' : inner ℝ (F p) (y - p) < m := by dsimp only [m]; linarith only [hn']
    have hwe : ∀ᶠ k in atTop, w k < m := hwlim.eventually (Iio_mem_nhds hm')
    have hEe : ∀ᶠ k in atTop, cmin * m < err k :=
      hErr.eventually (Ioi_mem_nhds (mul_neg_of_pos_of_neg hcmin hm₀))
    obtain ⟨k, hwk, hek⟩ := (hwe.and hEe).exists
    have ht : c (ψ k) * w k ≤ cmin * w k :=
      mul_le_mul_of_nonpos_right (hc (ψ k)) (hwk.trans hm₀).le
    exact hek.not_ge ((hlow k).trans (ht.trans
      (mul_le_mul_of_nonneg_left hwk.le hcmin.le)))
  obtain ⟨m, hm⟩ := hlim p hpSol
  have hpD : Tendsto (fun k => D p (ψ k)) atTop (𝓝 0) := by
    have ha := A.continuous.tendsto (0 : E)
    have hsub := hp.sub_const p
    rw [sub_self] at hsub
    have hh := (((ha.comp hsub).norm.pow 2).const_mul (3 / 2 : ℝ))
    simpa only [D, Function.comp_def, sub_self, map_zero, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hh
  have hm₀ : m = 0 := tendsto_nhds_unique (hm.comp hψ.tendsto_atTop) hpD
  have hnormConv : Tendsto (fun k => ‖A (x k - p)‖) atTop (𝓝 0) := by
    have he : Tendsto (fun k => (‖A (x k - p)‖) ^ 2) atTop (𝓝 0) := by
      have hh := (hm₀ ▸ hm).const_mul (2 / 3 : ℝ)
      rw [mul_zero] at hh
      refine hh.congr fun k => ?_
      dsimp only [D]
      ring
    have hh := (Real.continuous_sqrt.tendsto 0).comp he
    change Tendsto (fun k => Real.sqrt (‖A (x k - p)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hh
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hh
  refine ⟨p, hpSol, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hh := hnormConv.const_mul C
  rw [mul_zero] at hh
  apply squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hh
  rw [dist_eq_norm]
  exact hnorm _

end FacchineiPang.Chapter12
