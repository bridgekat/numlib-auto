/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Existence
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section07.BarrierGeometry

/-!
# Existence for the interior/exterior barrier equations

At fixed positive parameter, scalar barrier sublevels provide compact
convex truncations. A limiting VI solution lies in the open domain and
hence has zero residual.
-/

open Filter Set Metric ConvexAnalysis InnerProductSpace
open scoped Topology

namespace FacchineiPang.Chapter12

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [Fintype ι] {g : ι → E → ℝ} {r : ℝ → EReal} {η : EReal} {F : E → E}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem solution_on_open_eq_zero {D : Set E} {H : E → E} (ho : IsOpen D)
    {x : E} (hx : IsVariationalInequalitySolution H 0 0 D x) : H x = 0 := by
  obtain ⟨hxD, hVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  by_contra hn
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hxD)
  let t := R / (2 * ‖H x‖)
  have ht : 0 < t := div_pos hR (mul_pos (by norm_num) (norm_pos_iff.mpr hn))
  have hp : x - t • H x ∈ D := hball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    have he : t * ‖H x‖ = R / 2 := by dsimp only [t]; field_simp
    rw [he]
    exact half_lt_self hR)
  have h := hVI (x - t • H x) hp
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at h
  exact (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge h

set_option maxHeartbeats 4000000 in
-- Compact truncations, uniform boundedness, and closed scalar epigraphs are used in succession.
/-- **Theorem 12.7.19** of [facchinei2003finite]. At every positive parameter
the interior/exterior barrier equation has a root in the effective domain
of the scaled penalty. -/
theorem theorem_12_7_19 (h : HasEquationReductionBarrierSetting g r η F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ equationReductionBarrierDomain r g ε, equationReductionBarrierError r g F ε x = 0 := by
  classical
  let D := equationReductionBarrierDomain r g ε
  let P := equationReductionBarrierPenalty r g ε
  let H := equationReductionBarrierError r g F ε
  let S := barrierTestSet g η
  let u (i : ι) (x : E) := g i x / ε
  let v (i : ι) (x : E) := (r (u i x)).toReal
  have hg (i : ι) : Continuous (u i) := (h.constraints_smooth i).continuous.div_const ε
  have hrClosed : IsClosed (epi r) :=
    lowerSemicontinuous_iff_isClosed_epi.mp
      ((closedConvex_iff_lowerSemicontinuous h.barrier.closedProper.proper.ne_bot).mp
        h.barrier.closedProper.closed)
  have hrcoe {x : E} (hx : x ∈ D) (i : ι) : (v i x : EReal) = r (u i x) :=
    EReal.coe_toReal (mem_convexDom.mp (hx i)).ne (h.barrier.closedProper.proper.ne_bot _)
  have ho := (h.barrier.domain_isOpen_convex h.constraints_convex
    (fun i => (h.constraints_smooth i).continuous) hε).1
  have hC₁ := (h.barrier.convexOn_contDiffOn_penalty h.constraints_convex h.constraints_smooth hε).2
  have hcont : ContinuousOn H D := by
    have hfd : ContinuousOn (fderiv ℝ P) D :=
      (hC₁.fderiv_of_isOpen ho (m := 0) (by norm_num)).continuousOn
    have hgrad : ContinuousOn (gradient P) D :=
      (toDual ℝ E).symm.continuous.comp_continuousOn hfd
    exact (h.field_on_domain hε).1.add (continuousOn_const.smul hgrad)
  obtain ⟨a, ha⟩ := h.barrierTestSet_nonempty
  have haD := h.barrierTestSet_subset_domain hε ha
  let R := 1 + ‖a‖ + ∑ i, |v i a|
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let T (n : ℕ) := R + (n : ℝ)
  let C (n : ℕ) : Set E :=
    closedBall 0 (T n) ∩ ⋂ i, {x | r (u i x) ≤ (T n : EReal)}
  have hcD (n : ℕ) : C n ⊆ D := by
    intro x hx i
    exact mem_convexDom.mpr (lt_of_le_of_lt (mem_iInter.mp hx.2 i) (EReal.coe_lt_top _))
  have hsublevel (i : ι) (b : ℝ) :
      IsClosed {x | r (u i x) ≤ (b : EReal)} ∧ Convex ℝ {x | r (u i x) ≤ (b : EReal)} := by
    constructor
    · exact hrClosed.preimage ((hg i).prodMk continuous_const)
    · intro x hx y hy a b' ha hb hab
      have hcv := (h.constraints_convex i).2 (mem_univ x) (mem_univ y) ha hb hab
      have hu : u i (a • x + b' • y) ≤ a • u i x + b' • u i y := by
        have hh := div_le_div_of_nonneg_right hcv hε.le
        simp only [u, smul_eq_mul] at hh ⊢
        rw [add_div] at hh
        convert hh using 1
        ring
      have huv := h.barrier.closedProper.convex.epi_combo hx hy ha hb hab
      have he : a * b + b' * b = b := by rw [← add_mul, hab, one_mul]
      exact (h.barrier.monotone hu).trans (by simpa only [he] using huv)
  have hCcompact (n : ℕ) : IsCompact (C n) :=
    (isCompact_closedBall 0 (T n)).inter_right (isClosed_iInter fun i => (hsublevel i (T n)).1)
  have hCconvex (n : ℕ) : Convex ℝ (C n) :=
    (convex_closedBall 0 (T n)).inter (convex_iInter fun i => (hsublevel i (T n)).2)
  have hCamem (n : ℕ) : a ∈ C n := by
    have hR₁ : ‖a‖ ≤ T n := by
      dsimp only [T, R]
      have hsum : 0 ≤ ∑ i, |v i a| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith only [hsum, Nat.cast_nonneg (α := ℝ) n]
    refine ⟨mem_closedBall_zero_iff.mpr hR₁, mem_iInter.mpr fun i => ?_⟩
    change r (u i a) ≤ (T n : EReal)
    rw [← hrcoe haD i, EReal.coe_le_coe_iff]
    have hS := Finset.single_le_sum (s := Finset.univ) (fun j _ => abs_nonneg (v j a))
      (Finset.mem_univ i)
    dsimp only [T, R]
    linarith only [hS, norm_nonneg a, le_abs_self (v i a), Nat.cast_nonneg (α := ℝ) n]
  have hcover {y : E} (hy : y ∈ D) : ∀ᶠ n in atTop, y ∈ C n := by
    have hT : Tendsto T atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hR) tendsto_natCast_atTop_atTop
    have ha := hT.eventually_ge_atTop ‖y‖
    have hh : ∀ᶠ n in atTop, ∀ i, v i y ≤ T n :=
      eventually_all.mpr fun i => hT.eventually_ge_atTop (v i y)
    filter_upwards [ha, hh] with n hn hi
    refine ⟨mem_closedBall_zero_iff.mpr hn, mem_iInter.mpr fun i => ?_⟩
    change r (u i y) ≤ (T n : EReal)
    rw [← hrcoe hy i, EReal.coe_le_coe_iff]
    exact hi i
  have hsol (n : ℕ) : ∃ x, IsVariationalInequalitySolution H 0 0 (C n) x :=
    (compact_nonempty_setOf_isVariationalInequalitySolution ⟨a, hCamem n⟩
      (hCcompact n) (hCconvex n) (hcont.mono (hcD n))).1
  choose x hx using hsol
  have hxD (n : ℕ) : x n ∈ D := hcD n (isVariationalInequalitySolution_zero_zero_iff.mp (hx n)).1
  have hminty (y : E) (hy : y ∈ S) : ∀ᶠ n in atTop,
      inner ℝ (F y) (x n - y) + ε * P (x n) ≤ ε * P y := by
    filter_upwards [hcover (h.barrierTestSet_subset_domain hε hy)] with n hn
    have hh : IsVariationalInequalitySolution (fun v => H v - 0) 0 0 (C n) (x n) := by
      simpa only [sub_zero] using hx n
    have hm : IsMonotoneOperatorOn F (C n) := isMonotoneOperatorOn_iff.mpr fun {_} h1 {_} h2 =>
      isMonotoneOperatorOn_iff.mp (h.field_on_domain hε).2 (hcD n h1) (hcD n h2)
    simpa only [sub_zero] using barrier_minty_of_variationalInequality h.barrier
      h.constraints_convex h.constraints_smooth hε (hcD n) hm hh hn
  have hb : Bornology.IsBounded (range x) := by
    apply barrier_minty_bounded h.barrier h.constraints_convex
      (fun i => (h.constraints_smooth i).differentiable (by norm_num))
      h.barrierTestSet_nonempty (fun d hd => h.recession_eq_zero hd)
      (ε := fun _ => ε) (M := ε) (e := fun _ => 0) (fun _ => ⟨hε, le_rfl⟩) hxD tendsto_const_nhds
    intro y hy
    exact ⟨ε * P y, by simpa only [sub_zero] using hminty y hy⟩
  obtain ⟨p, -, ψ, hψ, hlim⟩ := hb.isCompact_closure.tendsto_subseq
    (fun n => subset_closure (show x n ∈ range x from ⟨n, rfl⟩))
  let z := x ∘ ψ
  have hlimz : Tendsto z atTop (𝓝 p) := hlim
  have hψt := hψ.tendsto_atTop
  have htotal : ∃ U : ℝ, ∀ᶠ k in atTop, P (z k) ≤ U := by
    let W := inner ℝ (F a) (p - a) - 1
    have ht : Tendsto (fun k => inner ℝ (F a) (z k - a)) atTop
        (𝓝 (inner ℝ (F a) (p - a))) :=
      tendsto_const_nhds.inner (hlimz.sub tendsto_const_nhds)
    have hW : W < inner ℝ (F a) (p - a) := by dsimp only [W]; linarith
    refine ⟨(ε * P a - W) / ε, ?_⟩
    filter_upwards [hψt.eventually (hminty a ha), ht.eventually_const_le hW] with k hk hkl
    apply (le_div_iff₀ hε).mpr
    change inner ℝ (F a) (z k - a) + ε * P (z k) ≤ ε * P a at hk
    linarith only [hk, hkl]
  obtain ⟨U, hU⟩ := htotal
  obtain ⟨α, β, -, -, hminor⟩ := h.barrier.exists_affineMinorant_smallSlope zero_lt_one
  let L (i : ι) := α * u i p - β - 1
  have hlo : ∀ᶠ k in atTop, ∀ i, L i ≤ v i (z k) := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun k => α * u i (z k) - β) atTop (𝓝 (α * u i p - β)) :=
      (((hg i).tendsto p).comp hlimz).const_mul α |>.sub_const β
    have hlt : L i < α * u i p - β := by dsimp only [L]; linarith
    filter_upwards [ht.eventually_const_le hlt] with k hk
    exact hk.trans (hminor _ (hxD (ψ k) i))
  have hp : p ∈ D := by
    intro i
    let B := U + L i - ∑ j, L j
    have ht : Tendsto (fun k => (u i (z k), B)) atTop (𝓝 (u i p, B)) :=
      (((hg i).tendsto p).comp hlimz).prodMk_nhds tendsto_const_nhds
    have he : ∀ᶠ k in atTop, (u i (z k), B) ∈ epi r := by
      filter_upwards [hU, hlo] with k hk hkl
      have hn := Finset.single_le_sum (s := Finset.univ)
        (fun j _ => sub_nonneg.mpr (hkl j)) (Finset.mem_univ i)
      rw [Finset.sum_sub_distrib] at hn
      change P (z k) ≤ U at hk
      have hub : v i (z k) ≤ B := by
        dsimp only [P, equationReductionBarrierPenalty, v, u] at hk hn ⊢
        dsimp only [B]
        linarith only [hn, hk]
      change r (u i (z k)) ≤ (B : EReal)
      rw [← hrcoe (show z k ∈ D from hxD (ψ k)) i, EReal.coe_le_coe_iff]
      exact hub
    have hmem := hrClosed.mem_of_tendsto ht he
    exact mem_convexDom.mpr (lt_of_le_of_lt hmem (EReal.coe_lt_top _))
  have hzD : Tendsto z atTop (𝓝[D] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlimz, Eventually.of_forall fun k => hxD (ψ k)⟩
  have hh : Tendsto (H ∘ z) atTop (𝓝 (H p)) := (hcont p hp).tendsto.comp hzD
  refine ⟨p, hp, solution_on_open_eq_zero ho ?_⟩
  refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hp, fun y hy => ?_⟩
  have hi : Tendsto (fun k => inner ℝ (H (z k)) (y - z k)) atTop
      (𝓝 (inner ℝ (H p) (y - p))) := hh.inner (tendsto_const_nhds.sub hlimz)
  apply ge_of_tendsto hi
  filter_upwards [hψt.eventually (hcover hy)] with k hk
  exact (isVariationalInequalitySolution_zero_zero_iff.mp (hx (ψ k))).2 y hk

end FacchineiPang.Chapter12
