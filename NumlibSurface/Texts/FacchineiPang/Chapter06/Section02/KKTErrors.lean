/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Numlib.Optimization.Constrained.VICriticalCone
import Numlib.Optimization.Constrained.MultiplierStability

/-!
# Primal estimates for the nonlinear KKT residual
-/

open Filter Set Metric InnerProductSpace Constrained ConvexAnalysis Asymptotics
open scoped Topology

namespace FacchineiPang.Chapter06

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

local notation "M" => EuclideanSpace ℝ (ι ⊕ κ)

/-- The residual in Proposition 6.2.7 of [facchinei2003finite].
The equality and inequality multipliers are coordinates of one
Euclidean vector. -/
noncomputable def kktResidual_6_2 (F : E → E) (h : ι → E → ℝ) (g : κ → E → ℝ)
    (x : E) (p : M) : ℝ :=
  ‖vectorLagrangian F h g x (fun i => p (.inl i)) (fun j => p (.inr j))‖ +
    ‖(WithLp.toLp 2 (fun i => h i x) : EuclideanSpace ℝ ι)‖ +
    ‖(WithLp.toLp 2 (fun j => min (p (.inr j)) (-g j x)) : EuclideanSpace ℝ κ)‖

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem tendsto_normalized_difference {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : E → Y} {a d : E} {A : E →L[ℝ] Y} {x : ℕ → E}
    (hA : HasFDerivAt f A a) (hx : Tendsto x atTop (𝓝 a))
    (hne : ∀ k, x k ≠ a)
    (hd : Tendsto (fun k => ‖x k - a‖⁻¹ • (x k - a)) atTop (𝓝 d)) :
    Tendsto (fun k => ‖x k - a‖⁻¹ • (f (x k) - f a)) atTop (𝓝 (A d)) := by
  have hp (k : ℕ) : 0 < ‖x k - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
  have he : Tendsto (fun k => ‖x k - a‖⁻¹ • (f (x k) - f a - A (x k - a))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hx.eventually (hA.isLittleO.bound (half_pos hε))] with k hk
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hp k)]
    calc
      _ ≤ ‖x k - a‖⁻¹ * (ε / 2 * ‖x k - a‖) :=
        mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (hp k).le)
      _ = ε / 2 := by field_simp [(hp k).ne']
      _ < ε := half_lt_self hε
  have hh := (A.continuous.tendsto d).comp hd
  have hh' := he.add hh
  have hu (k : ℕ) : ‖x k - a‖⁻¹ • (f (x k) - f a - A (x k - a)) +
      A (‖x k - a‖⁻¹ • (x k - a)) = ‖x k - a‖⁻¹ • (f (x k) - f a) := by
    simp only [map_smul, ← smul_add, sub_add_cancel]
  simpa only [Function.comp_apply, hu, zero_add] using hh'

private theorem differentiableAt_gradient_of_contDiffAt_two {h : E → ℝ} {a : E}
    (hh : ContDiffAt ℝ 2 h a) : DifferentiableAt ℝ (gradient h) a := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ h) a := hh.fderiv_right (by norm_num)
  exact (toDual ℝ E).symm.toContinuousLinearMap.differentiableAt.comp a hd.differentiableAt_one

omit [FiniteDimensional ℝ E] in
private theorem kktResidual_controls {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ}
    (x : E) (p : M) :
    ‖vectorLagrangian F h g x (fun i => p (.inl i)) (fun j => p (.inr j))‖ ≤
        kktResidual_6_2 F h g x p ∧
      (∀ i, |h i x| ≤ kktResidual_6_2 F h g x p) ∧
      ∀ j, |min (p (.inr j)) (-g j x)| ≤ kktResidual_6_2 F h g x p := by
  let a := ‖vectorLagrangian F h g x (fun i => p (.inl i)) (fun j => p (.inr j))‖
  let b := ‖(WithLp.toLp 2 (fun i => h i x) : EuclideanSpace ℝ ι)‖
  let c := ‖(WithLp.toLp 2 (fun j => min (p (.inr j)) (-g j x)) : EuclideanSpace ℝ κ)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  change a ≤ a + b + c ∧ (∀ i, |h i x| ≤ a + b + c) ∧
    ∀ j, |min (p (.inr j)) (-g j x)| ≤ a + b + c
  refine ⟨by linarith only [hb, hc], fun i => ?_, fun j => ?_⟩
  · have hn := PiLp.norm_apply_le (WithLp.toLp 2 (fun i => h i x) : EuclideanSpace ℝ ι) i
    exact hn.trans (by linarith only [ha, hc])
  · have hn := PiLp.norm_apply_le
      (WithLp.toLp 2 (fun j => min (p (.inr j)) (-g j x)) : EuclideanSpace ℝ κ) j
    exact hn.trans (by linarith only [ha, hb])

set_option maxHeartbeats 3200000 in
-- The min residual controls the signs of normalized active rows and the limiting dual pairing.
/-- The primal estimate of Proposition 6.2.7 of [facchinei2003finite].
Uniform absence of nonzero critical directions solving the homogeneous
linearized VI gives an error bound near the reference point for
multipliers in any bounded set. -/
theorem proposition_6_2_7_primal {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (ha : a ∈ Constrained.feasible h g)
    (hA : IsAbadiePoint h (fun i => fderiv ℝ (h i)) g (fun j => fderiv ℝ (g j)) a)
    (hF : DifferentiableAt ℝ F a) (hh : ∀ i, ContDiffAt ℝ 2 (h i) a)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) a)
    (hR : ∀ μ lam, IsVIKKTPoint F h g a μ lam →
      ∀ d, IsVariationalInequalitySolution (fderiv ℝ (fun y => vectorLagrangian F h g y μ lam) a)
        0 0 (criticalConeAt (Constrained.feasible h g) a (-F a)) d → d = 0)
    (B : ℝ) :
    ∃ c > 0, ∃ δ > 0, ∀ x p, ‖x - a‖ ≤ δ → ‖p‖ ≤ B →
      ‖x - a‖ ≤ c * kktResidual_6_2 F h g x p := by
  classical
  by_contra! hn
  let b (k : ℕ) := (1 / 2 : ℝ) ^ k
  have hb (k : ℕ) : 0 < b k := pow_pos (by norm_num) _
  have hbt : Tendsto b atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose x p hx hp hbad using fun k => hn (1 / b k) (div_pos one_pos (hb k)) (b k) (hb k)
  have hnonneg (k : ℕ) : 0 ≤ kktResidual_6_2 F h g (x k) (p k) := by
    unfold kktResidual_6_2
    positivity
  have hp₀ (k : ℕ) : 0 < ‖x k - a‖ :=
    (mul_nonneg (div_nonneg zero_le_one (hb k).le) (hnonneg k)).trans_lt (hbad k)
  let direction (k : ℕ) := ‖x k - a‖⁻¹ • (x k - a)
  have hd (k : ℕ) : direction k ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp only [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hp₀ k),
      inv_mul_cancel₀ (hp₀ k).ne']
  have hdpair (k : ℕ) : (direction k, p k) ∈ sphere (0 : E) 1 ×ˢ closedBall (0 : M) B :=
    ⟨hd k, mem_closedBall_zero_iff.mpr (hp k)⟩
  obtain ⟨⟨d, P⟩, hdp, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : E) 1).prod (isCompact_closedBall (0 : M) B)).tendsto_subseq hdpair
  let y := x ∘ φ
  let q := p ∘ φ
  let t (k : ℕ) := ‖y k - a‖
  let L (y : E) (q : M) := vectorLagrangian F h g y (fun i => q (.inl i)) (fun j => q (.inr j))
  let R (k : ℕ) := kktResidual_6_2 F h g (y k) (q k)
  have ht (k : ℕ) : 0 < t k := hp₀ (φ k)
  have htt : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => hx (φ k)) (hbt.comp hφ.tendsto_atTop)
  have hy : Tendsto y atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr
    (by simpa only [dist_eq_norm] using htt)
  have hq : Tendsto q atTop (𝓝 P) := hlim.snd_nhds
  have hdir : Tendsto (fun k => (t k)⁻¹ • (y k - a)) atTop (𝓝 d) := hlim.fst_nhds
  have hN : Tendsto (fun k => R k / t k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => div_nonneg (hnonneg (φ k)) (ht k).le) (fun k => ?_)
      (hbt.comp hφ.tendsto_atTop)
    have he : R k / b (φ k) ≤ t k := by
      have hhbad := (hbad (φ k)).le
      change (1 / b (φ k)) * R k ≤ t k at hhbad
      simpa only [div_eq_inv_mul, mul_one] using hhbad
    change R k / t k ≤ b (φ k)
    exact (div_le_iff₀ (ht k)).mpr (by simpa only [mul_comm] using (div_le_iff₀ (hb (φ k))).mp he)
  have hRt : Tendsto R atTop (𝓝 0) := by
    have he := hN.mul htt
    rw [zero_mul] at he
    exact he.congr fun k => div_mul_cancel₀ _ (ht k).ne'
  have hdatum (k : ℕ) := kktResidual_controls (F := F) (h := h) (g := g) (y k) (q k)
  have hLzero : Tendsto (fun k => L (y k) (q k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hdatum k).1) hRt
  have hmin (j : κ) : Tendsto (fun k => min (q k (.inr j)) (-g j (y k))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun k => (hdatum k).2.2 j) hRt
  have hscaled (j : κ) :
      Tendsto (fun k => min (q k (.inr j)) (-g j (y k)) / t k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs, abs_div]
    refine squeeze_zero (fun _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (fun k => ?_) hN
    rw [abs_of_pos (ht k)]
    exact div_le_div_of_nonneg_right ((hdatum k).2.2 j) (ht k).le
  have hqμ (i : ι) : Tendsto (fun k => q k (.inl i)) atTop (𝓝 (P (.inl i))) :=
    ((PiLp.continuous_apply 2 (fun _ : ι ⊕ κ => ℝ) (.inl i)).tendsto P).comp hq
  have hqLam (j : κ) : Tendsto (fun k => q k (.inr j)) atTop (𝓝 (P (.inr j))) :=
    ((PiLp.continuous_apply 2 (fun _ : ι ⊕ κ => ℝ) (.inr j)).tendsto P).comp hq
  have hgc (j : κ) : Tendsto (fun k => g j (y k)) atTop (𝓝 (g j a)) :=
    (hg j).continuousAt.tendsto.comp hy
  have hmin₀ (j : κ) : min (P (.inr j)) (-g j a) = 0 :=
    tendsto_nhds_unique ((hqLam j).min (hgc j).neg) (hmin j)
  have hhd (i : ι) : DifferentiableAt ℝ (gradient (h i)) a :=
    differentiableAt_gradient_of_contDiffAt_two (hh i)
  have hgd (j : κ) : DifferentiableAt ℝ (gradient (g j)) a :=
    differentiableAt_gradient_of_contDiffAt_two (hg j)
  have hLp : Tendsto (fun k => L (y k) (q k)) atTop (𝓝 (L a P)) := by
    unfold L vectorLagrangian
    refine ((hF.continuousAt.tendsto.comp hy).add (tendsto_finsetSum _ fun i _ => ?_)).add
      (tendsto_finsetSum _ fun j _ => ?_)
    · exact (hqμ i).smul ((hhd i).continuousAt.tendsto.comp hy)
    · exact (hqLam j).smul ((hgd j).continuousAt.tendsto.comp hy)
  have hkkt : IsVIKKTPoint F h g a (fun i => P (.inl i)) (fun j => P (.inr j)) := by
    refine isVIKKTPoint_iff.mpr ⟨ha, tendsto_nhds_unique hLp hLzero, fun j => ?_, fun j => ?_⟩
    · exact (le_min_iff.mp (hmin₀ j).ge).1
    · have hminj := hmin₀ j
      rcases le_total (P (.inr j)) (-g j a) with he | he
      · rw [min_eq_left he] at hminj
        rw [hminj, zero_mul]
      · rw [min_eq_right he, neg_eq_zero] at hminj
        rw [hminj, mul_zero]
  have hne (k : ℕ) : y k ≠ a := by
    intro he
    exact (ht k).ne' (by simp [t, he])
  have hgy (j : κ) : Tendsto (fun k => (g j (y k) - g j a) / t k) atTop
      (𝓝 (fderiv ℝ (g j) a d)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      tendsto_normalized_difference ((hg j).differentiableAt (by norm_num)).hasFDerivAt hy hne hdir
  have hEq (i : ι) : fderiv ℝ (h i) a d = 0 := by
    have hta := tendsto_normalized_difference
      ((hh i).differentiableAt (by norm_num)).hasFDerivAt hy hne hdir
    have htb : Tendsto (fun k => h i (y k) / t k) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs, abs_div]
      refine squeeze_zero (fun _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (fun k => ?_) hN
      rw [abs_of_pos (ht k)]
      exact div_le_div_of_nonneg_right ((hdatum k).2.1 i) (ht k).le
    exact tendsto_nhds_unique (by
      simpa only [(mem_feasible.mp ha).1 i, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
        using hta) htb
  have hIneq (j : κ) (hj : j ∈ activeSet g a) : fderiv ℝ (g j) a d ≤ 0 := by
    have hgy' : Tendsto (fun k => g j (y k) / t k) atTop (𝓝 (fderiv ℝ (g j) a d)) := by
      simpa only [mem_activeSet.mp hj, sub_zero] using hgy j
    have hh := (hscaled j).neg
    have hbound (k : ℕ) : g j (y k) / t k ≤ -(min (q k (.inr j)) (-g j (y k)) / t k) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith only [min_le_right (q k (.inr j)) (-g j (y k))])
        (ht k).le
    simpa only [neg_zero] using le_of_tendsto_of_tendsto' hgy' hh hbound
  have hPos (j : κ) (hj : j ∈ activeSet g a) (hpj : 0 < P (.inr j)) :
      fderiv ℝ (g j) a d = 0 := by
    have he : ∀ᶠ k in atTop, min (q k (.inr j)) (-g j (y k)) = -g j (y k) := by
      have hx := (hgc j).neg
      rw [mem_activeSet.mp hj, neg_zero] at hx
      filter_upwards [hx.eventually (ge_mem_nhds (half_pos hpj)),
        (hqLam j).eventually (le_mem_nhds (half_lt_self hpj))] with k h₁ h₂
      exact min_eq_right (h₁.trans h₂)
    have ht₁ : Tendsto (fun k => g j (y k) / t k) atTop (𝓝 (fderiv ℝ (g j) a d)) := by
      simpa only [mem_activeSet.mp hj, sub_zero] using hgy j
    have ht₂ : Tendsto (fun k => g j (y k) / t k) atTop (𝓝 0) := by
      have ht₂ := (hscaled j).neg
      rw [neg_zero] at ht₂
      apply ht₂.congr'
      filter_upwards [he] with k hk
      rw [hk, neg_div, neg_neg]
    exact tendsto_nhds_unique ht₁ ht₂
  let C := criticalConeAt (Constrained.feasible h g) a (-F a)
  have hdC : d ∈ C := by
    rw [show C = _ from criticalConeAt_eq_criticalCone_of_isVIKKTPoint hA hkkt]
    exact ⟨hEq, hPos, fun j hj _ => hIneq j hj⟩
  let A := fderiv ℝ (fun y => L y P) a
  let T (k : ℕ) := (t k)⁻¹ • (L (y k) (q k) - L a (q k))
  have hT : Tendsto T atTop (𝓝 (A d)) := by
    let Dh (i : ι) := fderiv ℝ (gradient (h i)) a
    let Dg (j : κ) := fderiv ℝ (gradient (g j)) a
    have htF := tendsto_normalized_difference hF.hasFDerivAt hy hne hdir
    have htH (i : ι) := (hqμ i).smul
      (tendsto_normalized_difference (hhd i).hasFDerivAt hy hne hdir)
    have htG (j : κ) := (hqLam j).smul
      (tendsto_normalized_difference (hgd j).hasFDerivAt hy hne hdir)
    have hh' := (htF.add (tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => htH i)).add
      (tendsto_finsetSum (Finset.univ : Finset κ) fun j _ => htG j)
    have hfH := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hhd i).hasFDerivAt.const_smul (P (.inl i)))
    have hfG := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (hgd j).hasFDerivAt.const_smul (P (.inr j)))
    have hf := (hF.hasFDerivAt.add hfH).add hfG
    have he : fderiv ℝ (fun y => L y P) a =
        fderiv ℝ F a + (∑ i, P (.inl i) • Dh i) + ∑ j, P (.inr j) • Dg j := hf.fderiv
    unfold A
    rw [he]
    simp only [add_apply, sum_apply, smul_apply]
    apply hh'.congr'
    filter_upwards with k
    dsimp only [T, L, vectorLagrangian, t]
    simp only [← Finset.smul_sum, smul_comm (q k _), smul_add, smul_sub, Finset.sum_sub_distrib]
    abel
  have hnormL : Tendsto (fun k => (t k)⁻¹ • L (y k) (q k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hN
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ht k), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hdatum k).1 (inv_nonneg.mpr (ht k).le)
  have hV : Tendsto (fun k => (t k)⁻¹ • L a (q k)) atTop (𝓝 (-A d)) := by
    have he := hnormL.sub hT
    simp only [zero_sub] at he
    apply he.congr'
    filter_upwards with k
    unfold T
    simp only [← smul_sub, sub_sub_cancel]
  have hInactive (j : κ) (hj : j ∉ activeSet g a) :
      Tendsto (fun k => q k (.inr j) / t k) atTop (𝓝 0) := by
    have hj₀ := hkkt.eq_zero_of_notMem_activeSet hj
    have hgj : g j a < 0 := lt_of_le_of_ne ((mem_feasible.mp ha).2 j)
      (fun hh => hj (mem_activeSet.mpr hh))
    have hl := (hgc j).neg
    have hqj := hqLam j
    rw [hj₀] at hqj
    apply (hscaled j).congr'
    filter_upwards [hqj.eventually (ge_mem_nhds (half_pos (neg_pos.mpr hgj))),
      hl.eventually (le_mem_nhds (half_lt_self (neg_pos.mpr hgj)))] with k hqj hgj'
    rw [min_eq_left (hqj.trans hgj')]
  have hStrict (j : κ) (hj : j ∈ activeSet g a) (hdj : fderiv ℝ (g j) a d < 0) :
      Tendsto (fun k => q k (.inr j) / t k) atTop (𝓝 0) := by
    have hgv : Tendsto (fun k => -g j (y k) / t k) atTop (𝓝 (-fderiv ℝ (g j) a d)) := by
      simpa only [mem_activeSet.mp hj, sub_zero, neg_div] using (hgy j).neg
    have hlt : 0 < -fderiv ℝ (g j) a d := neg_pos.mpr hdj
    apply (hscaled j).congr'
    filter_upwards [(hscaled j).eventually (gt_mem_nhds (half_pos hlt)),
      hgv.eventually (le_mem_nhds (half_lt_self hlt))] with k hk hgk
    have he : min (q k (.inr j)) (-g j (y k)) < -g j (y k) :=
      (div_lt_div_iff_of_pos_right (ht k)).mp (hk.trans_le hgk)
    have hn : q k (.inr j) ≤ -g j (y k) := by
      by_contra! HH
      rw [min_eq_right HH.le] at he
      exact he.false
    rw [min_eq_left hn]
  have hPair (w : E) (hw : w ∈ C) :
      Tendsto (fun k => ∑ j, (q k (.inr j) / t k) * fderiv ℝ (g j) a w) atTop
        (𝓝 (-inner ℝ (A d) w)) := by
    have hw' := mem_criticalConeAt.mp hw
    have hwLin := mem_linearizationCone_iff.mp (hA.2 ▸ hw'.1)
    have hwF : inner ℝ (F a) w = 0 := by
      rw [inner_neg_right, neg_eq_zero, real_inner_comm] at hw'
      exact hw'.2
    have hp : Tendsto (fun x : E => inner ℝ x w) (𝓝 (-A d)) (𝓝 (inner ℝ (-A d) w)) :=
      (continuous_id.inner continuous_const).tendsto _
    have ht := hp.comp hV
    rw [inner_neg_left] at ht
    apply ht.congr'
    filter_upwards with k
    change inner ℝ ((t k)⁻¹ • L a (q k)) w = _
    have hgrad (f : E → ℝ) : inner ℝ (gradient f a) w = fderiv ℝ f a w := by
      rw [← toDual_apply_apply, toDual_gradient]
    simp only [L, vectorLagrangian, real_inner_smul_left, inner_add_left, sum_inner,
      hgrad, hwLin.1, mul_zero, Finset.sum_const_zero, add_zero, hwF, zero_add,
      Finset.mul_sum, div_eq_inv_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hDual (w : E) (hw : w ∈ C) : 0 ≤ inner ℝ (A d) w := by
    have hwLin := mem_linearizationCone_iff.mp (hA.2 ▸ (mem_criticalConeAt.mp hw).1)
    let b (j : κ) (k : ℕ) :=
      if j ∈ activeSet g a then min (q k (.inr j)) (-g j (y k)) / t k
        else q k (.inr j) / t k
    have hb (j : κ) : Tendsto (b j) atTop (𝓝 0) := by
      by_cases hj : j ∈ activeSet g a
      · simpa only [b, ite_eq_left hj] using hscaled j
      · simpa only [b, ite_eq_right hj] using hInactive j hj
    have hlimb : Tendsto (fun k => ∑ j, b j k * fderiv ℝ (g j) a w) atTop (𝓝 0) := by
      simpa only [zero_mul, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun j _ => (hb j).mul_const (fderiv ℝ (g j) a w))
    have hl := le_of_tendsto_of_tendsto' (hPair w hw) hlimb (fun k => Finset.sum_le_sum
      (fun j _ => by
        by_cases hj : j ∈ activeSet g a
        · simp only [b, ite_eq_left hj]
          exact mul_le_mul_of_nonpos_right
            (div_le_div_of_nonneg_right (min_le_left _ _) (ht k).le) (hwLin.2 j hj)
        · simp only [b, ite_eq_right hj, le_refl]))
    exact neg_nonpos.mp hl
  have hort : inner ℝ (A d) d = 0 := by
    have hzero : Tendsto (fun k => ∑ j, (q k (.inr j) / t k) * fderiv ℝ (g j) a d) atTop
        (𝓝 0) := by
      have hrow (j : κ) : Tendsto (fun k => (q k (.inr j) / t k) * fderiv ℝ (g j) a d) atTop
          (𝓝 0) := by
        by_cases hj : j ∈ activeSet g a
        · rcases (hIneq j hj).lt_or_eq with hj' | hj'
          · simpa only [zero_mul] using (hStrict j hj hj').mul_const (fderiv ℝ (g j) a d)
          · simp only [hj', mul_zero]; exact tendsto_const_nhds
        · simpa only [zero_mul] using (hInactive j hj).mul_const (fderiv ℝ (g j) a d)
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hrow j)
    exact neg_eq_zero.mp (tendsto_nhds_unique (hPair d hdC) hzero)
  have hsol : IsVariationalInequalitySolution A 0 0 C d := by
    apply isVariationalInequalitySolution_zero_zero_iff.mpr
    refine ⟨hdC, fun w hw => ?_⟩
    rw [inner_sub_right, hort, sub_zero]
    exact hDual w hw
  have hzero := hR _ _ hkkt d hsol
  have hd₁ := mem_sphere_zero_iff_norm.mp hdp.1
  rw [hzero, norm_zero] at hd₁
  exact zero_ne_one hd₁

/-- The isolation conclusion of Proposition 6.2.7 of [facchinei2003finite].
The uniform multiplier bound near an MFCQ point allows the primal estimate
to apply to every nearby exact KKT point. -/
theorem proposition_6_2_7_isolated_kkt {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hq : IsMFCQPoint h g a)
    (hF : DifferentiableAt ℝ F a) (hh : ∀ i, ContDiffAt ℝ 2 (h i) a)
    (hg : ∀ j, ContDiffAt ℝ 2 (g j) a)
    (hR : ∀ μ lam, IsVIKKTPoint F h g a μ lam →
      ∀ d, IsVariationalInequalitySolution (fderiv ℝ (fun y => vectorLagrangian F h g y μ lam) a)
        0 0 (criticalConeAt (Constrained.feasible h g) a (-F a)) d → d = 0) :
    ∀ᶠ x in 𝓝 a, (∃ μ lam, IsVIKKTPoint F h g x μ lam) → x = a := by
  have hh₁ (i : ι) : ContDiffAt ℝ 1 (h i) a := (hh i).of_le (by norm_num)
  have hg₁ (j : κ) : ContDiffAt ℝ 1 (g j) a := (hg j).of_le (by norm_num)
  have hA := hq.isAbadiePoint (fun i => (hh₁ i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j => (hg₁ j).differentiableAt one_ne_zero)
  obtain ⟨C, hC, hbound⟩ := hq.eventually_mfcq_and_kktMultiplierSet_bounded hh₁ hg₁
    hF.continuousAt.continuousWithinAt
  let B := (Fintype.card (ι ⊕ κ) + 1 : ℝ) * C
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨c, _, δ, hδ, herr⟩ := proposition_6_2_7_primal hq.1 hA hF hh hg hR B
  filter_upwards [hbound, ball_mem_nhds a hδ] with x hx hxδ
  rintro ⟨μ, lam, hk⟩
  let p : M := WithLp.toLp 2 (Sum.elim μ lam)
  have hp₀ : ‖(μ, lam)‖ ≤ C := hx.2.2 (μ, lam) hk
  have hpcoord (i : ι ⊕ κ) : ‖p i‖ ≤ C := by
    cases i with
    | inl i =>
      exact (norm_le_pi_norm (f := μ) i).trans ((norm_fst_le (μ, lam)).trans hp₀)
    | inr j =>
      exact (norm_le_pi_norm (f := lam) j).trans ((norm_snd_le (μ, lam)).trans hp₀)
  have hp : ‖p‖ ≤ B := by
    apply (sq_le_sq₀ (norm_nonneg _) hB.le).mp
    rw [EuclideanSpace.norm_sq_eq]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ι ⊕ κ)))
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hpcoord i) 2)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    apply hsum.trans
    dsimp only [B]
    nlinarith only [sq_nonneg (Fintype.card (ι ⊕ κ) : ℝ), sq_nonneg C,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (ι ⊕ κ))) (sq_nonneg C),
      mul_nonneg (sq_nonneg (Fintype.card (ι ⊕ κ) : ℝ)) (sq_nonneg C)]
  have hz : kktResidual_6_2 F h g x p = 0 := by
    obtain ⟨hfeas, hstationary, hnonneg, hcomp⟩ := isVIKKTPoint_iff.mp hk
    have he : (fun i => h i x) = 0 := funext hfeas.1
    have hi : (fun j => min (lam j) (-g j x)) = 0 := by
      ext j
      change min (lam j) (-g j x) = 0
      rcases mul_eq_zero.mp (hcomp j) with hl | hg
      · rw [hl, min_eq_left (neg_nonneg.mpr (hfeas.2 j))]
      · rw [hg, neg_zero, min_eq_right (hnonneg j)]
    change ‖vectorLagrangian F h g x μ lam‖ + ‖(WithLp.toLp 2 (fun i => h i x) :
      EuclideanSpace ℝ ι)‖ + ‖(WithLp.toLp 2 (fun j => min (lam j) (-g j x)) :
      EuclideanSpace ℝ κ)‖ = 0
    simp only [hstationary, he, hi, WithLp.toLp_zero, norm_zero, add_zero]
  have hle := herr x p (by have hd : dist x a < δ := hxδ; simpa only [dist_eq_norm] using hd.le) hp
  rw [hz, mul_zero, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

end FacchineiPang.Chapter06
