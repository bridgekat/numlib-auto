/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Subproblem.MinimizerCurve
import Numlib.Optimization.Subproblem.Multiplier

/-!
# Minimizer curves of regularized quadratic models

Let $E$ be a finite-dimensional real inner product space, $H$ a symmetric operator, $g \ne 0$,
$t(s) = \langle g, s\rangle + \frac12 \langle s, H s\rangle$ (`Subproblem.quadModel g H`) and
$p \ge 2$, so that the regularized model $m_\sigma = t + \frac{\sigma}{p+1}\|s\|^{p+1}$ is
`Subproblem.regModel g H σ (p + 1)`. Theorem 2 of [cartis2026efficient] ($p = 2$) states that the
global minimizers of $m_\sigma$ are persistent regularized minimizers. This file proves the
stronger and more general statement: for $p \ge 2$ and $\sigma > 0$, every global minimizer of
$m_\sigma$ lies on a minimizer curve that persists from $0$ and consists of global minimizers.

## Main definitions

* `Subproblem.regWeight`: the weight $\sigma_1(\lambda) = \lambda / \|s(\lambda)\|^{p-1}$ of (48)
  of [cartis2026efficient].

## Main results

* `Subproblem.isMinOn_regularized_step`: $s(\lambda)$ is a global minimizer of
  $m_{\sigma_1(\lambda)}$.
* `Subproblem.strictMonoOn_regWeight`: $\sigma_1$ is continuous, strictly increasing and
  unbounded ((49)).
* `Subproblem.tendsto_regWeight_shiftThreshold`: the limit of $\sigma_1$ at the threshold ((53)).
* `Subproblem.exists_isMinimizerCurve_of_isMinOn_regularized_quadModel`: Theorem 2, generalized.
* `Subproblem.isPersistentRegularizedMinimizer_of_isMinOn_regularized_quadModel`: Theorem 2 in
  the form of the source.

## Proof outline

Let $\lambda_s = \max\{0, -\lambda_1\}$ and $s(\lambda) = -(H + \lambda I)^{-1} g$. A global
minimizer $s_*$ of $m_\sigma$ solves $(H + \lambda_* I) s_* = -g$ with $H + \lambda_* I \succeq 0$
and $\lambda_* = \sigma \|s_*\|^{p-1} \ge \lambda_s$ (Theorem 8.2.8 of [cartis2022evaluation]).
The inverse of $\sigma_1$ maps $(c, \infty)$, where $c$ is the limit of $\sigma_1$ at
$\lambda_s$, onto $(\lambda_s, \infty)$, and $\tau \mapsto s(\sigma_1^{-1}(\tau))$ is a curve of
global minimizers. If $c = 0$ this curve is defined on $(0, \infty)$. Otherwise
$\lambda_s = -\lambda_1 > 0$, $g \perp K = \ker(H + \lambda_s I)$ and $c = \sigma_s =
\lambda_s / \|s_s\|^{p-1}$ for the minimum-norm solution $s_s$; for a unit vector $v \in K$ and
$\tau \in (0, \sigma_s]$ the point $s_s + \alpha v$ with $\|s_s + \alpha v\| =
(\lambda_s / \tau)^{1/(p-1)}$, $\alpha \ge 0$, is a global minimizer of $m_\tau$, and the two
branches meet continuously at $\sigma_s$ in $s_s$. When $\lambda_* = \lambda_s$ the vector $v$ is
the direction of $s_* - s_s \in K$.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace Subproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : E →L[ℝ] E} {g : E} {p : ℕ}

/-! ### Auxiliary facts -/

omit [FiniteDimensional ℝ E] in
/-- For $p \ge 2$, the exponent $r - 2$ of `Subproblem.regModel` with $r = p + 1$ is the natural
number $p - 1$. -/
private theorem rpow_sub_two_eq (hp : 2 ≤ p) (x : ℝ) :
    x ^ ((p : ℝ) + 1 - 2) = x ^ (p - 1) := by
  have : ((p : ℝ) + 1 - 2) = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this, Real.rpow_natCast]

/-- For $p \ge 2$, the exponent $r = p + 1$ satisfies $r > 2$. -/
private theorem two_lt_cast_add_one (hp : 2 ≤ p) : (2 : ℝ) < (p : ℝ) + 1 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- For $g \ne 0$ and $\lambda > -\lambda_1$, the step $s(\lambda)$ is nonzero. -/
private theorem norm_step_pos {hH : (H : E →ₗ[ℝ] E).IsSymmetric} (hg : g ≠ 0) {lam : ℝ}
    (hlam : -leftmost hH < lam) : 0 < ‖step g H lam‖ := by
  have := secular_pos (hH := hH) hg hlam
  rw [secular] at this
  exact norm_pos_iff.2 fun h => by simp [h] at this

/-- For $g \ne 0$, the norm of the step $s(\lambda)$ is antitone on $(-\lambda_1, \infty)$. -/
private theorem norm_step_le {hH : (H : E →ₗ[ℝ] E).IsSymmetric} (hg : g ≠ 0) {a b : ℝ}
    (ha : -leftmost hH < a) (hab : a ≤ b) : ‖step g H b‖ ≤ ‖step g H a‖ := by
  have h := ((secular_shape (hH := hH) hg 1).2.2.1).antitoneOn ha (ha.trans_le hab) hab
  rw [secular, secular] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The step $s(\lambda)$ is continuous at every $\lambda > -\lambda_1$. -/
private theorem continuousAt_step (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {lam : ℝ}
    (hlam : -leftmost hH < lam) : ContinuousAt (step g H) lam := by
  have hev : particular hH g =ᶠ[𝓝 lam] step g H :=
    Filter.eventually_of_mem (Ioi_mem_nhds hlam) fun x hx =>
      (particular_spec (hH := hH) (g := g) x).2.2 hx
  refine ContinuousAt.congr ?_ hev
  have hne : ∀ i, lam + hH.eigenvalues rfl i ≠ 0 := fun i => by
    have := leftmost_le_eigenvalues (hH := hH) i; linarith
  have : Tendsto (fun x => ∑ i, (⟪hH.eigenvectorBasis rfl i, g⟫ /
      (x + hH.eigenvalues rfl i)) • hH.eigenvectorBasis rfl i) (𝓝 lam)
      (𝓝 (∑ i, (⟪hH.eigenvectorBasis rfl i, g⟫ /
      (lam + hH.eigenvalues rfl i)) • hH.eigenvectorBasis rfl i)) :=
    tendsto_finsetSum _ fun i _ =>
      ((continuousAt_const.div (continuousAt_id.add continuousAt_const) (hne i)).smul
        continuousAt_const).tendsto
  exact this.neg

/-- The inverse of a continuous strictly increasing function $f$ on $(a, \infty)$ with
$f \to b$ at $a^+$ and $f \to \infty$ at $\infty$: a continuous function $h$ on $(b, \infty)$
with values in $(a, \infty)$, inverse to $f$, with $h \to a^+$ at $b^+$. -/
private theorem exists_inverse {f : ℝ → ℝ} {a b : ℝ} (hmono : StrictMonoOn f (Ioi a))
    (hcont : ContinuousOn f (Ioi a)) (hlim : Tendsto f (𝓝[>] a) (𝓝 b))
    (htop : Tendsto f atTop atTop) :
    ∃ h : ℝ → ℝ, (∀ τ ∈ Ioi b, h τ ∈ Ioi a ∧ f (h τ) = τ) ∧
      (∀ x ∈ Ioi a, f x ∈ Ioi b ∧ h (f x) = x) ∧ ContinuousOn h (Ioi b) ∧
      Tendsto h (𝓝[>] b) (𝓝[>] a) := by
  have hfb : ∀ x ∈ Ioi a, b < f x := fun x hx => by
    have hx' : a < (a + x) / 2 := by simp only [mem_Ioi] at hx; linarith
    have hy : (a + x) / 2 ∈ Ioi a := hx'
    have hlt : f ((a + x) / 2) < f x := hmono hy hx (by simp only [mem_Ioi] at hx; linarith)
    refine lt_of_le_of_lt (le_of_tendsto hlim ?_) hlt
    filter_upwards [Ioo_mem_nhdsGT hx'] with z hz
    exact hmono.monotoneOn hz.1 hy hz.2.le
  have hsurj : ∀ τ ∈ Ioi b, ∃ x ∈ Ioi a, f x = τ := fun τ hτ => by
    obtain ⟨z₁, hz₁, hz₁a⟩ :=
      ((hlim.eventually (gt_mem_nhds hτ)).and self_mem_nhdsWithin).exists
    obtain ⟨z₂, hz₂, hz₁₂⟩ := ((htop.eventually (eventually_gt_atTop τ)).and
      (eventually_ge_atTop z₁)).exists
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hz₁₂
      (hcont.mono fun y hy => lt_of_lt_of_le hz₁a hy.1) ⟨hz₁.le, hz₂.le⟩
    exact ⟨x, lt_of_lt_of_le hz₁a hx.1, hfx⟩
  refine ⟨Function.invFunOn f (Ioi a), fun τ hτ =>
    ⟨Function.invFunOn_mem (hsurj τ hτ), Function.invFunOn_eq (hsurj τ hτ)⟩, fun x hx =>
    ⟨hfb x hx, hmono.injOn.leftInvOn_invFunOn hx⟩, ?_, ?_⟩
  · have hmem : ∀ τ ∈ Ioi b, Function.invFunOn f (Ioi a) τ ∈ Ioi a := fun τ hτ =>
      Function.invFunOn_mem (hsurj τ hτ)
    have hmon : MonotoneOn (Function.invFunOn f (Ioi a)) (Ioi b) := fun τ₁ h₁ τ₂ h₂ h12 => by
      rw [← hmono.le_iff_le (hmem τ₁ h₁) (hmem τ₂ h₂), Function.invFunOn_eq (hsurj τ₁ h₁),
        Function.invFunOn_eq (hsurj τ₂ h₂)]
      exact h12
    intro τ hτ
    refine (continuousAt_of_monotoneOn_of_image_mem_nhds hmon (Ioi_mem_nhds hτ) ?_)
      |>.continuousWithinAt
    refine mem_of_superset (Ioi_mem_nhds (hmem τ hτ)) fun x hx => ?_
    exact ⟨f x, hfb x hx, hmono.injOn.leftInvOn_invFunOn hx⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩,
      eventually_nhdsWithin_of_forall fun τ hτ => Function.invFunOn_mem (hsurj τ hτ)⟩
    · exact eventually_nhdsWithin_of_forall fun τ hτ =>
        hc.trans (Function.invFunOn_mem (hsurj τ hτ))
    · filter_upwards [Ioo_mem_nhdsGT (hfb c hc)] with τ hτ
      rw [← hmono.lt_iff_lt (Function.invFunOn_mem (hsurj τ hτ.1)) hc,
        Function.invFunOn_eq (hsurj τ hτ.1)]
      exact hτ.2

/-- The weight $\sigma_1(\lambda) = \lambda / \|s(\lambda)\|^{p-1}$ of (48) of
[cartis2026efficient], for which the step $s(\lambda) = -(H + \lambda I)^{-1} g$
(`Subproblem.step`) is a global minimizer of $m_{\sigma_1(\lambda)}$. -/
def regWeight (g : E) (H : E →L[ℝ] E) (p : ℕ) (lam : ℝ) : ℝ := lam / ‖step g H lam‖ ^ (p - 1)

/-- Let $H$ be symmetric, $g \ne 0$, $p \ge 2$ and $\lambda > \lambda_s$
(`Subproblem.shiftThreshold`). Then $s(\lambda)$ is a global minimizer of
$m_{\sigma_1(\lambda)}$. This is (48)–(50) of [cartis2026efficient]. -/
theorem isMinOn_regularized_step (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (hp : 2 ≤ p)
    {lam : ℝ} (hlam : shiftThreshold hH < lam) :
    IsMinOn (regularized (quadModel g H) p (regWeight g H p lam)) univ (step g H lam) := by
  have hlam' : -leftmost hH < lam := neg_leftmost_le_shiftThreshold.trans_lt hlam
  have hlam0 : 0 < lam := shiftThreshold_nonneg.trans_lt hlam
  have hd : 0 < ‖step g H lam‖ ^ (p - 1) := pow_pos (norm_step_pos hg hlam') _
  have hσ : 0 < regWeight g H p lam := div_pos hlam0 hd
  rw [regularized_quadModel_eq_regModel, isMinOn_regModel_iff hH hσ (two_lt_cast_add_one hp),
    rpow_sub_two_eq hp, regWeight, div_mul_cancel₀ _ hd.ne']
  exact ⟨(step_spec (hH := hH) hlam').1, isPositive_add_smul_of_le hlam'.le⟩

/-- (49) of [cartis2026efficient]: for symmetric $H$, $g \ne 0$ and $p \ge 2$, the weight
$\sigma_1$ is continuous and strictly increasing on $(\lambda_s, \infty)$, and
$\sigma_1(\lambda) \to \infty$ as $\lambda \to \infty$. The proof does not use $p \ge 2$. -/
theorem strictMonoOn_regWeight (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (_hp : 2 ≤ p) :
    StrictMonoOn (regWeight g H p) (Ioi (shiftThreshold hH)) ∧
      ContinuousOn (regWeight g H p) (Ioi (shiftThreshold hH)) ∧
      Tendsto (regWeight g H p) atTop atTop := by
  have hpos : ∀ lam ∈ Ioi (shiftThreshold hH), -leftmost hH < lam := fun lam h =>
    neg_leftmost_le_shiftThreshold.trans_lt h
  refine ⟨fun a ha b hb hab => ?_, fun lam h => ?_, ?_⟩
  · have ha0 : 0 < a := shiftThreshold_nonneg.trans_lt ha
    have hdb : 0 < ‖step g H b‖ ^ (p - 1) := pow_pos (norm_step_pos hg (hpos b hb)) _
    have hle : ‖step g H b‖ ^ (p - 1) ≤ ‖step g H a‖ ^ (p - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_step_le hg (hpos a ha) hab.le) _
    calc regWeight g H p a ≤ a / ‖step g H b‖ ^ (p - 1) :=
          div_le_div_of_nonneg_left ha0.le hdb hle
      _ < regWeight g H p b := div_lt_div_of_pos_right hab hdb
  · exact (continuousAt_id.div ((continuousAt_step hH (hpos lam h)).norm.pow _)
      (pow_pos (norm_step_pos hg (hpos lam h)) _).ne').continuousWithinAt
  · have h1 : ∀ᶠ lam in atTop, secular g H lam < 1 :=
      (secular_shape (hH := hH) hg 1).2.2.2.2.1.eventually (gt_mem_nhds one_pos)
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [h1, eventually_gt_atTop (shiftThreshold hH)] with lam h1 hl
    have hl0 : 0 < lam := shiftThreshold_nonneg.trans_lt hl
    have hn := norm_step_pos hg (hpos lam hl)
    have hn1 : ‖step g H lam‖ ≤ 1 := by
      rw [secular] at h1
      nlinarith [norm_nonneg (step g H lam)]
    have hd : ‖step g H lam‖ ^ (p - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hn1
    change lam ≤ lam / ‖step g H lam‖ ^ (p - 1)
    exact (le_div_iff₀ (pow_pos hn _)).2 (mul_le_of_le_one_right hl0.le hd)

open Classical in
/-- The limit of $\sigma_1$ at the threshold ((53) of [cartis2026efficient], corrected): for
symmetric $H$, $g \ne 0$ and $p \ge 2$, as $\lambda \downarrow \lambda_s$,
$\sigma_1(\lambda) \to \lambda_s / \|s_s\|^{p-1}$ if $g \perp \ker(H + \lambda_s I)$, where
$s_s = -(H + \lambda_s I)^\dagger g$ is `Subproblem.particular hH g λ_s`, and
$\sigma_1(\lambda) \to 0$ otherwise. (The first limit is $0$ as well when $\lambda_s = 0$.) -/
theorem tendsto_regWeight_shiftThreshold (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    (hp : 2 ≤ p) :
    Tendsto (regWeight g H p) (𝓝[>] (shiftThreshold hH))
      (𝓝 (if g ∈ (LinearMap.ker
          ((H + shiftThreshold hH • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E))ᗮ then
        shiftThreshold hH / ‖particular hH g (shiftThreshold hH)‖ ^ (p - 1) else 0)) := by
  rcases (shiftThreshold_nonneg (hH := hH)).eq_or_lt with h0 | h0
  · -- `λ_s = 0`: the limit is `0`, by comparison with `λ / ‖s(1)‖ ^ (p - 1)`.
    have h0' : shiftThreshold hH = 0 := h0.symm
    have hlim : Tendsto (regWeight g H p) (𝓝[>] (shiftThreshold hH)) (𝓝 0) := by
      rw [h0']
      have hL : ∀ lam, 0 < lam → -leftmost hH < lam := fun lam hl =>
        (neg_leftmost_le_shiftThreshold.trans h0'.le).trans_lt hl
      have hup : Tendsto (fun lam => lam / ‖step g H 1‖ ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
        have := ((continuous_id.div_const (‖step g H 1‖ ^ (p - 1))).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · exact eventually_nhdsWithin_of_forall fun lam hl =>
          div_nonneg (le_of_lt hl) (pow_nonneg (norm_nonneg _) _)
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with lam hl
        exact div_le_div_of_nonneg_left hl.1.le (pow_pos (norm_step_pos hg (hL 1 one_pos)) _)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_step_le hg (hL lam hl.1) hl.2.le) _)
    convert hlim using 2
    split_ifs <;> simp [h0']
  · -- `λ_s = -λ₁ > 0`
    have hL : shiftThreshold hH = -leftmost hH := by
      have h := h0
      rw [shiftThreshold] at h ⊢
      rcases le_total 0 (-leftmost hH) with h' | h'
      · exact max_eq_right h'
      · rw [max_eq_left h'] at h; exact absurd h (lt_irrefl 0)
    rw [hL]
    split_ifs with hK
    · obtain ⟨hst, -⟩ := (tendsto_step_threshold (hH := hH)).1 hK
      have hss : particular hH g (-leftmost hH) ≠ 0 := by
        intro h
        have := ((particular_spec (hH := hH) (g := g) (-leftmost hH)).2.1 hK).1
        rw [h, map_zero] at this
        exact hg (neg_eq_zero.1 this.symm)
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).div (hst.norm.pow _)
        (pow_ne_zero _ (norm_ne_zero_iff.2 hss))
    · have hsec := (tendsto_step_threshold (hH := hH)).2 hK
      have hn : Tendsto (fun lam => ‖step g H lam‖) (𝓝[>] (-leftmost hH)) atTop := by
        refine (Real.tendsto_sqrt_atTop.comp hsec).congr fun lam => ?_
        simp [secular, Real.sqrt_sq (norm_nonneg _)]
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).div_atTop
        ((tendsto_pow_atTop (by omega : p - 1 ≠ 0)).comp hn)

/-! ### The two branches of the curve -/

/-- If $\lambda_s > 0$, then $\lambda_s = -\lambda_1$. -/
private theorem shiftThreshold_eq_of_pos {hH : (H : E →ₗ[ℝ] E).IsSymmetric}
    (h : 0 < shiftThreshold hH) : shiftThreshold hH = -leftmost hH := by
  rw [shiftThreshold] at h ⊢
  rcases le_total 0 (-leftmost hH) with h' | h'
  · exact max_eq_right h'
  · rw [max_eq_left h'] at h; exact absurd h (lt_irrefl 0)

/-- If $g \ne 0$ and $g \perp \ker(H + \lambda I)$, the minimum-norm solution of
$(H + \lambda I) x = -g$ is nonzero. -/
private theorem particular_ne_zero {hH : (H : E →ₗ[ℝ] E).IsSymmetric} (hg : g ≠ 0) {lam : ℝ}
    (hK : g ∈ (LinearMap.ker ((H + lam • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E))ᗮ) :
    particular hH g lam ≠ 0 := by
  intro h
  have := ((particular_spec (hH := hH) (g := g) lam).2.1 hK).1
  rw [h, map_zero] at this
  exact hg (neg_eq_zero.1 this.symm)

/-- The easy branch: the inverse $h$ of $\sigma_1$ on $(c, \infty)$, where $c$ is the limit of
$\sigma_1$ at $\lambda_s$, gives a continuous curve $\tau \mapsto s(h(\tau))$ of global minimizers
of $m_\tau$. -/
private theorem exists_easyBranch (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (hp : 2 ≤ p)
    {c : ℝ} (hc : Tendsto (regWeight g H p) (𝓝[>] (shiftThreshold hH)) (𝓝 c)) :
    ∃ h : ℝ → ℝ, (∀ τ ∈ Ioi c, shiftThreshold hH < h τ ∧ regWeight g H p (h τ) = τ) ∧
      (∀ lam ∈ Ioi (shiftThreshold hH), c < regWeight g H p lam ∧
        h (regWeight g H p lam) = lam) ∧
      ContinuousOn (fun τ => step g H (h τ)) (Ioi c) ∧
      Tendsto h (𝓝[>] c) (𝓝[>] (shiftThreshold hH)) ∧
      ∀ τ ∈ Ioi c, IsMinOn (regularized (quadModel g H) p τ) univ (step g H (h τ)) := by
  obtain ⟨hmono, hcont, htop⟩ := strictMonoOn_regWeight hH hg hp
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_inverse hmono hcont hc htop
  refine ⟨h, h1, h2, fun τ hτ => ?_, h4, fun τ hτ => ?_⟩
  · exact ((continuousAt_step hH (neg_leftmost_le_shiftThreshold.trans_lt (h1 τ hτ).1)).comp
      (h3.continuousAt (Ioi_mem_nhds hτ))).continuousWithinAt
  · have := isMinOn_regularized_step hH hg hp (h1 τ hτ).1
    rwa [(h1 τ hτ).2] at this

/-- The hard branch: let $\lambda_s > 0$, $g \perp K = \ker(H + \lambda_s I)$, $s_s$ the
minimum-norm solution, $v \in K$ a unit vector and $0 < \tau \le \lambda_s / \|s_s\|^{p-1}$.
With $\rho = (\lambda_s / \tau)^{1/(p-1)}$, the point $s_s + \sqrt{\rho^2 - \|s_s\|^2}\, v$ is a
global minimizer of $m_\tau$. -/
private theorem isMinOn_hardBranch (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hp : 2 ≤ p)
    (hK : g ∈ (LinearMap.ker ((H + shiftThreshold hH • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E))ᗮ) {v : E}
    (hv : v ∈ LinearMap.ker ((H + shiftThreshold hH • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E))
    (hv1 : ‖v‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    (hτs : τ ≤ shiftThreshold hH / ‖particular hH g (shiftThreshold hH)‖ ^ (p - 1)) :
    IsMinOn (regularized (quadModel g H) p τ) univ (particular hH g (shiftThreshold hH) +
      √(((shiftThreshold hH / τ) ^ ((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 -
        ‖particular hH g (shiftThreshold hH)‖ ^ 2) • v) := by
  set ls := shiftThreshold hH
  set ss := particular hH g ls
  have hp1 : p - 1 ≠ 0 := by omega
  have hss : ‖ss‖ ≤ (ls / τ) ^ ((p - 1 : ℕ) : ℝ)⁻¹ := by
    rw [← Real.pow_rpow_inv_natCast (norm_nonneg ss) hp1]
    refine Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) ?_ (by positivity)
    rcases (pow_nonneg (norm_nonneg ss) (p - 1)).eq_or_lt with h | h
    · rw [← h]; exact div_nonneg shiftThreshold_nonneg hτ.le
    · rw [le_div_iff₀ h] at hτs
      rw [le_div_iff₀ hτ]; linarith
  have hsq : ((ls / τ) ^ ((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 = (ls / τ) ^ (2 / ((p : ℝ) + 1 - 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg shiftThreshold_nonneg hτ.le)]
    congr 1
    have : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    rw [Nat.cast_sub (by omega), Nat.cast_one, show (p : ℝ) + 1 - 2 = (p : ℝ) - 1 by ring]
    field_simp
    norm_num
  rw [regularized_quadModel_eq_regModel]
  refine isMinOn_regModel_of_hardCase (hH := hH) hτ (two_lt_cast_add_one hp)
    shiftThreshold_nonneg neg_leftmost_le_shiftThreshold hK (Submodule.smul_mem _ _ hv) ?_
  have horth : ⟪ss, √(((ls / τ) ^ ((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 - ‖ss‖ ^ 2) • v⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.smul_mem _ _ hv)
      (particular_spec (hH := hH) (g := g) ls).1
  rw [show particular hH g ls = ss from rfl, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth,
    norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_mul_abs_self,
    Real.mul_self_sqrt (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hss 2)), ← hsq]
  ring

/-- The glued curve: if $\lambda_s > 0$ and $g \perp K = \ker(H + \lambda_s I)$, then for every
unit vector $v \in K$ the easy branch on $[\sigma_s, \infty)$ and the hard branch on
$(0, \sigma_s]$, $\sigma_s = \lambda_s / \|s_s\|^{p-1}$, form a minimizer curve on $(0, \infty)$
of global minimizers. -/
private theorem exists_gluedCurve (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (hp : 2 ≤ p)
    (hls : 0 < shiftThreshold hH)
    (hK : g ∈ (LinearMap.ker ((H + shiftThreshold hH • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E))ᗮ) {v : E}
    (hv : v ∈ LinearMap.ker ((H + shiftThreshold hH • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E))
    (hv1 : ‖v‖ = 1) :
    ∃ ψ : ℝ → E, IsMinimizerCurve (quadModel g H) p (Ioi 0) ψ ∧
      (∀ τ ∈ Ioi 0, IsMinOn (regularized (quadModel g H) p τ) univ (ψ τ)) ∧
      (∀ lam ∈ Ioi (shiftThreshold hH), ψ (regWeight g H p lam) = step g H lam) ∧
      (∀ τ ∈ Ioc 0 (shiftThreshold hH / ‖particular hH g (shiftThreshold hH)‖ ^ (p - 1)),
        ψ τ = particular hH g (shiftThreshold hH) +
          √(((shiftThreshold hH / τ) ^ ((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 -
            ‖particular hH g (shiftThreshold hH)‖ ^ 2) • v) := by
  have hL := shiftThreshold_eq_of_pos hls
  have hss := particular_ne_zero (hH := hH) hg hK
  have hc := tendsto_regWeight_shiftThreshold hH hg hp
  simp only [hK, ↓reduceIte] at hc
  have hst : Tendsto (step g H) (𝓝[>] (shiftThreshold hH))
      (𝓝 (particular hH g (shiftThreshold hH))) := by
    have hK' := hK
    rw [hL] at hK' ⊢
    exact ((tendsto_step_threshold (hH := hH)).1 hK').1
  set ls := shiftThreshold hH
  set ss := particular hH g ls
  have hp1 : p - 1 ≠ 0 := by omega
  have hd : 0 < ‖ss‖ ^ (p - 1) := pow_pos (norm_pos_iff.2 hss) _
  set σs := ls / ‖ss‖ ^ (p - 1)
  have hσs : 0 < σs := div_pos hls hd
  obtain ⟨h, h1, h2, hcont, hlim, hmin⟩ := exists_easyBranch hH hg hp hc
  set hard : ℝ → E := fun τ => ss + √(((ls / τ) ^ ((p - 1 : ℕ) : ℝ)⁻¹) ^ 2 - ‖ss‖ ^ 2) • v
  set ψ : ℝ → E := fun τ => if τ ≤ σs then hard τ else step g H (h τ)
  have hψσs : ψ σs = ss := by
    have h1 : ls / σs = ‖ss‖ ^ (p - 1) := by simp only [σs]; field_simp
    simp only [ψ, hard, le_refl, ↓reduceIte, h1, Real.pow_rpow_inv_natCast (norm_nonneg ss) hp1,
      sub_self, Real.sqrt_zero, zero_smul, add_zero]
  have hcontHard : ContinuousOn hard (Ioi 0) := fun τ hτ => by
    have hτ' : (0 : ℝ) < τ := hτ
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.add
      (((((continuousAt_const.div continuousAt_id hτ'.ne').rpow_const
        (Or.inl (div_pos hls hτ').ne')).pow 2).sub continuousAt_const).sqrt.smul continuousAt_const)
  have hminψ : ∀ τ ∈ Ioi 0, IsMinOn (regularized (quadModel g H) p τ) univ (ψ τ) := by
    intro τ hτ
    by_cases hτs : τ ≤ σs
    · simp only [ψ, hτs, ↓reduceIte]
      exact isMinOn_hardBranch hH hp hK hv hv1 hτ hτs
    · simp only [ψ, hτs, ↓reduceIte]
      exact hmin τ (not_le.1 hτs)
  have hC1 : IsMinimizerCurve (quadModel g H) p (Ioc 0 σs) ψ :=
    ⟨⟨σs, hσs, le_rfl⟩, ordConnected_Ioc, fun τ hτ => le_of_lt hτ.1,
      (hcontHard.mono Ioc_subset_Ioi_self).congr fun τ hτ => by simp only [ψ, hτ.2, ↓reduceIte],
      fun τ hτ => (hminψ τ hτ.1).isLocalMin univ_mem⟩
  have hC2 : IsMinimizerCurve (quadModel g H) p (Ici σs) ψ := by
    refine ⟨⟨σs, mem_Ici.2 le_rfl⟩, ordConnected_Ici, fun τ hτ => hσs.le.trans hτ, fun τ hτ => ?_,
      fun τ hτ => (hminψ τ (hσs.trans_le hτ)).isLocalMin univ_mem⟩
    rcases (show σs ≤ τ from hτ).eq_or_lt with rfl | hlt
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hψσs]
      refine (hst.comp hlim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [ψ, Function.comp_apply, not_le.2 (show σs < x from hx), ↓reduceIte]
    · refine ContinuousAt.continuousWithinAt ?_
      refine (hcont.continuousAt (Ioi_mem_nhds hlt)).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with x hx
      simp only [ψ, not_le.2 (show σs < x from hx), ↓reduceIte]
  refine ⟨ψ, ?_, hminψ, fun lam hlam => ?_, fun τ hτ => by simp only [ψ, hard, hτ.2, ↓reduceIte]⟩
  · have := hC1.union hC2 ⟨σs, ⟨hσs, le_rfl⟩, mem_Ici.2 le_rfl⟩
    rwa [Ioc_union_Ici_eq_Ioi hσs] at this
  · simp only [ψ, not_le.2 (h2 lam hlam).1, ↓reduceIte, (h2 lam hlam).2]

/-- **Theorem 2** of [cartis2026efficient], corrected and generalized. Let $E$ be
finite-dimensional, $H$ symmetric, $g \ne 0$, $p \ge 2$, $\sigma > 0$, and let $s_*$ be a global
minimizer of $m_\sigma = t + \frac{\sigma}{p+1}\|s\|^{p+1}$ with
$t(s) = \langle g, s \rangle + \frac12 \langle s, H s \rangle$. Then there is a minimizer curve
$(I, \psi)$ of $t$ that persists from $0$, with $\sigma \in I$, $\psi(\sigma) = s_*$, and
$\psi(\tau)$ a global minimizer of $m_\tau$ for every $\tau \in I$. -/
theorem exists_isMinimizerCurve_of_isMinOn_regularized_quadModel
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (hp : 2 ≤ p) {σ : ℝ} (hσ : 0 < σ) {s : E}
    (hs : IsMinOn (regularized (quadModel g H) p σ) univ s) :
    ∃ (I : Set ℝ) (ψ : ℝ → E), IsMinimizerCurve (quadModel g H) p I ψ ∧ PersistsFrom I 0 ∧
      σ ∈ I ∧ ψ σ = s ∧ ∀ τ ∈ I, IsMinOn (regularized (quadModel g H) p τ) univ (ψ τ) := by
  have : Nontrivial E := ⟨⟨g, 0, hg⟩⟩
  have hr := two_lt_cast_add_one hp
  have hs' := hs
  rw [regularized_quadModel_eq_regModel] at hs'
  obtain ⟨hle, hker, -, hstepc⟩ := shiftThreshold_le_of_isMinOn_regModel (hH := hH) hσ hr hs'
  have hclass := (multiplier_classification_of_regularization (hH := hH) hσ hr hs').1.1
  obtain ⟨hshift, -⟩ := (isMinOn_regModel_iff hH hσ hr).1 hs'
  rw [rpow_sub_two_eq hp] at hle hker hstepc hshift hclass
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hshift
    exact hg (neg_eq_zero.1 hshift.symm)
  have hn : 0 < ‖s‖ ^ (p - 1) := pow_pos (norm_pos_iff.2 hs0) _
  have hμ0 : 0 < σ * ‖s‖ ^ (p - 1) := mul_pos hσ hn
  have heasy : shiftThreshold hH < σ * ‖s‖ ^ (p - 1) →
      s = step g H (σ * ‖s‖ ^ (p - 1)) ∧ regWeight g H p (σ * ‖s‖ ^ (p - 1)) = σ := fun h => by
    have hs1 := (hstepc (neg_leftmost_le_shiftThreshold.trans_lt h)).2
    refine ⟨hs1, ?_⟩
    rw [regWeight, ← hs1]
    field_simp
  by_cases hii : 0 < shiftThreshold hH ∧
      g ∈ (LinearMap.ker ((H + shiftThreshold hH • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E))ᗮ
  · obtain ⟨hls, hK⟩ := hii
    have hL := shiftThreshold_eq_of_pos hls
    have hKne : LinearMap.ker ((H + shiftThreshold hH • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ ⊥ := by
      rw [hL]; exact ker_add_neg_leftmost_ne_bot
    obtain ⟨v₀, hv₀K, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    have hv₁K := Submodule.smul_mem _ ‖v₀‖⁻¹ hv₀K
    have hv₁ : ‖‖v₀‖⁻¹ • v₀‖ = 1 := norm_smul_inv_norm hv₀
    rcases hle.lt_or_eq with hlt | heq
    · -- easy case: `s = s(μ)`
      obtain ⟨ψ, hψ, hmin, hstep, -⟩ := exists_gluedCurve hH hg hp hls hK hv₁K hv₁
      obtain ⟨hs1, hσ1⟩ := heasy hlt
      exact ⟨Ioi 0, ψ, hψ, subset_rfl, hσ,
        by rw [← hσ1, hstep (σ * ‖s‖ ^ (p - 1)) hlt, ← hs1], hmin⟩
    · -- hard case: `μ = λ_s`, `s = s_s + w` with `w ∈ ker(H + λ_s I)`
      rw [← heq] at hker
      set K := LinearMap.ker ((H + shiftThreshold hH • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E)
      set ss := particular hH g (shiftThreshold hH)
      have horth : ⟪ss, s - ss⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal hker (particular_spec (hH := hH) (g := g) _).1
      have hnorm : ‖s‖ ^ 2 = ‖ss‖ ^ 2 + ‖s - ss‖ ^ 2 := by
        have := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
        rw [add_sub_cancel] at this
        rw [sq, sq, sq, this]
      have hss_le : ‖ss‖ ≤ ‖s‖ := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
        rw [hnorm]; nlinarith [norm_nonneg (s - ss)]
      have hss := particular_ne_zero (hH := hH) hg hK
      have hσle : σ ≤ shiftThreshold hH / ‖ss‖ ^ (p - 1) := by
        rw [heq, mul_div_assoc]
        refine le_mul_of_one_le_right hσ.le ?_
        rw [one_le_div (pow_pos (norm_pos_iff.2 hss) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hss_le _
      obtain ⟨v, hvK, hv1, hvw⟩ : ∃ v ∈ K, ‖v‖ = 1 ∧ ‖s - ss‖ • v = s - ss := by
        by_cases hw0 : s - ss = 0
        · exact ⟨_, hv₁K, hv₁, by rw [hw0, norm_zero, zero_smul]⟩
        · refine ⟨‖s - ss‖⁻¹ • (s - ss), Submodule.smul_mem _ _ hker, norm_smul_inv_norm hw0, ?_⟩
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]
      obtain ⟨ψ, hψ, hmin, -, hhard⟩ := exists_gluedCurve hH hg hp hls hK hvK hv1
      refine ⟨Ioi 0, ψ, hψ, subset_rfl, hσ, ?_, hmin⟩
      have hρ : (shiftThreshold hH / σ) ^ ((p - 1 : ℕ) : ℝ)⁻¹ = ‖s‖ := by
        rw [heq, mul_div_cancel_left₀ _ hσ.ne', Real.pow_rpow_inv_natCast (norm_nonneg _)
          (by omega)]
      rw [hhard σ ⟨hσ, hσle⟩, hρ, hnorm, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _), hvw,
        add_sub_cancel]
  · -- no hard branch: `σ₁ → 0` at the threshold
    have hc := tendsto_regWeight_shiftThreshold hH hg hp
    have hc0 : Tendsto (regWeight g H p) (𝓝[>] (shiftThreshold hH)) (𝓝 0) := by
      split_ifs at hc with hK
      · have h0 : shiftThreshold hH = 0 :=
          le_antisymm (not_lt.1 fun h => hii ⟨h, hK⟩) shiftThreshold_nonneg
        rw [h0, zero_div] at hc
        rwa [h0]
      · exact hc
    obtain ⟨h, -, h2, hcont, -, hmin⟩ := exists_easyBranch hH hg hp hc0
    have hlt : shiftThreshold hH < σ * ‖s‖ ^ (p - 1) := by
      refine hle.lt_of_ne fun heq => hii ⟨heq ▸ hμ0, (hclass heq.symm).1⟩
    obtain ⟨hs1, hσ1⟩ := heasy hlt
    refine ⟨Ioi 0, fun τ => step g H (h τ), ⟨⟨1, mem_Ioi.2 one_pos⟩, ordConnected_Ioi,
      fun τ hτ => mem_Ici.2 (le_of_lt hτ), hcont, fun τ hτ => (hmin τ hτ).isLocalMin univ_mem⟩,
      subset_rfl, hσ, ?_, hmin⟩
    change step g H (h σ) = s
    rw [← hσ1, (h2 (σ * ‖s‖ ^ (p - 1)) hlt).2, ← hs1]

/-- **Theorem 2** of [cartis2026efficient] for $\sigma > 0$ and every $p \ge 2$: every global
minimizer of $m_\sigma$ is a persistent regularized minimizer of
$t(s) = \langle g, s \rangle + \frac12 \langle s, H s \rangle$. -/
theorem isPersistentRegularizedMinimizer_of_isMinOn_regularized_quadModel
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) (hp : 2 ≤ p) {σ : ℝ} (hσ : 0 < σ) {s : E}
    (hs : IsMinOn (regularized (quadModel g H) p σ) univ s) :
    IsPersistentRegularizedMinimizer (quadModel g H) p s := by
  obtain ⟨I, ψ, hψ, hI, hσI, hψσ, -⟩ :=
    exists_isMinimizerCurve_of_isMinOn_regularized_quadModel hH hg hp hσ hs
  rw [← hψσ]
  exact isPersistentRegularizedMinimizer_of_mem_image hψ ⟨0, hI⟩ hσI hσ

end Subproblem

end
