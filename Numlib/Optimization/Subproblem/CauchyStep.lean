/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Subproblem.Regularization

/-!
# The Cauchy step of the regularized model

Let $E$ be a real inner product space, $g \in E$, $H : E \to E$ a continuous linear operator and
$\sigma, r \in \mathbb{R}$, and let
$$m^R(s) = \langle g, s\rangle + \tfrac12\langle s, Hs\rangle + \tfrac{\sigma}{r}\|s\|^r$$
be the regularized model (`Subproblem.regModel g H σ r`). A **Cauchy step** is $s^C = -\alpha^C g$
with $\alpha^C \in \arg\min_{\alpha \ge 0} m^R(-\alpha g)$, as in (2.3) of [cartis2011adaptiveI]
and [cartis2011adaptiveII]. This file proves that Cauchy steps exist, and, for the cubic model
$r = 3$ of the ARC method, the Cauchy decrease of Lemma 2.1 of [cartis2011adaptiveI] and the
step-length bound of Lemma 2.2 of [cartis2011adaptiveI], which are (3.3) and (3.4) of
[cartis2011adaptiveII]. The decrease holds for every step whose model value is at most the
Cauchy value, and the length bound for every step with $m^R(s) \le 0$.

## Main definitions

* `Subproblem.IsRegCauchyStep`: $s$ is a Cauchy step of $m^R$.

## Main results

* `Subproblem.exists_isRegCauchyStep`: a Cauchy step exists for $\sigma > 0$ and $r > 2$.
* `Subproblem.regModel_nonpos_of_isRegCauchyStep`: $m^R(s^C) \le 0$.
* `Subproblem.IsRegCauchyStep.isMinOn_span`: a Cauchy step minimizes $m^R$ over the line
  $\mathbb{R} g$.
* `Subproblem.regModel_le_of_isRegCauchyStep`: the Cauchy decrease
  $m^R(s) \le -\frac{\|g\|}{6\sqrt2}\min\bigl(\frac{\|g\|}{1 + \|H\|},
  \frac12\sqrt{\|g\|/\sigma}\bigr)$ for $r = 3$.
* `Subproblem.regModel_le_five_twelfths_of_isRegCauchyStep`: the same with the sharper constant
  $5/12$ in place of $1/(6\sqrt2)$.
* `Subproblem.regModel_lt_zero_of_isRegCauchyStep`: for $g \ne 0$, $m^R(s) < 0$, which is (2.7)
  of [cartis2011adaptiveII].
* `Subproblem.norm_le_of_regModel_nonpos`: the step-length bound
  $\|s\| \le \frac{3}{\sigma}\max(\|H\|, \sqrt{\sigma\|g\|})$ for $r = 3$.

## Implementation notes

* No result needs $H$ to be symmetric: only $|\langle s, H s\rangle| \le \|H\|\|s\|^2$ is used.
* The exponent $r$ is real, and $\|s\|^r$ is `Real.rpow`. `Subproblem.regModel_three` rewrites the
  cubic model with the natural power $\|s\|^3$.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace Subproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E} {H : E →L[ℝ] E} {σ r : ℝ} {s sC : E}

/-! ### The model along the steepest-descent line -/

omit [InnerProductSpace ℝ E] in
/-- For every vector $s$ of a normed space, $\|s\|^3$ with the real exponent $3$ equals the
natural power $\|s\|^3$. -/
theorem norm_rpow_three (s : E) : ‖s‖ ^ (3 : ℝ) = ‖s‖ ^ 3 := Real.rpow_ofNat _ 3

/-- The regularized model with $r = 3$ is the cubic model
$$m^R(s) = \langle g, s\rangle + \tfrac12\langle s, Hs\rangle + \tfrac{\sigma}{3}\|s\|^3,$$
with the natural power $\|s\|^3$. -/
theorem regModel_three (g : E) (H : E →L[ℝ] E) (σ : ℝ) (s : E) :
    regModel g H σ 3 s = ⟪g, s⟫ + (1 / 2) * ⟪s, H s⟫ + σ / 3 * ‖s‖ ^ 3 := by
  rw [regModel, quadModel, norm_rpow_three]

/-- Along the line through $g$, for $t \in \mathbb{R}$,
$$m^R(t g) = t \|g\|^2 + \frac{t^2}{2} \langle g, H g\rangle + \frac{\sigma}{r} (|t| \|g\|)^r.$$
-/
theorem regModel_smul (g : E) (H : E →L[ℝ] E) (σ r t : ℝ) :
    regModel g H σ r (t • g) =
      t * ‖g‖ ^ 2 + t ^ 2 / 2 * ⟪g, H g⟫ + σ / r * (|t| * ‖g‖) ^ r := by
  simp only [regModel, quadModel, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs]
  ring

/-- For $t \ge 0$, the regularized model is at least as small at $-t g$ as at $t g$:
$m^R(-t g) \le m^R(t g)$. Indeed $m^R(t g) - m^R(-t g) = 2 t \|g\|^2$. -/
theorem regModel_neg_smul_le_smul (g : E) (H : E →L[ℝ] E) (σ r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    regModel g H σ r ((-t) • g) ≤ regModel g H σ r (t • g) := by
  rw [regModel_smul, regModel_smul, abs_neg]
  nlinarith [sq_nonneg ‖g‖]

/-! ### The Cauchy step -/

/-- The **Cauchy step** of the regularized model, (2.3) of [cartis2011adaptiveII] and
[cartis2011adaptiveI]. Let $g \in E$, let $H$ be a continuous linear operator on $E$, let
$\sigma, r \in \mathbb{R}$, and let $m^R$ be `Subproblem.regModel g H σ r`. A vector $s$ is a
Cauchy step if $s = -\alpha g$ for some $\alpha \ge 0$ that minimizes $\beta \mapsto m^R(-\beta g)$
over $\beta \ge 0$:
$$s = -\alpha^C g, \qquad \alpha^C \in \arg\min_{\alpha \ge 0} m^R(-\alpha g).$$

The definition does not fix the minimizer when there are several, and it makes sense for every
$\sigma$ and $r$. Existence for $\sigma > 0$ and $r > 2$ is
`Subproblem.exists_isRegCauchyStep`. -/
def IsRegCauchyStep (g : E) (H : E →L[ℝ] E) (σ r : ℝ) (s : E) : Prop :=
  ∃ α : ℝ, 0 ≤ α ∧ s = (-α) • g ∧
    ∀ β : ℝ, 0 ≤ β → regModel g H σ r ((-α) • g) ≤ regModel g H σ r ((-β) • g)

/-- The defining property of a Cauchy step: $s$ is a Cauchy step if and only if $s = -\alpha g$
for some $\alpha \ge 0$ with $m^R(-\alpha g) \le m^R(-\beta g)$ for all $\beta \ge 0$. -/
theorem isRegCauchyStep_iff :
    IsRegCauchyStep g H σ r s ↔
      ∃ α : ℝ, 0 ≤ α ∧ s = (-α) • g ∧
        ∀ β : ℝ, 0 ≤ β → regModel g H σ r ((-α) • g) ≤ regModel g H σ r ((-β) • g) :=
  Iff.rfl

/-- A Cauchy step has a model value no larger than that of every point $-\beta g$ with
$\beta \ge 0$: $m^R(s) \le m^R(-\beta g)$. -/
theorem IsRegCauchyStep.regModel_le (h : IsRegCauchyStep g H σ r s) {β : ℝ} (hβ : 0 ≤ β) :
    regModel g H σ r s ≤ regModel g H σ r ((-β) • g) := by
  obtain ⟨α, -, rfl, hα⟩ := h
  exact hα β hβ

/-- A Cauchy step lies on the line spanned by $g$: $s \in \mathbb{R} g$. -/
theorem IsRegCauchyStep.mem_span (h : IsRegCauchyStep g H σ r s) : s ∈ (ℝ ∙ g) := by
  obtain ⟨α, -, rfl, -⟩ := h
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g)

/-- A Cauchy step minimizes the regularized model $m^R$ over the whole line $\mathbb{R} g$, not only
over the half-line $\{-\beta g : \beta \ge 0\}$, because $m^R(-t g) \le m^R(t g)$ for $t \ge 0$.
No condition on $\sigma$ or $r$ is needed. -/
theorem IsRegCauchyStep.isMinOn_span (h : IsRegCauchyStep g H σ r s) :
    IsMinOn (regModel g H σ r) ((ℝ ∙ g : Submodule ℝ E) : Set E) s := by
  intro u hu
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hu)
  change regModel g H σ r s ≤ regModel g H σ r (t • g)
  rcases le_total t 0 with ht | ht
  · simpa using h.regModel_le (β := -t) (by linarith)
  · exact (h.regModel_le ht).trans (regModel_neg_smul_le_smul g H σ r ht)

/-- For $g \ne 0$, $\sigma > 0$ and $r > 2$, the model $t \mapsto m^R(-|t| g)$ tends to $+\infty$
as $|t| \to \infty$. -/
private theorem tendsto_regModel_neg_abs_smul (hg : g ≠ 0) (hσ : 0 < σ) (hr : 2 < r) :
    Tendsto (fun t : ℝ => regModel g H σ r ((-|t|) • g)) (cocompact ℝ) atTop := by
  set C := ‖g‖ + ‖H‖ / 2
  have hφ : Tendsto (fun t : ℝ => t ^ 2 * (σ / r * t ^ (r - 2) - C)) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _
        ((tendsto_rpow_atTop (by linarith)).const_mul_atTop (by positivity)))
  have hψ : Tendsto (fun t : ℝ => σ / r * t ^ r - C * t ^ 2) atTop atTop := by
    refine hφ.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [show t ^ r = t ^ 2 * t ^ (r - 2) by
      rw [← Real.rpow_two, ← Real.rpow_add ht]; ring_nf]
    ring
  have hn : Tendsto (fun t : ℝ => ‖(-|t|) • g‖) (cocompact ℝ) atTop := by
    simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_abs]
    exact (tendsto_norm_cocompact_atTop.atTop_mul_const (norm_pos_iff.2 hg))
  refine tendsto_atTop_mono' _ ?_ (hψ.comp hn)
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with t ht
  exact regModel_ge g H σ r ht

/-- **Existence of a Cauchy step.** Let $g \in E$, let $H$ be a continuous linear operator on $E$,
and let $\sigma > 0$ and $r > 2$. Then a Cauchy step of the regularized model exists.

For $g = 0$ the Cauchy step is $0$. For $g \ne 0$ the function $\beta \mapsto m^R(-\beta g)$ is
continuous on $[0, \infty)$ and tends to $+\infty$, so it attains its minimum. -/
theorem exists_isRegCauchyStep (g : E) (H : E →L[ℝ] E) (hσ : 0 < σ) (hr : 2 < r) :
    ∃ s, IsRegCauchyStep g H σ r s := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨0, 0, le_rfl, by simp, fun β _ => by simp⟩
  have hc : Continuous fun t : ℝ => regModel g H σ r ((-|t|) • g) :=
    (continuous_regModel g H σ (by linarith : (0 : ℝ) ≤ r)).comp (by fun_prop)
  obtain ⟨t, ht⟩ := hc.exists_forall_le (tendsto_regModel_neg_abs_smul hg hσ hr)
  refine ⟨(-|t|) • g, |t|, abs_nonneg t, rfl, fun β hβ => ?_⟩
  simpa [abs_of_nonneg hβ] using ht β

/-- A Cauchy step does not increase the regularized model: if $s$ is a Cauchy step of
$m^R$ = `Subproblem.regModel g H σ r` and $r \ne 0$, then
$$m^R(s) \le m^R(0) = 0.$$
-/
theorem regModel_nonpos_of_isRegCauchyStep (h : IsRegCauchyStep g H σ r s) (hr : r ≠ 0) :
    regModel g H σ r s ≤ 0 := by
  simpa [regModel_zero g H σ hr] using h.regModel_le le_rfl

/-! ### Cauchy decrease and the step-length bound for $r = 3$ -/

/-- The cubic model on the steepest-descent line. Let $g \in E$, let $H$ be a continuous linear
operator on $E$, let $\sigma \in \mathbb{R}$, and let $\beta \ge 0$ satisfy
$\beta (1 + \|H\|) \le 1$ and $4 \sigma \beta^2 \|g\| \le 1$. Then for
$m^R$ = `Subproblem.regModel g H σ 3`
$$m^R(-\beta g) \le -\frac{5}{12}\,\beta\,\|g\|^2.$$
-/
theorem regModel_three_neg_smul_le {β : ℝ} (hβ : 0 ≤ β)
    (h1 : β * (1 + ‖H‖) ≤ 1) (h2 : 4 * σ * β ^ 2 * ‖g‖ ≤ 1) :
    regModel g H σ 3 ((-β) • g) ≤ -(5 / 12 * β * ‖g‖ ^ 2) := by
  set a := ‖g‖
  have ha : 0 ≤ a := norm_nonneg g
  have hH : 0 ≤ ‖H‖ := norm_nonneg H
  rw [regModel_three]
  simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hβ]
  have hgHg : ⟪g, H g⟫ ≤ ‖H‖ * a ^ 2 := (le_abs_self _).trans (abs_inner_apply_self_le H g)
  have hq : (-β) * ((-β) * ⟪g, H g⟫) ≤ β * a ^ 2 := by
    have hβH : β * ‖H‖ ≤ 1 := by nlinarith
    calc (-β) * ((-β) * ⟪g, H g⟫) = β ^ 2 * ⟪g, H g⟫ := by ring
      _ ≤ β ^ 2 * (‖H‖ * a ^ 2) := mul_le_mul_of_nonneg_left hgHg (sq_nonneg β)
      _ = (β * ‖H‖) * (β * a ^ 2) := by ring
      _ ≤ 1 * (β * a ^ 2) := mul_le_mul_of_nonneg_right hβH (by positivity)
      _ = β * a ^ 2 := one_mul _
  have hc : σ / 3 * (β * a) ^ 3 ≤ β * a ^ 2 / 12 := by
    calc σ / 3 * (β * a) ^ 3 = (4 * σ * β ^ 2 * a) * (β * a ^ 2) / 12 := by ring
      _ ≤ 1 * (β * a ^ 2) / 12 := by gcongr
      _ = β * a ^ 2 / 12 := by ring
  linarith

/-- **Cauchy decrease with the constant $5/12$.** Let $g \in E$, let $H$ be a continuous linear
operator on $E$, let $\sigma > 0$, let $s^C$ be a Cauchy step of the cubic model
$m^R$ = `Subproblem.regModel g H σ 3`, and let $s \in E$ satisfy $m^R(s) \le m^R(s^C)$. Then
$$m^R(s) \le -\frac{5}{12}\,\|g\|\,\min\Bigl(\frac{\|g\|}{1 + \|H\|},\
  \frac12\sqrt{\frac{\|g\|}{\sigma}}\Bigr).$$

The operator $H$ need not be symmetric. The proof evaluates $m^R(-\beta g)$ at
$\beta = M / \|g\|$, where $M$ is the minimum above (`Subproblem.regModel_three_neg_smul_le`). -/
theorem regModel_le_five_twelfths_of_isRegCauchyStep (hσ : 0 < σ)
    (hC : IsRegCauchyStep g H σ 3 sC) (hs : regModel g H σ 3 s ≤ regModel g H σ 3 sC) :
    regModel g H σ 3 s ≤
      -(5 / 12 * ‖g‖ * min (‖g‖ / (1 + ‖H‖)) (1 / 2 * √(‖g‖ / σ))) := by
  set a := ‖g‖
  set M := min (a / (1 + ‖H‖)) (1 / 2 * √(a / σ))
  rcases (norm_nonneg g).eq_or_lt with ha0 | ha
  · rw [show 5 / 12 * a * M = 0 by simp [a, ← ha0], neg_zero]
    exact hs.trans (regModel_nonpos_of_isRegCauchyStep hC (by norm_num))
  have hH : 0 ≤ ‖H‖ := norm_nonneg H
  have hM0 : 0 ≤ M := le_min (by positivity) (by positivity)
  have hM1 : M * (1 + ‖H‖) ≤ a := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hM2 : 4 * σ * M ^ 2 ≤ a := by
    have h1 : M ^ 2 ≤ (1 / 2 * √(a / σ)) ^ 2 := pow_le_pow_left₀ hM0 (min_le_right _ _) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    calc 4 * σ * M ^ 2 ≤ 4 * σ * ((1 / 2) ^ 2 * (a / σ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = a := by field_simp; ring
  have hβ1 : M / a * (1 + ‖H‖) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one ha]; exact hM1
  have hβ2 : 4 * σ * (M / a) ^ 2 * a ≤ 1 := by
    rw [div_pow, show 4 * σ * (M ^ 2 / a ^ 2) * a = 4 * σ * M ^ 2 / a by field_simp,
      div_le_one ha]
    exact hM2
  have hval := regModel_three_neg_smul_le (g := g) (H := H) (by positivity) hβ1 hβ2
  have e : 5 / 12 * (M / a) * a ^ 2 = 5 / 12 * a * M := by field_simp
  rw [e] at hval
  exact hs.trans ((hC.regModel_le (by positivity)).trans hval)

/-- **Cauchy decrease** (Lemma 2.1 of [cartis2011adaptiveI], (3.3) of [cartis2011adaptiveII]).
Let $g \in E$, let $H$ be a continuous linear operator on $E$, let $\sigma > 0$, let $s^C$ be a
Cauchy step of the cubic model $m^R$ = `Subproblem.regModel g H σ 3`, and let $s \in E$ satisfy
$m^R(s) \le m^R(s^C)$. Then
$$m^R(s) \le -\frac{\|g\|}{6\sqrt2}\,\min\Bigl(\frac{\|g\|}{1 + \|H\|},\
  \frac12\sqrt{\frac{\|g\|}{\sigma}}\Bigr).$$

The operator $H$ need not be symmetric. The constant $1/(6\sqrt2)$ is that of the source. The
proof weakens the constant $5/12$ of `Subproblem.regModel_le_five_twelfths_of_isRegCauchyStep`. -/
theorem regModel_le_of_isRegCauchyStep (hσ : 0 < σ) (hC : IsRegCauchyStep g H σ 3 sC)
    (hs : regModel g H σ 3 s ≤ regModel g H σ 3 sC) :
    regModel g H σ 3 s ≤
      -(‖g‖ / (6 * √2) * min (‖g‖ / (1 + ‖H‖)) (1 / 2 * √(‖g‖ / σ))) := by
  have h := regModel_le_five_twelfths_of_isRegCauchyStep hσ hC hs
  have ha : 0 ≤ ‖g‖ := norm_nonneg g
  have hM : 0 ≤ min (‖g‖ / (1 + ‖H‖)) (1 / 2 * √(‖g‖ / σ)) :=
    le_min (div_nonneg ha (by positivity)) (by positivity)
  have hconst : ‖g‖ / (6 * √2) ≤ 5 / 12 * ‖g‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.one_lt_sqrt_two]
  nlinarith

/-- **Strict decrease from the Cauchy step**, (2.7) of [cartis2011adaptiveII]. Let $\sigma > 0$,
$g \ne 0$, let $s^C$ be a Cauchy step of the cubic model $m^R$ = `Subproblem.regModel g H σ 3`,
and let $s \in E$ satisfy $m^R(s) \le m^R(s^C)$. Then $m^R(s) < 0$. -/
theorem regModel_lt_zero_of_isRegCauchyStep (hσ : 0 < σ) (hg : g ≠ 0)
    (hC : IsRegCauchyStep g H σ 3 sC) (hs : regModel g H σ 3 s ≤ regModel g H σ 3 sC) :
    regModel g H σ 3 s < 0 := by
  have ha : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hM : 0 < min (‖g‖ / (1 + ‖H‖)) (1 / 2 * √(‖g‖ / σ)) := by
    have : 0 < √(‖g‖ / σ) := Real.sqrt_pos.2 (by positivity)
    exact lt_min (by positivity) (by positivity)
  have := regModel_le_of_isRegCauchyStep hσ hC hs
  have : 0 < ‖g‖ / (6 * √2) * min (‖g‖ / (1 + ‖H‖)) (1 / 2 * √(‖g‖ / σ)) := by positivity
  linarith

/-- **Step-length bound** (Lemma 2.2 of [cartis2011adaptiveI], (3.4) of [cartis2011adaptiveII]).
Let $g \in E$, let $H$ be a continuous linear operator on $E$, let $\sigma > 0$, and let $s \in E$
satisfy $m^R(s) \le 0$ for the cubic model $m^R$ = `Subproblem.regModel g H σ 3`. Then
$$\|s\| \le \frac{3}{\sigma}\max\bigl(\|H\|, \sqrt{\sigma\|g\|}\bigr).$$

The operator $H$ need not be symmetric. The proof uses
$\frac{\sigma}{3}\|s\|^3 \le \|g\|\|s\| + \frac12\|H\|\|s\|^2$. -/
theorem norm_le_of_regModel_nonpos (hσ : 0 < σ) (hs : regModel g H σ 3 s ≤ 0) :
    ‖s‖ ≤ 3 / σ * max ‖H‖ √(σ * ‖g‖) := by
  set n := ‖s‖
  set a := ‖g‖
  set m := max ‖H‖ √(σ * a)
  have hn : 0 ≤ n := norm_nonneg s
  have ha : 0 ≤ a := norm_nonneg g
  have hH : 0 ≤ ‖H‖ := norm_nonneg H
  have hlow := div_mul_rpow_sub_le_regModel g H σ 3 s
  rw [norm_rpow_three] at hlow
  have hcub : σ / 3 * n ^ 3 ≤ a * n + 1 / 2 * ‖H‖ * n ^ 2 := by linarith
  by_contra hlt
  push Not at hlt
  have hm : 3 * m < σ * n := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hσ] at hlt; linarith
  have hHm : ‖H‖ ≤ m := le_max_left _ _
  have hsq : √(σ * a) ≤ m := le_max_right _ _
  have hsq' : σ * a < (σ * n / 3) ^ 2 := by
    have h0 : 0 ≤ √(σ * a) := Real.sqrt_nonneg _
    have : √(σ * a) < σ * n / 3 := by linarith
    calc σ * a = √(σ * a) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < (σ * n / 3) ^ 2 := by gcongr
  have hn0 : 0 < n := by
    have : 0 ≤ m := hH.trans hHm
    nlinarith
  have ha' : a < σ * n ^ 2 / 9 := by
    have : σ * a < σ * (σ * n ^ 2 / 9) := by nlinarith
    exact lt_of_mul_lt_mul_left this hσ.le
  have hH' : ‖H‖ < σ * n / 3 := by linarith
  have e1 : a * n < σ * n ^ 3 / 9 := by nlinarith
  have e2 : 1 / 2 * ‖H‖ * n ^ 2 < σ * n ^ 3 / 6 := by nlinarith [sq_pos_of_pos hn0]
  nlinarith [pow_pos hn0 3]

end Subproblem
