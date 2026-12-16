/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Numlib.MeasureTheory.Integral.IntervalIntegral

/-!
# Gronwall's lemma in integral form, and linear differential inequalities

This file proves Gronwall's lemma in the integral form with a variable weight, as numerical analysis
books state it: let $p \ge 0$ be integrable on $[a, b]$, let $g$ be nondecreasing and $\varphi$
continuous on $[a, b]$. If $\varphi(t) \le g(t) + \int_a^t p \varphi$ for all $t \in [a, b]$, then
$$\varphi(t) \le g(t) \exp\Big(\int_a^t p\Big), \qquad t \in [a, b].$$
This is Lemma 11.1 of [quarteroni2000numerical], which refers to [quarteroni1994numerical] for the
proof. The file also proves the differential forms with a variable coefficient and a forcing term
that the energy estimates (13.7) and (13.67) of [quarteroni2000numerical] use. Mathlib's
`Mathlib.Analysis.ODE.Gronwall` proves only the differential form with a constant coefficient and a
constant forcing term (`le_gronwallBound_of_liminf_deriv_right_le`,
`norm_le_gronwallBound_of_norm_deriv_right_le`).

All results follow from one variation-of-constants inequality: if $F' \le pF + q$ on $[a, b)$, then
$F$ is bounded by the solution of the linear equation $F' = pF + q$ with the same initial value,
$$F(t) \le e^{P(t)} \Big(F(a) + \int_a^t e^{-P(s)} q(s) \, ds\Big), \qquad P(t) = \int_a^t p.$$
The discrete Gronwall lemma, in the summed form of the theory of one-step and multistep methods, is
in `Numlib.Analysis.ODE.DiscreteGronwall`, in the same namespace `Gronwall`.

## Main results

* `Gronwall.le_exp_integral_mul_of_hasDerivWithinAt_le`: the variation-of-constants inequality.
* `Gronwall.le_mul_exp_integral_of_hasDerivWithinAt_le`: if $\Phi' \le p \Phi + g$ with
  $p, g \ge 0$, then $\Phi(t) \le (\Phi(a) + \int_a^t g) \exp(\int_a^t p)$.
* `Gronwall.le_exp_neg_mul_add_integral_of_hasDerivWithinAt_le`: if $E' \le -\gamma E + g$, then
  $E(t) \le e^{-\gamma (t - a)} E(a) + \int_a^t e^{\gamma (s - t)} g(s) \, ds$.
* `Gronwall.le_mul_exp_integral_of_continuousOn`: Gronwall's lemma in integral form for a continuous
  weight.
* `Gronwall.le_mul_exp_integral`: Gronwall's lemma in integral form for an integrable weight.
* `Gronwall.le_mul_exp_of_le_add_integral`: Gronwall's lemma with a constant weight $L \ge 0$.

## Proof outline

The variation-of-constants inequality is the comparison $(e^{-P} F)' \le e^{-P} q$, closed by
Mathlib's `image_le_of_deriv_right_le_deriv_boundary`. The proof integrates nothing and needs no
integrability of $F'$. The integral form for a continuous weight applies this inequality to the
majorant $\Psi(t) = \int_a^t p \varphi$, shifted by $g(t)(e^{P} - 1)$. The right derivative of
$\Psi$ is $p \varphi$ by the fundamental theorem of calculus
(`intervalIntegral.hasDerivWithinAt_integral_Ici`). The version with an integrable weight follows
from the continuous one: approximate the weight in $L^1$ by continuous functions.

## Implementation notes

* Intervals are `Icc a b`, as in Mathlib's Gronwall file. The interval $[t_0, t_0 + T]$ of the books
  is $a = t_0$, $b = t_0 + T$.
* Derivatives are right derivatives on `Ico a b`, together with continuity on `Icc a b`. These are
  the weakest hypotheses under which the comparison argument runs. A function with
  `HasDerivWithinAt F (F' t) (Icc a b) t` satisfies them through `HasDerivWithinAt.continuousOn` and
  `HasDerivWithinAt.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)`.
-/

open Set Filter Topology intervalIntegral Real
open MeasureTheory (volume)

namespace Gronwall

variable {a b t : ℝ}

/-- The **variation-of-constants inequality**. Let $F, F', p, q : \mathbb{R} \to \mathbb{R}$. Assume
that $F$, $p$ and $q$ are continuous on $[a, b]$, that $F$ has the right derivative $F'(t)$ at
every $t \in [a, b)$, and that $F'(t) \le p(t) F(t) + q(t)$ for $t \in [a, b)$. Then for every
$t \in [a, b]$,
$$F(t) \le e^{P(t)} \Big(F(a) + \int_a^t e^{-P(s)} q(s) \, ds\Big), \qquad P(t) = \int_a^t p.$$

Every Gronwall-type inequality of this file is an instance. The right derivative is
`HasDerivWithinAt F (F' t) (Ici t) t`. The proof is the comparison $(e^{-P} F)' \le e^{-P} q$ on
$[a, b)$, closed by `image_le_of_deriv_right_le_deriv_boundary`. It integrates nothing and needs
no integrability of $F'$. -/
theorem le_exp_integral_mul_of_hasDerivWithinAt_le {F F' p q : ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hF' : ∀ t ∈ Ico a b, HasDerivWithinAt F (F' t) (Ici t) t)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (bound : ∀ t ∈ Ico a b, F' t ≤ p t * F t + q t) (ht : t ∈ Icc a b) :
    F t ≤ exp (∫ s in a..t, p s) *
      (F a + ∫ s in a..t, exp (-∫ r in a..s, p r) * q s) := by
  set P : ℝ → ℝ := fun u => ∫ s in a..u, p s with hP
  have hPc : ContinuousOn P (Icc a b) := continuousOn_integral_Icc hp
  have hP' : ∀ u ∈ Ico a b, HasDerivWithinAt P (p u) (Ici u) u := fun u hu =>
    hasDerivWithinAt_integral_Ici hp hu
  have hQc : ContinuousOn (fun s => exp (-P s) * q s) (Icc a b) := (hPc.neg.rexp).mul hq
  set B : ℝ → ℝ := fun u => F a + ∫ s in a..u, exp (-P s) * q s with hB
  have hBc : ContinuousOn B (Icc a b) := continuousOn_const.add (continuousOn_integral_Icc hQc)
  have hB' : ∀ u ∈ Ico a b, HasDerivWithinAt B (exp (-P u) * q u) (Ici u) u := fun u hu =>
    (hasDerivWithinAt_integral_Ici hQc hu).const_add _
  have hGc : ContinuousOn (fun u => exp (-P u) * F u) (Icc a b) := (hPc.neg.rexp).mul hF
  have hG' : ∀ u ∈ Ico a b, HasDerivWithinAt (fun u => exp (-P u) * F u)
      (exp (-P u) * (F' u - p u * F u)) (Ici u) u := by
    intro u hu
    exact (((hP' u hu).neg.exp).mul (hF' u hu)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have key : exp (-P t) * F t ≤ B t := by
    refine image_le_of_deriv_right_le_deriv_boundary hGc hG' ?_ hBc hB' ?_ ht
    · simp [P, B]
    · intro u hu
      exact mul_le_mul_of_nonneg_left (by linarith [bound u hu]) (exp_pos _).le
  calc F t = exp (P t) * (exp (-P t) * F t) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ ≤ exp (P t) * B t := by gcongr

/-- **Differential Gronwall inequality with a variable coefficient and a forcing term.** Let
$\Phi, \Phi', p, g : \mathbb{R} \to \mathbb{R}$. Assume that $\Phi$ is continuous on $[a, b]$
with the right derivative $\Phi'(t)$ at every $t \in [a, b)$, that $p$ and $g$ are continuous
and nonnegative on $[a, b]$, and that $\Phi'(t) \le p(t) \Phi(t) + g(t)$ for $t \in [a, b)$.
Then for every $t \in [a, b]$,
$$\Phi(t) \le \Big(\Phi(a) + \int_a^t g\Big) \exp\Big(\int_a^t p\Big).$$
This is the inequality (13.67) of [quarteroni2000numerical], the differential form of their
Lemma 11.1. -/
theorem le_mul_exp_integral_of_hasDerivWithinAt_le {Φ Φ' p g : ℝ → ℝ}
    (hΦ : ContinuousOn Φ (Icc a b)) (hΦ' : ∀ t ∈ Ico a b, HasDerivWithinAt Φ (Φ' t) (Ici t) t)
    (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0 ≤ p t)
    (hg : ContinuousOn g (Icc a b)) (hg0 : ∀ t ∈ Icc a b, 0 ≤ g t)
    (bound : ∀ t ∈ Ico a b, Φ' t ≤ p t * Φ t + g t) (ht : t ∈ Icc a b) :
    Φ t ≤ (Φ a + ∫ s in a..t, g s) * exp (∫ s in a..t, p s) := by
  have hPc : ContinuousOn (fun u => ∫ s in a..u, p s) (Icc a b) := continuousOn_integral_Icc hp
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hmono : ∫ s in a..t, exp (-∫ r in a..s, p r) * g s ≤ ∫ s in a..t, g s := by
    refine integral_mono_on ht.1 ?_ ?_ fun s hs => ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact (((hPc.neg.rexp).mul hg).mono hsub).integrableOn_Icc
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact (hg.mono hsub).integrableOn_Icc
    · have h0 : 0 ≤ ∫ r in a..s, p r :=
        integral_nonneg hs.1 fun r hr => hp0 r (hsub ⟨hr.1, hr.2.trans hs.2⟩)
      exact mul_le_of_le_one_left (hg0 s (hsub hs)) (exp_le_one_iff.2 (neg_nonpos.2 h0))
  calc Φ t ≤ exp (∫ s in a..t, p s) * (Φ a + ∫ s in a..t, exp (-∫ r in a..s, p r) * g s) :=
        le_exp_integral_mul_of_hasDerivWithinAt_le hΦ hΦ' hp hg bound ht
    _ ≤ exp (∫ s in a..t, p s) * (Φ a + ∫ s in a..t, g s) := by gcongr
    _ = (Φ a + ∫ s in a..t, g s) * exp (∫ s in a..t, p s) := mul_comm _ _

/-- **Linear differential inequality with a constant coefficient and a forcing term.** Let
$E, E', g : \mathbb{R} \to \mathbb{R}$ and $\gamma \in \mathbb{R}$. Assume that $E$ is
continuous on $[a, b]$ with the right derivative $E'(t)$ at every $t \in [a, b)$, that $g$ is
continuous on $[a, b]$, and that $E'(t) \le -\gamma E(t) + g(t)$ for $t \in [a, b)$. Then for
every $t \in [a, b]$,
$$E(t) \le e^{-\gamma (t - a)} E(a) + \int_a^t e^{\gamma (s - t)} g(s) \, ds.$$
This is the form behind the exponential decay of the energy of the heat equation, (13.7) of
[quarteroni2000numerical].

There is no sign condition on $\gamma$, $g$ or $E$. -/
theorem le_exp_neg_mul_add_integral_of_hasDerivWithinAt_le {E E' g : ℝ → ℝ} {γ : ℝ}
    (hE : ContinuousOn E (Icc a b)) (hE' : ∀ t ∈ Ico a b, HasDerivWithinAt E (E' t) (Ici t) t)
    (hg : ContinuousOn g (Icc a b)) (bound : ∀ t ∈ Ico a b, E' t ≤ -γ * E t + g t)
    (ht : t ∈ Icc a b) :
    E t ≤ exp (-γ * (t - a)) * E a + ∫ s in a..t, exp (γ * (s - t)) * g s := by
  have key := le_exp_integral_mul_of_hasDerivWithinAt_le hE hE' (p := fun _ => -γ)
    continuousOn_const hg bound ht
  simp only [integral_const, smul_eq_mul] at key
  refine key.trans (le_of_eq ?_)
  rw [mul_add, ← integral_const_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show (t - a) * -γ = -γ * (t - a) by ring]
  · refine integral_congr fun s _ => ?_
    rw [← mul_assoc, ← exp_add]
    ring_nf

/-- **Gronwall's lemma, integral form, continuous weight.** Let
$p, g, \varphi : \mathbb{R} \to \mathbb{R}$. Assume that $p$ and $\varphi$ are continuous on
$[a, b]$, that $p \ge 0$ on $[a, b]$, and that $g$ is nondecreasing on $[a, b]$. If $\varphi(t)
\le g(t) + \int_a^t p(s) \varphi(s) \, ds$ for all $t \in [a, b]$, then
$$\varphi(t) \le g(t) \exp\Big(\int_a^t p\Big), \qquad t \in [a, b].$$
This is Lemma 11.1 of [quarteroni2000numerical] for a continuous weight $p$. The book also
assumes that $g$ is continuous. The proof does not use this, because only the value $g(t)$ at
the point of evaluation enters.

Proof idea: with $\Psi(u) = \int_a^u p \varphi$ and $P(u) = \int_a^u p$, the function
$F(u) = \Psi(u) - g(t)(e^{P(u)} - 1)$ satisfies $F' \le pF$ on $[a, t)$ and $F(a) = 0$. The
variation-of-constants inequality gives $F(t) \le 0$, that is $\Psi(t) \le g(t)(e^{P(t)} - 1)$,
and $\varphi(t) \le g(t) + \Psi(t)$. -/
theorem le_mul_exp_integral_of_continuousOn {p g φ : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0 ≤ p t) (hgm : MonotoneOn g (Icc a b))
    (hφ : ContinuousOn φ (Icc a b)) (hle : ∀ t ∈ Icc a b, φ t ≤ g t + ∫ s in a..t, p s * φ s)
    (ht : t ∈ Icc a b) : φ t ≤ g t * exp (∫ s in a..t, p s) := by
  set P : ℝ → ℝ := fun u => ∫ s in a..u, p s with hP
  set Ψ : ℝ → ℝ := fun u => ∫ s in a..u, p s * φ s with hΨ
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hsub' : Ico a t ⊆ Ico a b := Ico_subset_Ico_right ht.2
  have hPc : ContinuousOn P (Icc a t) := (continuousOn_integral_Icc hp).mono hsub
  have hΨc : ContinuousOn Ψ (Icc a t) := (continuousOn_integral_Icc (hp.mul hφ)).mono hsub
  have hFc : ContinuousOn (fun u => Ψ u - g t * (exp (P u) - 1)) (Icc a t) :=
    hΨc.sub (continuousOn_const.mul (hPc.rexp.sub continuousOn_const))
  have hF' : ∀ u ∈ Ico a t, HasDerivWithinAt (fun u => Ψ u - g t * (exp (P u) - 1))
      (p u * φ u - g t * (exp (P u) * p u)) (Ici u) u := fun u hu =>
    (hasDerivWithinAt_integral_Ici (hp.mul hφ) (hsub' hu)).sub
      (((hasDerivWithinAt_integral_Ici hp (hsub' hu)).exp.sub_const 1).const_mul _)
  have bound : ∀ u ∈ Ico a t, p u * φ u - g t * (exp (P u) * p u) ≤
      p u * (Ψ u - g t * (exp (P u) - 1)) + 0 := by
    intro u hu
    have hu' : u ∈ Icc a b := hsub (Ico_subset_Icc_self hu)
    have h1 : φ u ≤ g t + Ψ u := (hle u hu').trans (by gcongr; exact hgm hu' ht hu.2.le)
    have h2 : 0 ≤ p u := hp0 u hu'
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have key := le_exp_integral_mul_of_hasDerivWithinAt_le hFc hF' (hp.mono hsub)
    continuousOn_const bound (right_mem_Icc.2 ht.1)
  simp only [P, Ψ, integral_same, exp_zero, sub_self, mul_zero, integral_zero, add_zero] at key
  have := hle t ht
  linarith

/-- **Gronwall's lemma, integral form.** Let $p, g, \varphi : \mathbb{R} \to \mathbb{R}$. Assume
that $p$ is integrable on $[a, b]$ and nonnegative on $[a, b]$, that $\varphi$ is continuous on
$[a, b]$, and that $g$ is nondecreasing on $[a, b]$. If $\varphi(t) \le g(t) + \int_a^t p(s)
\varphi(s) \, ds$ for all $t \in [a, b]$, then
$$\varphi(t) \le g(t) \exp\Big(\int_a^t p\Big), \qquad t \in [a, b].$$
This is Lemma 11.1 of [quarteroni2000numerical]. The book also assumes that $g$ is continuous.
This assumption is not needed.

Proof idea: approximate $p$ in $L^1(a, b)$ within $\varepsilon$ by a continuous $q \ge 0$
(`intervalIntegral.exists_continuous_nonneg_integral_abs_sub_le`). With $C$ a bound of
$|\varphi|$ on $[a, b]$, the hypothesis holds for $q$ with $g$ replaced by $g + C\varepsilon$.
The continuous version then gives $\varphi(t) \le (g(t) + C\varepsilon) \exp(\int_a^t q)$, where
$|\int_a^t q - \int_a^t p| \le \varepsilon$. Let $\varepsilon \to 0^+$. -/
theorem le_mul_exp_integral {p g φ : ℝ → ℝ} (hp : IntervalIntegrable p volume a b)
    (hp0 : ∀ t ∈ Icc a b, 0 ≤ p t) (hgm : MonotoneOn g (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (hle : ∀ t ∈ Icc a b, φ t ≤ g t + ∫ s in a..t, p s * φ s) (ht : t ∈ Icc a b) :
    φ t ≤ g t * exp (∫ s in a..t, p s) := by
  have hab : a ≤ b := ht.1.trans ht.2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht)
  set P : ℝ := ∫ s in a..t, p s with hP
  -- the estimate for a fixed `ε`
  have key : ∀ ε > 0, ∃ Q : ℝ, |Q - P| ≤ ε ∧ φ t ≤ (g t + C * ε) * exp Q := by
    intro ε hε
    obtain ⟨q, hqc, hq0, hqε⟩ := exists_continuous_nonneg_integral_abs_sub_le hab hp hp0 hε
    have hqint : ∀ t' ∈ Icc a b, IntervalIntegrable q volume a t' := fun t' _ =>
      hqc.intervalIntegrable _ _
    have hmem : ∀ t' ∈ Icc a b, t' ∈ uIcc a b := fun t' ht' => by
      rw [uIcc_of_le hab]; exact ht'
    have hpint : ∀ t' ∈ Icc a b, IntervalIntegrable p volume a t' := fun t' ht' =>
      hp.mono_set (uIcc_subset_uIcc_left (hmem t' ht'))
    have hdint : IntervalIntegrable (fun s => |p s - q s|) volume a b :=
      (hp.sub (hqint b ⟨hab, le_rfl⟩)).abs
    -- the `L¹` distance on a subinterval
    have hsub : ∀ t' ∈ Icc a b, ∫ s in a..t', |p s - q s| ≤ ε := fun t' ht' =>
      (integral_mono_interval le_rfl ht'.1 ht'.2
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) hdint).trans hqε
    -- the hypothesis for the continuous weight, with `g + C ε`
    have hle' : ∀ t' ∈ Icc a b, φ t' ≤ (g t' + C * ε) + ∫ s in a..t', q s * φ s := by
      intro t' ht'
      have hφc : ContinuousOn φ (uIcc a t') := by
        rw [uIcc_of_le ht'.1]; exact hφ.mono (Icc_subset_Icc_right ht'.2)
      have h1 : IntervalIntegrable (fun s => p s * φ s) volume a t' :=
        (hpint t' ht').mul_continuousOn hφc
      have h2 : IntervalIntegrable (fun s => q s * φ s) volume a t' :=
        (hqint t' ht').mul_continuousOn hφc
      have hdiff : |(∫ s in a..t', p s * φ s) - ∫ s in a..t', q s * φ s| ≤ C * ε := by
        rw [← integral_sub h1 h2]
        refine (abs_integral_le_integral_abs ht'.1).trans ?_
        calc ∫ s in a..t', |p s * φ s - q s * φ s|
            ≤ ∫ s in a..t', C * |p s - q s| := by
              refine integral_mono_on ht'.1 (h1.sub h2).abs
                ((hdint.mono_set (uIcc_subset_uIcc_left (hmem t' ht'))).const_mul C)
                fun s hs => ?_
              rw [← sub_mul, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right
                (by simpa [Real.norm_eq_abs] using hC s (Icc_subset_Icc_right ht'.2 hs))
                (abs_nonneg _)
          _ = C * ∫ s in a..t', |p s - q s| := integral_const_mul _ _
          _ ≤ C * ε := mul_le_mul_of_nonneg_left (hsub t' ht') hC0
      have := hle t' ht'
      linarith [(abs_le.1 hdiff).2]
    refine ⟨∫ s in a..t, q s, ?_, ?_⟩
    · rw [hP, ← integral_sub (hqint t ht) (hpint t ht)]
      refine (abs_integral_le_integral_abs ht.1).trans ((le_of_eq ?_).trans (hsub t ht))
      exact integral_congr fun s _ => abs_sub_comm _ _
    · exact le_mul_exp_integral_of_continuousOn hqc.continuousOn (fun s _ => hq0 s)
        (hgm.add_const _) hφ hle' ht
  -- pass to the limit `ε → 0⁺`
  set F : ℝ → ℝ := fun ε =>
    max ((g t + C * ε) * exp (P + ε)) ((g t + C * ε) * exp (P - ε)) with hF
  have hFc : Continuous F := by fun_prop
  have hF0 : F 0 = g t * exp P := by simp [F]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ t ≤ F ε := by
    refine eventually_nhdsWithin_of_forall fun ε hε => ?_
    obtain ⟨Q, hQ, hφQ⟩ := key ε hε
    obtain ⟨hQ1, hQ2⟩ := abs_le.1 hQ
    refine hφQ.trans ?_
    rcases le_or_gt 0 (g t + C * ε) with hg | hg
    · exact (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hg).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonpos_left (exp_le_exp.2 (by linarith)) hg.le).trans
        (le_max_right _ _)
  have hlim : Filter.Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (g t * exp P)) :=
    hF0 ▸ (hFc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim hev

/-- **Gronwall's lemma with a constant weight.** Let $g, \varphi : \mathbb{R} \to \mathbb{R}$ and
$L \ge 0$. Assume that $\varphi$ is continuous on $[a, b]$ and that $g$ is nondecreasing on
$[a, b]$. If $\varphi(t) \le g(t) + L \int_a^t \varphi$ for all $t \in [a, b]$, then
$$\varphi(t) \le g(t) e^{L (t - a)}, \qquad t \in [a, b].$$
This is the instance behind the Liapunov stability of the Cauchy problem with a Lipschitz
right-hand side, §11.1 of [quarteroni2000numerical]. -/
theorem le_mul_exp_of_le_add_integral {g φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hgm : MonotoneOn g (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (hle : ∀ t ∈ Icc a b, φ t ≤ g t + L * ∫ s in a..t, φ s) (ht : t ∈ Icc a b) :
    φ t ≤ g t * exp (L * (t - a)) := by
  have key := le_mul_exp_integral_of_continuousOn (p := fun _ => L) continuousOn_const
    (fun _ _ => hL) hgm hφ (fun t ht => by simpa [integral_const_mul] using hle t ht) ht
  simpa [integral_const, smul_eq_mul, mul_comm] using key

end Gronwall
