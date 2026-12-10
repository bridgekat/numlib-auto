/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ConnGouldToint.Chapter12.Section01
import NumlibSurface.Texts.ConnGouldToint.Chapter06.Section04
import Numlib.Analysis.Calculus.Deriv.Taylor
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Conn, Gould and Toint, Section 12.2: Generalized Cauchy decrease

This module formalizes Section 12.2 of [conn2000trust] on the trust-region method for minimizing $f$
over a closed convex set $C$ in a real Hilbert space $E$. An approximate generalized Cauchy point
(12.2.1)–(12.2.4) is a point $z = p(t)$ of the projected-gradient path
$p(t) = P_C(x - t \nabla f(x))$ that lies in the trust region, decreases the model $m$ by a fixed
fraction of the linear decrease, and is not too short. Theorem 12.2.2 shows that such a point
decreases the model by a multiple of $\chi \min\{\chi/\beta, \Delta, 1\}$, where $\chi = \chi(x, 1)$
is the criticality measure (12.1.13) and $\beta$ bounds the curvature of the model. Algorithm 12.2.2
searches for such a point by doubling and bisection of $t$, and Theorem 12.2.1 shows that the search
terminates at a noncritical point when the model gradient agrees with the objective gradient. A
feasible run of the trust-region Algorithm 12.2.1 whose steps decrease the model at least as much as
a fraction of the generalized Cauchy decrease converges to first-order critical points (Section
12.2.2).

The path and the criticality measure come from
`NumlibSurface.Texts.ConnGouldToint.Chapter12.Section01`, and the run is
`ConnGouldToint.Chapter06.BTRRun` of Chapter 6.

## Main definitions

* Equation (12.2.3), `ConnGouldToint.Chapter12.GeneralizedCauchyParams`: the constants of the
  search.
* Equations (12.2.1)–(12.2.4), `ConnGouldToint.Chapter12.IsApproxGeneralizedCauchyPoint`: an
  approximate generalized Cauchy point.
* Equation (12.2.15), `ConnGouldToint.Chapter12.cappedCriticality`: the capped criticality measure
  $\pi(x) = \min\{1, \chi(x, 1)\}$.
* Algorithm 12.2.2, `ConnGouldToint.Chapter12.CauchySearchState`,
  `ConnGouldToint.Chapter12.cauchySearchStep` and `ConnGouldToint.Chapter12.cauchySearchIterate`:
  the bracket states and the iteration of the search.
* Algorithm 12.2.2, `ConnGouldToint.Chapter12.InfiniteCauchySearch`: an infinite nonterminating
  trace of the search.

## Main results

* Theorem 12.2.1, `ConnGouldToint.Chapter12.theorem_12_2_1`: at a noncritical point, with
  model-gradient agreement, the search has no infinite nonterminating trace.
* Theorem 12.2.1, termination, `ConnGouldToint.Chapter12.theorem_12_2_1_terminates`: Algorithm
  12.2.2 reaches an approximate generalized Cauchy point for every positive initial trial.
* Theorem 12.2.1, critical points,
  `ConnGouldToint.Chapter12.isApproxGeneralizedCauchyPoint_of_normal`: a first-order critical point
  is its own approximate generalized Cauchy point.
* Theorem 12.2.1, bisection argument, `ConnGouldToint.Chapter12.not_infiniteCauchySearch`: scalar
  conditions on the tests that exclude an infinite nonterminating trace.
* Theorem 12.2.1, finite stopping, `ConnGouldToint.Chapter12.exists_cauchySearch_accept`: without
  infinite traces, the iteration reaches a parameter that passes the tests.
* Theorem 12.2.1, counterexample,
  `ConnGouldToint.Chapter12.theorem_12_2_1_without_model_gradient_agreement_counterexample`: with
  opposite model and objective gradients, no approximate generalized Cauchy point exists.
* Theorem 12.2.2, `ConnGouldToint.Chapter12.theorem_12_2_2`: an approximate generalized Cauchy point
  gives the decrease $\kappa \chi \min\{\chi/\beta, \Delta, 1\}$.
* Theorem 12.2.2, with an explicit Taylor estimate,
  `ConnGouldToint.Chapter12.theorem_12_2_2_of_taylor_bound`: the same decrease bounds from a
  quadratic upper bound on the model error at the trial point.
* Equation (12.2.15), `ConnGouldToint.Chapter12.cappedCriticality_decrease`: the decrease bound in
  terms of the capped measure $\pi$.
* Section 12.2.2, `ConnGouldToint.Chapter12.feasible_cauchy_run_firstOrder_convergence`: a feasible
  run has $\pi(x_k) \to 0$ and $\chi(x_k, 1) \to 0$, and every limit point is first-order critical.
* Section 12.2.2, with Hessian bounds,
  `ConnGouldToint.Chapter12.feasible_cauchy_run_firstOrder_convergence_of_hessian_bounds`: the same
  conclusions from bounds on the Hessians of the objective and the models.

## Notation

* $\kappa_1, \kappa_2, \kappa_3, \kappa_4$: the constants `upperSlope`, `lowerSlope`,
  `radiusFraction` and `endpointFactor` of (12.2.3).
* $P_{T_C(z)}$: the projection onto the tangent cone of $C$ at $z$.

## Deviations from the source

* **Reading.** The decrease theorem isolates the one-sided Taylor estimate and model-gradient
  agreement used in the proof. See `ConnGouldToint.Chapter12.theorem_12_2_2_of_taylor_bound`,
  `ConnGouldToint.Chapter12.theorem_12_2_2`.
* **Reading.** First-order convergence is stated for a feasible compact run with explicit trial,
  decrease and model control. See
  `ConnGouldToint.Chapter12.feasible_cauchy_run_firstOrder_convergence`,
  `ConnGouldToint.Chapter12.feasible_cauchy_run_firstOrder_convergence_of_hessian_bounds`.
* **Correction.** A one-dimensional counterexample tests the missing model-gradient agreement in the
  printed hypotheses. See
  `ConnGouldToint.Chapter12.theorem_12_2_1_without_model_gradient_agreement_counterexample`.
* **Representation.** The search uses an optional bracket and scalar tests, accepts any positive
  start, and represents stopping by a fixed state. See `ConnGouldToint.Chapter12.CauchySearchState`,
  `ConnGouldToint.Chapter12.cauchySearchStep`, `ConnGouldToint.Chapter12.cauchySearchIterate`,
  `ConnGouldToint.Chapter12.InfiniteCauchySearch`,
  `ConnGouldToint.Chapter12.exists_cauchySearch_accept`,
  `ConnGouldToint.Chapter12.not_infiniteCauchySearch`.
* **Correction.** The generalized Cauchy search requires model-gradient agreement and works for
  arbitrary positive initial trials in a closed convex set. See
  `ConnGouldToint.Chapter12.theorem_12_2_1`, `ConnGouldToint.Chapter12.theorem_12_2_1_terminates`.
* **Reading.** A critical point can be returned directly without the printed division by a possibly
  zero gradient. See `ConnGouldToint.Chapter12.isApproxGeneralizedCauchyPoint_of_normal`.
* **Theorem 12.2.1** (correction). The statement assumes that the model gradient at the base point
  equals the objective gradient. With opposite gradients every positive trial fails the upper
  decrease test. See
  `ConnGouldToint.Chapter12.theorem_12_2_1_without_model_gradient_agreement_counterexample`.
* **Algorithm 12.2.2** (reading). A first-order critical base point is returned before the initial
  trial parameter is computed, which would divide by a zero gradient. See
  `ConnGouldToint.Chapter12.isApproxGeneralizedCauchyPoint_of_normal`.
-/

open Optimization Filter Topology
open scoped RealInnerProductSpace

namespace ConnGouldToint.Chapter12

/-- **Equation (12.2.3)** of [conn2000trust]. The constants of the projected-path search are real
numbers $\kappa_1, \kappa_2, \kappa_3, \kappa_4$ with
$$0 < \kappa_1 < \kappa_2 < 1, \qquad 0 < \kappa_3 < 1, \qquad 0 < \kappa_4 < \tfrac12.$$
-/
structure GeneralizedCauchyParams where
  /-- The slope $\kappa_1$ of the upper decrease test. -/
  upperSlope : ℝ
  /-- The slope $\kappa_2$ of the lower decrease test. -/
  lowerSlope : ℝ
  /-- The fraction $\kappa_3$ of the radius in the length test. -/
  radiusFraction : ℝ
  /-- The factor $\kappa_4$ of the tangent endpoint test. -/
  endpointFactor : ℝ
  /-- The upper slope is positive: $\kappa_1 > 0$. -/
  upper_pos : 0 < upperSlope
  /-- The slopes are ordered: $\kappa_1 < \kappa_2$. -/
  slope_order : upperSlope < lowerSlope
  /-- The lower slope is less than one: $\kappa_2 < 1$. -/
  lower_lt_one : lowerSlope < 1
  /-- The radius fraction is positive: $\kappa_3 > 0$. -/
  fraction_pos : 0 < radiusFraction
  /-- The radius fraction is less than one: $\kappa_3 < 1$. -/
  fraction_lt_one : radiusFraction < 1
  /-- The endpoint factor is positive: $\kappa_4 > 0$. -/
  endpoint_pos : 0 < endpointFactor
  /-- The endpoint factor is less than one half: $\kappa_4 < 1/2$. -/
  endpoint_lt_half : endpointFactor < 1 / 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Equations (12.2.1)–(12.2.4)** of [conn2000trust]. A point $z$ is an **approximate generalized
Cauchy point** for the objective $f$, the model $m$, the base point $x$ and the radius $\Delta$
if $z = p(t)$ for some $t > 0$, $\|z - x\| \le \Delta$,
$$m(z) \le m(x) + \kappa_1 \langle \nabla f(x), z - x \rangle,$$
and at least one of the following holds:
* $\|z - x\| \ge \kappa_3 \Delta$;
* $m(z) \ge m(x) + \kappa_2 \langle \nabla f(x), z - x \rangle$;
* $\|P_{T_C(z)}(-\nabla f(x))\| \le \kappa_4 |\langle \nabla f(x), z - x \rangle| / \Delta$.

The last alternative is the tangent stopping test. The path $p$ is
`ConnGouldToint.Chapter12.projectedGradientPath C f x`. -/
def IsApproxGeneralizedCauchyPoint (P : GeneralizedCauchyParams) (C : Set E)
    (f m : E → ℝ) (x : E) (Δ : ℝ) (z : E) : Prop :=
  ∃ t > 0, z = projectedGradientPath C f x t ∧ ‖z - x‖ ≤ Δ ∧
    m z ≤ m x + P.upperSlope * ⟪gradient f x, z - x⟫ ∧
    (P.radiusFraction * Δ ≤ ‖z - x‖ ∨
      m x + P.lowerSlope * ⟪gradient f x, z - x⟫ ≤ m z ∨
      ‖bestApprox (tangentDirections C z) (-gradient f x)‖ ≤
        P.endpointFactor * (|⟪gradient f x, z - x⟫| / Δ))

/-- **Theorem 12.2.2** of [conn2000trust], with the Taylor estimate explicit. Let $C$ be closed and
convex, $x \in C$, $\Delta > 0$ and $\beta > 0$, and let $z$ be an approximate generalized
Cauchy point with
$$m(z) - m(x) - \langle \nabla f(x), z - x \rangle \le \frac{\beta}{2} \|z - x\|^2.$$
Let $\kappa = \min\{\kappa_1 \kappa_3 / 2, \ 2 \kappa_1 (1 - \kappa_2)\}$ and
$\chi = \chi(x, 1)$. Then $\kappa > 0$,
$$\kappa \chi \min\left\{\frac{\chi}{\beta}, \Delta, 1\right\} \le m(x) - m(z), \qquad \kappa_1
  |\langle \nabla f(x), z - x \rangle| \le m(x) - m(z).$$

The curvature estimate is needed only at the trial point, and it is used in the case of the
lower decrease test.

**Reading.** The first version uses only a one-sided Taylor bound at the trial, while the
differentiable-model version uses a segment Hessian bound and explicit agreement of derivatives at
the base. Both use a positive curvature bound and give an explicit positive decrease coefficient.
-/
theorem theorem_12_2_2_of_taylor_bound (P : GeneralizedCauchyParams) {C : Set E}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {f m : E → ℝ} {x z : E}
    (hx : x ∈ C) {Δ β : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β)
    (hm : IsApproxGeneralizedCauchyPoint P C f m x Δ z)
    (hTaylor : m z - (m x + ⟪gradient f x, z - x⟫) ≤ β * ‖z - x‖ ^ 2 / 2) :
    let κ := min (P.upperSlope * P.radiusFraction / 2)
      (2 * P.upperSlope * (1 - P.lowerSlope))
    0 < κ ∧
    κ * criticality C f x 1 * min (criticality C f x 1 / β) (min Δ 1) ≤ m x - m z ∧
    P.upperSlope * |⟪gradient f x, z - x⟫| ≤ m x - m z := by
  obtain ⟨t, ht, rfl, _, hupper, hstop⟩ := hm
  let z := projectedGradientPath C f x t
  let d := z - x
  let r := ‖d‖
  let χ := criticality C f x 1
  let L := |⟪gradient f x, d⟫|
  let D := m x - m z
  let u := P.upperSlope
  let a := P.radiusFraction
  let κ := min (u * a / 2) (2 * u * (1 - P.lowerSlope))
  let q := min (χ / β) (min Δ 1)
  obtain ⟨hz, hmin, _⟩ := theorem_12_1_4 hclosed hconv (f := f) hx ht.le
  have hd : x + d = z := by dsimp [d]; abel
  have hz' : x + d ∈ C := hd ▸ hz
  have hs : ⟪gradient f x, d⟫ ≤ 0 := by
    have h := (isMinOn_iff.mp hmin) (0 : E) (by simp [hx])
    simpa only [inner_zero_right] using h
  have hL : L = -⟪gradient f x, d⟫ := abs_of_nonpos hs
  have hcr : criticality C f x r = L := by
    change linearDecrease C x (-gradient f x) r = L
    rw [hL, ← inner_neg_left]
    apply le_antisymm _ (inner_le_linearDecrease hz' le_rfl)
    apply linearDecrease_le hx (norm_nonneg _)
    intro v hv hn
    simpa only [inner_neg_left, neg_le_neg_iff] using (isMinOn_iff.mp hmin) v ⟨hv, hn⟩
  have hχ : 0 ≤ χ := linearDecrease_nonneg hx zero_le_one
  have hq : 0 ≤ q := le_min (div_nonneg hχ hβ.le) (le_min hΔ.le zero_le_one)
  have hD : u * L ≤ D := by
    change m z ≤ m x + u * ⟪gradient f x, d⟫ at hupper
    dsimp [D]
    rw [hL, mul_neg]
    linarith
  have hu : 0 < u := P.upper_pos
  have ha : 0 < a := P.fraction_pos
  have ha₁ : a ≤ 1 := P.fraction_lt_one.le
  have hκ : 0 < κ := lt_min (half_pos (mul_pos hu ha))
    (mul_pos (by positivity) (sub_pos.mpr P.lower_lt_one))
  have hκu : κ ≤ u := (min_le_left _ _).trans
    (by nlinarith [mul_le_mul_of_nonneg_left ha₁ hu.le])
  change 0 < κ ∧ κ * χ * q ≤ D ∧ u * L ≤ D
  refine ⟨hκ, ?_, hD⟩
  have hscale (b : ℝ) (hb : 0 < b) (hb₁ : b ≤ 1) :
      χ * b ≤ criticality C f x b := by
    have h := (theorem_12_1_5 (f := f) hconv hx).2.1
      (show b ∈ Set.Ioi 0 from hb) (show (1 : ℝ) ∈ Set.Ioi 0 from (zero_lt_one : (0 : ℝ) < 1)) hb₁
    change χ / 1 ≤ criticality C f x b / b at h
    rw [div_one] at h
    exact (le_div_iff₀ hb).mp h
  by_cases hbig : 1 ≤ r
  · have hc : χ ≤ L := hcr ▸ linearDecrease_mono_radius hx zero_le_one hbig
    have hq₁ : q ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    calc
      κ * χ * q ≤ κ * χ := mul_le_of_le_one_right (mul_nonneg hκ.le hχ) hq₁
      _ ≤ u * L := mul_le_mul hκu hc hχ hu.le
      _ ≤ D := hD
  have hr₁ : r < 1 := lt_of_not_ge hbig
  by_cases hzero : r = 0
  · have hdx : d = 0 := norm_eq_zero.mp hzero
    have hp : z = x := sub_eq_zero.mp hdx
    have hn := projectedRay_residual_mem_normal ⟨x, hx⟩ hclosed hconv x (-gradient f x) t
    change x + t • (-gradient f x) - z ∈ normalDirections C z at hn
    rw [hp, add_sub_cancel_left] at hn
    have hcrit : ∀ y ∈ C, 0 ≤ ⟪gradient f x, y - x⟫ := by
      intro y hy
      have h := mem_normalDirections.mp hn y hy
      rw [real_inner_smul_left, inner_neg_left] at h
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * ⟪gradient f x, y - x⟫) ht
    have hχ₀ := (linearDecrease_eq_zero_iff (v := -gradient f x) hconv hx).mpr
      (mem_normalDirections.mpr fun y hy ↦ by
        simpa only [inner_neg_left, neg_nonpos] using hcrit y hy)
    change χ = 0 at hχ₀
    rw [hχ₀, mul_zero, zero_mul]
    exact (mul_nonneg hu.le (abs_nonneg _)).trans hD
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have hχr : χ * r ≤ L := hcr ▸ hscale r hr hr₁.le
  have hqΔ : q ≤ Δ := (min_le_right _ _).trans (min_le_left _ _)
  have hqβ : q ≤ χ / β := min_le_left _ _
  have hfrom (c : ℝ) (hc : 0 ≤ c) (hcκ : κ ≤ u * c) (hL' : c * χ * q ≤ L) :
      κ * χ * q ≤ D := by
    calc
      κ * χ * q ≤ (u * c) * χ * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcκ hχ) hq
      _ = u * (c * χ * q) := by ring
      _ ≤ u * L := mul_le_mul_of_nonneg_left hL' hu.le
      _ ≤ D := hD
  by_cases hfar : a * Δ ≤ r
  · apply hfrom a ha.le
    · exact (min_le_left _ _).trans (by linarith [mul_pos hu ha])
    · calc
        a * χ * q = χ * (a * q) := by ring
        _ ≤ χ * r := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hqΔ ha.le).trans hfar) hχ
        _ ≤ L := hχr
  rcases hstop with hf | hlower | hend
  · exact (hfar hf).elim
  · have hl : (1 - P.lowerSlope) * L ≤ β * r ^ 2 / 2 := by
      change m x + P.lowerSlope * ⟪gradient f x, d⟫ ≤ m z at hlower
      change m z - (m x + ⟪gradient f x, d⟫) ≤ β * r ^ 2 / 2 at hTaylor
      rw [hL]
      linarith
    have hl₀ : 0 ≤ 1 - P.lowerSlope := sub_nonneg.mpr P.lower_lt_one.le
    have hmul := (mul_le_mul_of_nonneg_left hχr hl₀).trans hl
    have hrr : 2 * (1 - P.lowerSlope) * (χ / β) ≤ r := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hβ).mpr
      apply (mul_le_mul_iff_of_pos_right hr).mp
      nlinarith only [hmul]
    apply hfrom (2 * (1 - P.lowerSlope)) (by positivity)
    · exact (min_le_right _ _).trans_eq (by ring)
    · calc
        _ = χ * (2 * (1 - P.lowerSlope) * q) := by ring
        _ ≤ χ * r := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hqβ (by positivity)).trans hrr) hχ
        _ ≤ L := hχr
  · let b := min (a * Δ) 1
    have hb : 0 < b := lt_min (mul_pos ha hΔ) zero_lt_one
    have hrb : r < b := lt_min (lt_of_not_ge hfar) hr₁
    have hbΔ : b ≤ Δ := (min_le_left _ _).trans (mul_le_of_le_one_left hΔ.le ha₁)
    let T := ‖bestApprox (tangentDirections C z) (-gradient f x)‖
    have hbound := (theorem_12_1_5 (f := f) hconv hx).2.2.1 d hz' b hrb
    have hT : T ≤ P.endpointFactor * (L / Δ) := hend
    have hLT : 0 ≤ L / Δ := div_nonneg (abs_nonneg _) hΔ.le
    have htwo : 2 * b * T ≤ L := by
      calc
        _ ≤ 2 * Δ * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbΔ (by norm_num)) (norm_nonneg _)
        _ ≤ 2 * Δ * (P.endpointFactor * (L / Δ)) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
        _ = (2 * P.endpointFactor) * L := by field_simp
        _ ≤ L := mul_le_of_le_one_left (abs_nonneg _) (by linarith [P.endpoint_lt_half])
    rw [hd] at hbound
    have hχb := (hscale b hb (min_le_right _ _)).trans (hbound.trans (add_le_add le_rfl htwo))
    have hab : a * q ≤ b := le_min (mul_le_mul_of_nonneg_left hqΔ ha.le)
      ((mul_le_of_le_one_left hq ha₁).trans ((min_le_right _ _).trans (min_le_right _ _)))
    apply hfrom (a / 2) (div_nonneg ha.le (by norm_num))
    · exact (min_le_left _ _).trans_eq (by ring)
    · have hh := (mul_le_mul_of_nonneg_left hab hχ).trans hχb
      linarith

/-- **Theorem 12.2.2** of [conn2000trust]. Let $C$ be closed and convex, $x \in C$, $\Delta > 0$ and
$\beta > 0$, and let $z$ be an approximate generalized Cauchy point. Let $m$ be twice
differentiable with $m'(x) = f'(x)$ and $\|\nabla^2 m(y)\| \le \beta$ for every $y$ on the
segment $[x, z]$. Then, with $\kappa$ and $\chi$ as in
`ConnGouldToint.Chapter12.theorem_12_2_2_of_taylor_bound`, $\kappa > 0$,
$$\kappa \chi \min\left\{\frac{\chi}{\beta}, \Delta, 1\right\} \le m(x) - m(z), \qquad \kappa_1
  |\langle \nabla f(x), z - x \rangle| \le m(x) - m(z).$$

The curvature bound is needed only on the segment to the trial point.

**Reading.** The first version uses only a one-sided Taylor bound at the trial, while the
differentiable-model version uses a segment Hessian bound and explicit agreement of derivatives at
the base. Both use a positive curvature bound and give an explicit positive decrease coefficient.
-/
theorem theorem_12_2_2 (P : GeneralizedCauchyParams) {C : Set E}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {f m : E → ℝ} {x z : E}
    (hx : x ∈ C) {Δ β : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β)
    (hpoint : IsApproxGeneralizedCauchyPoint P C f m x Δ z)
    (hm : Differentiable ℝ m) (hdm : Differentiable ℝ (fderiv ℝ m))
    (hgrad : fderiv ℝ m x = fderiv ℝ f x)
    (hH : ∀ y ∈ segment ℝ x z, ‖fderiv ℝ (fderiv ℝ m) y‖ ≤ β) :
    let κ := min (P.upperSlope * P.radiusFraction / 2)
      (2 * P.upperSlope * (1 - P.lowerSlope))
    0 < κ ∧
    κ * criticality C f x 1 * min (criticality C f x 1 / β) (min Δ 1) ≤ m x - m z ∧
    P.upperSlope * |⟪gradient f x, z - x⟫| ≤ m x - m z := by
  have he : x + (z - x) = z := by abel
  have ht := norm_sub_firstOrder_le_of_hessian_bound (s := z - x)
    (convex_segment x z) (left_mem_segment ℝ x z)
    (by rw [he]; exact right_mem_segment ℝ x z)
    (fun y _ ↦ hm y) (fun y _ ↦ hdm y) hH
  rw [he, hgrad, ← inner_gradient_left, Real.norm_eq_abs] at ht
  apply theorem_12_2_2_of_taylor_bound P hclosed hconv hx hΔ hβ hpoint
  exact (le_abs_self _).trans (ht.trans_eq (by ring))

/-- **Equation (12.2.15)** of [conn2000trust]. The **capped criticality measure** is
$\pi(x) = \min\{1, \chi(x, 1)\}$. -/
noncomputable def cappedCriticality (C : Set E) (f : E → ℝ) (x : E) : ℝ :=
  min 1 (criticality C f x 1)

/-- **Equation (12.2.15)** of [conn2000trust], sufficient decrease. Let $x \in C$, $\kappa \ge 0$,
$\beta \ge 1$ and $\Delta \ge 0$, and let $\chi = \chi(x, 1)$. If $\kappa \chi \min\{\chi/\beta,
\min\{\Delta, 1\}\} \le D$, then
$$\kappa \pi(x) \min\left\{\frac{\pi(x)}{\beta}, \Delta\right\} \le D.$$
So the decrease of Theorem 12.2.2 gives the sufficient-decrease test with the capped measure and
the conventional curvature denominator $\beta \ge 1$. -/
theorem cappedCriticality_decrease {C : Set E} {f : E → ℝ} {x : E}
    (hx : x ∈ C) {κ β Δ D : ℝ} (hκ : 0 ≤ κ) (hβ : 1 ≤ β) (hΔ : 0 ≤ Δ)
    (h : κ * criticality C f x 1 * min (criticality C f x 1 / β) (min Δ 1) ≤ D) :
    κ * cappedCriticality C f x * min (cappedCriticality C f x / β) Δ ≤ D := by
  let π := cappedCriticality C f x
  let χ := criticality C f x 1
  have hχ : 0 ≤ χ := linearDecrease_nonneg hx zero_le_one
  have hπ : π ≤ χ := min_le_right _ _
  have hp : π / β ≤ 1 := (div_le_one (zero_lt_one.trans_le hβ)).mpr
    ((min_le_left _ _).trans hβ)
  have hmin : min (π / β) Δ ≤ min (χ / β) (min Δ 1) :=
    le_min ((min_le_left _ _).trans (div_le_div_of_nonneg_right hπ (by linarith)))
      (le_min (min_le_right _ _) ((min_le_left _ _).trans hp))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hπ hκ) hmin
    (le_min (div_nonneg (le_min zero_le_one hχ) (by linarith)) hΔ)
    (mul_nonneg hκ hχ)).trans h

open Chapter06 in
/-- **Section 12.2.2** of [conn2000trust], first-order convergence of Algorithm 12.2.1. Consider a
run of the basic trust-region algorithm whose iterates lie in $C \cap K$, with $C$ closed and
convex and $K$ compact, and let $\nabla f$ be continuous and $f(x_k)$ bounded below. Let
$\|s_k\| \le \Delta_k$, let $u_k$ be an approximate generalized Cauchy point for the model $m_k$
at $x_k$ with radius $\Delta_k$, and let $a \in (0, 1]$, $B$ and $\beta_k \in [1, B]$ satisfy,
for all $k$,
$$a \bigl(m_k(x_k) - m_k(u_k)\bigr) \le m_k(x_k) - m_k(x_k + s_k), \qquad m_k(u_k) - m_k(x_k) -
  \langle \nabla f(x_k), u_k - x_k \rangle \le \frac{\beta_k}{2} \|u_k - x_k\|^2,$$
$f(x_k) = m_k(x_k)$ and $|f(x_k + s_k) - m_k(x_k + s_k)| \le B \Delta_k^2$. Then
$\pi(x_k) \to 0$ and $\chi(x_k, 1) \to 0$, and every limit $z$ of a subsequence $x_{j(k)}$ with
$j(k) \to \infty$ satisfies $z \in C$ and $-\nabla f(z) \in N_C(z)$.

So the capped and the uncapped criticality measures both tend to zero, and every limit point
satisfies the convex first-order condition.

**Reading.** The convergence result uses a feasible run of the shared basic trust-region algorithm
with an explicit compact set containing the iterates. It requires bounded curvature surrogates and
model decrease compared to the trial point. The two versions use Taylor or Hessian control for the
model errors.
-/
theorem feasible_cauchy_run_firstOrder_convergence
    {P : BTRParams} {C K : Set E} {f : E → ℝ}
    {sufficient : ℕ → (E → ℝ) → E → E → Prop}
    (run : BTRRun f P sufficient) (Q : GeneralizedCauchyParams)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hK : IsCompact K)
    (hx : ∀ k, run.x k ∈ C) (hxK : ∀ k, run.x k ∈ K)
    (hg : Continuous (gradient f)) (hstep : ∀ k, ‖run.s k‖ ≤ run.Δ k)
    (u : ℕ → E) (β : ℕ → ℝ) {B a : ℝ} (hβ : ∀ k, 1 ≤ β k) (hβB : ∀ k, β k ≤ B)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (htrial : ∀ k, IsApproxGeneralizedCauchyPoint Q C f (run.model k) (run.x k) (run.Δ k) (u k))
    (hcmp : ∀ k, a * (run.model k (run.x k) - run.model k (u k)) ≤
      run.model k (run.x k) - run.model k (run.x k + run.s k))
    (hTaylor : ∀ k, run.model k (u k) -
      (run.model k (run.x k) + ⟪gradient f (run.x k), u k - run.x k⟫) ≤
        β k * ‖u k - run.x k‖ ^ 2 / 2)
    (hval : ∀ k, f (run.x k) = run.model k (run.x k))
    (herr : ∀ k, |f (run.x k + run.s k) - run.model k (run.x k + run.s k)| ≤ B * run.Δ k ^ 2)
    (hlower : BddBelow (Set.range (f ∘ run.x))) :
    Tendsto (cappedCriticality C f ∘ run.x) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ criticality C f (run.x k) 1) atTop (𝓝 0) ∧
      ∀ z (j : ℕ → ℕ), Tendsto j atTop atTop → Tendsto (run.x ∘ j) atTop (𝓝 z) →
        z ∈ C ∧ -gradient f z ∈ normalDirections C z := by
  let κ := min (Q.upperSlope * Q.radiusFraction / 2) (2 * Q.upperSlope * (1 - Q.lowerSlope))
  have hκpos : 0 < κ := lt_min (half_pos (mul_pos Q.upper_pos Q.fraction_pos))
    (mul_pos (mul_pos (by norm_num : 0 < (2 : ℝ)) Q.upper_pos) (sub_pos.mpr Q.lower_lt_one))
  have hκlt : κ < 1 := (min_le_left _ _).trans_lt (by
    have hU := Q.slope_order.trans Q.lower_lt_one
    have h := mul_le_mul_of_nonneg_left Q.fraction_lt_one.le Q.upper_pos.le
    linarith only [hU, h])
  have hc : ContinuousOn (fun x ↦ criticality C f x 1) C :=
    continuousOn_linearDecrease_one hconv hg.neg.continuousOn
  have hcap : ContinuousOn (cappedCriticality C f) C := ContinuousOn.inf' continuousOn_const hc
  have huncap (x : E) (h : cappedCriticality C f x < 1) :
      cappedCriticality C f x = criticality C f x 1 := by
    apply min_eq_right
    by_contra! hh
    exact h.not_ge (min_eq_left hh.le).ge
  have hdec (k : ℕ) : (a * κ) * cappedCriticality C f (run.x k) *
      min (cappedCriticality C f (run.x k) / β k) (run.Δ k) ≤
        run.model k (run.x k) - run.model k (run.x k + run.s k) := by
    have h := theorem_12_2_2_of_taylor_bound Q hclosed hconv (hx k) (run.delta_pos k)
      (zero_lt_one.trans_le (hβ k)) (htrial k) (hTaylor k)
    have hcap := cappedCriticality_decrease (hx k) hκpos.le (hβ k) (run.delta_pos k).le h.2.1
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hcap ha.1.le).trans (hcmp k)
  have hπ : Tendsto (cappedCriticality C f ∘ run.x) atTop (𝓝 0) :=
    tendsto_criticality_zero_of_uniformContinuousOn run (cappedCriticality C f) β (S := C ∩ K)
      ⟨mul_pos ha.1 hκpos, (mul_le_of_le_one_left hκpos.le ha.2).trans_lt hκlt⟩
      (fun k ↦ zero_lt_one.trans_le (hβ k)) hβB zero_le_one
      (fun k ↦ by simpa only [one_mul] using hstep k) (fun k ↦ ⟨hx k, hxK k⟩)
      ((hK.inter_left hclosed).uniformContinuousOn_of_continuous
        (hcap.mono Set.inter_subset_left))
      (fun k ↦ le_min zero_le_one (linearDecrease_nonneg (hx k) zero_le_one))
      hval hdec herr hlower
  have hχ : Tendsto (fun k ↦ criticality C f (run.x k) 1) atTop (𝓝 0) :=
    hπ.congr' ((hπ.eventually (gt_mem_nhds zero_lt_one)).mono fun k hk ↦ huncap _ hk)
  refine ⟨hπ, hχ, ?_⟩
  intro z j hj hjz
  have hz : z ∈ C := hclosed.mem_of_tendsto hjz (.of_forall fun k ↦ hx (j k))
  have hzC : Tendsto (run.x ∘ j) atTop (𝓝[C] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hjz, .of_forall fun k ↦ hx (j k)⟩
  have hz0 : criticality C f z 1 = 0 :=
    tendsto_nhds_unique ((hc z hz).tendsto.comp hzC) (hχ.comp hj)
  exact ⟨hz, (linearDecrease_eq_zero_iff hconv hz).mp hz0⟩

open Chapter06 in
/-- **Section 12.2.2** of [conn2000trust], first-order convergence under Hessian bounds. Consider a
run as in `ConnGouldToint.Chapter12.feasible_cauchy_run_firstOrder_convergence`, with iterates
in $C \cap K$, $\|s_k\| \le \Delta_k$, approximate generalized Cauchy points $u_k$, the
comparison $a (m_k(x_k) - m_k(u_k)) \le m_k(x_k) - m_k(x_k + s_k)$ with $a \in (0, 1]$, and
$f(x_k) = m_k(x_k)$. Assume that $f$ is twice continuously differentiable with
$\|\nabla^2 f(y)\| \le H$ for all $y$, that each $m_k$ is twice differentiable with
$m_k'(x_k) = f'(x_k)$, and that $\|\nabla^2 m_k(y)\| \le \beta_k - 1$ on the closed ball of
radius $\Delta_k$ about $x_k$, with $1 \le \beta_k \le B$. Then $\pi(x_k) \to 0$ and
$\chi(x_k, 1) \to 0$, and every limit $z$ of a subsequence $x_{j(k)}$ with $j(k) \to \infty$
satisfies $z \in C$ and $-\nabla f(z) \in N_C(z)$.

The Hessian bounds supply the model accuracy hypotheses of the first-order convergence theorem.

**Reading.** The convergence result uses a feasible run of the shared basic trust-region algorithm
with an explicit compact set containing the iterates. It requires bounded curvature surrogates and
model decrease compared to the trial point. The two versions use Taylor or Hessian control for the
model errors.
-/
theorem feasible_cauchy_run_firstOrder_convergence_of_hessian_bounds
    {P : BTRParams} {C K : Set E} {f : E → ℝ}
    {sufficient : ℕ → (E → ℝ) → E → E → Prop}
    (run : BTRRun f P sufficient) (Q : GeneralizedCauchyParams)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hK : IsCompact K)
    (hx : ∀ k, run.x k ∈ C) (hxK : ∀ k, run.x k ∈ K)
    (hf : ContDiff ℝ 2 f) (hstep : ∀ k, ‖run.s k‖ ≤ run.Δ k)
    (u : ℕ → E) (β : ℕ → ℝ) {B H a : ℝ}
    (hβ : ∀ k, 1 ≤ β k) (hβB : ∀ k, β k ≤ B)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (htrial : ∀ k, IsApproxGeneralizedCauchyPoint Q C f (run.model k) (run.x k) (run.Δ k) (u k))
    (hcmp : ∀ k, a * (run.model k (run.x k) - run.model k (u k)) ≤
      run.model k (run.x k) - run.model k (run.x k + run.s k))
    (hval : ∀ k, f (run.x k) = run.model k (run.x k))
    (hmatch : ∀ k, fderiv ℝ (run.model k) (run.x k) = fderiv ℝ f (run.x k))
    (hF : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ H)
    (hm : ∀ k, Differentiable ℝ (run.model k))
    (hdm : ∀ k, Differentiable ℝ (fderiv ℝ (run.model k)))
    (hM : ∀ k, ∀ y ∈ Metric.closedBall (run.x k) (run.Δ k),
      ‖fderiv ℝ (fderiv ℝ (run.model k)) y‖ ≤ β k - 1) :
    Tendsto (cappedCriticality C f ∘ run.x) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ criticality C f (run.x k) 1) atTop (𝓝 0) ∧
      ∀ z (j : ℕ → ℕ), Tendsto j atTop atTop → Tendsto (run.x ∘ j) atTop (𝓝 z) →
        z ∈ C ∧ -gradient f z ∈ normalDirections C z := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf1.continuous_fderiv one_ne_zero)
  have hbelow : BddBelow (Set.range (f ∘ run.x)) :=
    (hK.bddBelow_image hf.continuous.continuousOn).mono
      (show Set.range (f ∘ run.x) ⊆ f '' K from fun _ ⟨k, hk⟩ ↦ ⟨run.x k, hxK k, hk⟩)
  have hTaylor (k : ℕ) : run.model k (u k) -
      (run.model k (run.x k) + ⟪gradient f (run.x k), u k - run.x k⟫) ≤
        β k * ‖u k - run.x k‖ ^ 2 / 2 := by
    obtain ⟨_, _, _, hball, _⟩ := htrial k
    have hu : u k ∈ Metric.closedBall (run.x k) (run.Δ k) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hball
    have he : run.x k + (u k - run.x k) = u k := by abel
    have h := norm_sub_firstOrder_le_of_hessian_bound (s := u k - run.x k)
      (convex_closedBall (run.x k) (run.Δ k))
      (Metric.mem_closedBall_self (run.delta_pos k).le) (he.symm ▸ hu) (fun y _ ↦ hm k y)
      (fun y _ ↦ hdm k y) (fun y hy ↦ (hM k y hy).trans (sub_le_self _ zero_le_one))
    rw [he, Real.norm_eq_abs, hmatch, ← toDual_gradient, InnerProductSpace.toDual_apply_apply] at h
    exact (le_abs_self _).trans (h.trans_eq (by ring))
  have herr (k : ℕ) : |f (run.x k + run.s k) - run.model k (run.x k + run.s k)| ≤
      max H B * run.Δ k ^ 2 := by
    let p := normSeminorm ℝ E
    have hsep (v : E) (hv : p v = 0) : v = 0 := norm_eq_zero.mp (show ‖v‖ = 0 from hv)
    have hm' (y : E) (hy : y ∈ p.closedBall (run.x k) (run.Δ k)) :
        ‖fderiv ℝ (fderiv ℝ (run.model k)) y‖ ≤ β k - 1 := by
      apply hM k y
      rw [Seminorm.mem_closedBall] at hy
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have h := (theorem_6_4_1 p hsep (run.delta_pos k).le (hβ k) (hstep k)
      hf hF (fun y _ ↦ hm k y) (fun y _ ↦ hdm k y) hm' (hval k).symm (hmatch k)).2
      1 zero_le_one (fun v ↦ by change ‖v‖ ≤ 1 * ‖v‖; rw [one_mul])
    exact h.trans (by
      simp only [uniformHessianConstant, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (hβB k)) (sq_nonneg _))
  exact feasible_cauchy_run_firstOrder_convergence run Q hclosed hconv hK hx hxK hg hstep
    u β hβ (fun k ↦ (hβB k).trans (le_max_right _ _)) ha htrial hcmp hTaylor hval herr hbelow

/-- **Theorem 12.2.1** of [conn2000trust], counterexample to the printed statement. For any
constants (12.2.3), let $C = \mathbb{R}$, $f(y) = y$, $m(y) = -y$, $x = 0$ and $\Delta = 1$.
Both functions are twice continuously differentiable, but no point $z$ is an approximate
generalized Cauchy point.

The model gradient is opposite to the objective gradient, so every positive projected trial
fails the upper decrease test (12.2.1). The feasible set is the whole line, which is described
by the constant strictly feasible constraint $1 \ge 0$.

**Correction.** The printed hypotheses omit AM.2. Opposite model and objective derivatives already
prevent any positive trial from passing the upper decrease test in one dimension.
-/
theorem theorem_12_2_1_without_model_gradient_agreement_counterexample
    (P : GeneralizedCauchyParams) :
    ContDiff ℝ 2 (id : ℝ → ℝ) ∧ ContDiff ℝ 2 (fun y : ℝ ↦ -y) ∧
    ∀ z, ¬ IsApproxGeneralizedCauchyPoint P Set.univ id (fun y : ℝ ↦ -y) 0 1 z := by
  refine ⟨contDiff_id, contDiff_id.neg, ?_⟩
  intro z hz
  obtain ⟨t, ht, rfl, _, hm, _⟩ := hz
  have hg : gradient (id : ℝ → ℝ) 0 = 1 := by rw [gradient_eq_deriv', deriv_id]
  have hp : projectedGradientPath Set.univ (id : ℝ → ℝ) 0 t = -t := by
    unfold projectedGradientPath projectedRay
    rw [hg]
    simp only [smul_eq_mul, mul_neg, mul_one, zero_add]
    apply (bestApprox_eq_iff ⟨0, Set.mem_univ _⟩ isClosed_univ
      (convex_univ : Convex ℝ (Set.univ : Set ℝ))).2
    exact ⟨Set.mem_univ _, by simp⟩
  rw [hp, hg] at hm
  simp only [neg_neg, neg_zero, sub_zero, zero_add, Real.inner_apply, one_mul] at hm
  nlinarith [mul_pos P.upper_pos ht]

/-- **Algorithm 12.2.2** of [conn2000trust]. A bracket state of the search consists of a lower
endpoint, an optional upper endpoint and a trial parameter. A missing upper endpoint means that
the search is still doubling its trial parameter.

**Reading.** Infinity is an absent upper bracket. The upper scalar test combines both required
inequalities and the endpoint predicate combines the applicable alternatives. The recursion accepts
an arbitrary positive initial parameter and remains at the accepted trial, while the source stops.
-/
structure CauchySearchState where
  /-- The lower endpoint of the bracket. -/
  lo : ℝ
  /-- The upper endpoint of the bracket, if one has been found. -/
  hi : Option ℝ
  /-- The current trial parameter. -/
  trial : ℝ

/-- **Algorithm 12.2.2** of [conn2000trust], one step. Given the upper test $U$, the lower test $L$
and the endpoint test, a state with trial $t$ is updated as follows. If $U(t) \le 0$ and either
$L(t) \ge 0$ or the endpoint test holds at $t$, the state is accepted and kept. If $U(t) \le 0$
and both stopping tests fail, $t$ becomes the lower endpoint and the next trial is $2t$ without
an upper endpoint $b$, or $(t + b)/2$ with one. If $U(t) > 0$, $t$ becomes the upper endpoint
and the next trial is $(\ell + t)/2$, with $\ell$ the lower endpoint.

Accepted states are kept, so that the iteration is defined at every natural index.

**Reading.** Infinity is an absent upper bracket. The upper scalar test combines both required
inequalities and the endpoint predicate combines the applicable alternatives. The recursion accepts
an arbitrary positive initial parameter and remains at the accepted trial, while the source stops.
-/
noncomputable def cauchySearchStep (U L : ℝ → ℝ) (endpoint : ℝ → Prop)
    (s : CauchySearchState) : CauchySearchState :=
  open Classical in
  if U s.trial ≤ 0 then
    if 0 ≤ L s.trial ∨ endpoint s.trial then s else
      ⟨s.trial, s.hi, match s.hi with
        | none => 2 * s.trial
        | some b => (s.trial + b) / 2⟩
  else
    ⟨s.lo, some s.trial, (s.lo + s.trial) / 2⟩

/-- **Algorithm 12.2.2** of [conn2000trust]. The sequence of bracket states, which starts with the
lower endpoint $0$, no upper endpoint and the trial $t_0$, and applies
`ConnGouldToint.Chapter12.cauchySearchStep` at each index.

**Reading.** Infinity is an absent upper bracket. The upper scalar test combines both required
inequalities and the endpoint predicate combines the applicable alternatives. The recursion accepts
an arbitrary positive initial parameter and remains at the accepted trial, while the source stops.
-/
noncomputable def cauchySearchIterate (U L : ℝ → ℝ) (endpoint : ℝ → Prop) (t₀ : ℝ) :
    ℕ → CauchySearchState
  | 0 => ⟨0, none, t₀⟩
  | k + 1 => cauchySearchStep U L endpoint (cauchySearchIterate U L endpoint t₀ k)

/-- **Algorithm 12.2.2** of [conn2000trust]. An infinite nonterminating trace of the search consists
of lower endpoints $\ell_k$, optional upper endpoints $b_k$ and trials $t_k$ with $t_0 > 0$,
$\ell_0 = 0$ and no initial upper endpoint, such that for all $k$:
* if $U(t_k) \le 0$, then $L(t_k) < 0$ and the endpoint test fails at $t_k$, and
  $\ell_{k+1} = t_k$, $b_{k+1} = b_k$;
* if $U(t_k) > 0$, then $\ell_{k+1} = \ell_k$ and $b_{k+1} = t_k$;
* $t_{k+1} = 2 t_k$ if there is no upper endpoint $b_{k+1}$, and
  $t_{k+1} = (\ell_{k+1} + b_{k+1})/2$ otherwise.

The upper test passes when $U \le 0$, the two scalar stopping tests pass when $L \ge 0$, and the
endpoint test is the remaining stopping test.

**Reading.** Infinity is an absent upper bracket. The upper scalar test combines both required
inequalities and the endpoint predicate combines the applicable alternatives. The recursion accepts
an arbitrary positive initial parameter and remains at the accepted trial, while the source stops.
-/
structure InfiniteCauchySearch (U L : ℝ → ℝ) (endpoint : ℝ → Prop) where
  /-- The lower endpoints $\ell_k$. -/
  lo : ℕ → ℝ
  /-- The optional upper endpoints $b_k$. -/
  hi : ℕ → Option ℝ
  /-- The trial parameters $t_k$. -/
  trial : ℕ → ℝ
  /-- The initial trial is positive: $t_0 > 0$. -/
  trial_initial_pos : 0 < trial 0
  /-- The initial lower endpoint is $\ell_0 = 0$. -/
  lo_initial : lo 0 = 0
  /-- There is no initial upper endpoint. -/
  hi_initial : hi 0 = none
  /-- The search never stops: whenever $U(t_k) \le 0$, also $L(t_k) < 0$ and the endpoint test
  fails. -/
  no_stop : ∀ k, U (trial k) ≤ 0 → L (trial k) < 0 ∧ ¬endpoint (trial k)
  /-- A trial that passes the upper test becomes the lower endpoint, and the upper endpoint is kept.
  -/
  pass : ∀ k, U (trial k) ≤ 0 → lo (k + 1) = trial k ∧ hi (k + 1) = hi k
  /-- A trial that fails the upper test becomes the upper endpoint, and the lower endpoint is kept.
  -/
  fail : ∀ k, 0 < U (trial k) → lo (k + 1) = lo k ∧ hi (k + 1) = some (trial k)
  /-- The next trial doubles without an upper endpoint and bisects the bracket with one. -/
  next : ∀ k, trial (k + 1) =
    match hi (k + 1) with
    | none => 2 * trial k
    | some b => (lo (k + 1) + b) / 2

/-- **Theorem 12.2.1** of [conn2000trust], finite stopping. If the tests $U$, $L$ and the endpoint
test admit no infinite nonterminating trace, then for every $t_0 > 0$ there is an index $k$ such
that the trial $t$ of `ConnGouldToint.Chapter12.cauchySearchIterate` at $k$ satisfies $t > 0$,
$U(t) \le 0$, and $L(t) \ge 0$ or the endpoint test holds at $t$.

**Reading.** Infinity is an absent upper bracket. The upper scalar test combines both required
inequalities and the endpoint predicate combines the applicable alternatives. The recursion accepts
an arbitrary positive initial parameter and remains at the accepted trial, while the source stops.
-/
theorem exists_cauchySearch_accept {U L : ℝ → ℝ} {endpoint : ℝ → Prop}
    (hfinite : IsEmpty (InfiniteCauchySearch U L endpoint)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ k, let t := (cauchySearchIterate U L endpoint t₀ k).trial
      0 < t ∧ U t ≤ 0 ∧ (0 ≤ L t ∨ endpoint t) := by
  classical
  let s := cauchySearchIterate U L endpoint t₀
  have hs (k : ℕ) : 0 ≤ (s k).lo ∧ 0 < (s k).trial ∧
      ∀ b, (s k).hi = some b → 0 < b := by
    induction k with
    | zero => exact ⟨le_rfl, ht₀, fun b h ↦ by simp [s, cauchySearchIterate] at h⟩
    | succ k ih =>
      change _ ∧ _ ∧ ∀ b, (cauchySearchStep U L endpoint (s k)).hi = some b → 0 < b
      change 0 ≤ (cauchySearchStep U L endpoint (s k)).lo ∧
        0 < (cauchySearchStep U L endpoint (s k)).trial ∧ _
      unfold cauchySearchStep
      split_ifs with hu ha
      · exact ih
      · refine ⟨ih.2.1.le, ?_, ih.2.2⟩
        cases hh : (s k).hi with
        | none => exact mul_pos (by norm_num) ih.2.1
        | some b => exact half_pos (add_pos ih.2.1 (ih.2.2 b hh))
      · refine ⟨ih.1, half_pos (add_pos_of_nonneg_of_pos ih.1 ih.2.1), ?_⟩
        intro b hb
        exact (Option.some.inj hb) ▸ ih.2.1
  by_contra h
  have hno (k : ℕ) (hu : U (s k).trial ≤ 0) : ¬(0 ≤ L (s k).trial ∨ endpoint (s k).trial) := by
    intro ha
    exact h ⟨k, (hs k).2.1, hu, ha⟩
  have hstop (k : ℕ) (hpass : U (s k).trial ≤ 0) :
      L (s k).trial < 0 ∧ ¬endpoint (s k).trial :=
    ⟨lt_of_not_ge fun hL ↦ hno k hpass (Or.inl hL), fun he ↦ hno k hpass (Or.inr he)⟩
  have hpass (k : ℕ) (hu : U (s k).trial ≤ 0) :
      s (k + 1) = ⟨(s k).trial, (s k).hi, match (s k).hi with
        | none => 2 * (s k).trial
        | some b => ((s k).trial + b) / 2⟩ := by
    change cauchySearchStep U L endpoint (s k) = _
    rw [cauchySearchStep, ite_eq_left hu, ite_eq_right (hno k hu)]
  have hfail (k : ℕ) (hu : 0 < U (s k).trial) :
      s (k + 1) = ⟨(s k).lo, some (s k).trial, ((s k).lo + (s k).trial) / 2⟩ := by
    change cauchySearchStep U L endpoint (s k) = _
    rw [cauchySearchStep, ite_eq_right (not_le_of_gt hu)]
  apply hfinite.false
  refine { lo := fun k ↦ (s k).lo, hi := fun k ↦ (s k).hi, trial := fun k ↦ (s k).trial
           trial_initial_pos := ht₀, lo_initial := rfl, hi_initial := rfl, no_stop := hstop
           pass := ?_, fail := ?_, next := ?_ }
  · intro k h
    rw [hpass k h]
    exact ⟨rfl, rfl⟩
  · intro k h
    rw [hfail k h]
    exact ⟨rfl, rfl⟩
  · intro k
    rcases le_or_gt (U (s k).trial) 0 with h | h
    · rw [hpass k h]
    · rw [hfail k h]

/-- **Theorem 12.2.1** of [conn2000trust], the doubling and bisection argument. Let $U$ and $L$ be
continuous with $L(0) \le 0$, and assume:
* there is $\varepsilon > 0$ with $U(t) \le 0$ for all $t \in (0, \varepsilon)$;
* $L(t) \le 0$ implies $U(t) < 0$ for every $t > 0$;
* for all sufficiently large $t$, $U(t) \le 0$ implies $L(t) \ge 0$ or the endpoint test at $t$.

Then there is no infinite nonterminating trace of the search.

A failed upper endpoint and a passed lower endpoint cannot accumulate at the same positive
parameter, because failure of the scalar stopping tests forces strict satisfaction of the upper
test.

**Reading.** Infinity is an absent upper bracket. The upper scalar test combines both required
inequalities and the endpoint predicate combines the applicable alternatives. The recursion accepts
an arbitrary positive initial parameter and remains at the accepted trial, while the source stops.
-/
theorem not_infiniteCauchySearch {U L : ℝ → ℝ} {endpoint : ℝ → Prop}
    (hU : Continuous U) (hL : Continuous L) (hL₀ : L 0 ≤ 0)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ∀ t, 0 < t → t < ε → U t ≤ 0)
    (hsep : ∀ t > 0, L t ≤ 0 → U t < 0)
    (hlarge : ∀ᶠ t in atTop, U t ≤ 0 → 0 ≤ L t ∨ endpoint t) :
    IsEmpty (InfiniteCauchySearch U L endpoint) := by
  constructor
  intro R
  have hinv (k : ℕ) :
      0 ≤ R.lo k ∧ R.lo k < R.trial k ∧ L (R.lo k) ≤ 0 ∧
      (∀ b, R.hi k = some b →
        R.trial k < b ∧ 0 < U b ∧ R.trial k = (R.lo k + b) / 2) := by
    induction k with
    | zero =>
      rw [R.lo_initial, R.hi_initial]
      exact ⟨le_rfl, R.trial_initial_pos, hL₀, fun b h ↦ by simp at h⟩
    | succ k ih =>
      obtain ⟨hlo, hlt, hLlo, hhi⟩ := ih
      have ht := hlo.trans_lt hlt
      by_cases hp : U (R.trial k) ≤ 0
      · obtain ⟨hla, hha⟩ := R.pass k hp
        have hLa := (R.no_stop k hp).1.le
        rw [hla]
        cases hk : R.hi k with
        | none =>
          have hh : R.hi (k + 1) = none := hha.trans hk
          have hn := R.next k
          rw [hh] at hn
          change R.trial (k + 1) = 2 * R.trial k at hn
          rw [hn]
          exact ⟨ht.le, by linarith, hLa, fun b h ↦ by rw [hh] at h; simp at h⟩
        | some b =>
          have hh : R.hi (k + 1) = some b := hha.trans hk
          obtain ⟨hbt, hbU, _⟩ := hhi b hk
          have hn := R.next k
          rw [hh, hla] at hn
          change R.trial (k + 1) = (R.trial k + b) / 2 at hn
          refine ⟨ht.le, by linarith, hLa, fun c hc ↦ ?_⟩
          have he : b = c := Option.some.inj (hh.symm.trans hc)
          subst c
          exact ⟨by linarith, hbU, hn⟩
      · obtain ⟨hla, hha⟩ := R.fail k (lt_of_not_ge hp)
        have hn := R.next k
        rw [hha, hla] at hn
        change R.trial (k + 1) = (R.lo k + R.trial k) / 2 at hn
        rw [hla]
        refine ⟨hlo, by linarith, hLlo, fun b hb ↦ ?_⟩
        have he := Option.some.inj (hha.symm.trans hb)
        subst b
        exact ⟨by linarith, lt_of_not_ge hp, hn⟩
  by_cases hall : ∀ k, R.hi k = none
  · have hpass (k : ℕ) : U (R.trial k) ≤ 0 := by
      by_contra! h
      have hh := (R.fail k h).2
      rw [hall] at hh
      simp at hh
    have hpow (k : ℕ) : R.trial k = (2 : ℝ) ^ k * R.trial 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hn := R.next k
        rw [hall] at hn
        change R.trial (k + 1) = 2 * R.trial k at hn
        rw [hn, ih, pow_succ', mul_assoc]
    have ht : Tendsto R.trial atTop atTop := by
      exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
        R.trial_initial_pos).congr (fun k ↦ (hpow k).symm)
    obtain ⟨k, hk⟩ := (ht.eventually hlarge).exists
    exact (hk (hpass k)).elim (not_le_of_gt (R.no_stop k (hpass k)).1)
      (R.no_stop k (hpass k)).2
  push Not at hall
  obtain ⟨N, hN⟩ := hall
  let A (k : ℕ) := R.lo (N + k)
  let B (k : ℕ) := (R.hi (N + k)).getD 0
  have hsome (k : ℕ) : R.hi (N + k) = some (B k) := by
    induction k with
    | zero =>
      change R.hi N = some ((R.hi N).getD 0)
      cases h : R.hi N with
      | none => exact (hN h).elim
      | some b => rfl
    | succ k ih =>
      rw [Nat.add_succ]
      rcases le_or_gt (U (R.trial (N + k))) 0 with h | h
      · have he := (R.pass (N + k) h).2.trans ih
        change R.hi (N + k + 1) = some ((R.hi (N + k + 1)).getD 0)
        rw [he]
        rfl
      · have he := (R.fail (N + k) h).2
        change R.hi (N + k + 1) = some ((R.hi (N + k + 1)).getD 0)
        rw [he]
        rfl
  have hbounds (k : ℕ) :
      A k < B k ∧ L (A k) ≤ 0 ∧ 0 < U (B k) ∧ R.trial (N + k) = (A k + B k) / 2 := by
    obtain ⟨_, hlt, hLa, hhi⟩ := hinv (N + k)
    obtain ⟨hbt, hbU, hmid⟩ := hhi (B k) (hsome k)
    exact ⟨hlt.trans hbt, hLa, hbU, hmid⟩
  have hrec (k : ℕ) : B (k + 1) - A (k + 1) = (B k - A k) / 2 ∧
      A k ≤ A (k + 1) ∧ B (k + 1) ≤ B k := by
    have hmid := (hbounds k).2.2.2
    have hle := (hbounds k).1.le
    rcases le_or_gt (U (R.trial (N + k))) 0 with h | h
    · obtain ⟨ha, hb⟩ := R.pass (N + k) h
      have ha' : A (k + 1) = R.trial (N + k) := by simpa only [A, Nat.add_succ] using ha
      have hb' : B (k + 1) = B k := by
        change (R.hi (N + k + 1)).getD 0 = _
        rw [hb]
      rw [ha', hb', hmid]
      exact ⟨by ring, by linarith, le_rfl⟩
    · obtain ⟨ha, hb⟩ := R.fail (N + k) h
      have ha' : A (k + 1) = A k := by simpa only [A, Nat.add_succ] using ha
      have hb' : B (k + 1) = R.trial (N + k) := by
        change (R.hi (N + k + 1)).getD 0 = _
        rw [hb]
        rfl
      rw [ha', hb', hmid]
      exact ⟨by ring, le_rfl, by linarith⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k ↦ (hrec k).2.1
  have hBm : Antitone B := antitone_nat_of_succ_le fun k ↦ (hrec k).2.2
  have hAb : BddAbove (Set.range A) := ⟨B 0, by
    rintro _ ⟨k, rfl⟩
    exact (hbounds k).1.le.trans (hBm (Nat.zero_le k))⟩
  have hBb : BddBelow (Set.range B) := ⟨A 0, by
    rintro _ ⟨k, rfl⟩
    exact (hAm (Nat.zero_le k)).trans (hbounds k).1.le⟩
  have hAl := tendsto_atTop_ciSup hAm hAb
  have hBl := tendsto_atTop_ciInf hBm hBb
  have hwidth (k : ℕ) : B k - A k = (B 0 - A 0) * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [(hrec k).1, ih, pow_succ]; ring
  have hwidthlim : Tendsto (fun k ↦ B k - A k) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).const_mul (B 0 - A 0)
    rw [mul_zero] at ht
    exact ht.congr (fun k ↦ (hwidth k).symm)
  have heq : (⨅ k, B k) = ⨆ k, A k :=
    sub_eq_zero.mp (tendsto_nhds_unique (hBl.sub hAl) hwidthlim)
  let τ := ⨅ k, B k
  have htB (k : ℕ) : ε ≤ B k := by
    by_contra! hlt
    have hh := (hinv (N + k)).1.trans_lt (hinv (N + k)).2.1
    have hpos := hh.trans ((hinv (N + k)).2.2.2 (B k) (hsome k)).1
    exact (not_le_of_gt (hbounds k).2.2.1) (hsmall (B k) hpos hlt)
  have hτ : 0 < τ := hε.trans_le (le_ciInf htB)
  have hAL : L τ ≤ 0 := by
    have hA' : Tendsto A atTop (𝓝 τ) := by dsimp [τ]; rwa [heq]
    exact le_of_tendsto ((hL.continuousAt.tendsto).comp hA')
      (Eventually.of_forall fun k ↦ (hbounds k).2.1)
  have hBU : 0 ≤ U τ :=
    ge_of_tendsto' ((hU.continuousAt.tendsto).comp hBl) (fun k ↦ (hbounds k).2.2.1.le)
  exact (not_lt_of_ge hBU) (hsep τ hτ hAL)

/-- **Theorem 12.2.1** of [conn2000trust]. Let $C$ be a closed convex subset of a real Hilbert space
$E$, let $x \in C$ be noncritical, $-\nabla f(x) \notin N_C(x)$, and let $\Delta > 0$. Let the
model $m$ be continuous and differentiable at $x$ with $m'(x) = f'(x)$. With
$r(t) = \|p(t) - x\|$ and $l(t) = \langle \nabla f(x), p(t) - x \rangle$, define the tests
$$U(t) = \max\{r(t) - \Delta, \ m(p(t)) - m(x) - \kappa_1 l(t)\}, \qquad L(t) = \max\{r(t) -
  \kappa_3 \Delta, \ m(p(t)) - m(x) - \kappa_2 l(t)\},$$
and the endpoint test $\|P_{T_C(p(t))}(-\nabla f(x))\| \le \kappa_4 |l(t)|/\Delta$. Then the
search of Algorithm 12.2.2 with these tests has no infinite nonterminating trace.

**Correction.** The source does not assume agreement of the model gradient with the objective
gradient. Without it, every positive trial can fail the upper test
(`ConnGouldToint.Chapter12.theorem_12_2_1_without_model_gradient_agreement_counterexample`).
With it, every sufficiently small positive trial passes the upper test.

A critical base point is handled separately by
`ConnGouldToint.Chapter12.isApproxGeneralizedCauchyPoint_of_normal`, which avoids an initial
trial parameter that divides by a zero gradient.

**Correction.** The noncritical search explicitly assumes model-gradient agreement at the base;
continuity alone cannot give a passing first trial near zero. The finite result accepts arbitrary
positive initial trial and dispenses with a smooth finite constraint representation.
-/
theorem theorem_12_2_1 (P : GeneralizedCauchyParams) {C : Set E}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {f m : E → ℝ} {x : E} (hx : x ∈ C)
    (hncrit : -gradient f x ∉ normalDirections C x) {Δ : ℝ} (hΔ : 0 < Δ)
    (hm : Continuous m) (hmd : DifferentiableAt ℝ m x)
    (hgrad : fderiv ℝ m x = fderiv ℝ f x) :
    let z := projectedGradientPath C f x
    let r := fun t ↦ ‖z t - x‖
    let l := fun t ↦ ⟪gradient f x, z t - x⟫
    let U := fun t ↦ max (r t - Δ) (m (z t) - m x - P.upperSlope * l t)
    let L := fun t ↦ max (r t - P.radiusFraction * Δ) (m (z t) - m x - P.lowerSlope * l t)
    let endpoint := fun t ↦
      ‖bestApprox (tangentDirections C (z t)) (-gradient f x)‖ ≤ P.endpointFactor * (|l t| / Δ)
    IsEmpty (InfiniteCauchySearch U L endpoint) := by
  let g := gradient f x
  let z := projectedGradientPath C f x
  let d (t : ℝ) := z t - x
  let r (t : ℝ) := ‖d t‖
  let l (t : ℝ) := ⟪g, d t⟫
  let U (t : ℝ) := max (r t - Δ) (m (z t) - m x - P.upperSlope * l t)
  let L (t : ℝ) := max (r t - P.radiusFraction * Δ) (m (z t) - m x - P.lowerSlope * l t)
  let endpoint (t : ℝ) :=
    ‖bestApprox (tangentDirections C (z t)) (-g)‖ ≤ P.endpointFactor * (|l t| / Δ)
  change IsEmpty (InfiniteCauchySearch U L endpoint)
  have hz (t : ℝ) : z t ∈ C := projectedRay_mem ⟨x, hx⟩ hclosed hconv x (-g) t
  have hz₀ : z 0 = x := by
    change bestApprox C (x + (0 : ℝ) • (-g)) = x
    rw [zero_smul, add_zero]
    exact (bestApprox_eq_iff ⟨x, hx⟩ hclosed hconv).2 ⟨hx, by simp⟩
  have hcont : Continuous z :=
    (lipschitzWith_bestApprox ⟨x, hx⟩ hclosed hconv).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hrc : Continuous r := (hcont.sub continuous_const).norm
  have hlc : Continuous l := continuous_const.inner (hcont.sub continuous_const)
  have hUc : Continuous U := (hrc.sub continuous_const).max
    (((hm.comp hcont).sub continuous_const).sub (continuous_const.mul hlc))
  have hLc : Continuous L := (hrc.sub continuous_const).max
    (((hm.comp hcont).sub continuous_const).sub (continuous_const.mul hlc))
  have hL₀ : L 0 ≤ 0 := by
    simp [L, r, l, d, hz₀, P.fraction_pos.le, hΔ.le, mul_nonneg]
  have hproj (t : ℝ) : r t ^ 2 ≤ t * (-l t) := by
    have hn := mem_normalDirections.mp
      (projectedRay_residual_mem_normal ⟨x, hx⟩ hclosed hconv x (-g) t) x hx
    change ⟪x + t • (-g) - z t, x - z t⟫ ≤ 0 at hn
    rw [show x + t • (-g) - z t = t • (-g) - d t by dsimp [d]; abel,
      show x - z t = -(d t) by dsimp [d]; abel, inner_neg_right, inner_sub_left,
      real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq] at hn
    change r t ^ 2 ≤ t * (-l t)
    linarith only [hn]
  have hneg (t : ℝ) (ht : 0 < t) : l t < 0 := by
    have hd : d t ≠ 0 := by
      intro h
      have he : z t = x := sub_eq_zero.mp h
      have hn := projectedRay_residual_mem_normal ⟨x, hx⟩ hclosed hconv x (-g) t
      change x + t • (-g) - z t ∈ normalDirections C (z t) at hn
      rw [he, add_sub_cancel_left] at hn
      apply hncrit
      apply mem_normalDirections.mpr
      intro y hy
      have hh := mem_normalDirections.mp hn y hy
      rw [real_inner_smul_left] at hh
      exact nonpos_of_mul_nonpos_right hh ht
    have hpos : 0 < r t ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    exact neg_pos.mp (pos_of_mul_pos_right (hpos.trans_le (hproj t)) ht.le)
  have hsep (t : ℝ) (ht : 0 < t) (h : L t ≤ 0) : U t < 0 := by
    obtain ⟨hr, hl⟩ := max_le_iff.mp h
    have hgap := mul_pos (sub_pos.mpr P.slope_order) (neg_pos.mpr (hneg t ht))
    apply max_lt_iff.mpr
    exact ⟨by nlinarith [mul_pos (sub_pos.mpr P.fraction_lt_one) hΔ], by linarith⟩
  have hlabs (t : ℝ) (ht : 0 ≤ t) : criticality C f x (r t) = -l t := by
    have hmin := (theorem_12_1_4 hclosed hconv (f := f) hx ht).2.1
    have he : x + d t = z t := by dsimp [d]; abel
    change linearDecrease C x (-g) (r t) = -l t
    rw [← show ⟪-g, d t⟫ = -l t from inner_neg_left _ _]
    apply le_antisymm _ (inner_le_linearDecrease (he ▸ hz t) le_rfl)
    apply linearDecrease_le hx (norm_nonneg _)
    intro v hv hvn
    simpa only [inner_neg_left, neg_le_neg_iff] using (isMinOn_iff.mp hmin) v ⟨hv, hvn⟩
  have hu : P.upperSlope < 1 := P.slope_order.trans P.lower_lt_one
  let χ := criticality C f x 1
  have hχ : 0 < χ := lt_of_le_of_ne (linearDecrease_nonneg hx zero_le_one)
    (fun he ↦ hncrit ((linearDecrease_eq_zero_iff hconv hx).mp he.symm))
  have hr₀ : r 0 = 0 := by simp [r, d, hz₀]
  have hrnear : ∀ᶠ t in 𝓝 (0 : ℝ), r t < min Δ 1 := by
    have ht := hrc.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, hr₀] at ht
    exact ht.eventually (gt_mem_nhds (lt_min hΔ zero_lt_one))
  have hznear : Tendsto z (𝓝 0) (𝓝 x) := by
    have ht := hcont.continuousAt (x := (0 : ℝ))
    rwa [ContinuousAt, hz₀] at ht
  let γ := (1 - P.upperSlope) * χ
  have hγ : 0 < γ := mul_pos (sub_pos.mpr hu) hχ
  have hrem := hmd.hasFDerivAt.isLittleO.bound hγ
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), r t < min Δ 1 ∧
      ‖m (z t) - m x - fderiv ℝ m x (z t - x)‖ ≤ γ * r t :=
    hrnear.and (hznear.eventually hrem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hsmall (t : ℝ) (ht : 0 < t) (htε : t < ε) : U t ≤ 0 := by
    have htball : t ∈ Metric.ball (0 : ℝ) ε := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htε
    obtain ⟨hr, he⟩ := hball htball
    have hrpos : 0 < r t := by
      apply norm_pos_iff.mpr
      intro hd
      have hlt := hneg t ht
      change ⟪g, d t⟫ < 0 at hlt
      rw [hd, inner_zero_right] at hlt
      exact (lt_irrefl 0) hlt
    have hc := (theorem_12_1_5 (f := f) hconv hx).2.1
      (show r t ∈ Set.Ioi 0 from hrpos)
      (show (1 : ℝ) ∈ Set.Ioi 0 from (zero_lt_one : (0 : ℝ) < 1))
      (hr.le.trans (min_le_right _ _))
    change χ / 1 ≤ criticality C f x (r t) / r t at hc
    rw [div_one, hlabs t ht.le] at hc
    have hχr : χ * r t ≤ -l t := (le_div_iff₀ hrpos).mp hc
    have herror : m (z t) - m x - l t ≤ γ * r t := by
      rw [hgrad, ← inner_gradient_left, Real.norm_eq_abs] at he
      exact (le_abs_self _).trans he
    have hγr : γ * r t ≤ (1 - P.upperSlope) * (-l t) := by
      dsimp [γ]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hχr (sub_nonneg.mpr hu.le)
    exact max_le_iff.mpr ⟨sub_nonpos.mpr (hr.le.trans (min_le_left _ _)), by linarith⟩
  have hlarge : ∀ᶠ t in atTop, U t ≤ 0 → 0 ≤ L t ∨ endpoint t := by
    let e := P.endpointFactor * (-l 1)
    have he : 0 < e := mul_pos P.endpoint_pos (neg_pos.mpr (hneg 1 zero_lt_one))
    filter_upwards [eventually_ge_atTop (max 1 (Δ ^ 2 / e))] with t ht hu
    right
    have ht₁ := (le_max_left _ _).trans ht
    have ht₀ := zero_lt_one.trans_le ht₁
    have hrΔ : r t ≤ Δ := sub_nonpos.mp (max_le_iff.mp hu).1
    have hmon := (theorem_12_1_3 hclosed hconv (f := f) hx).1
      (show (1 : ℝ) ∈ Set.Ici 0 from (zero_le_one : (0 : ℝ) ≤ 1))
      (show t ∈ Set.Ici 0 from ht₀.le) ht₁
    have hlmono : -l 1 ≤ -l t := by
      rw [← hlabs 1 zero_le_one, ← hlabs t ht₀.le]
      exact linearDecrease_mono_radius hx (norm_nonneg _) hmon
    have hΔt : Δ / t ≤ e / Δ := by
      apply (div_le_div_iff₀ ht₀ hΔ).mpr
      have hh := (div_le_iff₀ he).mp ((le_max_right _ _).trans ht)
      nlinarith only [hh]
    have htan := norm_tangentProjection_projectedRay_le ⟨x, hx⟩ hclosed hconv x (-g) ht₀
    change ‖bestApprox (tangentDirections C (z t)) (-g)‖ ≤ r t / t at htan
    change ‖bestApprox (tangentDirections C (z t)) (-g)‖ ≤ P.endpointFactor * (|l t| / Δ)
    rw [abs_of_neg (hneg t ht₀), ← mul_div_assoc]
    exact htan.trans ((div_le_div_of_nonneg_right hrΔ ht₀.le).trans
      (hΔt.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlmono P.endpoint_pos.le) hΔ.le)))
  exact not_infiniteCauchySearch hUc hLc hL₀ hε hsmall hsep hlarge

/-- **Theorem 12.2.1** of [conn2000trust], termination of Algorithm 12.2.2. Under the hypotheses of
`ConnGouldToint.Chapter12.theorem_12_2_1` and with the same tests, for every initial trial
$t_0 > 0$ there is an index $k$ such that $p(t_k)$ is an approximate generalized Cauchy point,
where $t_k$ is the trial of `ConnGouldToint.Chapter12.cauchySearchIterate` at $k$.

**Correction.** As in `ConnGouldToint.Chapter12.theorem_12_2_1`, the statement assumes
$m'(x) = f'(x)$.

**Correction.** The noncritical search explicitly assumes model-gradient agreement at the base;
continuity alone cannot give a passing first trial near zero. The finite result accepts arbitrary
positive initial trial and dispenses with a smooth finite constraint representation.
-/
theorem theorem_12_2_1_terminates (P : GeneralizedCauchyParams) {C : Set E}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {f m : E → ℝ} {x : E} (hx : x ∈ C)
    (hncrit : -gradient f x ∉ normalDirections C x) {Δ : ℝ} (hΔ : 0 < Δ)
    (hm : Continuous m) (hmd : DifferentiableAt ℝ m x)
    (hgrad : fderiv ℝ m x = fderiv ℝ f x)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    let z := projectedGradientPath C f x
    let r := fun t ↦ ‖z t - x‖
    let l := fun t ↦ ⟪gradient f x, z t - x⟫
    let U := fun t ↦ max (r t - Δ) (m (z t) - m x - P.upperSlope * l t)
    let L := fun t ↦ max (r t - P.radiusFraction * Δ) (m (z t) - m x - P.lowerSlope * l t)
    let endpoint := fun t ↦
      ‖bestApprox (tangentDirections C (z t)) (-gradient f x)‖ ≤ P.endpointFactor * (|l t| / Δ)
    ∃ k, IsApproxGeneralizedCauchyPoint P C f m x Δ
      (z (cauchySearchIterate U L endpoint t₀ k).trial) := by
  have hfinite := theorem_12_2_1 P hclosed hconv hx hncrit hΔ hm hmd hgrad
  obtain ⟨k, ht, hu, hl⟩ := exists_cauchySearch_accept hfinite ht₀
  dsimp only at ht hu hl ⊢
  obtain ⟨hR, hmU⟩ := max_le_iff.mp hu
  refine ⟨k, _, ht, rfl, sub_nonpos.mp hR, by linarith, ?_⟩
  rcases hl with hl | he
  · rcases le_max_iff.mp hl with hR' | hmL
    · exact Or.inl (sub_nonneg.mp hR')
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr he)

/-- **Algorithm 12.2.2** of [conn2000trust], critical base point. Let $C$ be closed and convex,
$x \in C$ with $-\nabla f(x) \in N_C(x)$, and $\Delta \ge 0$. Then $x$ is an approximate
generalized Cauchy point for any model $m$.

**Reading.** The source computes the initial trial parameter by a division by the gradient,
which is undefined at a critical point. Such a point already satisfies the tests and is returned
before the search starts.

**Reading.** A critical base point already satisfies the approximate Cauchy conditions because the
projected path is constant. This supplies a separate branch for zero gradient, for which the printed
initial division is undefined.
-/
theorem isApproxGeneralizedCauchyPoint_of_normal (P : GeneralizedCauchyParams)
    {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C) {f m : E → ℝ} {x : E}
    (hx : x ∈ C) (hn : -gradient f x ∈ normalDirections C x) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsApproxGeneralizedCauchyPoint P C f m x Δ x := by
  have hp : projectedGradientPath C f x 1 = x :=
    (projectedRay_eq_self_iff ⟨x, hx⟩ hclosed hconv hx).2 hn 1 zero_le_one
  refine ⟨1, zero_lt_one, hp.symm, ?_, ?_, Or.inr (Or.inl ?_)⟩ <;>
    simp [hΔ]

end ConnGouldToint.Chapter12
