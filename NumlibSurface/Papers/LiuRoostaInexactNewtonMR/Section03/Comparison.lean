/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section03.ExactUpdates

/-!
# Liu and Roosta, Section 3.3: Comparison with subsampled Newton

This module formalizes the quantitative part of Section 3.3 of [liu2021convergence]: the
specialization of the results to a $\gamma$-strongly convex $f$, $H(x) \succeq \gamma I$,
satisfying (1.4). Then the Hessian and every approximation with (2.1), $\varepsilon < \gamma$, are
invertible, Assumptions 2–5 hold with $L(x_0) = L_g^2 + L_H\|g(x_0)\|$, $\nu = 1$ and
$C = \max\{1, \varepsilon/(\gamma - \varepsilon)\}$, and Algorithm 3.1 with exact updates
converges with the rate
$$\eta = \max\Bigl\{0, \frac{4\rho(\gamma - \varepsilon)^2}{L(x_0)}\Bigl((1 - \rho) -
  \frac{\varepsilon}{\gamma - \varepsilon}\Bigr)\Bigr\} .$$
With $\kappa_0 = \sqrt{L(x_0)}/\gamma$, choosing $\varepsilon \le (1 - \rho)\gamma/(3 - \rho)$
gives $\eta \ge 8\rho(1 - \rho)/((3 - \rho)^2\kappa_0^2)$.

## Main definitions

* §3.3, `LiuRoostaInexactNewtonMR.StronglyConvex`: $\gamma\|v\|^2 \le \langle H(x)v, v\rangle$.
* §3.3, `LiuRoostaInexactNewtonMR.eta_ge_printed`: the bound on $\eta$ as printed.

## Main results

* §3.3, `LiuRoostaInexactNewtonMR.strongly_convex_assumptions`: Assumptions 2–4 with $\nu = 1$.
* §3.3, `LiuRoostaInexactNewtonMR.strongly_convex_approx`: invertibility of $\tilde H$ and
  Assumption 5.
* §3.3, `LiuRoostaInexactNewtonMR.strongly_convex_rate`: linear convergence with the rate above.
* §3.3, `LiuRoostaInexactNewtonMR.eta_ge`: the lower bound on $\eta$.
* §3.3, `LiuRoostaInexactNewtonMR.eta_ge_printed_counterexample`: the printed condition on
  $\varepsilon$ does not give the bound.

## Deviations from the source

* §3.3, (1.4) implies Assumption 2 (correction). As in Section 1.2, $L_g > 0$ is assumed, so that
  $L(x_0) = L_g^2 + L_H\|g(x_0)\| > 0$.
* §3.3 (typo). The source prints $\varepsilon \le (1 - \rho)\gamma/(2 - \rho)$; at that endpoint
  $\eta = 0$ (`LiuRoostaInexactNewtonMR.eta_ge_printed_counterexample`). The constant
  $8\rho(1 - \rho)/(3 - \rho)^2$ is the value at $\varepsilon = (1 - \rho)\gamma/(3 - \rho)$, the
  intended bound (`LiuRoostaInexactNewtonMR.eta_ge`).
* §3.3 (generalization). The bound on $\eta$ does not need $\varepsilon \ge 0$.
* §3.3 (reading). "$\tilde\nu = 1$" is the exact value
  $\|P_{\operatorname{range}\tilde H}g\|^2/\|g\|^2 = 1$ for an invertible $\tilde H$, not the
  constant of Lemma 2.4. `LiuRoostaInexactNewtonMR.strongly_convex_rate` is proved with the
  sufficient-descent constant $1$, not from Theorem 3.4.

## Not formalized

* Table 1, the sample sizes and the complexity comparison with subsampled Newton methods: they are
  order-of-magnitude statements about the algorithms of other papers.
-/

open Set
open scoped RealInnerProductSpace

namespace LiuRoostaInexactNewtonMR

open Optimization (hessianOperator)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **$\gamma$-strong convexity** in the form used in §3.3 of [liu2021convergence]:
$H(x) \succeq \gamma I$, that is, $\gamma\|v\|^2 \le \langle H(x)v, v\rangle$ for all $x, v$. -/
def StronglyConvex (f : E → ℝ) (γ : ℝ) : Prop :=
  ∀ x v, γ * ‖v‖ ^ 2 ≤ ⟪hessianOperator f x v, v⟫

/-- Under $\gamma$-strong convexity, $\gamma\|v\| \le \|H(x)v\|$ for all $x, v$. -/
theorem StronglyConvex.mul_norm_le {f : E → ℝ} {γ : ℝ} (h : StronglyConvex f γ) (x v : E) :
    γ * ‖v‖ ≤ ‖hessianOperator f x v‖ := by
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · rw [← hv, mul_zero]; exact norm_nonneg _
  · have h1 := (h x v).trans (real_inner_le_norm _ _)
    rw [sq, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hv

/-- If $\gamma' \|v\| \le \|Av\|$ for all $v$ with $\gamma' > 0$, then
$\operatorname{range} A = E$. -/
theorem range_eq_top_of_mul_norm_le {A : E →L[ℝ] E} {γ' : ℝ} (hγ' : 0 < γ')
    (h : ∀ v, γ' * ‖v‖ ≤ ‖A v‖) : LinearMap.range (A : E →ₗ[ℝ] E) = ⊤ := by
  have hinj : Function.Injective (A : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 := h v
    rw [ContinuousLinearMap.coe_coe] at hv
    rw [hv, norm_zero] at h1
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h1 hγ') (norm_nonneg v))
  exact LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj)

/-- **Assumptions under strong convexity** (§3.3 of [liu2021convergence]). Let $f$ satisfy
Assumption 1, (1.4) with $L_g > 0$, and be $\gamma$-strongly convex with $\gamma > 0$. Then
Assumption 2 holds with $L(x_0) = L_g^2 + L_H\|g(x_0)\|$, Assumption 3 with $\gamma$, Assumption 4
with $\nu = 1$, and $\operatorname{rank} H(x) = \dim E$ for every $x$.

**Correction.** The source applies (1.4) with $0 \le L_g$; for $L_g = 0$ the constant
$L(x_0) = L_g^2 + L_H\|g(x_0)\|$ can vanish, while Assumption 2 needs $L(x_0) > 0$. The statement
assumes $L_g > 0$ (`LiuRoostaInexactNewtonMR.assumption2_of_eq_1_4`). -/
theorem strongly_convex_assumptions {f : E → ℝ} {γ Lg LH : ℝ} (hγ : 0 < γ)
    (hconv : StronglyConvex f γ) (ha : eq_1_4a f Lg) (hb : eq_1_4b f LH) (hLg : 0 < Lg) :
    Assumption2 f (fun x₀ => Lg ^ 2 + LH * ‖gradient f x₀‖) ∧ Assumption3 f γ ∧
      Assumption4 f 1 ∧ ∀ x, rank (hessianOperator f x) = Module.finrank ℝ E := by
  have hrange : ∀ x, LinearMap.range (hessianOperator f x : E →ₗ[ℝ] E) = ⊤ :=
    fun x => range_eq_top_of_mul_norm_le hγ (hconv.mul_norm_le x)
  refine ⟨assumption2_of_eq_1_4 ha hb hLg, ⟨hγ, fun x p _ => hconv.mul_norm_le x p⟩,
    ⟨one_pos, le_rfl, fun x => ?_⟩, fun x => by rw [rank, hrange x, finrank_top]⟩
  have hP : NewtonMR.rangeProj f x (gradient f x) = gradient f x :=
    Submodule.starProjection_eq_self_iff.2 (by rw [hrange x]; trivial)
  rw [hP, sub_self]
  simp

/-- **The approximate Hessian under strong convexity** (§3.3 of [liu2021convergence]). Let
$H(x) \succeq \gamma I$ and let $\tilde H$ be a symmetric approximation with (2.1) and
$0 < \varepsilon < \gamma$. Then $\operatorname{rank}\tilde H = \dim E$ (so the perturbation is
acute), $\|\tilde H^{-1}y\| \le \|y\|/(\gamma - \varepsilon)$, Assumption 5 holds with
$C = \max\{1, \varepsilon/(\gamma - \varepsilon)\}$, $\tilde P g = g$, and the exact direction
satisfies the inexactness condition (3.3) for every $\theta \ge 0$. -/
theorem strongly_convex_approx {f : E → ℝ} {γ ε : ℝ} (hconv : StronglyConvex f γ) (hε0 : 0 < ε)
    (hεγ : ε < γ) {x : E} {H' : E →L[ℝ] E} (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hε : eq_2_1 (hessianOperator f x) H' ε) :
    rank H' = Module.finrank ℝ E ∧
      (∀ y, ‖(H' : E →ₗ[ℝ] E).pinv y‖ ≤ ‖y‖ / (γ - ε)) ∧
      Assumption5 H' ε (max 1 (ε / (γ - ε))) ∧ (∀ g, rangeProj H' g = g) ∧
      ∀ g θ, 0 ≤ θ → eq_3_3 H' g θ (NewtonMR.exactDirection H' g) := by
  have hγε : 0 < γ - ε := sub_pos.2 hεγ
  have hlow : ∀ v, (γ - ε) * ‖v‖ ≤ ‖H' v‖ := by
    intro v
    have h1 := hconv.mul_norm_le x v
    have h2 := hε v
    have h3 : ‖hessianOperator f x v‖ ≤ ‖H' v‖ + ‖(H' - hessianOperator f x) v‖ := by
      rw [sub_apply]
      calc ‖hessianOperator f x v‖ = ‖H' v - (H' v - hessianOperator f x v)‖ := by
            rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    nlinarith
  have hrange := range_eq_top_of_mul_norm_le hγε hlow
  have hpinv : ∀ y, ‖(H' : E →ₗ[ℝ] E).pinv y‖ ≤ 1 / (γ - ε) * ‖y‖ := by
    refine ((H' : E →ₗ[ℝ] E).norm_pinv_apply_le_iff (by positivity)).2 fun v _ => ?_
    rw [ContinuousLinearMap.coe_coe, one_div_mul_eq_div, le_div_iff₀ hγε, mul_comm]
    exact hlow v
  have hP : ∀ g, rangeProj H' g = g := fun g => by
    exact Submodule.starProjection_eq_self_iff.2 (by rw [hrange]; trivial)
  refine ⟨by rw [rank, hrange, finrank_top], fun y => (hpinv y).trans_eq (by ring),
    ⟨le_max_left _ _, fun y => (hpinv y).trans ?_⟩, hP, fun g θ hθ => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_div_iff₀ hγε hε0]
    have := (div_le_iff₀ hγε).1 (le_max_right 1 (ε / (γ - ε)))
    linarith
  · refine eq_3_3_of_exactDirection hH' ?_
    rw [hP]
    nlinarith [sq_nonneg ‖g‖]

/-- **Linear convergence under strong convexity** (§3.3 of [liu2021convergence]). Let $f$ satisfy
Assumption 1, (1.4) with $L_g > 0$, and $H(x) \succeq \gamma I$ with $\gamma > 0$, let
$0 < \varepsilon < \gamma$, and let $(x_k, p_k, \alpha_k, \tilde H_k)$ be a run of
Algorithm 3.1 with exact updates such that every $\tilde H_k$ satisfies (2.1), and
$g(x_0) \ne 0$. Then for every $k$,
$$\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2, \qquad \eta = \max\Bigl\{0,
  \frac{4\rho(\gamma - \varepsilon)^2}{L(x_0)}\Bigl((1 - \rho) -
  \frac{\varepsilon}{\gamma - \varepsilon}\Bigr)\Bigr\} \in [0, 1],$$
with $L(x_0) = L_g^2 + L_H\|g(x_0)\|$.

**Correction.** The source applies (1.4) with $0 \le L_g$; for $L_g = 0$ the constant
$L(x_0) = L_g^2 + L_H\|g(x_0)\|$ can vanish, while Assumption 2 needs $L(x_0) > 0$. The statement
assumes $L_g > 0$ (`LiuRoostaInexactNewtonMR.assumption2_of_eq_1_4`).

**Reading.** The source sets "$\tilde\nu = 1$" in Theorem 3.4. This is read as the exact value
$\|P_{\operatorname{range}\tilde H_k}g_k\|^2/\|g_k\|^2 = 1$ for the invertible $\tilde H_k$, not as
the constant of Lemma 2.4 (which is $1 - 2\varepsilon/\gamma < 1$). The proof therefore uses the
sufficient-descent constant $1$: $\langle p_k, \tilde H_k g_k\rangle = -\|g_k\|^2$.

The rate $\eta$ is `NewtonMR.decreaseRate ρ 1 (γ - ε) (L x0) ε`. -/
theorem strongly_convex_rate {f : E → ℝ} {γ Lg LH ε ρ : ℝ} (hγ : 0 < γ)
    (h1 : Assumption1 f) (hconv : StronglyConvex f γ) (ha : eq_1_4a f Lg) (hb : eq_1_4b f LH)
    (hLg : 0 < Lg) (hε0 : 0 < ε) (hεγ : ε < γ) {xs ps : ℕ → E} {αs : ℕ → ℝ}
    {Hs : ℕ → E →L[ℝ] E} (hrun : algorithm_3_1 f ExactUpdate ρ xs ps αs Hs)
    (hε : ∀ k, eq_2_1 (hessianOperator f (xs k)) (Hs k) ε)
    (hg0 : gradient f (xs 0) ≠ 0) (k : ℕ) :
    ‖gradient f (xs (k + 1))‖ ^ 2 ≤ (1 - NewtonMR.decreaseRate ρ 1 (γ - ε)
        (Lg ^ 2 + LH * ‖gradient f (xs 0)‖) ε) * ‖gradient f (xs k)‖ ^ 2 ∧
      NewtonMR.decreaseRate ρ 1 (γ - ε) (Lg ^ 2 + LH * ‖gradient f (xs 0)‖) ε ∈ Icc 0 1 := by
  obtain ⟨h2, h3, h4, hrank⟩ := strongly_convex_assumptions hγ hconv ha hb hLg
  have happrox := fun k => strongly_convex_approx hconv hε0 hεγ (hrun.isSymmetric k) (hε k)
  have hs : StandingHypotheses true ExactUpdate f (fun x₀ => Lg ^ 2 + LH * ‖gradient f x₀‖) γ 1
      ε (max 1 (ε / (γ - ε))) ρ xs ps αs Hs :=
    { assumption1 := h1, assumption2 := h2, assumption3 := h3, assumption4 := h4, run := hrun,
      eq_2_1 := hε, eps_pos := hε0, assumption5 := fun k => (happrox k).2.2.1,
      rank_eq := fun _ k => (happrox k).1.trans (hrank (xs k)).symm, gradient_ne_zero := hg0 }
  have hγε : 0 < γ - ε := sub_pos.2 hεγ
  have hνγ : 1 * γ ^ 2 ≤ Lg ^ 2 + LH * ‖gradient f (xs 0)‖ :=
    NewtonMR.mul_sq_le_of_isMorallySmooth (h2 (xs 0)).2 h3.2 hγ h1.differentiable
      h1.differentiable_gradient (lemma_1_1 h4 (xs 0)).1 hg0
  refine hs.norm_gradient_sq_succ_le one_pos le_rfl hγε ?_ (fun k => ?_) (fun k => ?_) k
  · refine hνγ.trans' ?_
    rw [one_mul, one_mul]
    exact pow_le_pow_left₀ hγε.le (by linarith) 2
  · have hp : ps k = NewtonMR.exactDirection (Hs k) (gradient f (xs k)) := hrun.dir_spec k
    rw [hp, (eq_3_1 (hrun.isSymmetric k) _).2.1, (happrox k).2.2.2.1]
    linarith
  · have hp : ps k = NewtonMR.exactDirection (Hs k) (gradient f (xs k)) := hrun.dir_spec k
    rw [hp, NewtonMR.exactDirection_apply, norm_neg]
    exact (happrox k).2.1 _

/-- **The lower bound on $\eta$** (§3.3 of [liu2021convergence], corrected constant). Let
$0 < \rho < 1$, $\gamma > 0$, $L > 0$ and $\varepsilon \le (1 - \rho)\gamma/(3 - \rho)$. Then
$$\eta = \max\Bigl\{0, \frac{4\rho(\gamma - \varepsilon)^2}{L}\Bigl((1 - \rho) -
  \frac{\varepsilon}{\gamma - \varepsilon}\Bigr)\Bigr\} \ge
  \frac{8\rho(1 - \rho)\gamma^2}{(3 - \rho)^2 L}$$
(with $L = L(x_0)$ this is $\eta \ge 8\rho(1 - \rho)/((3 - \rho)^2\kappa_0^2)$), and
$\varepsilon/(\gamma - \varepsilon) \le (1 - \rho)/2$, the bound $c_2 \le (1 - \rho)/2$ of
Theorem 3.8 with $\tilde\nu = 1$.

**Typo.** The source prints the condition $\varepsilon \le (1 - \rho)\gamma/(2 - \rho)$, under
which the bound fails (`LiuRoostaInexactNewtonMR.eta_ge_printed_counterexample`). The constant
$8\rho(1 - \rho)/(3 - \rho)^2$ is the value of the bound at
$\varepsilon = (1 - \rho)\gamma/(3 - \rho)$, which is the intended condition.

**Generalization.** The source also assumes $\varepsilon \ge 0$, which is not needed. -/
theorem eta_ge {ρ γ L ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 < γ) (hL : 0 < L)
    (hε : ε ≤ (1 - ρ) * γ / (3 - ρ)) :
    8 * ρ * (1 - ρ) * γ ^ 2 / ((3 - ρ) ^ 2 * L) ≤ NewtonMR.decreaseRate ρ 1 (γ - ε) L ε ∧
      ε / (γ - ε) ≤ (1 - ρ) / 2 := by
  have h3ρ : 0 < 3 - ρ := by linarith
  rw [le_div_iff₀ h3ρ] at hε
  have hγε : 2 * γ / (3 - ρ) ≤ γ - ε := by
    rw [div_le_iff₀ h3ρ]
    nlinarith
  have hγε0 : 0 < γ - ε := lt_of_lt_of_le (by positivity) hγε
  have hr : ε / (γ - ε) ≤ (1 - ρ) / 2 := by
    rw [div_le_div_iff₀ hγε0 two_pos]
    nlinarith
  refine ⟨?_, hr⟩
  calc 8 * ρ * (1 - ρ) * γ ^ 2 / ((3 - ρ) ^ 2 * L) =
        4 * ρ * (2 * γ / (3 - ρ)) ^ 2 / L * ((1 - ρ) / 2) := by
        field_simp
        ring
    _ ≤ 4 * ρ * 1 * (γ - ε) ^ 2 / L * ((1 - ρ) * 1 - ε / (γ - ε)) := by
        rw [mul_one, mul_one]
        gcongr
        linarith
    _ ≤ NewtonMR.decreaseRate ρ 1 (γ - ε) L ε := le_max_right _ _

/-- **The lower bound on $\eta$ as printed** in §3.3 of [liu2021convergence]: for
$0 < \rho < 1$, $\gamma > 0$, $L > 0$ and $0 \le \varepsilon \le (1 - \rho)\gamma/(2 - \rho)$,
$$\eta = \max\Bigl\{0, \frac{4\rho(\gamma - \varepsilon)^2}{L}\Bigl((1 - \rho) -
  \frac{\varepsilon}{\gamma - \varepsilon}\Bigr)\Bigr\} \ge
  \frac{8\rho(1 - \rho)\gamma^2}{(3 - \rho)^2 L} .$$
It is false (`LiuRoostaInexactNewtonMR.eta_ge_printed_counterexample`); the corrected statement
is `LiuRoostaInexactNewtonMR.eta_ge`. -/
def eta_ge_printed : Prop :=
  ∀ ρ γ L ε : ℝ, 0 < ρ → ρ < 1 → 0 < γ → 0 < L → 0 ≤ ε → ε ≤ (1 - ρ) * γ / (2 - ρ) →
    8 * ρ * (1 - ρ) * γ ^ 2 / ((3 - ρ) ^ 2 * L) ≤ NewtonMR.decreaseRate ρ 1 (γ - ε) L ε

/-- **The printed bound on $\eta$ in §3.3** of [liu2021convergence] is false: at $\rho = 1/2$,
$\gamma = L = 1$ and $\varepsilon = (1 - \rho)\gamma/(2 - \rho) = 1/3$,
$\varepsilon/(\gamma - \varepsilon) = 1 - \rho$, so $\eta = 0$, while the claimed lower bound is
$8/25 > 0$. -/
theorem eta_ge_printed_counterexample : ¬ eta_ge_printed := by
  intro h
  have := h (1 / 2) 1 1 (1 / 3) (by norm_num) (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num)
  rw [NewtonMR.decreaseRate] at this
  norm_num at this

end LiuRoostaInexactNewtonMR
