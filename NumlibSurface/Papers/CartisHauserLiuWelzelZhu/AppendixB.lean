/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.MultivariateTaylor.DerivBound
import Numlib.Optimization.Subproblem.MinimizerCurve.Quadratic
import Numlib.Optimization.Subproblem.MinimizerCurve.Univariate

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, Appendix B: Proofs of Theorems 1 and 2 and Corollary 1

Appendix B of [cartis2026efficient] proves Theorem 1, Theorem 2 and Corollary 1 of §4. This module
states the displays of these proofs that carry a claim of their own. Throughout, $t : E \to
\mathbb{R}$ and $m_\sigma(s) = t(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$ (`Subproblem.regularized`).

* Proof of Theorem 1: the stationarity condition (41) at a local minimizer, the weight
  $\tilde\sigma(s) = \|\nabla t(s)\|/\|s\|^p$ of (42) with $\tilde\sigma(\psi(\sigma)) = \sigma$
  along a minimizer curve, and the bounds (43)–(44) for a Taylor expansion $t$.
* Proof of Theorem 2, with $t(s) = g^\top s + \frac12 s^\top H s$ and $p = 2$: the curve
  $\sigma_1(\lambda) = \lambda/\|s_1(\lambda)\|$, $s_1(\lambda) = -(H + \lambda I)^{-1}g$ of
  (48)–(50) and its limit (53) in the hard case.
* Proof of Corollary 1: the limit (54).

The proofs specialize `Numlib.Optimization.Subproblem.MinimizerCurve` (stationarity and the
bound (44)), `Numlib.Optimization.Subproblem.MinimizerCurve.Quadratic` ((48)–(53)),
`Numlib.Optimization.Subproblem.Secular` (the limit of the step in (53)) and
`Numlib.Optimization.Subproblem.MinimizerCurve.Univariate` ((54)). The theorems themselves are
`CartisHauserLiuWelzelZhu.theorem_1`, `CartisHauserLiuWelzelZhu.theorem_2` and
`CartisHauserLiuWelzelZhu.corollary_1`.

## Main results

* (41), `CartisHauserLiuWelzelZhu.eq_41`: $\nabla t(s) + \sigma\|s\|^{p-1}s = 0$ at a local
  minimizer $s$ of $m_\sigma$.
* (42), `CartisHauserLiuWelzelZhu.eq_42`: $\|\nabla t(s)\| = \sigma\|s\|^p$; if
  $\nabla t(0) \ne 0$, then $s \ne 0$ and $\sigma = \tilde\sigma(s)$, so
  $\tilde\sigma(\psi(\sigma)) = \sigma$ along every minimizer curve.
* (43)–(44), `CartisHauserLiuWelzelZhu.eq_44`: for a Taylor expansion $t$ of degree $p$,
  $\tilde\sigma(s) \le \max\{C_1\|s\|^{-1}, C_2\|s\|^{-p}\}$, and every local minimizer of
  $m_\sigma$ has norm at most $\max\{C_1/\sigma, (C_2/\sigma)^{1/p}\} \to 0$.
* (48)–(50), `CartisHauserLiuWelzelZhu.eq_49`: $\sigma_1$ is continuous, strictly increasing and
  unbounded, and $s_1(\lambda)$ is a global minimizer of $m_{\sigma_1(\lambda)}$.
* (53), `CartisHauserLiuWelzelZhu.eq_53`: in the hard case
  $s_1(\lambda) \to -(H + \lambda_* I)^\dagger g$ and
  $\sigma_1(\lambda) \to \lambda_*/\|(H + \lambda_* I)^\dagger g\|$ as
  $\lambda \downarrow \lambda_*$.
* (54), `CartisHauserLiuWelzelZhu.eq_54`: along a globally persistent minimizer curve
  $-t'(\psi(\sigma))/\psi(\sigma)^p = \sigma \to 0$, and $-t'(\bar\alpha)/\bar\alpha^p = 0$.

## Deviations from the source

* **(53)** (typo). The source prints $-(H - \lambda_* I)^\dagger g$; the limit is
  $-(H + \lambda_* I)^\dagger g$. See `CartisHauserLiuWelzelZhu.eq_53`.
* **(54)** (typo). The source prints $t'(\bar\alpha)/\bar\alpha^p$ on the left; the minus sign of
  $-t'(\bar\alpha)/\bar\alpha^p$ is missing. Both sides are $0$. See
  `CartisHauserLiuWelzelZhu.eq_54`.
* **(54)** (generalization). The minimizer curve need not be assumed bounded. See
  `CartisHauserLiuWelzelZhu.eq_54`.

## Not formalized

* (45): a step of the proof of Theorem 1 (`Subproblem.IsMinimizerCurve.tfae_isPersistent`).
* (46)–(47) and (50)–(52): definitions and the citation of Theorem 8.2.8 of
  [cartis2022evaluation] (`Subproblem.isMinOn_regModel_iff`) inside the proof of Theorem 2; they
  are steps of `Subproblem.exists_isMinimizerCurve_of_isMinOn_regularized_quadModel`.
-/

open Set Filter Topology Polynomial
open scoped RealInnerProductSpace

namespace CartisHauserLiuWelzelZhu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Proof of Theorem 1 -/

omit [FiniteDimensional ℝ E] in
/-- The norm of the gradient is the norm of the derivative: $\|\nabla t(s)\| = \|t'(s)\|$. -/
theorem norm_gradient_eq_norm_fderiv [CompleteSpace E] (t : E → ℝ) (s : E) :
    ‖gradient t s‖ = ‖fderiv ℝ t s‖ := by
  simp [gradient]

/-- **Equation (41)** of [cartis2026efficient]. Let $p \ge 1$, $\sigma \in \mathbb{R}$, and let
$s$ be a local minimizer of $m_\sigma(s) = t(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$ at which
$t : E \to \mathbb{R}$ is differentiable. Then $s$ is a stationary point of $m_\sigma$:
$$\nabla t(s) + \sigma\|s\|^{p-1}s = 0.$$

The proof specializes `Subproblem.fderiv_eq_of_isLocalMin_regularized`. -/
theorem eq_41 {t : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {σ : ℝ} {s : E} (ht : DifferentiableAt ℝ t s)
    (hmin : IsLocalMin (Subproblem.regularized t p σ) s) :
    gradient t s + (σ * ‖s‖ ^ (p - 1)) • s = 0 := by
  have h := Subproblem.fderiv_eq_of_isLocalMin_regularized hp ht.hasFDerivAt hmin
  have hs : innerSL ℝ s = InnerProductSpace.toDual ℝ E s := by ext; simp
  rw [gradient, h, hs, ← map_smul, ← map_neg, LinearIsometryEquiv.symm_apply_apply]
  simp

/-- **Equation (42)** of [cartis2026efficient]. Let $p \ge 1$ and let $t : E \to \mathbb{R}$ be
differentiable.
* If $\sigma \ge 0$ and $s$ is a local minimizer of $m_\sigma$, then
  $\|\nabla t(s)\| = \sigma\|s\|^p$; if moreover $\nabla t(0) \ne 0$, then $s \ne 0$ and
  $$\sigma = \frac{\|\nabla t(s)\|}{\|s\|^p} =: \tilde\sigma(s).$$
* If $\nabla t(0) \ne 0$, then $\tilde\sigma(\psi(\sigma)) = \sigma$ for every minimizer curve
  $(I, \psi)$ of $t$ (`Subproblem.IsMinimizerCurve`) and every $\sigma \in I$.

The proof specializes `Subproblem.norm_fderiv_eq_of_isLocalMin_regularized` and
`Subproblem.ne_zero_of_isLocalMin_regularized`. -/
theorem eq_42 {t : E → ℝ} {p : ℕ} (hp : 1 ≤ p) (ht : Differentiable ℝ t) :
    (∀ σ ≥ 0, ∀ s, IsLocalMin (Subproblem.regularized t p σ) s →
      ‖gradient t s‖ = σ * ‖s‖ ^ p ∧
        (gradient t 0 ≠ 0 → s ≠ 0 ∧ σ = ‖gradient t s‖ / ‖s‖ ^ p)) ∧
    (gradient t 0 ≠ 0 → ∀ (I : Set ℝ) (ψ : ℝ → E), Subproblem.IsMinimizerCurve t p I ψ →
      ∀ σ ∈ I, ‖gradient t (ψ σ)‖ / ‖ψ σ‖ ^ p = σ) := by
  have key : ∀ σ ≥ 0, ∀ s, IsLocalMin (Subproblem.regularized t p σ) s →
      ‖gradient t s‖ = σ * ‖s‖ ^ p ∧
        (gradient t 0 ≠ 0 → s ≠ 0 ∧ σ = ‖gradient t s‖ / ‖s‖ ^ p) := by
    intro σ hσ s hmin
    have hn : ‖gradient t s‖ = σ * ‖s‖ ^ p := by
      rw [norm_gradient_eq_norm_fderiv]
      exact Subproblem.norm_fderiv_eq_of_isLocalMin_regularized hp hσ (ht s).hasFDerivAt hmin
    refine ⟨hn, fun h₀ => ?_⟩
    have h₀' : fderiv ℝ t 0 ≠ 0 := fun h => h₀ (by simp [gradient, h])
    have hs := Subproblem.ne_zero_of_isLocalMin_regularized hp (ht 0).hasFDerivAt h₀' hmin
    refine ⟨hs, ?_⟩
    have : 0 < ‖s‖ ^ p := pow_pos (norm_pos_iff.2 hs) p
    rw [hn, mul_div_assoc, div_self this.ne', mul_one]
  refine ⟨key, fun h₀ I ψ hψ σ hσ => ?_⟩
  exact ((key σ (hψ.subset_Ici hσ) (ψ σ) (hψ.isLocalMin σ hσ)).2 h₀).2.symm

/-- **Equations (43)–(44)** of [cartis2026efficient]. Let $D$ be real derivative data
(`FormalMultilinearSeries ℝ E ℝ`), $p \ge 1$, and let $t = T_p$ be the Taylor sum of degree $p$
of $D$ (a polynomial of degree at most $p$). There are constants $C_1, C_2 \ge 0$ such that:
* (43): for every $s \ne 0$,
  $$\tilde\sigma(s) = \frac{\|\nabla t(s)\|}{\|s\|^p} \le
    \max\left\{\frac{C_1}{\|s\|}, \frac{C_2}{\|s\|^p}\right\};$$
* (44): for every $\sigma > 0$, every local minimizer $s$ of $m_\sigma$ satisfies
  $$\|s\| \le \max\left\{\frac{C_1}{\sigma}, \left(\frac{C_2}{\sigma}\right)^{1/p}\right\};$$
* this bound tends to $0$ as $\sigma \to \infty$.

The source applies (44) to the points $\psi(\sigma)$ of a persistent minimizer curve. The proof
takes $C_1 = C_2 = 2C$ for the growth constant $C$ of
`FormalMultilinearSeries.norm_fderiv_taylorSum_le` and specializes
`Subproblem.norm_le_of_isLocalMin_regularized`. -/
theorem eq_44 (D : FormalMultilinearSeries ℝ E ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ s, s ≠ 0 → ‖gradient (D.taylorSum p) s‖ / ‖s‖ ^ p ≤ max (C₁ / ‖s‖) (C₂ / ‖s‖ ^ p)) ∧
      (∀ σ > 0, ∀ s, IsLocalMin (Subproblem.regularized (D.taylorSum p) p σ) s →
        ‖s‖ ≤ max (C₁ / σ) ((C₂ / σ) ^ ((p : ℝ)⁻¹))) ∧
      Tendsto (fun σ => max (C₁ / σ) ((C₂ / σ) ^ ((p : ℝ)⁻¹))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := D.norm_fderiv_taylorSum_le hp
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC 0)
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hC₁ : ∀ s, 1 ≤ ‖s‖ → ‖fderiv ℝ (D.taylorSum p) s‖ ≤ 2 * C * ‖s‖ ^ (p - 1) := by
    intro s hs
    have h1 : 1 ≤ ‖s‖ ^ (p - 1) := one_le_pow₀ hs
    nlinarith [hC s]
  have hC₂ : ∀ s, ‖s‖ ≤ 1 → ‖fderiv ℝ (D.taylorSum p) s‖ ≤ 2 * C := by
    intro s hs
    have h1 : ‖s‖ ^ (p - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    nlinarith [hC s]
  refine ⟨2 * C, 2 * C, by positivity, by positivity, fun s hs => ?_, fun σ hσ s hmin => ?_, ?_⟩
  · have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs
    rw [norm_gradient_eq_norm_fderiv]
    rcases le_total 1 ‖s‖ with h1 | h1
    · refine le_max_of_le_left ?_
      have hpow : ‖s‖ ^ p = ‖s‖ ^ (p - 1) * ‖s‖ := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      have hq : 0 < ‖s‖ ^ (p - 1) := pow_pos hpos _
      rw [hpow, div_le_div_iff₀ (mul_pos hq hpos) hpos]
      calc ‖fderiv ℝ (D.taylorSum p) s‖ * ‖s‖ ≤ 2 * C * ‖s‖ ^ (p - 1) * ‖s‖ := by
            gcongr; exact hC₁ s h1
        _ = 2 * C * (‖s‖ ^ (p - 1) * ‖s‖) := by ring
    · exact le_max_of_le_right (div_le_div_of_nonneg_right (hC₂ s h1) (pow_nonneg hpos.le _))
  · exact Subproblem.norm_le_of_isLocalMin_regularized hp hσ hC₁ hC₂
      ((D.contDiff_taylorSum p (n := 1)).differentiable one_ne_zero s) hmin
  · have h1 : Tendsto (fun σ : ℝ => 2 * C / σ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hpinv : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp)
    have h2 : Tendsto (fun σ : ℝ => (2 * C / σ) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 _ (Or.inr hpinv.le)).tendsto.comp h1
      rwa [Real.zero_rpow hpinv.ne'] at this
    simpa using h1.max h2

/-! ### Proof of Theorem 2 -/

section Quadratic

variable {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {g : E}
include hH

/-- **Equations (48)–(50)** of [cartis2026efficient]. Let $H$ be a symmetric operator on $E$,
$g \ne 0$, $t(s) = g^\top s + \frac12 s^\top H s$, and $\lambda_s = \max\{0, -\lambda_{\min}(H)\}$
(`Subproblem.shiftThreshold`). For $\lambda > \lambda_s$ let
$s_1(\lambda) = -(H + \lambda I)^{-1}g$ (`Subproblem.step`) and
$$\sigma_1(\lambda) = \frac{\lambda}{\|s_1(\lambda)\|}$$
(`Subproblem.regWeight g H 2`). Then:
* (49): $\sigma_1$ is strictly increasing and continuous on $(\lambda_s, \infty)$, and
  $\sigma_1(\lambda) \to \infty$ as $\lambda \to \infty$;
* (50): for every $\lambda > \lambda_s$, $s_1(\lambda)$ is a global minimizer of the cubic model
  $m_{\sigma_1(\lambda)}(s) = t(s) + \frac{\sigma_1(\lambda)}{3}\|s\|^3$.

The first conjunct identifies `Subproblem.regWeight g H 2 λ` with $\lambda/\|s_1(\lambda)\|$. The
source shows (49) through the sign of $\sigma_1'$. The proof specializes
`Subproblem.strictMonoOn_regWeight` and `Subproblem.isMinOn_regularized_step` with $p = 2$. -/
theorem eq_49 (hg : g ≠ 0) :
    (∀ lam, Subproblem.regWeight g H 2 lam = lam / ‖Subproblem.step g H lam‖) ∧
    StrictMonoOn (Subproblem.regWeight g H 2) (Ioi (Subproblem.shiftThreshold hH)) ∧
    ContinuousOn (Subproblem.regWeight g H 2) (Ioi (Subproblem.shiftThreshold hH)) ∧
    Tendsto (Subproblem.regWeight g H 2) atTop atTop ∧
    ∀ lam > Subproblem.shiftThreshold hH,
      IsMinOn (Subproblem.regularized (Subproblem.quadModel g H) 2
        (Subproblem.regWeight g H 2 lam)) univ (Subproblem.step g H lam) := by
  obtain ⟨h1, h2, h3⟩ := Subproblem.strictMonoOn_regWeight hH hg le_rfl
  exact ⟨fun lam => by simp [Subproblem.regWeight], h1, h2, h3,
    fun lam hlam => Subproblem.isMinOn_regularized_step hH hg le_rfl hlam⟩

/-- **Equation (53)** of [cartis2026efficient] (the hard case). Let $H$ be a symmetric operator on
$E$ with leftmost eigenvalue $\lambda_{\min}(H) \le 0$ (`Subproblem.leftmost`), put
$\lambda_* = -\lambda_{\min}(H) \ge 0$, and let $g \ne 0$ be orthogonal to the kernel of
$H + \lambda_* I$. Then, as $\lambda \downarrow \lambda_*$,
$$s_1(\lambda) \to -(H + \lambda_* I)^\dagger g = s_2(0) \quad\text{and}\quad
  \sigma_1(\lambda) \to \frac{\lambda_*}{\|s_2(0)\|} = \sigma_2(0).$$

**Typo.** The source prints $-(H - \lambda_* I)^\dagger g$; the limit is
$-(H + \lambda_* I)^\dagger g$.

The vector $-(H + \lambda_* I)^\dagger g$ is the minimum-norm solution
`Subproblem.particular hH g λ_*` of $(H + \lambda_* I)s = -g$. In the source the orthogonality of
$g$ follows from (47). The proof specializes `Subproblem.tendsto_step_threshold` and
`Subproblem.tendsto_regWeight_shiftThreshold`. -/
theorem eq_53 (hg : g ≠ 0) (hleft : Subproblem.leftmost hH ≤ 0)
    (hker : g ∈ (LinearMap.ker
      ((H + (-Subproblem.leftmost hH) • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E))ᗮ) :
    Tendsto (Subproblem.step g H) (𝓝[>] (-Subproblem.leftmost hH))
        (𝓝 (Subproblem.particular hH g (-Subproblem.leftmost hH))) ∧
      Tendsto (Subproblem.regWeight g H 2) (𝓝[>] (-Subproblem.leftmost hH))
        (𝓝 (-Subproblem.leftmost hH /
          ‖Subproblem.particular hH g (-Subproblem.leftmost hH)‖)) := by
  have hs : Subproblem.shiftThreshold hH = -Subproblem.leftmost hH :=
    max_eq_right (by linarith)
  refine ⟨((Subproblem.tendsto_step_threshold (hH := hH)).1 hker).1, ?_⟩
  have h := Subproblem.tendsto_regWeight_shiftThreshold hH hg (le_refl 2)
  rw [hs] at h
  simp only [hker, ↓reduceIte, Nat.reduceSub, pow_one] at h
  exact h

end Quadratic

/-! ### Proof of Corollary 1 -/

/-- **Equation (54)** of [cartis2026efficient]. Let $t \in \mathbb{R}[X]$ and $p \ge 1$ satisfy the
hypotheses of Corollary 1: $\deg t \le p$, $t'(0) < 0$, $\bar\alpha$ is the least element of the
set $\mathcal{R}_+$ of (19) (`Subproblem.criticalRoots`), and $\bar\alpha$ is a simple root of
$t'$ or of $q = X t'' - p t'$ (`Subproblem.persistenceTest`). Let $(I, \psi)$ be a minimizer curve
of $t$ that persists from $0$, that is $(0, \infty) \subseteq I$. Then:
* $-t'(\psi(\sigma))/\psi(\sigma)^p = \sigma$ for every $\sigma \in I$;
* hence $-t'(\psi(\sigma))/\psi(\sigma)^p \to 0$ as $\sigma \to 0^+$;
* and
  $$\frac{-t'(\bar\alpha)}{\bar\alpha^p} = 0.$$

**Typo.** The source prints $t'(\bar\alpha)/\bar\alpha^p$ on the left of (54); the minus sign is
missing. Since both sides are $0$, the conclusion $t'(\bar\alpha) = 0$ is unaffected.

**Generalization.** The source assumes that $\psi$ is bounded. This assumption is not needed:
Theorem 3 (`Subproblem.le_of_isPersistentRegularizedMinimizer`) gives
$0 < \psi(\sigma) \le \bar\alpha$ for $\sigma \in I$, $\sigma > 0$, so $\psi$ is bounded.

The last claim is the "only if" direction of Corollary 1
(`CartisHauserLiuWelzelZhu.corollary_1`), proved by
`Subproblem.exists_bounded_globallyPersistent_iff`. The polynomial $t$ acts on $\mathbb{R}$ by
`Polynomial.eval`. -/
theorem eq_54 {t : ℝ[X]} {p : ℕ} (hp : 1 ≤ p) (ht : t.natDegree ≤ p)
    (h₀ : (derivative t).eval 0 < 0) {αbar : ℝ}
    (hbar : IsLeast (Subproblem.criticalRoots t p) αbar)
    (hsimple : (derivative t).rootMultiplicity αbar = 1 ∨
      (Subproblem.persistenceTest t p).rootMultiplicity αbar = 1)
    {I : Set ℝ} {ψ : ℝ → ℝ} (hψ : Subproblem.IsMinimizerCurve (fun α => t.eval α) p I ψ)
    (hI : Subproblem.PersistsFrom I 0) :
    (∀ σ ∈ I, -(derivative t).eval (ψ σ) / ψ σ ^ p = σ) ∧
      Tendsto (fun σ => -(derivative t).eval (ψ σ) / ψ σ ^ p) (𝓝[>] 0) (𝓝 0) ∧
      -(derivative t).eval αbar / αbar ^ p = 0 := by
  have hodd : Odd ((derivative t).rootMultiplicity αbar) ∨
      Odd ((Subproblem.persistenceTest t p).rootMultiplicity αbar) := by
    rcases hsimple with h | h <;> simp [h]
  have hpers : Subproblem.IsPersistent I := ⟨0, hI⟩
  have hpos : ∀ σ ∈ I, 0 < ψ σ := fun σ hσ =>
    Subproblem.IsMinimizerCurve.pos_of_isPersistent hp ht h₀ hψ hpers hσ
  have hval : ∀ σ ∈ I, -(derivative t).eval (ψ σ) / ψ σ ^ p = σ := fun σ hσ =>
    (Subproblem.conditions_of_isLocalMin_regularized_of_pos hp (hψ.subset_Ici hσ) (hpos σ hσ)
      (hψ.isLocalMin σ hσ)).1.symm
  refine ⟨hval, ?_, ?_⟩
  · refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hval σ (hI hσ)).symm
  · have hbdd : Bornology.IsBounded (ψ '' I) := by
      refine (Metric.isBounded_Icc 0 (max αbar (ψ 0))).subset ?_
      rintro _ ⟨σ, hσ, rfl⟩
      refine ⟨(hpos σ hσ).le, ?_⟩
      rcases (mem_Ici.1 (hψ.subset_Ici hσ)).eq_or_lt with h | h
      · rw [← h]; exact le_max_right _ _
      · exact le_max_of_le_left (Subproblem.le_of_isPersistentRegularizedMinimizer hp ht h₀ hbar
          hodd (Subproblem.isPersistentRegularizedMinimizer_of_mem_image hψ hpers hσ h)).2
    have h := (Subproblem.exists_bounded_globallyPersistent_iff hp ht h₀ hbar hodd).1
      ⟨I, ψ, hψ, hI, hbdd⟩
    simp [h]

end CartisHauserLiuWelzelZhu
