/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Subproblem.Stopping
import Numlib.Optimization.Subproblem.SubspaceMinimizer
import NumlibSurface.Papers.CartisGouldTointPartII.Section02

/-!
# Cartis, Gould and Toint, Part II, Section 4: A second-order ARC algorithm

Section 4 of [cartis2011adaptiveII] strengthens the step condition of ARC. For the cubic model
$m(s) = f(x) + s^T g + \frac12 s^T B s + \frac13\sigma\|s\|^3$ with $g = \nabla f(x)$ and
symmetric $B$, the step $s$ is required to satisfy
$$g^T s + s^T B s + \sigma\|s\|^3 = 0 \quad (4.1), \qquad
  s^T B s + \sigma\|s\|^3 \ge 0 \quad (4.2),$$
which hold at every minimizer of $m$ over a subspace $\mathcal{L}$ (Lemma 4.1) and give the model
decrease $f(x) - m(s) \ge \frac16\sigma\|s\|^3$ (Lemma 4.2). Together with the termination
criterion TC.s, $\|\nabla_s m(s)\| \le \kappa_\theta\min(1, \|s\|)\|g\|$, they define the variant
$\mathrm{ARC}_{(\mathrm{S})}$ (Algorithm 4.1). The proofs specialize
`Numlib.Optimization.Subproblem.SubspaceMinimizer` (first- and second-order conditions on a
subspace), `Numlib.Optimization.Subproblem.Stopping` (the relative-gradient test) and
`Numlib.Optimization.Subproblem.Regularization` (global minimizers of the regularized model).

## Main definitions

* (4.1), `CartisGouldTointPartII.eq_4_1`: $g^T s + s^T B s + \sigma\|s\|^3 = 0$.
* (4.2), `CartisGouldTointPartII.eq_4_2`: $s^T B s + \sigma\|s\|^3 \ge 0$.
* TC.s (4.7), `CartisGouldTointPartII.TCs`:
  $\|g + Bs + \sigma\|s\|s\| \le \kappa_\theta\min(1, \|s\|)\|g\|$.
* Algorithm 4.1, `CartisGouldTointPartII.algorithm_4_1`: an ARC run whose steps satisfy (2.2),
  (4.1), (4.2) and TC.s, with $\kappa_\theta \in (0, 1)$.

## Main results

* Lemma 4.1, `CartisGouldTointPartII.lemma_4_1`: a minimizer of $m$ over a subspace
  $\mathcal{L}$ satisfies (4.1), (4.2) and (4.3).
* Lemma 4.1, last sentence, `CartisGouldTointPartII.lemma_4_1_top`: a global minimizer satisfies
  (4.1) and (4.2).
* Remark after Lemma 4.1, `CartisGouldTointPartII.cauchyPoint_eq_4_1_eq_4_2`: the Cauchy point
  satisfies (4.1) and (4.2).
* Lemma 4.2, `CartisGouldTointPartII.lemma_4_2`: (4.1) and (4.2) imply
  $f(x) - m(s) \ge \frac16\sigma\|s\|^3$.
* Remark after (4.6), `CartisGouldTointPartII.tcs_of_isLocalMin`: a local minimizer of the model
  satisfies TC.s.
* Algorithm 4.1, `CartisGouldTointPartII.algorithm_4_1.toAlgorithm_2_1`: every
  $\mathrm{ARC}_{(\mathrm{S})}$ run is an ARC run.
* (4.8), `CartisGouldTointPartII.eq_4_8`: if (4.3) holds and $\lambda_{\min}$ of $B$ on
  $\mathcal{L}$ is negative, then $s \ne 0$.
* Paragraph after (4.8), `CartisGouldTointPartII.eq_2_6_of_leftmostOn_neg`: a minimizer over
  $\mathcal{L}$, where $\lambda_{\min}$ of $B$ on $\mathcal{L}$ is negative, satisfies (2.6),
  $m(s) < f(x)$.
* Paragraph after (4.8), `CartisGouldTointPartII.eq_4_1_eq_zero_of_gradient_eq_zero`: if
  $\lambda_{\min}$ of $B$ on $\mathcal{L}$ is nonnegative and $g = 0$, then (4.1) forces $s = 0$.

## Conventions

* The matrix $Q_k$ with orthonormal columns spanning $\mathcal{L}_k$ is replaced by the subspace
  $\mathcal{L}_k$ (`L : Submodule ℝ (EuclideanSpace ℝ (Fin n))`), and
  $\lambda_{\min}(Q_k^T B_k Q_k)$ by `Subproblem.leftmostOn B L`, the least Rayleigh quotient
  $\lambda_{\min}(B|_{\mathcal{L}}) = \inf\{d^T B d : d \in \mathcal{L}, \|d\| = 1\}$, which is
  $0$ when $\mathcal{L} = 0$.
* $\nabla_s m(s)$ is written out as $g + Bs + \sigma\|s\|s$, its value for symmetric $B$.

## Implementation notes

* The cubic model `CartisGouldTointPartII.cubicModel` uses the natural power $\|s\|^3$; it equals
  $f(x)$ plus `Subproblem.regModel (gradient f x) B σ 3`, whose power is a real power
  (`CartisGouldTointPartII.cubicModel_eq_add_regModel`).

## Deviations from the source

* **Lemma 4.1, (4.3)** (reading). $Q_k^T B_k Q_k + \sigma_k\|s_k\| I \succeq 0$ is stated as
  $d^T B_k d + \sigma_k\|s_k\|\|d\|^2 \ge 0$ for all $d \in \mathcal{L}_k$.
* **TC.s** (reading). $\nabla_s m(s)$ is written out as $g + Bs + \sigma\|s\|s$, which is the
  gradient of $m$ for symmetric $B$; in $\mathrm{ARC}_{(\mathrm{S})}$ the $B_k$ are symmetric
  (`Optimization.IsARCRun.symm`).
* **Remark after (4.6)** (generalization). TC.s holds for every $\kappa_\theta \ge 0$.

## Not formalized

* **Remark after (4.8) on Lanczos bases.** It is a probabilistic remark without a precise
  statement.
-/

open scoped RealInnerProductSpace
open Optimization

namespace CartisGouldTointPartII

variable {n : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Condition (4.1)** of [cartis2011adaptiveII]. For $f : \mathbb{R}^n \to \mathbb{R}$,
$x, s \in \mathbb{R}^n$, an operator $B$ and $\sigma \in \mathbb{R}$, with $g = \nabla f(x)$,
$$g^T s + s^T B s + \sigma\|s\|^3 = 0.$$ -/
def eq_4_1 (f : 𝔼 → ℝ) (x : 𝔼) (B : 𝔼 →L[ℝ] 𝔼) (σ : ℝ) (s : 𝔼) : Prop :=
  ⟪gradient f x, s⟫ + ⟪s, B s⟫ + σ * ‖s‖ ^ 3 = 0

/-- **Condition (4.2)** of [cartis2011adaptiveII]. For an operator $B$ on $\mathbb{R}^n$,
$\sigma \in \mathbb{R}$ and $s \in \mathbb{R}^n$,
$$s^T B s + \sigma\|s\|^3 \ge 0.$$ -/
def eq_4_2 (B : 𝔼 →L[ℝ] 𝔼) (σ : ℝ) (s : 𝔼) : Prop := 0 ≤ ⟪s, B s⟫ + σ * ‖s‖ ^ 3

variable {f : 𝔼 → ℝ} {x s : 𝔼} {B : 𝔼 →L[ℝ] 𝔼} {σ : ℝ}

/-- A point $s$ minimizes the cubic model (1.2) over a set $S$ if and only if it minimizes the
regularized model `Subproblem.regModel (gradient f x) B σ 3` over $S$. -/
theorem isMinOn_cubicModel_iff {S : Set 𝔼} :
    IsMinOn (cubicModel f x B σ) S s ↔
      IsMinOn (Subproblem.regModel (gradient f x) B σ 3) S s := by
  simp only [isMinOn_iff, cubicModel_eq_add_regModel, add_le_add_iff_left]

private theorem rpow_three_sub_two (s : 𝔼) : ‖s‖ ^ ((3 : ℝ) - 2) = ‖s‖ := by norm_num

/-- **Lemma 4.1** of [cartis2011adaptiveII], with (4.3). Let $f : \mathbb{R}^n \to \mathbb{R}$,
$x \in \mathbb{R}^n$, let $B$ be a symmetric operator on $\mathbb{R}^n$, $\sigma > 0$, and let
$\mathcal{L}$ be a subspace of $\mathbb{R}^n$. If $s \in \mathcal{L}$ minimizes the cubic model
$m$ of (1.2) over $\mathcal{L}$, then $s$ satisfies (4.1) and (4.2), and
$$d^T B d + \sigma\|s\|\,\|d\|^2 \ge 0 \quad \text{for all } d \in \mathcal{L}. \quad (4.3)$$

**Reading.** The source states (4.3) as positive semidefiniteness of
$Q^T B Q + \sigma\|s\| I$ for a matrix $Q$ with orthonormal columns spanning $\mathcal{L}$; with
$d = Qy$ this is the inequality above.

The proof specializes `Subproblem.inner_add_eq_zero_of_isMinOn_regModel_subspace` and
`Subproblem.inner_apply_add_nonneg_of_isMinOn_regModel_subspace`; (4.2) is (4.3) at $d = s$. -/
theorem lemma_4_1 (hB : (B : 𝔼 →ₗ[ℝ] 𝔼).IsSymmetric) (hσ : 0 < σ) {L : Submodule ℝ 𝔼}
    (hs : s ∈ L) (hmin : IsMinOn (cubicModel f x B σ) L s) :
    eq_4_1 f x B σ s ∧ eq_4_2 B σ s ∧ ∀ d ∈ L, 0 ≤ ⟪d, B d⟫ + σ * ‖s‖ * ‖d‖ ^ 2 := by
  have hmin' := isMinOn_cubicModel_iff.1 hmin
  have h3 : ∀ d ∈ L, 0 ≤ ⟪d, B d⟫ + σ * ‖s‖ * ‖d‖ ^ 2 := fun d hd => by
    have := Subproblem.inner_apply_add_nonneg_of_isMinOn_regModel_subspace hB hσ (by norm_num)
      hs hmin' hd
    rwa [rpow_three_sub_two] at this
  refine ⟨?_, ?_, h3⟩
  · have h1 := Subproblem.inner_add_eq_zero_of_isMinOn_regModel_subspace hB hσ (by norm_num)
      hs hmin'
    rwa [Subproblem.norm_rpow_three] at h1
  · have := h3 s hs
    unfold eq_4_2
    linarith [show σ * ‖s‖ * ‖s‖ ^ 2 = σ * ‖s‖ ^ 3 by ring]

/-- **Lemma 4.1** of [cartis2011adaptiveII], last sentence. Let $B$ be a symmetric operator on
$\mathbb{R}^n$ and $\sigma > 0$. A global minimizer $s^*$ of the cubic model $m$ of (1.2) over
$\mathbb{R}^n$ satisfies (4.1) and (4.2).

This is `CartisGouldTointPartII.lemma_4_1` for $\mathcal{L} = \mathbb{R}^n$. -/
theorem lemma_4_1_top (hB : (B : 𝔼 →ₗ[ℝ] 𝔼).IsSymmetric) (hσ : 0 < σ)
    (hmin : IsMinOn (cubicModel f x B σ) Set.univ s) :
    eq_4_1 f x B σ s ∧ eq_4_2 B σ s := by
  obtain ⟨h1, h2, -⟩ := lemma_4_1 (L := ⊤) hB hσ Submodule.mem_top (by simpa using hmin)
  exact ⟨h1, h2⟩

/-- **Remark after Lemma 4.1** of [cartis2011adaptiveII]. Let $B$ be a symmetric operator on
$\mathbb{R}^n$, $\sigma > 0$, and let $s^C$ be a Cauchy point (2.3) of the cubic model (1.2), i.e.
`Subproblem.IsRegCauchyStep (gradient f x) B σ 3 sC`. Then $s^C$ satisfies (4.1) and (4.2).

The Cauchy point minimizes the model over the line $\mathrm{span}\{-g\} = \mathrm{span}\{g\}$
(`Subproblem.IsRegCauchyStep.isMinOn_span`), so Lemma 4.1 applies. -/
theorem cauchyPoint_eq_4_1_eq_4_2 (hB : (B : 𝔼 →ₗ[ℝ] 𝔼).IsSymmetric) (hσ : 0 < σ) {sC : 𝔼}
    (hC : Subproblem.IsRegCauchyStep (gradient f x) B σ 3 sC) :
    eq_4_1 f x B σ sC ∧ eq_4_2 B σ sC := by
  obtain ⟨h1, h2, -⟩ := lemma_4_1 hB hσ hC.mem_span (isMinOn_cubicModel_iff.2 hC.isMinOn_span)
  exact ⟨h1, h2⟩

/-- **Lemma 4.2** of [cartis2011adaptiveII]. Let $f : \mathbb{R}^n \to \mathbb{R}$,
$x, s \in \mathbb{R}^n$, $B$ an operator on $\mathbb{R}^n$ and $\sigma \ge 0$. If $s$ satisfies
(4.1) and (4.2), then the cubic model $m$ of (1.2) satisfies
$$f(x) - m(s) \ge \frac16\sigma\|s\|^3. \quad (4.4)$$ -/
theorem lemma_4_2 (_hσ : 0 ≤ σ) (h1 : eq_4_1 f x B σ s) (h2 : eq_4_2 B σ s) :
    σ / 6 * ‖s‖ ^ 3 ≤ f x - cubicModel f x B σ s := by
  unfold eq_4_1 at h1
  unfold eq_4_2 at h2
  rw [cubicModel_eq_add_regModel, Subproblem.regModel_three]
  linarith

/-- **The termination criterion TC.s** (4.7) of [cartis2011adaptiveII]. For
$\kappa_\theta \in \mathbb{R}$, $f : \mathbb{R}^n \to \mathbb{R}$, $x, s \in \mathbb{R}^n$, an
operator $B$ and $\sigma \in \mathbb{R}$, with $g = \nabla f(x)$, the step $s$ satisfies **TC.s**
if
$$\|g + Bs + \sigma\|s\|s\| \le \theta\|g\|, \qquad \theta = \kappa_\theta\min(1, \|s\|).$$

**Reading.** The source writes $\|\nabla_s m(s)\|$ on the left; for symmetric $B$ the gradient
of the cubic model (1.2) is $g + Bs + \sigma\|s\|s$, and in $\mathrm{ARC}_{(\mathrm{S})}$ the $B_k$
are symmetric (`Optimization.IsARCRun.symm`). The source requires
$\kappa_\theta \in (0, 1)$, which `CartisGouldTointPartII.algorithm_4_1` assumes.

This is `Subproblem.RegRelativeGradientTest` with $r = 3$ and tolerance $\theta$
(`CartisGouldTointPartII.tcs_iff_regRelativeGradientTest`). -/
def TCs (κθ : ℝ) (f : 𝔼 → ℝ) (x : 𝔼) (B : 𝔼 →L[ℝ] 𝔼) (σ : ℝ) (s : 𝔼) : Prop :=
  ‖gradient f x + B s + (σ * ‖s‖) • s‖ ≤ κθ * min 1 ‖s‖ * ‖gradient f x‖

/-- TC.s for $(\kappa_\theta, f, x, B, \sigma, s)$ is the relative-gradient test
`Subproblem.RegRelativeGradientTest (gradient f x) B σ 3 θ s` with
$\theta = \kappa_\theta\min(1, \|s\|)$. -/
theorem tcs_iff_regRelativeGradientTest {κθ : ℝ} :
    TCs κθ f x B σ s ↔
      Subproblem.RegRelativeGradientTest (gradient f x) B σ 3 (κθ * min 1 ‖s‖) s := by
  rw [TCs, Subproblem.RegRelativeGradientTest, rpow_three_sub_two]

/-- A step satisfying TC.s passes the relative-gradient test
`Subproblem.RegRelativeGradientTest (gradient f x) B σ 3 θ s` with
$\theta = \kappa_\theta\min(1, \|s\|)$. -/
theorem TCs.regRelativeGradientTest {κθ : ℝ} (h : TCs κθ f x B σ s) :
    Subproblem.RegRelativeGradientTest (gradient f x) B σ 3 (κθ * min 1 ‖s‖) s :=
  tcs_iff_regRelativeGradientTest.1 h

/-- **Remark after (4.6)** of [cartis2011adaptiveII]. Let $f : \mathbb{R}^n \to \mathbb{R}$,
$x \in \mathbb{R}^n$, let $B$ be a symmetric operator on $\mathbb{R}^n$, $\sigma \in \mathbb{R}$
and $\kappa_\theta \ge 0$. A local minimizer $s$ of the cubic model (1.2) satisfies TC.s.

**Generalization.** The source takes $\kappa_\theta \in (0, 1)$.

At a local minimizer the gradient $\nabla_s m(s) = g + Bs + \sigma\|s\|s$ vanishes
(`Subproblem.hasFDerivAt_regModel` and `IsLocalMin.hasFDerivAt_eq_zero`). -/
theorem tcs_of_isLocalMin (hB : (B : 𝔼 →ₗ[ℝ] 𝔼).IsSymmetric) {κθ : ℝ} (hκθ : 0 ≤ κθ)
    (hmin : IsLocalMin (cubicModel f x B σ) s) : TCs κθ f x B σ s := by
  have hmin' : IsLocalMin (Subproblem.regModel (gradient f x) B σ 3) s :=
    hmin.mono fun y hy => by rwa [cubicModel_eq_add_regModel, cubicModel_eq_add_regModel,
      add_le_add_iff_left] at hy
  have h0 := hmin'.hasFDerivAt_eq_zero
    (Subproblem.hasFDerivAt_regModel hB σ (by norm_num : (1 : ℝ) < 3) s)
  have hv : gradient f x + B s + (σ * ‖s‖ ^ ((3 : ℝ) - 2)) • s = 0 := by
    have := congrArg
      (fun L : 𝔼 →L[ℝ] ℝ => L (gradient f x + B s + (σ * ‖s‖ ^ ((3 : ℝ) - 2)) • s)) h0
    simp only [innerSL_apply_apply, zero_apply] at this
    exact inner_self_eq_zero.mp this
  rw [rpow_three_sub_two] at hv
  rw [TCs, hv, norm_zero]
  have : 0 ≤ min 1 ‖s‖ := le_min zero_le_one (norm_nonneg s)
  positivity

/-- A global minimizer of the cubic model (1.2), for symmetric $B$, satisfies TC.s for every
$\kappa_\theta \ge 0$ (the global case of `CartisGouldTointPartII.tcs_of_isLocalMin`). -/
theorem tcs_of_isMinOn (hB : (B : 𝔼 →ₗ[ℝ] 𝔼).IsSymmetric) {κθ : ℝ} (hκθ : 0 ≤ κθ)
    (hmin : IsMinOn (cubicModel f x B σ) Set.univ s) : TCs κθ f x B σ s :=
  tcs_of_isLocalMin hB hκθ (hmin.isLocalMin Filter.univ_mem)

/-- **Algorithm 4.1** ($\mathrm{ARC}_{(\mathrm{S})}$) of [cartis2011adaptiveII]. Let
$f : \mathbb{R}^n \to \mathbb{R}$, let $P$ be the parameters of ARC (`Optimization.ARCParams`)
and $\kappa_\theta \in \mathbb{R}$. Sequences $x_k$, $s_k$, $\sigma_k$, $B_k$ form a **run of
$\mathrm{ARC}_{(\mathrm{S})}$** if $0 < \kappa_\theta < 1$ and they form a run of ARC
(Algorithm 2.1, `Optimization.IsARCRun`) in which Step 1 computes, at every reached iteration $k$,
a step $s_k$ satisfying the Cauchy condition (2.2), (4.1), (4.2) and TC.s.

As in `Optimization.IsARCRun`, the run terminates at the first iteration at which (2.6),
$m_k(s_k) < f(x_k)$, fails. -/
structure algorithm_4_1 (f : 𝔼 → ℝ) (P : ARCParams) (κθ : ℝ) (x s : ℕ → 𝔼) (σ : ℕ → ℝ)
    (B : ℕ → 𝔼 →L[ℝ] 𝔼) : Prop where
  /-- $\kappa_\theta > 0$. -/
  κθ_pos : 0 < κθ
  /-- $\kappa_\theta < 1$. -/
  κθ_lt_one : κθ < 1
  /-- The iterates form an ARC run whose steps satisfy (2.2), (4.1), (4.2) and TC.s. -/
  run : IsARCRun P f (fun k => cauchyCondition f (x k) (B k) (σ k) (s k) ∧
    eq_4_1 f (x k) (B k) (σ k) (s k) ∧ eq_4_2 (B k) (σ k) (s k) ∧
    TCs κθ f (x k) (B k) (σ k) (s k)) x s σ B

/-- **Section 4** of [cartis2011adaptiveII], "(2.2) remains satisfied": every run of
$\mathrm{ARC}_{(\mathrm{S})}$ (Algorithm 4.1) with parameters $P$ and $\kappa_\theta$ is a run of
ARC (Algorithm 2.1) with parameters $P$. -/
theorem algorithm_4_1.toAlgorithm_2_1 {P : ARCParams} {κθ : ℝ} {x s : ℕ → 𝔼} {σ : ℕ → ℝ}
    {B : ℕ → 𝔼 →L[ℝ] 𝔼} (h : algorithm_4_1 f P κθ x s σ B) : algorithm_2_1 f P x s σ B :=
  h.run.mono fun _ hk => hk.1

/-- **Implication (4.8)** of [cartis2011adaptiveII]. Let $B$ be an operator on $\mathbb{R}^n$,
$\sigma \in \mathbb{R}$, $s \in \mathbb{R}^n$ and $\mathcal{L}$ a subspace of $\mathbb{R}^n$. If
(4.3) holds,
$$d^T B d + \sigma\|s\|\,\|d\|^2 \ge 0 \quad \text{for all } d \in \mathcal{L},$$
and $\lambda_{\min}(B|_{\mathcal{L}}) < 0$, then $s \ne 0$.

$\lambda_{\min}(Q^T B Q)$ is `Subproblem.leftmostOn B L`. For $s = 0$, (4.3) says that $B$ is
positive semidefinite on $\mathcal{L}$ (`Subproblem.le_leftmostOn`). -/
theorem eq_4_8 {L : Submodule ℝ 𝔼} (h43 : ∀ d ∈ L, 0 ≤ ⟪d, B d⟫ + σ * ‖s‖ * ‖d‖ ^ 2)
    (hneg : Subproblem.leftmostOn B L < 0) : s ≠ 0 := by
  rintro rfl
  have : (0 : ℝ) ≤ Subproblem.leftmostOn B L :=
    Subproblem.le_leftmostOn le_rfl fun d hd => by simpa using h43 d hd
  linarith

/-- **Section 4** of [cartis2011adaptiveII], paragraph after (4.8). Let
$f : \mathbb{R}^n \to \mathbb{R}$, $x \in \mathbb{R}^n$, let $B$ be a symmetric operator on
$\mathbb{R}^n$, $\sigma > 0$, and let $\mathcal{L}$ be a subspace of $\mathbb{R}^n$ with
$\lambda_{\min}(B|_{\mathcal{L}}) < 0$. If $s \in \mathcal{L}$ minimizes the cubic model $m$ of
(1.2) over $\mathcal{L}$, then $s \ne 0$ and (2.6) holds, $m(s) < f(x)$, even when
$\nabla f(x) = 0$.

$\lambda_{\min}(Q^T B Q)$ is `Subproblem.leftmostOn B L`. The proof combines Lemma 4.1, (4.8)
and (4.4). -/
theorem eq_2_6_of_leftmostOn_neg (hB : (B : 𝔼 →ₗ[ℝ] 𝔼).IsSymmetric) (hσ : 0 < σ)
    {L : Submodule ℝ 𝔼} (hs : s ∈ L) (hmin : IsMinOn (cubicModel f x B σ) L s)
    (hneg : Subproblem.leftmostOn B L < 0) :
    s ≠ 0 ∧ cubicModel f x B σ s < f x := by
  obtain ⟨h1, h2, h3⟩ := lemma_4_1 hB hσ hs hmin
  have hs0 := eq_4_8 h3 hneg
  have hdec := lemma_4_2 hσ.le h1 h2
  have : 0 < σ / 6 * ‖s‖ ^ 3 := by
    have := norm_pos_iff.2 hs0
    positivity
  exact ⟨hs0, by linarith⟩

/-- **Section 4** of [cartis2011adaptiveII], paragraph after (4.8). Let
$f : \mathbb{R}^n \to \mathbb{R}$, $x, s \in \mathbb{R}^n$, let $B$ be an operator on
$\mathbb{R}^n$, $\sigma > 0$, and let $\mathcal{L}$ be a subspace of $\mathbb{R}^n$ with
$s \in \mathcal{L}$ and $\lambda_{\min}(B|_{\mathcal{L}}) \ge 0$. If $\nabla f(x) = 0$ and $s$
satisfies (4.1), then $s = 0$, so that (2.6) fails and $\mathrm{ARC}_{(\mathrm{S})}$ terminates.

$\lambda_{\min}(Q^T B Q)$ is `Subproblem.leftmostOn B L`. -/
theorem eq_4_1_eq_zero_of_gradient_eq_zero (hσ : 0 < σ) {L : Submodule ℝ 𝔼} (hs : s ∈ L)
    (h1 : eq_4_1 f x B σ s) (hL : 0 ≤ Subproblem.leftmostOn B L) (hg : gradient f x = 0) :
    s = 0 := by
  unfold eq_4_1 at h1
  rw [hg, inner_zero_left, zero_add] at h1
  have hc := Subproblem.leftmostOn_mul_norm_sq_le (H := B) hs
  have h0 : 0 ≤ ⟪s, B s⟫ := (mul_nonneg hL (sq_nonneg _)).trans hc
  by_contra hs0
  have := norm_pos_iff.2 hs0
  have : 0 < σ * ‖s‖ ^ 3 := by positivity
  linarith

end CartisGouldTointPartII
