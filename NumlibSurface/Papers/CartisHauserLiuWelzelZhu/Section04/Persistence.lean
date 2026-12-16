/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.MultivariateTaylor.DerivBound
import Numlib.Optimization.Subproblem.MinimizerCurve.Quadratic
import Numlib.Optimization.Subproblem.MinimizerCurve.Univariate
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu.Section01

/-!
# Cartis, Hauser, Liu, Welzel and Zhu, §4.2: Persistent and transient model minimizers

§4.2 of [cartis2026efficient]. For $t : E \to \mathbb{R}$ and an order $p \ge 1$ the regularized
model is $m_{t,\sigma}(s) = t(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$ (`Subproblem.regularized`). A
regularized minimizer is a local minimizer of $m_{t,\sigma}$ for some $\sigma > 0$ (Definition 1); a
minimizer curve follows local minimizers continuously in $\sigma$ (Definition 2); it is persistent
if it survives as $\sigma \to \infty$ and transient otherwise (Definition 3). Theorem 1 shows that
the persistent curves are those that approach $0$, and Theorem 2 that the global minimizers of the
cubically regularized quadratic model are persistent. The section illustrates the definitions with
the AR1 model, the models of Figure 6 for $f(x) = 3x^4 - 10x^3 + 12x^2 - 5x$ at $0$, and an AR2
model with a transient curve. The theory is in `Numlib.Optimization.Subproblem.MinimizerCurve`,
`Numlib.Optimization.Subproblem.MinimizerCurve.Quadratic` and
`Numlib.Optimization.Subproblem.MinimizerCurve.Univariate`.

## Main definitions

* Definition 1, `CartisHauserLiuWelzelZhu.definition_1`: regularized minimizers.
* Definition 2, `CartisHauserLiuWelzelZhu.definition_2` and
  `CartisHauserLiuWelzelZhu.definition_2_maximal`: minimizer curves and maximal minimizer curves.
* Definition 3, `CartisHauserLiuWelzelZhu.definition_3_cPersistent`,
  `CartisHauserLiuWelzelZhu.definition_3_persistent`,
  `CartisHauserLiuWelzelZhu.definition_3_globallyPersistent`,
  `CartisHauserLiuWelzelZhu.definition_3_transient`,
  `CartisHauserLiuWelzelZhu.definition_3_bounded`,
  `CartisHauserLiuWelzelZhu.definition_3_persistentMinimizer` and
  `CartisHauserLiuWelzelZhu.definition_3_transientMinimizer`: persistence and transience.

## Main results

* The remark after Definition 2, `CartisHauserLiuWelzelZhu.definition_2_remark`: points of a
  minimizer curve with $\sigma > 0$ are regularized minimizers, and every regularized minimizer lies
  on a maximal curve; the printed form `CartisHauserLiuWelzelZhu.definition_2_remark_printed` is
  refuted by `CartisHauserLiuWelzelZhu.definition_2_remark_counterexample`.
* Theorem 1, `CartisHauserLiuWelzelZhu.theorem_1`: a maximal minimizer curve of a Taylor expansion
  with $\nabla t(0) \ne 0$ is persistent iff it tends to $0$ iff $\inf_I \|\psi\| = 0$.
* Theorem 2, `CartisHauserLiuWelzelZhu.theorem_2`: for $\sigma > 0$, every global minimizer of the
  cubically regularized quadratic model is a persistent regularized minimizer; the printed form
  `CartisHauserLiuWelzelZhu.theorem_2_printed` is refuted by
  `CartisHauserLiuWelzelZhu.theorem_2_counterexample`, and its reading through minimizer curves
  `CartisHauserLiuWelzelZhu.theorem_2_curve_printed` by
  `CartisHauserLiuWelzelZhu.theorem_2_curve_counterexample`.
* Theorem 2 at $\sigma = 0$, `CartisHauserLiuWelzelZhu.theorem_2_singular_example`: for
  $t(s) = -s_1 + s_1^2/2$ on $\mathbb{R}^2$, a global minimizer $(1, 1)$ of $t = m_0$ lies on no
  minimizer curve that reaches a weight $\sigma > 0$.
* §4.2, `CartisHauserLiuWelzelZhu.ar1_minimizer_curve`: the AR1 model has a single maximal minimizer
  curve, which is globally persistent and unbounded.
* §4.2, `CartisHauserLiuWelzelZhu.figure_6_ar2`: the case $p = 2$ of Figure 6, with its unique
  maximal minimizer curve, which is globally persistent and bounded.
* Footnote 11, `CartisHauserLiuWelzelZhu.footnote_11`: the case $p = 3$ of Figure 6, with its two
  maximal minimizer curves.
* §4.2, `CartisHauserLiuWelzelZhu.ar2_transient_curve`: an AR2 model with a transient maximal
  minimizer curve.

## Proof outline

In one dimension, for $\alpha > 0$ the derivative of the model is $m_\sigma'(\alpha) =
\alpha^p(\sigma - \sigma(\alpha))$ with the stationary weight
$\sigma(\alpha) = -t'(\alpha)/\alpha^p$. The local minimizers of $m_\sigma$ are therefore read off
from the monotonicity of $\sigma(\alpha)$, and minimizer curves are inverses of $\sigma(\alpha)$ on
intervals where it is strictly decreasing
(`CartisHauserLiuWelzelZhu.exists_isMinimizerCurve_of_strictAntiOn`). The examples are reduced to
this description.

## Conventions

* The source fixes $t$ to be a Taylor expansion of degree $p$. The definitions and the remark after
  Definition 2 hold for every $t$; Theorem 1 is stated for the Taylor sum `D.taylorSum p` of
  real-valued data $D$, and Theorem 2 for $t(s) = c + \langle g, s\rangle + \frac12\langle s,
  Hs\rangle$.
* A curve is a function $\psi : \mathbb{R} \to E$ together with its domain $I$; values outside $I$
  are irrelevant.

## Deviations from the source

* **Remark after Definition 2** (correction): the image of a minimizer curve consists of regularized
  minimizers only at weights $\sigma > 0$. See `CartisHauserLiuWelzelZhu.definition_2_remark`.
* **Theorem 2** (correction): false for $\sigma = 0$, not only because Definition 1 asks
  $\sigma > 0$: for a singular positive semidefinite $H$ a global minimizer of $m_0$ need not lie on
  any minimizer curve that reaches a weight $\sigma > 0$, and the proof in Appendix B.2 breaks when
  $\lambda_* = 0$ and $v \ne 0$, where the curve $\sigma_2$ is identically $0$. Stated for
  $\sigma > 0$, together with the globally persistent curve claimed after the theorem. See
  `CartisHauserLiuWelzelZhu.theorem_2`, `CartisHauserLiuWelzelZhu.theorem_2_counterexample` and
  `CartisHauserLiuWelzelZhu.theorem_2_curve_counterexample`.
* **Definitions 2–3** (reading): minimizer curves have nonempty domains, and persistence is a
  property of the domain $I$.
-/

open Set Filter Topology Polynomial
open scoped RealInnerProductSpace Nat

noncomputable section

namespace CartisHauserLiuWelzelZhu

open Subproblem

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Definitions 1–3 -/

/-- **Definition 1** of [cartis2026efficient] (regularized minimizer). Let $t : E \to \mathbb{R}$
and $p \in \mathbb{N}$. A point $s \in E$ is a **regularized minimizer** of $t$ if it is a local
minimizer of $m_{t,\sigma}(s) = t(s) + \frac{\sigma}{p+1}\|s\|^{p+1}$ for some $\sigma > 0$.

This is `Subproblem.IsRegularizedMinimizer`. -/
abbrev definition_1 (t : E → ℝ) (p : ℕ) (s : E) : Prop := IsRegularizedMinimizer t p s

/-- **Definition 2** of [cartis2026efficient] (minimizer curve). Let $t : E \to \mathbb{R}$ and
$p \in \mathbb{N}$. A **minimizer curve** of $t$ is a nonempty interval
$I \subseteq [0, \infty)$ with a function $\psi$ that is continuous on $I$ and such that
$\psi(\sigma)$ is a local minimizer of $m_{t,\sigma}$ for every $\sigma \in I$.

**Reading.** The source does not exclude the empty interval; the domain is required to be
nonempty.

This is `Subproblem.IsMinimizerCurve`; the curve is $\psi : \mathbb{R} \to E$, and its values
outside $I$ are irrelevant. -/
abbrev definition_2 (t : E → ℝ) (p : ℕ) (I : Set ℝ) (ψ : ℝ → E) : Prop :=
  IsMinimizerCurve t p I ψ

/-- **Definition 2** of [cartis2026efficient], maximality. A minimizer curve $(I, \psi)$ of $t$ is
**maximal** if every minimizer curve $(J, \psi')$ with $I \subseteq J$ and $\psi' = \psi$ on $I$
has $J = I$.

This is `Subproblem.IsMaximalMinimizerCurve`. -/
abbrev definition_2_maximal (t : E → ℝ) (p : ℕ) (I : Set ℝ) (ψ : ℝ → E) : Prop :=
  IsMaximalMinimizerCurve t p I ψ

/-- **Definition 3(1)** of [cartis2026efficient]. A curve with domain $I$ is **$c$-persistent** if
$(c, \infty) \subseteq I$.

**Reading.** The source defines persistence for a maximal minimizer curve $\psi : I \to E$; the
property depends only on $I$. The source requires $c \ge 0$; for a minimizer curve
($I \subseteq [0, \infty)$) the inclusion forces $c \ge 0$.

This is `Subproblem.PersistsFrom`. -/
abbrev definition_3_cPersistent (I : Set ℝ) (c : ℝ) : Prop := PersistsFrom I c

/-- **Definition 3(2)** of [cartis2026efficient]. A curve with domain $I$ is **persistent** if it is
$c$-persistent for some $c$, that is, $(c, \infty) \subseteq I$.

This is `Subproblem.IsPersistent`; by `Subproblem.isPersistent_iff` one may take $c \ge 0$. -/
abbrev definition_3_persistent (I : Set ℝ) : Prop := IsPersistent I

/-- **Definition 3(3)** of [cartis2026efficient]. A curve with domain $I$ is **globally persistent**
if it is $0$-persistent: $(0, \infty) \subseteq I$. -/
abbrev definition_3_globallyPersistent (I : Set ℝ) : Prop := PersistsFrom I 0

/-- **Definition 3(4)** of [cartis2026efficient]. A curve with domain $I$ is **transient** if it is
not persistent. -/
abbrev definition_3_transient (I : Set ℝ) : Prop := ¬ IsPersistent I

/-- **Definition 3(5)** of [cartis2026efficient]. A curve $(I, \psi)$ is **bounded** if
$\sup_{\sigma \in I}\|\psi(\sigma)\| < \infty$, that is, if $\psi(I)$ is a bounded set. -/
abbrev definition_3_bounded (I : Set ℝ) (ψ : ℝ → E) : Prop := Bornology.IsBounded (ψ '' I)

/-- **Definition 3** of [cartis2026efficient], last sentence. A point $s$ is a **persistent
regularized minimizer** of $t$ if it is a regularized minimizer of $t$ and $s = \psi(\sigma)$
for a maximal minimizer curve $(I, \psi)$ of $t$ with persistent domain and some $\sigma \in I$.

This is `Subproblem.IsPersistentRegularizedMinimizer`. The source says "lies on a persistent
minimizer curve"; every minimizer curve extends to a maximal one with a larger domain
(`Subproblem.IsMinimizerCurve.exists_isMaximal`), so the two readings agree. -/
abbrev definition_3_persistentMinimizer (t : E → ℝ) (p : ℕ) (s : E) : Prop :=
  IsPersistentRegularizedMinimizer t p s

/-- **Definition 3** of [cartis2026efficient], last sentence. A regularized minimizer of $t$ is
**transient** if it is not persistent.

This is `Subproblem.IsTransientRegularizedMinimizer`. -/
abbrev definition_3_transientMinimizer (t : E → ℝ) (p : ℕ) (s : E) : Prop :=
  IsTransientRegularizedMinimizer t p s

/-! ### Adding a constant -/

/-- Adding a constant $c$ to $t$ adds $c$ to the regularized model. -/
theorem regularized_const_add (c : ℝ) (t : E → ℝ) (p : ℕ) (σ : ℝ) :
    regularized (fun s => c + t s) p σ = fun s => c + regularized t p σ s := by
  funext s
  simp only [regularized_def]
  ring

omit [NormedAddCommGroup E] in
/-- Adding a constant does not change local minimizers. -/
theorem isLocalMin_const_add_iff [TopologicalSpace E] (c : ℝ) (f : E → ℝ) (x : E) :
    IsLocalMin (fun s => c + f s) x ↔ IsLocalMin f x := by
  simp only [IsLocalMin, IsMinFilter, add_le_add_iff_left]

omit [NormedAddCommGroup E] in
/-- Adding a constant does not change global minimizers. -/
theorem isMinOn_const_add_iff (c : ℝ) (f : E → ℝ) (S : Set E) (x : E) :
    IsMinOn (fun s => c + f s) S x ↔ IsMinOn f S x := by
  simp only [isMinOn_iff, add_le_add_iff_left]

/-- The local minimizers of the regularized models of $c + t$ and $t$ agree. -/
theorem isLocalMin_regularized_const_add_iff (c : ℝ) (t : E → ℝ) (p : ℕ) (σ : ℝ) (x : E) :
    IsLocalMin (regularized (fun s => c + t s) p σ) x ↔ IsLocalMin (regularized t p σ) x := by
  rw [regularized_const_add, isLocalMin_const_add_iff]

/-- $(I, \psi)$ is a minimizer curve of $c + t$ iff it is one of $t$. -/
theorem isMinimizerCurve_const_add_iff (c : ℝ) (t : E → ℝ) (p : ℕ) (I : Set ℝ) (ψ : ℝ → E) :
    IsMinimizerCurve (fun s => c + t s) p I ψ ↔ IsMinimizerCurve t p I ψ := by
  constructor
  · intro h
    exact ⟨h.nonempty, h.ordConnected, h.subset_Ici, h.continuousOn, fun σ hσ =>
      (isLocalMin_regularized_const_add_iff c t p σ _).1 (h.isLocalMin σ hσ)⟩
  · intro h
    exact ⟨h.nonempty, h.ordConnected, h.subset_Ici, h.continuousOn, fun σ hσ =>
      (isLocalMin_regularized_const_add_iff c t p σ _).2 (h.isLocalMin σ hσ)⟩

/-- $(I, \psi)$ is a maximal minimizer curve of $c + t$ iff it is one of $t$. -/
theorem isMaximalMinimizerCurve_const_add_iff (c : ℝ) (t : E → ℝ) (p : ℕ) (I : Set ℝ)
    (ψ : ℝ → E) :
    IsMaximalMinimizerCurve (fun s => c + t s) p I ψ ↔ IsMaximalMinimizerCurve t p I ψ := by
  constructor
  · intro h
    exact ⟨(isMinimizerCurve_const_add_iff c t p I ψ).1 h.toIsMinimizerCurve,
      fun J ψ' hJ => h.eq_of_le J ψ' ((isMinimizerCurve_const_add_iff c t p J ψ').2 hJ)⟩
  · intro h
    exact ⟨(isMinimizerCurve_const_add_iff c t p I ψ).2 h.toIsMinimizerCurve,
      fun J ψ' hJ => h.eq_of_le J ψ' ((isMinimizerCurve_const_add_iff c t p J ψ').1 hJ)⟩

/-- The regularized minimizers of $c + t$ and $t$ agree. -/
theorem isRegularizedMinimizer_const_add_iff (c : ℝ) (t : E → ℝ) (p : ℕ) (s : E) :
    IsRegularizedMinimizer (fun s => c + t s) p s ↔ IsRegularizedMinimizer t p s := by
  simp only [IsRegularizedMinimizer, isLocalMin_regularized_const_add_iff]

/-- The persistent regularized minimizers of $c + t$ and $t$ agree. -/
theorem isPersistentRegularizedMinimizer_const_add_iff (c : ℝ) (t : E → ℝ) (p : ℕ) (s : E) :
    IsPersistentRegularizedMinimizer (fun s => c + t s) p s ↔
      IsPersistentRegularizedMinimizer t p s := by
  simp only [IsPersistentRegularizedMinimizer, isRegularizedMinimizer_const_add_iff,
    isMaximalMinimizerCurve_const_add_iff]

/-! ### The remark after Definition 2 -/

variable [InnerProductSpace ℝ E]

/-- **Remark after Definition 2** of [cartis2026efficient], as printed: for every finite-dimensional
real inner product space $E$, all real-valued derivative data $D$ on $E$ and $p \ge 1$, with
$t = T_p$ the Taylor sum of $D$, the image of every minimizer curve $(I, \psi)$ of $t$ consists
of regularized minimizers of $t$.

**Correction.** This is false: see
`CartisHauserLiuWelzelZhu.definition_2_remark_counterexample`. The corrected statement is
`CartisHauserLiuWelzelZhu.definition_2_remark`. -/
def definition_2_remark_printed : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : FormalMultilinearSeries ℝ E ℝ) (p : ℕ) (I : Set ℝ) (ψ : ℝ → E), 1 ≤ p →
    IsMinimizerCurve (D.taylorSum p) p I ψ → ∀ σ ∈ I, IsRegularizedMinimizer (D.taylorSum p) p (ψ σ)

/-- Derivative data on $\mathbb{R}$ whose Taylor sums are a given polynomial $P$: the $n$-th term is
$n!\,P_n$ times the product $(s_1, \dots, s_n) \mapsto s_1 \cdots s_n$. -/
def polynomialData (P : ℝ[X]) : FormalMultilinearSeries ℝ ℝ ℝ :=
  fun n => (P.coeff n * n !) • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ

/-- If $\deg P \le p$, the Taylor sum of order $p$ of `CartisHauserLiuWelzelZhu.polynomialData P` is
$P$. -/
theorem taylorSum_polynomialData {P : ℝ[X]} {p : ℕ} (hP : P.natDegree ≤ p) (s : ℝ) :
    (polynomialData P).taylorSum p s = P.eval s := by
  rw [FormalMultilinearSeries.taylorSum_def, eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (i ! : ℝ) ≠ 0 := by positivity
  simp [polynomialData]
  field_simp

/-- The polynomial $-X + X^2/2$, the witness of
`CartisHauserLiuWelzelZhu.definition_2_remark_counterexample` and
`CartisHauserLiuWelzelZhu.theorem_2_counterexample`. -/
def counterexamplePoly : ℝ[X] := -X + C (1 / 2) * X ^ 2

private theorem natDegree_counterexamplePoly_le : counterexamplePoly.natDegree ≤ 2 := by
  unfold counterexamplePoly; compute_degree

private theorem eval_counterexamplePoly (s : ℝ) : counterexamplePoly.eval s = -s + s ^ 2 / 2 := by
  simp [counterexamplePoly]; ring

/-- The point $1$ is the global minimizer of $-s + s^2/2$. -/
theorem isMinOn_counterexamplePoly : IsMinOn (fun s => counterexamplePoly.eval s) univ 1 := by
  intro s _
  change counterexamplePoly.eval 1 ≤ counterexamplePoly.eval s
  rw [eval_counterexamplePoly, eval_counterexamplePoly]
  nlinarith [sq_nonneg (s - 1)]

/-- The point $1$ is not a regularized minimizer of $-s + s^2/2$ (order $2$). -/
theorem not_isRegularizedMinimizer_counterexamplePoly :
    ¬ IsRegularizedMinimizer (fun s => counterexamplePoly.eval s) 2 1 := by
  rintro ⟨σ, hσ, hmin⟩
  have h := (conditions_of_isLocalMin_regularized_of_pos (by norm_num) hσ.le one_pos hmin).1
  simp [counterexamplePoly] at h
  linarith

/-- **Remark after Definition 2** of [cartis2026efficient], the printed claim fails. For
$t(s) = -s + s^2/2$ on $\mathbb{R}$ and $p = 2$, the constant curve $\psi \equiv 1$ on
$I = \{0\}$ is a minimizer curve, since $1$ minimizes $t = m_{t,0}$. But $1$ is not a
regularized minimizer: $m_{t,\sigma}'(1) = \sigma \ne 0$ for $\sigma > 0$. So
`CartisHauserLiuWelzelZhu.definition_2_remark_printed` is false.

Definition 1 requires $\sigma > 0$, while the domain of a minimizer curve may contain
$\sigma = 0$. The function $t$ is the Taylor sum of `CartisHauserLiuWelzelZhu.polynomialData`. -/
theorem definition_2_remark_counterexample : ¬ definition_2_remark_printed := by
  intro h
  have hD := h ℝ (polynomialData counterexamplePoly) 2 {0} (fun _ => 1) (by norm_num)
  have ht : (polynomialData counterexamplePoly).taylorSum 2 =
      fun s => counterexamplePoly.eval s :=
    funext (taylorSum_polynomialData natDegree_counterexamplePoly_le)
  rw [ht] at hD
  refine not_isRegularizedMinimizer_counterexamplePoly (hD ⟨singleton_nonempty 0,
    ordConnected_singleton, by simp, continuousOn_const, fun σ hσ => ?_⟩ 0 rfl)
  rw [mem_singleton_iff.1 hσ, regularized_zero_weight]
  exact isMinOn_counterexamplePoly.isLocalMin univ_mem

omit [InnerProductSpace ℝ E] in
/-- **Remark after Definition 2** of [cartis2026efficient], corrected. Let $t : E \to \mathbb{R}$
and $p \in \mathbb{N}$.
1. If $(I, \psi)$ is a minimizer curve of $t$ and $\sigma \in I$ with $\sigma > 0$, then
   $\psi(\sigma)$ is a regularized minimizer of $t$.
2. Every regularized minimizer $s$ of $t$ lies on a maximal minimizer curve: there are a maximal
   minimizer curve $(I, \psi)$ and $\sigma \in I$ with $\sigma > 0$ and $\psi(\sigma) = s$.

**Correction.** The source states the first part for every $\sigma \in I$. It fails at
$\sigma = 0$: see `CartisHauserLiuWelzelZhu.definition_2_remark_counterexample`.

The second part uses Zorn's lemma
(`Subproblem.IsRegularizedMinimizer.exists_isMaximalMinimizerCurve`). -/
theorem definition_2_remark {t : E → ℝ} {p : ℕ} :
    (∀ (I : Set ℝ) (ψ : ℝ → E), IsMinimizerCurve t p I ψ → ∀ σ ∈ I, 0 < σ →
      IsRegularizedMinimizer t p (ψ σ)) ∧
    ∀ s, IsRegularizedMinimizer t p s → ∃ (I : Set ℝ) (ψ : ℝ → E) (σ : ℝ), σ ∈ I ∧ 0 < σ ∧
      ψ σ = s ∧ IsMaximalMinimizerCurve t p I ψ :=
  ⟨fun _ _ h _ hσ hσ₀ => h.isRegularizedMinimizer hσ hσ₀,
    fun _ h => h.exists_isMaximalMinimizerCurve⟩

/-! ### Theorem 1 -/

/-- **Theorem 1** of [cartis2026efficient]. Let $E$ be a real inner product space, let $D$ be
real-valued derivative data on $E$, let $p \ge 1$ and let $t = T_p$ be its Taylor sum of order
$p$, with $\nabla t(0) \ne 0$. For every maximal minimizer curve $(I, \psi)$ of $t$ the
following are equivalent:
1. $\psi$ is persistent;
2. $\psi$ is persistent and $\psi(\sigma) \to 0$ as $\sigma \to \infty$;
3. $\inf_{\sigma \in I}\|\psi(\sigma)\| = 0$.

The proof specializes `Subproblem.IsMinimizerCurve.tfae_isPersistent`, which holds for every
minimizer curve, maximal or not, and every $t$ whose gradient is continuous at $0$ and grows at
most like $\|s\|^{p-1}$ (`FormalMultilinearSeries.norm_fderiv_taylorSum_le`). The infimum is
`sInf` of the image of $I$ under $\sigma \mapsto \|\psi(\sigma)\|$. -/
theorem theorem_1 {D : FormalMultilinearSeries ℝ E ℝ} {p : ℕ} (hp : 1 ≤ p)
    (h₀ : fderiv ℝ (D.taylorSum p) 0 ≠ 0) {I : Set ℝ} {ψ : ℝ → E}
    (h : IsMaximalMinimizerCurve (D.taylorSum p) p I ψ) :
    List.TFAE [IsPersistent I, IsPersistent I ∧ Tendsto ψ atTop (𝓝 0),
      sInf ((fun σ => ‖ψ σ‖) '' I) = 0] := by
  obtain ⟨C, hC⟩ := D.norm_fderiv_taylorSum_le hp
  have hD : ContDiff ℝ 1 (D.taylorSum p) := D.contDiff_taylorSum p
  exact h.toIsMinimizerCurve.tfae_isPersistent hp (hD.differentiable one_ne_zero)
    (hD.continuous_fderiv one_ne_zero).continuousAt h₀ hC

/-! ### Theorem 2 -/

section Quadratic

variable [FiniteDimensional ℝ E]

/-- **Theorem 2** of [cartis2026efficient], as printed: for every finite-dimensional real inner
product space $E$, every quadratic $t(s) = c + \langle g, s\rangle + \frac12\langle s,
Hs\rangle$ with $H$ symmetric and $\nabla t(0) = g \ne 0$, and every $\sigma \ge 0$, every
global minimizer of $m_\sigma = t + \frac{\sigma}{3}\|s\|^3$ is a persistent regularized
minimizer of $t$ (order $p = 2$).

**Correction.** This is false at $\sigma = 0$: see
`CartisHauserLiuWelzelZhu.theorem_2_counterexample`. The reading through minimizer curves,
`CartisHauserLiuWelzelZhu.theorem_2_curve_printed`, is false at $\sigma = 0$ as well. The corrected
statement is `CartisHauserLiuWelzelZhu.theorem_2`. -/
def theorem_2_printed : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (c : ℝ) (g : E) (H : E →L[ℝ] E), (H : E →ₗ[ℝ] E).IsSymmetric → g ≠ 0 → ∀ σ : ℝ, 0 ≤ σ →
    ∀ s : E, IsMinOn (regularized (fun s => c + quadModel g H s) 2 σ) univ s →
      IsPersistentRegularizedMinimizer (fun s => c + quadModel g H s) 2 s

/-- **Theorem 2** of [cartis2026efficient], the printed claim fails at $\sigma = 0$. For
$t(s) = -s + s^2/2$ on $\mathbb{R}$ ($c = 0$, $g = -1$, $H = 1$), the point $s_* = 1$ is the
global minimizer of $m_0 = t$, but $m_\sigma'(1) = \sigma \ne 0$ for $\sigma > 0$, so $1$ is not
a regularized minimizer and a fortiori not a persistent one. So
`CartisHauserLiuWelzelZhu.theorem_2_printed` is false.

This refutation only uses that Definition 1 asks $\sigma > 0$. The claim also fails in the reading
through minimizer curves when $H$ is singular and positive semidefinite: see
`CartisHauserLiuWelzelZhu.theorem_2_curve_counterexample`. -/
theorem theorem_2_counterexample : ¬ theorem_2_printed := by
  intro h
  have hH : ((ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun _ _ => rfl
  have ht : (fun s => (0 : ℝ) + quadModel (-1) (ContinuousLinearMap.id ℝ ℝ) s) =
      fun s => counterexamplePoly.eval s := by
    funext s
    simp [quadModel_def, eval_counterexamplePoly]
    ring
  have h1 := h ℝ 0 (-1) _ hH (by norm_num) 0 le_rfl 1
  rw [ht, regularized_zero_weight] at h1
  exact not_isRegularizedMinimizer_counterexamplePoly (h1 isMinOn_counterexamplePoly).1

/-- **Theorem 2** of [cartis2026efficient] and the claim after it. Let $E$ be a finite-dimensional
real inner product space, let $t(s) = c + \langle g, s\rangle + \frac12\langle s, Hs\rangle$
with $H$ symmetric and $g \ne 0$, and let $\sigma > 0$. If $s_*$ is a global minimizer of
$m_\sigma = t + \frac{\sigma}{3}\|s\|^3$, then $s_*$ is a persistent regularized minimizer of
$t$ (order $p = 2$), and there is a globally persistent minimizer curve $(I, \psi)$ of $t$ with
$\sigma \in I$ and $\psi(\sigma) = s_*$.

**Correction.** The source states the theorem for every $\sigma \ge 0$. It fails for
$\sigma = 0$ in two ways. First, Definition 1 asks $\sigma > 0$, so a global minimizer of $m_0$
need not be a regularized minimizer (`CartisHauserLiuWelzelZhu.theorem_2_counterexample`).
Second, when $H$ is singular and positive semidefinite, a global minimizer of $m_0$ need not lie on
any minimizer curve that reaches a weight $\sigma > 0$
(`CartisHauserLiuWelzelZhu.theorem_2_curve_counterexample`). The proof in Appendix B.2 breaks in
this case: there $\lambda_* = \sigma\|s_*\| = 0 = -\lambda_{\min}(H)$ and the component $v$ of
$s_*$ in the null space of $H$ is nonzero, so the weight $\sigma_2(\alpha) =
\lambda_*/\|\alpha v + w\|$ of (51) is identically $0$ and (52) defines no curve.

The constant $c$ does not change minimizers
(`CartisHauserLiuWelzelZhu.isPersistentRegularizedMinimizer_const_add_iff`). The proof
specializes `Subproblem.exists_isMinimizerCurve_of_isMinOn_regularized_quadModel` and
`Subproblem.isPersistentRegularizedMinimizer_of_isMinOn_regularized_quadModel`, which hold for
every order $p \ge 2$. -/
theorem theorem_2 {c : ℝ} {g : E} {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) {s : E}
    (hs : IsMinOn (regularized (fun s => c + quadModel g H s) 2 σ) univ s) :
    IsPersistentRegularizedMinimizer (fun s => c + quadModel g H s) 2 s ∧
      ∃ (I : Set ℝ) (ψ : ℝ → E), IsMinimizerCurve (fun s => c + quadModel g H s) 2 I ψ ∧
        PersistsFrom I 0 ∧ σ ∈ I ∧ ψ σ = s := by
  rw [regularized_const_add, isMinOn_const_add_iff] at hs
  obtain ⟨I, ψ, hψ, hI, hσI, hψσ, -⟩ :=
    exists_isMinimizerCurve_of_isMinOn_regularized_quadModel hH hg le_rfl hσ hs
  exact ⟨(isPersistentRegularizedMinimizer_const_add_iff c _ 2 s).2
      (isPersistentRegularizedMinimizer_of_isMinOn_regularized_quadModel hH hg le_rfl hσ hs),
    I, ψ, (isMinimizerCurve_const_add_iff c _ 2 I ψ).2 hψ, hI, hσI, hψσ⟩

/-- **Theorem 2** of [cartis2026efficient], as printed, in the reading through minimizer curves:
for every finite-dimensional real inner product space $E$, every quadratic
$t(s) = c + \langle g, s\rangle + \frac12\langle s, Hs\rangle$ with $H$ symmetric and $g \ne 0$,
and every $\sigma \ge 0$, every global minimizer $s_*$ of $m_\sigma = t + \frac{\sigma}{3}\|s\|^3$
lies on a persistent minimizer curve through $\sigma$: there is a minimizer curve $(I, \psi)$ of
$t$ (order $p = 2$) with persistent domain, $\sigma \in I$ and $\psi(\sigma) = s_*$.

**Correction.** This is false at $\sigma = 0$ when $H$ is singular and positive semidefinite: see
`CartisHauserLiuWelzelZhu.theorem_2_curve_counterexample`. The corrected statement is
`CartisHauserLiuWelzelZhu.theorem_2`. -/
def theorem_2_curve_printed : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (c : ℝ) (g : E) (H : E →L[ℝ] E), (H : E →ₗ[ℝ] E).IsSymmetric → g ≠ 0 → ∀ σ : ℝ, 0 ≤ σ →
    ∀ s : E, IsMinOn (regularized (fun s => c + quadModel g H s) 2 σ) univ s →
      ∃ (I : Set ℝ) (ψ : ℝ → E), IsMinimizerCurve (fun s => c + quadModel g H s) 2 I ψ ∧
        IsPersistent I ∧ σ ∈ I ∧ ψ σ = s

end Quadratic

/-! ### Theorem 2 at $\sigma = 0$ with a singular Hessian -/

section SingularHessian

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- The gradient $g = (-1, 0) \in \mathbb{R}^2$ of the counterexample
`CartisHauserLiuWelzelZhu.theorem_2_singular_example`. -/
def theorem2Grad : E₂ := -EuclideanSpace.single 0 1

/-- The Hessian $H = \operatorname{diag}(1, 0)$ of the counterexample
`CartisHauserLiuWelzelZhu.theorem_2_singular_example`: $Hs = s_1 e_1$, where $e_1, e_2$ are the
unit vectors of $\mathbb{R}^2$. -/
def theorem2Hessian : E₂ →L[ℝ] E₂ :=
  (innerSL ℝ (EuclideanSpace.single 0 1 : E₂)).smulRight (EuclideanSpace.single 0 1)

/-- The point $s_* = (1, 1) \in \mathbb{R}^2$ of the counterexample
`CartisHauserLiuWelzelZhu.theorem_2_singular_example`. -/
def theorem2Point : E₂ := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

private theorem inner_single_zero_single_one :
    ⟪(EuclideanSpace.single 0 1 : E₂), EuclideanSpace.single 1 1⟫ = 0 := by
  simp [EuclideanSpace.inner_single_left]

private theorem theorem2Hessian_apply (s : E₂) :
    theorem2Hessian s = ⟪(EuclideanSpace.single 0 1 : E₂), s⟫ • EuclideanSpace.single 0 1 := rfl

private theorem theorem2Hessian_isSymmetric : (theorem2Hessian : E₂ →ₗ[ℝ] E₂).IsSymmetric := by
  intro x y
  simp [theorem2Hessian, inner_smul_left, inner_smul_right, real_inner_comm]
  ring

private theorem quadModel_theorem2 (s : E₂) :
    quadModel theorem2Grad theorem2Hessian s =
      -⟪EuclideanSpace.single 0 1, s⟫ + ⟪EuclideanSpace.single 0 1, s⟫ ^ 2 / 2 := by
  simp [quadModel_def, theorem2Grad, theorem2Hessian, inner_smul_right, real_inner_comm s]
  ring

/-- At a local minimizer $s$ of $m_\sigma$ with $\sigma > 0$ for the data
`CartisHauserLiuWelzelZhu.theorem2Grad` and `CartisHauserLiuWelzelZhu.theorem2Hessian`, the second
coordinate of $s$ vanishes: the second coordinate of the stationarity condition
$g + Hs + \sigma\|s\|s = 0$ is $\sigma\|s\|s_2 = 0$. -/
private theorem inner_eq_zero_of_isLocalMin_theorem2 {σ : ℝ} (hσ : 0 < σ) {s : E₂}
    (h : IsLocalMin (regularized (quadModel theorem2Grad theorem2Hessian) 2 σ) s) :
    ⟪s, EuclideanSpace.single 1 1⟫ = 0 := by
  have hd := fderiv_eq_of_isLocalMin_regularized (by norm_num)
    (hasFDerivAt_quadModel theorem2Hessian_isSymmetric s) h
  have h1 : (σ = 0 ∨ s = 0) ∨ ⟪s, EuclideanSpace.single 1 1⟫ = 0 := by
    simpa [theorem2Grad, theorem2Hessian, inner_single_zero_single_one] using
      congrArg (fun L : E₂ →L[ℝ] ℝ => L (EuclideanSpace.single 1 1)) hd
  rcases h1 with (h1 | rfl) | h1
  · exact absurd h1 hσ.ne'
  · exact inner_zero_left _
  · exact h1

/-- A singleton is not persistent. -/
theorem not_isPersistent_singleton (a : ℝ) : ¬ IsPersistent ({a} : Set ℝ) := by
  rintro ⟨c, hc⟩
  have h1 := hc (show max c a + 1 ∈ Ioi c by rw [mem_Ioi]; linarith [le_max_left c a])
  have h2 := hc (show max c a + 2 ∈ Ioi c by rw [mem_Ioi]; linarith [le_max_left c a])
  rw [mem_singleton_iff] at h1 h2
  linarith

/-- **Theorem 2** of [cartis2026efficient] at $\sigma = 0$ with a singular Hessian. Let
$t(s) = \langle g, s\rangle + \frac12\langle s, Hs\rangle = -s_1 + s_1^2/2$ on $\mathbb{R}^2$, with
$g = (-1, 0)$ and $H = \operatorname{diag}(1, 0)$, order $p = 2$, and $s_* = (1, 1)$. Then:
1. $H$ is symmetric, positive semidefinite and singular ($He_2 = 0$), and $g \ne 0$;
2. $s_*$ is a global minimizer of $m_0 = t$;
3. for every $\sigma > 0$, every local minimizer $s$ of $m_\sigma$ has $s_2 = 0$;
4. every minimizer curve $(I, \psi)$ of $t$ with $0 \in I$ and $\psi(0) = s_*$ has $I = \{0\}$;
5. so the maximal minimizer curve of $t$ through $s_*$ at $\sigma = 0$ is the constant curve on
   $\{0\}$, which is not persistent.

Item 3 is the second coordinate $\sigma\|s\|s_2 = 0$ of the stationarity condition
$g + Hs + \sigma\|s\|s = 0$. For item 4, if $\sigma \in I$ with $\sigma > 0$, then
$(0, \sigma] \subseteq I$, the second coordinate of $\psi$ vanishes on $(0, \sigma]$, and by
continuity it vanishes at $0$, while the second coordinate of $s_*$ is $1$. Coordinates are
inner products with the unit vectors `EuclideanSpace.single i 1`, indexed from $0$ in Lean. -/
theorem theorem_2_singular_example :
    (theorem2Hessian : E₂ →ₗ[ℝ] E₂).IsSymmetric ∧
      (∀ s, 0 ≤ ⟪s, theorem2Hessian s⟫) ∧ theorem2Hessian (EuclideanSpace.single 1 1) = 0 ∧
      theorem2Grad ≠ 0 ∧
    IsMinOn (regularized (quadModel theorem2Grad theorem2Hessian) 2 0) univ theorem2Point ∧
    (∀ σ > 0, ∀ s, IsLocalMin (regularized (quadModel theorem2Grad theorem2Hessian) 2 σ) s →
      ⟪s, EuclideanSpace.single 1 1⟫ = 0) ∧
    (∀ (I : Set ℝ) (ψ : ℝ → E₂), IsMinimizerCurve (quadModel theorem2Grad theorem2Hessian) 2 I ψ →
      0 ∈ I → ψ 0 = theorem2Point → I = {0}) ∧
    IsMaximalMinimizerCurve (quadModel theorem2Grad theorem2Hessian) 2 {0}
      (fun _ => theorem2Point) ∧ ¬ IsPersistent ({0} : Set ℝ) := by
  have hmin : IsMinOn (regularized (quadModel theorem2Grad theorem2Hessian) 2 0) univ
      theorem2Point := by
    rw [regularized_zero_weight]
    intro s _
    change quadModel _ _ _ ≤ quadModel _ _ _
    rw [quadModel_theorem2, quadModel_theorem2]
    have : ⟪(EuclideanSpace.single 0 1 : E₂), theorem2Point⟫ = 1 := by
      simp [theorem2Point, inner_add_right, inner_single_zero_single_one]
    rw [this]
    nlinarith [sq_nonneg (⟪(EuclideanSpace.single 0 1 : E₂), s⟫ - 1)]
  have hcurve : ∀ (I : Set ℝ) (ψ : ℝ → E₂),
      IsMinimizerCurve (quadModel theorem2Grad theorem2Hessian) 2 I ψ → 0 ∈ I →
      ψ 0 = theorem2Point → I = {0} := by
    intro I ψ h h0 hψ
    refine Subset.antisymm (fun σ hσ => ?_) (singleton_subset_iff.2 h0)
    by_contra hne
    have hpos : 0 < σ := lt_of_le_of_ne (h.subset_Ici hσ) (Ne.symm hne)
    have hsub : Ioc 0 σ ⊆ I := fun x hx => h.ordConnected.out h0 hσ (Ioc_subset_Icc_self hx)
    have hc : ContinuousWithinAt (fun x => ⟪ψ x, EuclideanSpace.single 1 1⟫) (Ioc 0 σ) 0 :=
      ((h.continuousOn 0 h0).mono hsub).inner continuousWithinAt_const
    have : (𝓝[Ioc 0 σ] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hpos.ne]
      exact left_mem_Icc.2 hpos.le
    have hlim : Tendsto (fun x => ⟪ψ x, EuclideanSpace.single 1 1⟫) (𝓝[Ioc 0 σ] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx =>
        (inner_eq_zero_of_isLocalMin_theorem2 hx.1 (h.isLocalMin x (hsub hx))).symm)
    have h0' := tendsto_nhds_unique hc hlim
    simp only [hψ] at h0'
    simp [theorem2Point, inner_add_left, inner_single_zero_single_one] at h0'
  refine ⟨theorem2Hessian_isSymmetric, fun s => ?_, ?_, ?_, hmin,
    fun σ hσ s h => inner_eq_zero_of_isLocalMin_theorem2 hσ h, hcurve,
    ⟨isMinimizerCurve_singleton le_rfl (hmin.isLocalMin univ_mem),
      fun J ψ' hJ hsub heq => hcurve J ψ' hJ (hsub rfl) (heq rfl)⟩,
    not_isPersistent_singleton 0⟩
  · rw [theorem2Hessian_apply, inner_smul_right, real_inner_comm]
    exact mul_self_nonneg _
  · simp [theorem2Hessian_apply, inner_single_zero_single_one]
  · simp [theorem2Grad]

/-- **Theorem 2** of [cartis2026efficient], the reading through minimizer curves fails at
$\sigma = 0$. For $t(s) = -s_1 + s_1^2/2$ on $\mathbb{R}^2$ ($c = 0$, $g = (-1, 0)$,
$H = \operatorname{diag}(1, 0)$), the point $s_* = (1, 1)$ is a global minimizer of $m_0 = t$, but
every minimizer curve $(I, \psi)$ of $t$ with $0 \in I$ and $\psi(0) = s_*$ has $I = \{0\}$, which
is not persistent (`CartisHauserLiuWelzelZhu.theorem_2_singular_example`). So
`CartisHauserLiuWelzelZhu.theorem_2_curve_printed` is false.

Here $H$ is positive semidefinite and singular. The proof in Appendix B.2 of the source breaks for
these data: $\lambda_* = 0 = -\lambda_{\min}(H)$ and the null-space component $v = (0, 1)$ of
$s_*$ is nonzero, so the weight $\sigma_2(\alpha) = \lambda_*/\|\alpha v + w\|$ of (51) is
identically $0$. -/
theorem theorem_2_curve_counterexample : ¬ theorem_2_curve_printed := by
  intro h
  obtain ⟨-, -, -, hg, hmin, -, hcurve, -, hnot⟩ := theorem_2_singular_example
  have ht : (fun s => (0 : ℝ) + quadModel theorem2Grad theorem2Hessian s) =
      quadModel theorem2Grad theorem2Hessian := funext fun s => zero_add _
  obtain ⟨I, ψ, hψ, hI, h0, hψ0⟩ :=
    h E₂ 0 theorem2Grad theorem2Hessian theorem2Hessian_isSymmetric hg 0 le_rfl theorem2Point
      (by rw [ht]; exact hmin)
  rw [ht] at hψ
  exact hnot (hcurve I ψ hψ h0 hψ0 ▸ hI)

end SingularHessian

/-! ### The AR1 minimizer curve -/

/-- **Section 4.2** of [cartis2026efficient], the AR1 subproblem. Let $a \in \mathbb{R}$ and
$g \in E$ with $g \ne 0$, and let $t(s) = a + \langle g, s\rangle$, with order $p = 1$. Then
$(I, \psi)$ is a maximal minimizer curve of $t$ iff $I = (0, \infty)$ and
$\psi(\sigma) = -\sigma^{-1}g$ on $I$. This curve is maximal, globally persistent and unbounded.

Global persistence, $(0, \infty) \subseteq (0, \infty)$, holds by the form of the domain. In the
source, $t$ is the first-order Taylor expansion with $g = \nabla f(x_k)$. -/
theorem ar1_minimizer_curve (a : ℝ) {g : E} (hg : g ≠ 0) :
    (∀ (I : Set ℝ) (ψ : ℝ → E), IsMaximalMinimizerCurve (fun s => a + ⟪g, s⟫) 1 I ψ ↔
      I = Ioi 0 ∧ EqOn ψ (fun σ => -σ⁻¹ • g) I) ∧
    IsMaximalMinimizerCurve (fun s => a + ⟪g, s⟫) 1 (Ioi 0) (fun σ => -σ⁻¹ • g) ∧
    PersistsFrom (Ioi 0) 0 ∧ ¬ Bornology.IsBounded ((fun σ : ℝ => -σ⁻¹ • g) '' Ioi 0) := by
  refine ⟨fun I ψ => isMaximalMinimizerCurve_affine_iff a hg,
    (isMaximalMinimizerCurve_affine_iff a hg).2 ⟨rfl, fun _ _ => rfl⟩, subset_rfl, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨R, hR⟩
  have hg' : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ ⟨1, mem_Ioi.2 one_pos, rfl⟩)
  have hσ : 0 < ‖g‖ / (R + 1) := by positivity
  have := hR (-(‖g‖ / (R + 1))⁻¹ • g) ⟨‖g‖ / (R + 1), hσ, rfl⟩
  rw [norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg hσ.le, inv_div,
    div_mul_cancel₀ _ hg'.ne'] at this
  linarith

/-! ### Univariate regularized models -/

section Univariate

variable {t : ℝ[X]} {p : ℕ}

/-- For $\alpha > 0$ the univariate regularized model is the polynomial
$t + \frac{\sigma}{p+1} X^{p+1}$ evaluated at $\alpha$. -/
theorem regularized_eval_of_pos (t : ℝ[X]) (p : ℕ) (σ : ℝ) {α : ℝ} (hα : 0 < α) :
    regularized (fun α => t.eval α) p σ α = (t + C (σ / (p + 1)) * X ^ (p + 1)).eval α := by
  simp [regularized_def, Real.norm_of_nonneg hα.le]

/-- The derivative of the polynomial $t + \frac{\sigma}{p+1} X^{p+1}$ is
$t' + \sigma X^p$. -/
theorem eval_derivative_regularizedPoly (t : ℝ[X]) (p : ℕ) (σ α : ℝ) :
    (derivative (t + C (σ / (p + 1)) * X ^ (p + 1))).eval α =
      (derivative t).eval α + σ * α ^ p := by
  have : (p : ℝ) + 1 ≠ 0 := by positivity
  simp [derivative_mul]
  field_simp

/-- For $\alpha > 0$, $t'(\alpha) = -\sigma(\alpha) \alpha^p$ with the stationary weight
$\sigma(\alpha)$. -/
theorem eval_derivative_eq_neg_stationaryWeight_mul (hp : 1 ≤ p) {α : ℝ} (hα : 0 < α) :
    (derivative t).eval α = -stationaryWeight t p α * α ^ p := by
  rw [stationaryWeight_of_pos hp hα]
  have : α ^ p ≠ 0 := (pow_pos hα p).ne'
  field_simp

/-- If the stationary weight exceeds $\sigma(\beta)$ on $(\beta, \beta + \delta)$, then $\beta > 0$
is not a local minimizer of $m_{\sigma(\beta)}$: the model decreases to the right of $\beta$. -/
theorem not_isLocalMin_of_stationaryWeight_lt_right (hp : 1 ≤ p) {β δ : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) (h : ∀ α ∈ Ioo β (β + δ), stationaryWeight t p β < stationaryWeight t p α) :
    ¬ IsLocalMin (regularized (fun α => t.eval α) p (stationaryWeight t p β)) β := by
  intro hmin
  set σ := stationaryWeight t p β
  set P := t + C (σ / (p + 1)) * X ^ (p + 1)
  have hanti : StrictAntiOn (fun x => P.eval x) (Ico β (β + δ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _) P.continuous.continuousOn fun x hx => ?_
    rw [interior_Ico] at hx
    have hx0 : 0 < x := hβ.trans hx.1
    rw [Polynomial.deriv, eval_derivative_regularizedPoly,
      eval_derivative_eq_neg_stationaryWeight_mul hp hx0]
    have := h x hx
    have hxp : 0 < x ^ p := pow_pos hx0 p
    nlinarith
  have hev : ∀ᶠ x in 𝓝[>] β, regularized (fun α => t.eval α) p σ β ≤
      regularized (fun α => t.eval α) p σ x :=
    (show ∀ᶠ x in 𝓝 β, _ from hmin).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx1, hx2⟩ := (hev.and (Ioo_mem_nhdsGT (by linarith : β < β + δ))).exists
  rw [regularized_eval_of_pos _ _ _ hβ, regularized_eval_of_pos _ _ _ (hβ.trans hx2.1)] at hx1
  exact absurd hx1 (not_le.2 (hanti ⟨le_rfl, by linarith⟩ ⟨hx2.1.le, hx2.2⟩ hx2.1))

/-- If the stationary weight is below $\sigma(\beta)$ on $(\beta - \delta, \beta)$ with
$0 < \delta \le \beta$, then $\beta$ is not a local minimizer of $m_{\sigma(\beta)}$: the model
increases to the left of $\beta$. -/
theorem not_isLocalMin_of_stationaryWeight_lt_left (hp : 1 ≤ p) {β δ : ℝ} (hδ : 0 < δ)
    (hδβ : δ ≤ β) (h : ∀ α ∈ Ioo (β - δ) β, stationaryWeight t p α < stationaryWeight t p β) :
    ¬ IsLocalMin (regularized (fun α => t.eval α) p (stationaryWeight t p β)) β := by
  intro hmin
  have hβ : 0 < β := hδ.trans_le hδβ
  set σ := stationaryWeight t p β
  set P := t + C (σ / (p + 1)) * X ^ (p + 1)
  have hmono : StrictMonoOn (fun x => P.eval x) (Ioc (β - δ) β) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) P.continuous.continuousOn fun x hx => ?_
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [Polynomial.deriv, eval_derivative_regularizedPoly,
      eval_derivative_eq_neg_stationaryWeight_mul hp hx0]
    have := h x hx
    have hxp : 0 < x ^ p := pow_pos hx0 p
    nlinarith
  have hev : ∀ᶠ x in 𝓝[<] β, regularized (fun α => t.eval α) p σ β ≤
      regularized (fun α => t.eval α) p σ x :=
    (show ∀ᶠ x in 𝓝 β, _ from hmin).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx1, hx2⟩ := (hev.and (Ioo_mem_nhdsLT (by linarith : β - δ < β))).exists
  have hx0 : 0 < x := by linarith [hx2.1]
  rw [regularized_eval_of_pos _ _ _ hβ, regularized_eval_of_pos _ _ _ hx0] at hx1
  exact absurd hx1 (not_le.2 (hmono ⟨hx2.1, hx2.2.le⟩ ⟨by linarith, le_rfl⟩ hx2.2))

end Univariate

open Pointwise in
/-- **Inverse curves.** Let $J, S \subseteq \mathbb{R}$ be open, $S$ a nonempty interval in
$[0, \infty)$, and let $w$ be strictly decreasing on $J$ and map $J$ onto $S$. If every
$\beta \in J$ is a local minimizer of $m_{f, w(\beta)}$, then the inverse of $w$ is a minimizer
curve of $f$ with domain $S$ and values in $J$. -/
theorem exists_isMinimizerCurve_of_strictAntiOn {f : ℝ → ℝ} {p : ℕ} {w : ℝ → ℝ} {J S : Set ℝ}
    (hJ : IsOpen J) (hS : IsOpen S) (hSne : S.Nonempty) (hSc : S.OrdConnected)
    (hS0 : S ⊆ Ici 0) (hw : StrictAntiOn w J) (hmaps : MapsTo w J S) (hsurj : SurjOn w J S)
    (hmin : ∀ β ∈ J, IsLocalMin (regularized f p (w β)) β) :
    ∃ ψ : ℝ → ℝ, IsMinimizerCurve f p S ψ ∧ MapsTo ψ S J ∧ ∀ σ ∈ S, w (ψ σ) = σ := by
  set g := Function.invFunOn w J
  have hg : ∀ σ ∈ S, g σ ∈ J ∧ w (g σ) = σ := fun σ hσ => Function.invFunOn_pos (hsurj hσ)
  have hganti : StrictAntiOn g S := by
    intro a ha b hb hab
    by_contra hle
    push Not at hle
    have := hw.antitoneOn (hg a ha).1 (hg b hb).1 hle
    rw [(hg a ha).2, (hg b hb).2] at this
    linarith
  have himage : g '' S = J := by
    ext β
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact (hg σ hσ).1
    · intro hβ
      exact ⟨w β, hmaps hβ, hw.injOn (hg _ (hmaps hβ)).1 hβ (hg _ (hmaps hβ)).2⟩
  have hcont : ContinuousOn g S := by
    intro σ hσ
    have hneg : StrictMonoOn (fun x => -g x) S := fun a ha b hb hab =>
      neg_lt_neg (hganti ha hb hab)
    have himg : (fun x => -g x) '' S ∈ 𝓝 (-g σ) := by
      have : (fun x => -g x) '' S = -J := by
        rw [show (fun x => -g x) = (fun x => -x) ∘ g from rfl, image_comp, himage,
          image_neg_eq_neg]
      rw [this]
      exact hJ.neg.mem_nhds (by simpa using (hg σ hσ).1)
    have := (hneg.continuousAt_of_image_mem_nhds (hS.mem_nhds hσ) himg).neg
    exact (this.congr (Eventually.of_forall fun x => neg_neg (g x))).continuousWithinAt
  refine ⟨g, ⟨hSne, hSc, hS0, hcont, fun σ hσ => ?_⟩, fun σ hσ => (hg σ hσ).1,
    fun σ hσ => (hg σ hσ).2⟩
  have := hmin _ (hg σ hσ).1
  rwa [(hg σ hσ).2] at this

/-! ### Taylor expansions of polynomials -/

/-- The iterated derivatives of a polynomial function: $\frac{d^k}{dx^k} P(x) = P^{(k)}(x)$. -/
theorem iteratedDeriv_eval (P : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => P.eval x) = fun x => (derivative^[k] P).eval x := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun x => P.eval x) = fun x => (derivative P).eval x from
      funext fun x => P.deriv, ih, Function.iterate_succ_apply]

/-- The Taylor expansion (1) of order $p$ at $0$ of a polynomial $P$ is its truncation
$\sum_{i=0}^p P_i s^i$. -/
theorem eq_1_eval_zero (P : ℝ[X]) (p : ℕ) (s : ℝ) :
    eq_1 (fun x => P.eval x) p 0 s = ∑ i ∈ Finset.range (p + 1), P.coeff i * s ^ i := by
  rw [eq_1, FormalMultilinearSeries.taylorSum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : (derivative^[i] P).eval 0 = i ! * P.coeff i := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul]
  have : (i ! : ℝ) ≠ 0 := by positivity
  simp only [ftaylorSeries, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_eval,
    h0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  field_simp

/-- The objective $f(x) = 3x^4 - 10x^3 + 12x^2 - 5x$ of Figure 6 of [cartis2026efficient]. -/
def figure6Objective (x : ℝ) : ℝ := 3 * x ^ 4 - 10 * x ^ 3 + 12 * x ^ 2 - 5 * x

private theorem figure6Objective_eq :
    figure6Objective = fun x => (C 3 * X ^ 4 + C (-10) * X ^ 3 + C 12 * X ^ 2 + C (-5) * X :
      ℝ[X]).eval x := by
  funext x; simp [figure6Objective]; ring

/-! ### The example of Figure 6, $p = 3$ -/

/-- The third-order Taylor expansion $t(\alpha) = -5\alpha + 12\alpha^2 - 10\alpha^3$ of
$f(x) = 3x^4 - 10x^3 + 12x^2 - 5x$ at $0$ (Figure 6 of [cartis2026efficient]). -/
def figure6Taylor3 : ℝ[X] := C (-5) * X + C 12 * X ^ 2 + C (-10) * X ^ 3

/-- The left end $\alpha_l = (4 - \sqrt{7/2})/5$ of the gap of Figure 6. -/
def figure6AlphaLeft : ℝ := (4 - √(7 / 2)) / 5

/-- The right end $\alpha_r = (4 + \sqrt{7/2})/5$ of the gap of Figure 6. -/
def figure6AlphaRight : ℝ := (4 + √(7 / 2)) / 5

/-- The weight $c_1 = \frac{176}{25} - \frac{28\sqrt{14}}{25}$ of footnote 11. -/
def figure6C1 : ℝ := 176 / 25 - 28 * √14 / 25

/-- The weight $c_2 = \frac{176}{25} + \frac{28\sqrt{14}}{25}$ of footnote 11. -/
def figure6C2 : ℝ := 176 / 25 + 28 * √14 / 25

/-- The cubic of Figure 6 is the Taylor expansion (1) of order $3$ of $f$ at $0$. -/
theorem eq_1_figure6Objective_three :
    eq_1 figure6Objective 3 0 = fun α => figure6Taylor3.eval α := by
  funext s
  rw [figure6Objective_eq, eq_1_eval_zero]
  simp [Finset.sum_range_succ, coeff_X, coeff_X_pow, figure6Taylor3]

section Figure6

local notation "t₃" => figure6Taylor3
local notation "αl" => figure6AlphaLeft
local notation "αr" => figure6AlphaRight
local notation "c₁" => figure6C1
local notation "c₂" => figure6C2

private theorem sqrt_seven_halves : √(7 / 2) = √14 / 2 := by
  rw [show (7 / 2 : ℝ) = 14 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq (by norm_num)]

private theorem sq_sqrt_fourteen : √14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)

private theorem sqrt_fourteen_bounds : 37 / 10 < √14 ∧ √14 < 15 / 4 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem figure6AlphaLeft_eq : αl = (8 - √14) / 10 := by
  rw [figure6AlphaLeft, sqrt_seven_halves]; ring

private theorem figure6AlphaRight_eq : αr = (8 + √14) / 10 := by
  rw [figure6AlphaRight, sqrt_seven_halves]; ring

/-- $\alpha_l > 0$. -/
theorem figure6AlphaLeft_pos : 0 < αl := by
  rw [figure6AlphaLeft_eq]; linarith [sqrt_fourteen_bounds.2]

/-- $\alpha_l < \alpha_r$. -/
theorem figure6AlphaLeft_lt_alphaRight : αl < αr := by
  rw [figure6AlphaLeft_eq, figure6AlphaRight_eq]; linarith [sqrt_fourteen_bounds.1]

private theorem figure6C1_pos : 0 < c₁ := by
  rw [figure6C1]; nlinarith [sqrt_fourteen_bounds.2]

private theorem figure6C1_lt_C2 : c₁ < c₂ := by
  rw [figure6C1, figure6C2]; linarith [sqrt_fourteen_bounds.1]

/-- The cubic of Figure 6 has degree at most $3$. -/
theorem natDegree_figure6Taylor3 : figure6Taylor3.natDegree ≤ 3 := by
  unfold figure6Taylor3; compute_degree

private theorem eval_derivative_figure6Taylor3 (α : ℝ) :
    (derivative t₃).eval α = -5 + 24 * α - 30 * α ^ 2 := by
  simp [figure6Taylor3, derivative_mul]; ring

/-- $t'(\alpha) = -5 + 24\alpha - 30\alpha^2 < 0$ for every $\alpha$. -/
theorem eval_derivative_figure6Taylor3_neg (α : ℝ) : (derivative t₃).eval α < 0 := by
  rw [eval_derivative_figure6Taylor3]; nlinarith [sq_nonneg (α - 2 / 5)]

/-- For the cubic of Figure 6, $q(\alpha) = \alpha t''(\alpha) - 3t'(\alpha) = 30\alpha^2 -
48\alpha + 15 = 30(\alpha - \alpha_l)(\alpha - \alpha_r)$. -/
theorem eval_persistenceTest_figure6Taylor3 (α : ℝ) :
    (persistenceTest t₃ 3).eval α = 30 * (α - αl) * (α - αr) := by
  rw [figure6AlphaLeft_eq, figure6AlphaRight_eq]
  simp [persistenceTest, figure6Taylor3, derivative_mul]
  ring_nf
  rw [sq_sqrt_fourteen]
  ring

private theorem stationaryWeight_figure6Taylor3 {α : ℝ} (hα : 0 < α) :
    stationaryWeight t₃ 3 α = (30 * α ^ 2 - 24 * α + 5) / α ^ 3 := by
  rw [stationaryWeight_of_pos (by norm_num) hα, eval_derivative_figure6Taylor3]
  ring

/-- The printed value of $c_1$ in footnote 11 is right: the stationary weight of the cubic of Figure
6 at $\alpha_l$ is $c_1 = \frac{176}{25} - \frac{28\sqrt{14}}{25}$. -/
theorem stationaryWeight_figure6AlphaLeft : stationaryWeight t₃ 3 αl = c₁ := by
  have hα := figure6AlphaLeft_pos
  rw [stationaryWeight_figure6Taylor3 hα, div_eq_iff (by positivity), figure6AlphaLeft_eq,
    figure6C1]
  linear_combination (-623 / 6250 + 106 / 3125 * √14 - 7 / 6250 * √14 ^ 2) * sq_sqrt_fourteen

/-- The printed value of $c_2$ in footnote 11 is right: the stationary weight of the cubic of Figure
6 at $\alpha_r$ is $c_2 = \frac{176}{25} + \frac{28\sqrt{14}}{25}$. -/
theorem stationaryWeight_figure6AlphaRight : stationaryWeight t₃ 3 αr = c₂ := by
  have hα := figure6AlphaLeft_pos.trans figure6AlphaLeft_lt_alphaRight
  rw [stationaryWeight_figure6Taylor3 hα, div_eq_iff (by positivity), figure6AlphaRight_eq,
    figure6C2]
  linear_combination (-623 / 6250 - 106 / 3125 * √14 - 7 / 6250 * √14 ^ 2) * sq_sqrt_fourteen

/-- $\alpha_r > 0$. -/
theorem figure6AlphaRight_pos : 0 < αr := figure6AlphaLeft_pos.trans figure6AlphaLeft_lt_alphaRight

private theorem deriv_stationaryWeight_figure6Taylor3 {α : ℝ} (hα : 0 < α) :
    deriv (stationaryWeight t₃ 3) α = -(30 * (α - αl) * (α - αr)) / α ^ 4 := by
  rw [(hasDerivAt_stationaryWeight (by norm_num) hα).deriv,
    eval_persistenceTest_figure6Taylor3]

/-- The stationary weight decreases strictly on $(0, \alpha_l]$. -/
theorem strictAntiOn_stationaryWeight_figure6_left :
    StrictAntiOn (stationaryWeight t₃ 3) (Ioc 0 αl) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    ((continuousOn_stationaryWeight (by norm_num)).mono Ioc_subset_Ioi_self) fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [deriv_stationaryWeight_figure6Taylor3 hx.1]
  have h1 : 0 < (x - αl) * (x - αr) := mul_pos_of_neg_of_neg (by linarith [hx.2])
    (by linarith [hx.2, figure6AlphaLeft_lt_alphaRight])
  have := pow_pos hx.1 4
  apply div_neg_of_neg_of_pos _ this
  nlinarith

/-- The stationary weight increases strictly on $[\alpha_l, \alpha_r]$. -/
theorem strictMonoOn_stationaryWeight_figure6_middle :
    StrictMonoOn (stationaryWeight t₃ 3) (Icc αl αr) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuousOn_stationaryWeight (by norm_num)).mono fun x hx =>
      figure6AlphaLeft_pos.trans_le hx.1) fun x hx => ?_
  rw [interior_Icc] at hx
  have hx0 : 0 < x := figure6AlphaLeft_pos.trans hx.1
  rw [deriv_stationaryWeight_figure6Taylor3 hx0]
  have h1 : (x - αl) * (x - αr) < 0 := mul_neg_of_pos_of_neg (by linarith [hx.1])
    (by linarith [hx.2])
  have := pow_pos hx0 4
  apply div_pos _ this
  nlinarith

/-- The stationary weight decreases strictly on $[\alpha_r, \infty)$. -/
theorem strictAntiOn_stationaryWeight_figure6_right :
    StrictAntiOn (stationaryWeight t₃ 3) (Ici αr) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    ((continuousOn_stationaryWeight (by norm_num)).mono fun x hx =>
      figure6AlphaRight_pos.trans_le hx) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := figure6AlphaRight_pos.trans hx
  rw [deriv_stationaryWeight_figure6Taylor3 hx0]
  have h1 : 0 < (x - αl) * (x - αr) :=
    mul_pos (by linarith [mem_Ioi.1 hx, figure6AlphaLeft_lt_alphaRight]) (sub_pos.2 hx)
  have := pow_pos hx0 4
  apply div_neg_of_neg_of_pos _ this
  nlinarith

/-- The local minimizers of the regularized models of the cubic of Figure 6: for $\sigma \ge 0$,
$\alpha$ is a local minimizer of $m_\sigma$ iff $\alpha \in (0, \alpha_l) \cup (\alpha_r, \infty)$
and $\sigma = \sigma(\alpha)$. -/
theorem isLocalMin_figure6_iff {σ α : ℝ} (hσ : 0 ≤ σ) :
    IsLocalMin (regularized (fun α => figure6Taylor3.eval α) 3 σ) α ↔
      (α ∈ Ioo 0 αl ∨ α ∈ Ioi αr) ∧ σ = stationaryWeight t₃ 3 α := by
  constructor
  · intro hmin
    have hα0 : α ≠ 0 := ne_zero_of_isLocalMin_regularized_eval (by norm_num)
      (eval_derivative_figure6Taylor3_neg 0).ne hmin
    have hpos : 0 < α := by
      have h := (conditions_of_isLocalMin_regularized (by norm_num) hσ hα0 hmin).2.2
      have hneg := eval_derivative_figure6Taylor3_neg α
      by_contra hle
      have hlt : α < 0 := lt_of_le_of_ne (not_lt.1 hle) hα0
      have : -(derivative t₃).eval α / α < 0 := div_neg_of_pos_of_neg (by linarith) hlt
      linarith
    obtain ⟨hσα, -, hq⟩ := conditions_of_isLocalMin_regularized_of_pos (by norm_num) hσ hpos hmin
    rw [← stationaryWeight_of_pos (by norm_num) hpos] at hσα
    refine ⟨?_, hσα⟩
    rw [eval_persistenceTest_figure6Taylor3] at hq
    rcases lt_trichotomy α αl with h | h | h
    · exact Or.inl ⟨hpos, h⟩
    · subst h
      rw [hσα] at hmin
      refine absurd hmin (not_isLocalMin_of_stationaryWeight_lt_right (by norm_num) hpos
        (sub_pos.2 figure6AlphaLeft_lt_alphaRight) fun x hx => ?_)
      exact strictMonoOn_stationaryWeight_figure6_middle ⟨le_rfl, figure6AlphaLeft_lt_alphaRight.le⟩
        ⟨hx.1.le, by linarith [hx.2]⟩ hx.1
    · rcases lt_trichotomy α αr with h' | h' | h'
      · have : 30 * (α - αl) * (α - αr) < 0 := by
          have := mul_neg_of_pos_of_neg (sub_pos.2 h) (sub_neg.2 h')
          linarith
        linarith
      · subst h'
        rw [hσα] at hmin
        refine absurd hmin (not_isLocalMin_of_stationaryWeight_lt_left (by norm_num)
          (sub_pos.2 figure6AlphaLeft_lt_alphaRight) (by linarith [figure6AlphaLeft_pos])
          fun x hx => ?_)
        have hx1 : αl < x := by linarith [hx.1]
        exact strictMonoOn_stationaryWeight_figure6_middle ⟨hx1.le, hx.2.le⟩
          ⟨figure6AlphaLeft_lt_alphaRight.le, le_rfl⟩ hx.2
      · exact Or.inr h'
  · rintro ⟨hα, rfl⟩
    have hpos : 0 < α := by rcases hα with hα | hα
                            · exact hα.1
                            · exact figure6AlphaRight_pos.trans hα
    have hq : 0 < (persistenceTest t₃ 3).eval α := by
      rw [eval_persistenceTest_figure6Taylor3]
      rcases hα with hα | hα
      · have := mul_pos_of_neg_of_neg (sub_neg.2 hα.2)
          (sub_neg.2 (hα.2.trans figure6AlphaLeft_lt_alphaRight))
        linarith
      · have hα' : αr < α := mem_Ioi.1 hα
        have := mul_pos (sub_pos.2 (figure6AlphaLeft_lt_alphaRight.trans hα')) (sub_pos.2 hα')
        linarith
    have := (isStrictLocalMin_regularized_of_pos (by norm_num) hpos
      (eval_derivative_figure6Taylor3_neg α) hq).2
    exact isLocalMinOn_univ_iff.1 this.isLocalMinOn

/-- For the cubic of Figure 6 the stationary weight is positive on $(0, \infty)$. -/
theorem stationaryWeight_figure6_pos {α : ℝ} (hα : 0 < α) : 0 < stationaryWeight t₃ 3 α := by
  rw [stationaryWeight_of_pos (by norm_num) hα]
  exact div_pos (by linarith [eval_derivative_figure6Taylor3_neg α]) (pow_pos hα 3)

/-- The stationary weight maps $(0, \alpha_l)$ onto $(c_1, \infty)$. -/
theorem mapsTo_stationaryWeight_figure6_left :
    MapsTo (stationaryWeight t₃ 3) (Ioo 0 αl) (Ioi c₁) := fun x hx => by
  rw [mem_Ioi, ← stationaryWeight_figure6AlphaLeft]
  exact strictAntiOn_stationaryWeight_figure6_left ⟨hx.1, hx.2.le⟩
    ⟨figure6AlphaLeft_pos, le_rfl⟩ hx.2

private theorem surjOn_stationaryWeight_figure6_left :
    SurjOn (stationaryWeight t₃ 3) (Ioo 0 αl) (Ioi c₁) := by
  intro σ hσ
  have hσ' : c₁ < σ := hσ
  have hev := ((tendsto_stationaryWeight_nhdsGT_zero (t := t₃) (p := 3) (by norm_num)
    (by rw [eval_derivative_figure6Taylor3]; norm_num)).eventually_gt_atTop σ).and
    (Ioo_mem_nhdsGT figure6AlphaLeft_pos)
  obtain ⟨ε, hε, hεI⟩ := hev.exists
  have hcont : ContinuousOn (stationaryWeight t₃ 3) (Icc ε αl) :=
    (continuousOn_stationaryWeight (by norm_num)).mono fun x hx => hεI.1.trans_le hx.1
  obtain ⟨β, hβ, hβσ⟩ := intermediate_value_Icc' hεI.2.le hcont
    ⟨by rw [stationaryWeight_figure6AlphaLeft]; exact hσ'.le, hε.le⟩
  refine ⟨β, ⟨hεI.1.trans_le hβ.1, lt_of_le_of_ne hβ.2 ?_⟩, hβσ⟩
  rintro rfl
  rw [stationaryWeight_figure6AlphaLeft] at hβσ
  exact hσ'.ne hβσ

/-- The stationary weight maps $(\alpha_r, \infty)$ onto $(0, c_2)$. -/
theorem mapsTo_stationaryWeight_figure6_right :
    MapsTo (stationaryWeight t₃ 3) (Ioi αr) (Ioo 0 c₂) := fun x hx => by
  refine ⟨stationaryWeight_figure6_pos (figure6AlphaRight_pos.trans hx), ?_⟩
  rw [← stationaryWeight_figure6AlphaRight]
  exact strictAntiOn_stationaryWeight_figure6_right (mem_Ici.2 le_rfl) (mem_Ici.2 (le_of_lt hx)) hx

private theorem surjOn_stationaryWeight_figure6_right :
    SurjOn (stationaryWeight t₃ 3) (Ioi αr) (Ioo 0 c₂) := by
  intro σ hσ
  have hev := ((tendsto_stationaryWeight_atTop (t := t₃) (p := 3) (by norm_num)
    natDegree_figure6Taylor3).eventually_lt_const hσ.1).and (eventually_gt_atTop αr)
  obtain ⟨A, hA, hAr⟩ := hev.exists
  have hcont : ContinuousOn (stationaryWeight t₃ 3) (Icc αr A) :=
    (continuousOn_stationaryWeight (by norm_num)).mono fun x hx =>
      figure6AlphaRight_pos.trans_le hx.1
  obtain ⟨β, hβ, hβσ⟩ := intermediate_value_Icc' hAr.le hcont
    ⟨hA.le, by rw [stationaryWeight_figure6AlphaRight]; exact hσ.2.le⟩
  refine ⟨β, lt_of_le_of_ne hβ.1 ?_, hβσ⟩
  rintro rfl
  rw [stationaryWeight_figure6AlphaRight] at hβσ
  exact hσ.2.ne' hβσ

/-- Every minimizer curve of the cubic of Figure 6 lies either in $(0, \alpha_l)$, with domain in
$(c_1, \infty)$, or in $(\alpha_r, \infty)$, with domain in $(0, c_2)$; and
$\sigma(\psi(\sigma)) = \sigma$ on the domain. -/
theorem figure6_cases_of_isMinimizerCurve {I : Set ℝ} {ψ : ℝ → ℝ}
    (h : IsMinimizerCurve (fun α => figure6Taylor3.eval α) 3 I ψ) :
    (∀ σ ∈ I, stationaryWeight t₃ 3 (ψ σ) = σ) ∧
      ((I ⊆ Ioi c₁ ∧ MapsTo ψ I (Ioo 0 αl)) ∨ (I ⊆ Ioo 0 c₂ ∧ MapsTo ψ I (Ioi αr))) := by
  have hloc : ∀ σ ∈ I, (ψ σ ∈ Ioo 0 αl ∨ ψ σ ∈ Ioi αr) ∧ σ = stationaryWeight t₃ 3 (ψ σ) :=
    fun σ hσ => (isLocalMin_figure6_iff (h.subset_Ici hσ)).1 (h.isLocalMin σ hσ)
  refine ⟨fun σ hσ => (hloc σ hσ).2.symm, ?_⟩
  have hsub : ψ '' I ⊆ Ioo 0 αl ∪ Ioi αr := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact (hloc σ hσ).1
  have hdisj : Disjoint (Ioo 0 αl) (Ioi αr) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd (hx.2.trans figure6AlphaLeft_lt_alphaRight) (not_lt.2 (le_of_lt hx'))
  rcases (h.ordConnected.isPreconnected.image ψ h.continuousOn).subset_or_subset isOpen_Ioo
    isOpen_Ioi hdisj hsub with h1 | h1
  · refine Or.inl ⟨fun σ hσ => ?_, fun σ hσ => h1 ⟨σ, hσ, rfl⟩⟩
    rw [(hloc σ hσ).2]
    exact mapsTo_stationaryWeight_figure6_left (h1 ⟨σ, hσ, rfl⟩)
  · refine Or.inr ⟨fun σ hσ => ?_, fun σ hσ => h1 ⟨σ, hσ, rfl⟩⟩
    rw [(hloc σ hσ).2]
    exact mapsTo_stationaryWeight_figure6_right (h1 ⟨σ, hσ, rfl⟩)

private theorem injOn_stationaryWeight_figure6_left : InjOn (stationaryWeight t₃ 3) (Ioo 0 αl) :=
  (strictAntiOn_stationaryWeight_figure6_left.mono Ioo_subset_Ioc_self).injOn

private theorem injOn_stationaryWeight_figure6_right : InjOn (stationaryWeight t₃ 3) (Ioi αr) :=
  (strictAntiOn_stationaryWeight_figure6_right.mono Ioi_subset_Ici_self).injOn

/-- The persistent minimizer curve of Figure 6: a minimizer curve with domain $(c_1, \infty)$ and
values in $(0, \alpha_l)$. -/
theorem exists_isMinimizerCurve_figure6_left :
    ∃ ψ : ℝ → ℝ, IsMinimizerCurve (fun α => figure6Taylor3.eval α) 3 (Ioi c₁) ψ ∧
      MapsTo ψ (Ioi c₁) (Ioo 0 αl) ∧ ∀ σ ∈ Ioi c₁, stationaryWeight t₃ 3 (ψ σ) = σ :=
  exists_isMinimizerCurve_of_strictAntiOn isOpen_Ioo isOpen_Ioi nonempty_Ioi ordConnected_Ioi
    (fun _ hx => le_of_lt (figure6C1_pos.trans hx))
    (strictAntiOn_stationaryWeight_figure6_left.mono Ioo_subset_Ioc_self)
    mapsTo_stationaryWeight_figure6_left surjOn_stationaryWeight_figure6_left
    fun _ hβ => (isLocalMin_figure6_iff (stationaryWeight_figure6_pos hβ.1).le).2 ⟨Or.inl hβ, rfl⟩

/-- The transient minimizer curve of Figure 6: a minimizer curve with domain $(0, c_2)$ and
values in $(\alpha_r, \infty)$. -/
theorem exists_isMinimizerCurve_figure6_right :
    ∃ ψ : ℝ → ℝ, IsMinimizerCurve (fun α => figure6Taylor3.eval α) 3 (Ioo 0 c₂) ψ ∧
      MapsTo ψ (Ioo 0 c₂) (Ioi αr) ∧ ∀ σ ∈ Ioo 0 c₂, stationaryWeight t₃ 3 (ψ σ) = σ :=
  exists_isMinimizerCurve_of_strictAntiOn isOpen_Ioi isOpen_Ioo
    (nonempty_Ioo.2 (figure6C1_pos.trans figure6C1_lt_C2)) ordConnected_Ioo
    (fun _ hx => le_of_lt hx.1)
    (strictAntiOn_stationaryWeight_figure6_right.mono Ioi_subset_Ici_self)
    mapsTo_stationaryWeight_figure6_right surjOn_stationaryWeight_figure6_right
    fun _ hβ => (isLocalMin_figure6_iff (stationaryWeight_figure6_pos
      (figure6AlphaRight_pos.trans hβ)).le).2 ⟨Or.inr hβ, rfl⟩

/-- The maximal minimizer curves of the cubic of Figure 6 have domain $(c_1, \infty)$ and values
in $(0, \alpha_l)$, or domain $(0, c_2)$ and values in $(\alpha_r, \infty)$. -/
theorem figure6_cases_of_isMaximalMinimizerCurve {I : Set ℝ} {ψ : ℝ → ℝ}
    (h : IsMaximalMinimizerCurve (fun α => figure6Taylor3.eval α) 3 I ψ) :
    (I = Ioi c₁ ∧ MapsTo ψ I (Ioo 0 αl)) ∨ (I = Ioo 0 c₂ ∧ MapsTo ψ I (Ioi αr)) := by
  obtain ⟨hw, hcases⟩ := figure6_cases_of_isMinimizerCurve h.toIsMinimizerCurve
  rcases hcases with ⟨hI, hmaps⟩ | ⟨hI, hmaps⟩
  · obtain ⟨ψ₁, hψ₁, hm₁, hw₁⟩ := exists_isMinimizerCurve_figure6_left
    refine Or.inl ⟨(h.eq_of_le _ ψ₁ hψ₁ hI fun σ hσ => ?_).symm, hmaps⟩
    exact injOn_stationaryWeight_figure6_left (hm₁ (hI hσ)) (hmaps hσ)
      ((hw₁ σ (hI hσ)).trans (hw σ hσ).symm)
  · obtain ⟨ψ₂, hψ₂, hm₂, hw₂⟩ := exists_isMinimizerCurve_figure6_right
    refine Or.inr ⟨(h.eq_of_le _ ψ₂ hψ₂ hI fun σ hσ => ?_).symm, hmaps⟩
    exact injOn_stationaryWeight_figure6_right (hm₂ (hI hσ)) (hmaps hσ)
      ((hw₂ σ (hI hσ)).trans (hw σ hσ).symm)

private theorem not_ioi_figure6C1_eq_ioo : Ioi c₁ ≠ Ioo 0 c₂ := by
  intro h
  have : c₂ + 1 ∈ Ioi c₁ := by rw [mem_Ioi]; linarith [figure6C1_lt_C2]
  rw [h] at this
  linarith [this.2]

/-- **Footnote 11** of [cartis2026efficient], with the case $p = 3$ of Figure 6. Let
$t(\alpha) = -5\alpha + 12\alpha^2 - 10\alpha^3$, the Taylor expansion of order $3$ of
$f(x) = 3x^4 - 10x^3 + 12x^2 - 5x$ at $0$
(`CartisHauserLiuWelzelZhu.eq_1_figure6Objective_three`), let
$\alpha_{l,r} = (4 \mp \sqrt{7/2})/5$ and $c_{1,2} = \frac{176}{25} \mp \frac{28\sqrt{14}}{25}$.
Then:
1. there is a maximal minimizer curve of $t$ with domain $(c_1, \infty)$ and values in
   $(0, \alpha_l)$;
2. there is a maximal minimizer curve of $t$ with domain $(0, c_2)$ and values in
   $(\alpha_r, \infty)$;
3. every maximal minimizer curve of $t$ is of one of these two kinds, and two maximal minimizer
   curves with the same domain agree on it;
4. the first curve is $c_1$-persistent but not globally persistent, and the second is transient;
5. no minimizer curve of $t$ is globally persistent;
6. for every $\sigma \in (0, c_1]$, every local minimizer of $m_\sigma$ is a transient
   regularized minimizer (§4.2: "as long as $\sigma$ is sufficiently small, any subproblem
   solver will find a transient minimizer").

The $c_1$-persistence in item 4, $(c_1, \infty) \subseteq (c_1, \infty)$, and the transience of
$(0, c_2)$ hold by the form of the domains. The printed values of $c_1$ and $c_2$ are the
stationary weights at $\alpha_l$ and $\alpha_r$
(`CartisHauserLiuWelzelZhu.stationaryWeight_figure6AlphaLeft`). The proof uses $t' < 0$ on
$\mathbb{R}$, so every local minimizer of $m_\sigma$ is positive, and the stationary weight
$(30\alpha^2 - 24\alpha + 5)/\alpha^3$ decreases on $(0, \alpha_l]$, increases on
$[\alpha_l, \alpha_r]$ and decreases on $[\alpha_r, \infty)$; at $\alpha_l$ and $\alpha_r$ the
model has an inflection point, not a minimizer
(`CartisHauserLiuWelzelZhu.isLocalMin_figure6_iff`). -/
theorem footnote_11 :
    (∃ ψ : ℝ → ℝ, IsMaximalMinimizerCurve (fun α => figure6Taylor3.eval α) 3 (Ioi c₁) ψ ∧
      MapsTo ψ (Ioi c₁) (Ioo 0 αl)) ∧
    (∃ ψ : ℝ → ℝ, IsMaximalMinimizerCurve (fun α => figure6Taylor3.eval α) 3 (Ioo 0 c₂) ψ ∧
      MapsTo ψ (Ioo 0 c₂) (Ioi αr)) ∧
    (∀ (I : Set ℝ) (ψ : ℝ → ℝ), IsMaximalMinimizerCurve (fun α => figure6Taylor3.eval α) 3 I ψ →
      (I = Ioi c₁ ∧ MapsTo ψ I (Ioo 0 αl)) ∨ (I = Ioo 0 c₂ ∧ MapsTo ψ I (Ioi αr))) ∧
    (∀ (I : Set ℝ) (ψ χ : ℝ → ℝ),
      IsMaximalMinimizerCurve (fun α => figure6Taylor3.eval α) 3 I ψ →
      IsMaximalMinimizerCurve (fun α => figure6Taylor3.eval α) 3 I χ → EqOn ψ χ I) ∧
    PersistsFrom (Ioi c₁) c₁ ∧ ¬ PersistsFrom (Ioi c₁) 0 ∧ ¬ IsPersistent (Ioo 0 c₂) ∧
    (¬ ∃ (I : Set ℝ) (ψ : ℝ → ℝ), IsMinimizerCurve (fun α => figure6Taylor3.eval α) 3 I ψ ∧
      PersistsFrom I 0) ∧
    ∀ σ ∈ Ioc 0 c₁, ∀ α, IsLocalMin (regularized (fun α => figure6Taylor3.eval α) 3 σ) α →
      IsTransientRegularizedMinimizer (fun α => figure6Taylor3.eval α) 3 α := by
  have hc₂ : 0 < c₂ := figure6C1_pos.trans figure6C1_lt_C2
  have hnotpers : ¬ IsPersistent (Ioo 0 c₂) := by
    rintro ⟨c, hc⟩
    have := (hc (show max c c₂ + 1 ∈ Ioi c by rw [mem_Ioi]; linarith [le_max_left c c₂])).2
    linarith [le_max_right c c₂]
  refine ⟨?_, ?_, fun I ψ h => figure6_cases_of_isMaximalMinimizerCurve h, ?_, subset_rfl, ?_,
    hnotpers, ?_, ?_⟩
  · obtain ⟨ψ₁, hψ₁, hm₁, -⟩ := exists_isMinimizerCurve_figure6_left
    refine ⟨ψ₁, ⟨hψ₁, fun J ψ' hJ hsub heq => ?_⟩, hm₁⟩
    rcases (figure6_cases_of_isMinimizerCurve hJ).2 with ⟨hJ1, -⟩ | ⟨-, hJm⟩
    · exact subset_antisymm hJ1 hsub
    · have h₀ : c₁ + 1 ∈ Ioi c₁ := by rw [mem_Ioi]; linarith
      have h1 := hJm (hsub h₀)
      rw [heq h₀] at h1
      exact absurd ((hm₁ h₀).2.trans figure6AlphaLeft_lt_alphaRight) (not_lt.2 (le_of_lt h1))
  · obtain ⟨ψ₂, hψ₂, hm₂, -⟩ := exists_isMinimizerCurve_figure6_right
    refine ⟨ψ₂, ⟨hψ₂, fun J ψ' hJ hsub heq => ?_⟩, hm₂⟩
    rcases (figure6_cases_of_isMinimizerCurve hJ).2 with ⟨-, hJm⟩ | ⟨hJ2, -⟩
    · have h₀ : c₂ / 2 ∈ Ioo 0 c₂ := ⟨by linarith, by linarith⟩
      have h1 := hJm (hsub h₀)
      rw [heq h₀] at h1
      exact absurd (h1.2.trans figure6AlphaLeft_lt_alphaRight) (not_lt.2 (le_of_lt (hm₂ h₀)))
    · exact subset_antisymm hJ2 hsub
  · intro I ψ χ hψ hχ σ hσ
    have hwψ := (figure6_cases_of_isMinimizerCurve hψ.toIsMinimizerCurve).1 σ hσ
    have hwχ := (figure6_cases_of_isMinimizerCurve hχ.toIsMinimizerCurve).1 σ hσ
    rcases figure6_cases_of_isMaximalMinimizerCurve hψ with ⟨hI, hmψ⟩ | ⟨hI, hmψ⟩ <;>
      rcases figure6_cases_of_isMaximalMinimizerCurve hχ with ⟨hI', hmχ⟩ | ⟨hI', hmχ⟩
    · exact injOn_stationaryWeight_figure6_left (hmψ hσ) (hmχ hσ) (hwψ.trans hwχ.symm)
    · exact absurd (hI.symm.trans hI') not_ioi_figure6C1_eq_ioo
    · exact absurd (hI'.symm.trans hI) not_ioi_figure6C1_eq_ioo
    · exact injOn_stationaryWeight_figure6_right (hmψ hσ) (hmχ hσ) (hwψ.trans hwχ.symm)
  · intro h
    have := h (show c₁ / 2 ∈ Ioi 0 from mem_Ioi.2 (by linarith [figure6C1_pos]))
    rw [mem_Ioi] at this
    linarith [figure6C1_pos]
  · rintro ⟨I, ψ, h, hI⟩
    rcases (figure6_cases_of_isMinimizerCurve h).2 with ⟨hI1, -⟩ | ⟨hI2, -⟩
    · have := hI1 (hI (show c₁ / 2 ∈ Ioi 0 from mem_Ioi.2 (by linarith [figure6C1_pos])))
      rw [mem_Ioi] at this
      linarith [figure6C1_pos]
    · have := hI2 (hI (show c₂ + 1 ∈ Ioi 0 from mem_Ioi.2 (by linarith)))
      linarith [this.2]
  · intro σ hσ α hmin
    refine ⟨⟨σ, hσ.1, hmin⟩, ?_⟩
    rintro ⟨-, I, ψ, hmax, hpers, σ', hσ', rfl⟩
    rcases figure6_cases_of_isMaximalMinimizerCurve hmax with ⟨hI, hm⟩ | ⟨hI, -⟩
    · have hchar := (isLocalMin_figure6_iff hσ.1.le).1 hmin
      have := mapsTo_stationaryWeight_figure6_left (hm hσ')
      rw [← hchar.2, mem_Ioi] at this
      linarith [hσ.2]
    · exact hnotpers (hI ▸ hpers)

end Figure6

/-! ### The example of Figure 6, $p = 2$ -/

/-- The second-order Taylor expansion $t(\alpha) = -5\alpha + 12\alpha^2$ of
$f(x) = 3x^4 - 10x^3 + 12x^2 - 5x$ at $0$ (Figure 6 of [cartis2026efficient]). -/
def figure6Taylor2 : ℝ[X] := C (-5) * X + C 12 * X ^ 2

/-- The quadratic of Figure 6 is the Taylor expansion (1) of order $2$ of $f$ at $0$. -/
theorem eq_1_figure6Objective_two :
    eq_1 figure6Objective 2 0 = fun α => figure6Taylor2.eval α := by
  funext s
  rw [figure6Objective_eq, eq_1_eval_zero]
  simp [Finset.sum_range_succ, coeff_X, coeff_X_pow, figure6Taylor2]

private theorem natDegree_figure6Taylor2 : figure6Taylor2.natDegree ≤ 2 := by
  unfold figure6Taylor2; compute_degree

private theorem eval_figure6Taylor2 (α : ℝ) : figure6Taylor2.eval α = -5 * α + 12 * α ^ 2 := by
  simp [figure6Taylor2]

private theorem eval_derivative_figure6Taylor2 (α : ℝ) :
    (derivative figure6Taylor2).eval α = -5 + 24 * α := by
  simp [figure6Taylor2, derivative_mul]; ring

private theorem eval_persistenceTest_figure6Taylor2 (α : ℝ) :
    (persistenceTest figure6Taylor2 2).eval α = 10 - 24 * α := by
  simp [persistenceTest, figure6Taylor2, derivative_mul]; ring

private theorem derivative_figure6Taylor2 : derivative figure6Taylor2 = C 24 * (X - C (5 / 24)) :=
  Polynomial.funext fun α => by rw [eval_derivative_figure6Taylor2]; simp; ring

private theorem criticalRoots_figure6Taylor2 :
    criticalRoots figure6Taylor2 2 = {5 / 24, 5 / 12} := by
  ext α
  simp only [criticalRoots, eval_derivative_figure6Taylor2, eval_persistenceTest_figure6Taylor2,
    mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- The global minimizer $5/24$ of $t(\alpha) = -5\alpha + 12\alpha^2$. -/
private theorem isMinOn_figure6Taylor2 :
    IsMinOn (fun α => figure6Taylor2.eval α) univ (5 / 24) := by
  intro x _
  change figure6Taylor2.eval (5 / 24) ≤ figure6Taylor2.eval x
  rw [eval_figure6Taylor2, eval_figure6Taylor2]
  nlinarith [sq_nonneg (x - 5 / 24)]

/-- The maximal minimizer curve of the case $p = 2$ of Figure 6:
$\psi(\sigma) = 10/(24 + \sqrt{576 + 20\sigma})$. For $\sigma \ge 0$ it is the positive root of
$\sigma\alpha^2 + 24\alpha - 5$, and $\psi(0) = 5/24$. -/
def figure6Ar2Curve (σ : ℝ) : ℝ := 10 / (24 + √(576 + 20 * σ))

private theorem figure6Ar2Curve_pos (σ : ℝ) : 0 < figure6Ar2Curve σ :=
  div_pos (by norm_num) (by positivity)

private theorem figure6Ar2Curve_le {σ : ℝ} (hσ : 0 ≤ σ) : figure6Ar2Curve σ ≤ 5 / 24 := by
  have : (24 : ℝ) ≤ √(576 + 20 * σ) := Real.le_sqrt_of_sq_le (by linarith)
  rw [figure6Ar2Curve, div_le_iff₀ (by positivity)]
  linarith

private theorem figure6Ar2Curve_eq {σ : ℝ} (hσ : 0 ≤ σ) :
    σ * figure6Ar2Curve σ ^ 2 + 24 * figure6Ar2Curve σ - 5 = 0 := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 576 + 20 * σ by linarith)
  have hr0 := Real.sqrt_nonneg (576 + 20 * σ)
  rw [figure6Ar2Curve]
  generalize √(576 + 20 * σ) = r at hr hr0 ⊢
  have : 24 + r ≠ 0 := by positivity
  field_simp
  linear_combination (-5) * hr

private theorem figure6Ar2Curve_zero : figure6Ar2Curve 0 = 5 / 24 := by
  have : √(576 + 20 * (0 : ℝ)) = 24 := by
    rw [show (576 + 20 * (0 : ℝ)) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [figure6Ar2Curve, this]
  norm_num

/-- For $\sigma \ge 0$, the model of $t(\alpha) = -5\alpha + 12\alpha^2$ with weight $\sigma$ has
exactly one local minimizer, $\psi(\sigma) = 10/(24 + \sqrt{576 + 20\sigma})$. -/
theorem isLocalMin_figure6Taylor2_iff {σ α : ℝ} (hσ : 0 ≤ σ) :
    IsLocalMin (regularized (fun α => figure6Taylor2.eval α) 2 σ) α ↔ α = figure6Ar2Curve σ := by
  constructor
  · intro hmin
    have hα0 : α ≠ 0 := ne_zero_of_isLocalMin_regularized_eval (by norm_num)
      (by rw [eval_derivative_figure6Taylor2]; norm_num) hmin
    have hpos : 0 < α := by
      have h := (conditions_of_isLocalMin_regularized (by norm_num) hσ hα0 hmin).2.2
      rw [eval_derivative_figure6Taylor2] at h
      by_contra hle
      have hlt : α < 0 := lt_of_le_of_ne (not_lt.1 hle) hα0
      have : -(-5 + 24 * α) / α < 0 := div_neg_of_pos_of_neg (by linarith) hlt
      linarith
    have h := (conditions_of_isLocalMin_regularized_of_pos (by norm_num) hσ hpos hmin).1
    rw [eval_derivative_figure6Taylor2, eq_div_iff (by positivity)] at h
    have hφ := figure6Ar2Curve_eq hσ
    have hφ0 := figure6Ar2Curve_pos σ
    have : (α - figure6Ar2Curve σ) * (σ * (α + figure6Ar2Curve σ) + 24) = 0 := by
      linear_combination h - hφ
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · nlinarith [mul_nonneg hσ (add_pos hpos hφ0).le]
  · rintro rfl
    rcases hσ.lt_or_eq with hσ | rfl
    · have hφ := figure6Ar2Curve_eq hσ.le
      have hφ0 := figure6Ar2Curve_pos σ
      have hle := figure6Ar2Curve_le hσ.le
      have hw : stationaryWeight figure6Taylor2 2 (figure6Ar2Curve σ) = σ := by
        rw [stationaryWeight_of_pos (by norm_num) hφ0, eval_derivative_figure6Taylor2,
          div_eq_iff (by positivity)]
        linarith
      have := (isStrictLocalMin_regularized_of_pos (t := figure6Taylor2) (p := 2) (by norm_num)
        hφ0 (by rw [eval_derivative_figure6Taylor2]; nlinarith [pow_pos hφ0 2])
        (by rw [eval_persistenceTest_figure6Taylor2]; linarith)).2
      rw [hw] at this
      exact isLocalMinOn_univ_iff.1 this.isLocalMinOn
    · rw [figure6Ar2Curve_zero, regularized_zero_weight]
      exact isMinOn_figure6Taylor2.isLocalMin univ_mem

/-- For $t(\alpha) = -5\alpha + 12\alpha^2$ and $p = 2$, $\sigma \mapsto 10/(24 + \sqrt{576 +
20\sigma})$ on $[0, \infty)$ is a minimizer curve. -/
private theorem isMinimizerCurve_figure6Ar2Curve :
    IsMinimizerCurve (fun α => figure6Taylor2.eval α) 2 (Ici 0) figure6Ar2Curve where
  nonempty := nonempty_Ici
  ordConnected := ordConnected_Ici
  subset_Ici := subset_rfl
  continuousOn := by
    refine ContinuousOn.div (f := fun _ => (10 : ℝ)) (g := fun σ => 24 + √(576 + 20 * σ))
      continuousOn_const (by fun_prop) fun σ _ => ?_
    positivity
  isLocalMin σ hσ := (isLocalMin_figure6Taylor2_iff hσ).2 rfl

/-- **Section 4.2** of [cartis2026efficient], the case $p = 2$ of Figure 6. Let
$t(\alpha) = -5\alpha + 12\alpha^2$, the Taylor expansion of order $2$ of
$f(x) = 3x^4 - 10x^3 + 12x^2 - 5x$ at $0$
(`CartisHauserLiuWelzelZhu.eq_1_figure6Objective_two`). Then:
1. $\mathcal{R}_+ = \{5/24, 5/12\}$ (the roots of $t' = -5 + 24\alpha$ and of
   $q = \alpha t'' - 2t' = 10 - 24\alpha$), with least element $\bar\alpha = 5/24$, a simple
   root of $t'$;
2. the persistent regularized minimizers of $t$ are exactly the $\alpha \in (0, 5/24)$;
3. $5/24$ is the global minimizer of $t = m_0$ but not a regularized minimizer;
4. the maximal minimizer curve of $t$ is unique: $(I, \psi)$ is a maximal minimizer curve iff
   $I = [0, \infty)$ and $\psi(\sigma) = 10/(24 + \sqrt{576 + 20\sigma})$ on $I$
   (`CartisHauserLiuWelzelZhu.figure6Ar2Curve`); this curve is globally persistent and bounded;
5. there is a minimizer curve of $t$ that is globally persistent and bounded (Corollary 1, since
   $t'(5/24) = 0$).

Item 4 is the claim of the source that the maximal minimizer curve for $p = 2$ is persistent and
bounded. Here $t$ is convex, and for every $\sigma \ge 0$ the model $m_\sigma$ has exactly one local
minimizer, the positive root of $\sigma\alpha^2 + 24\alpha - 5$
(`CartisHauserLiuWelzelZhu.isLocalMin_figure6Taylor2_iff`). Global persistence of $[0, \infty)$
holds by its definition, $(0, \infty) \subseteq [0, \infty)$. -/
theorem figure_6_ar2 :
    criticalRoots figure6Taylor2 2 = {5 / 24, 5 / 12} ∧
    IsLeast (criticalRoots figure6Taylor2 2) (5 / 24) ∧
    (derivative figure6Taylor2).rootMultiplicity (5 / 24) = 1 ∧
    (∀ α, IsPersistentRegularizedMinimizer (fun α => figure6Taylor2.eval α) 2 α ↔
      α ∈ Ioo 0 (5 / 24)) ∧
    IsMinOn (fun α => figure6Taylor2.eval α) univ (5 / 24) ∧
    ¬ IsRegularizedMinimizer (fun α => figure6Taylor2.eval α) 2 (5 / 24) ∧
    (∀ (I : Set ℝ) (ψ : ℝ → ℝ), IsMaximalMinimizerCurve (fun α => figure6Taylor2.eval α) 2 I ψ ↔
      I = Ici 0 ∧ EqOn ψ figure6Ar2Curve I) ∧
    PersistsFrom (Ici 0) 0 ∧ Bornology.IsBounded (figure6Ar2Curve '' Ici 0) ∧
    ∃ (I : Set ℝ) (ψ : ℝ → ℝ), IsMinimizerCurve (fun α => figure6Taylor2.eval α) 2 I ψ ∧
      PersistsFrom I 0 ∧ Bornology.IsBounded (ψ '' I) := by
  have hR := criticalRoots_figure6Taylor2
  have hleast : IsLeast (criticalRoots figure6Taylor2 2) (5 / 24) := by
    rw [hR]
    refine ⟨by simp, ?_⟩
    rintro x (rfl | rfl) <;> norm_num
  have hmult : (derivative figure6Taylor2).rootMultiplicity (5 / 24) = 1 := by
    rw [derivative_figure6Taylor2, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 (by norm_num))
      (X_sub_C_ne_zero _)), rootMultiplicity_C, rootMultiplicity_X_sub_C_self]
  have hodd : Odd ((derivative figure6Taylor2).rootMultiplicity (5 / 24)) ∨
      Odd ((persistenceTest figure6Taylor2 2).rootMultiplicity (5 / 24)) :=
    Or.inl (by rw [hmult]; exact odd_one)
  have h₀ : (derivative figure6Taylor2).eval 0 < 0 := by
    rw [eval_derivative_figure6Taylor2]; norm_num
  have hnot : ¬ IsRegularizedMinimizer (fun α => figure6Taylor2.eval α) 2 (5 / 24) := by
    rintro ⟨σ, hσ, hmin⟩
    have h := (conditions_of_isLocalMin_regularized_of_pos (by norm_num) hσ.le (by norm_num)
      hmin).1
    rw [eval_derivative_figure6Taylor2] at h
    norm_num at h
    linarith
  have hmaxiff : ∀ (I : Set ℝ) (ψ : ℝ → ℝ),
      IsMaximalMinimizerCurve (fun α => figure6Taylor2.eval α) 2 I ψ ↔
        I = Ici 0 ∧ EqOn ψ figure6Ar2Curve I := by
    intro I ψ
    constructor
    · intro h
      have heq : EqOn ψ figure6Ar2Curve I := fun σ hσ =>
        (isLocalMin_figure6Taylor2_iff (h.subset_Ici hσ)).1 (h.isLocalMin σ hσ)
      exact ⟨(h.eq_of_le _ _ isMinimizerCurve_figure6Ar2Curve h.subset_Ici heq.symm).symm, heq⟩
    · rintro ⟨rfl, heq⟩
      exact ⟨isMinimizerCurve_figure6Ar2Curve.congr heq,
        fun J ψ' hJ hsub _ => subset_antisymm hJ.subset_Ici hsub⟩
  have hbdd : Bornology.IsBounded (figure6Ar2Curve '' Ici 0) :=
    (Metric.isBounded_Icc (0 : ℝ) (5 / 24)).subset (image_subset_iff.2 fun σ hσ =>
      ⟨(figure6Ar2Curve_pos σ).le, figure6Ar2Curve_le hσ⟩)
  refine ⟨hR, hleast, hmult, fun α => ⟨fun h => ?_, fun h => ?_⟩, isMinOn_figure6Taylor2, hnot,
    hmaxiff, Ioi_subset_Ici_self, hbdd,
    (exists_bounded_globallyPersistent_iff (by norm_num) natDegree_figure6Taylor2 h₀ hleast
      hodd).2 (by rw [eval_derivative_figure6Taylor2]; norm_num)⟩
  · obtain ⟨hα, hle⟩ := le_of_isPersistentRegularizedMinimizer (by norm_num)
      natDegree_figure6Taylor2 h₀ hleast hodd h
    refine ⟨hα, lt_of_le_of_ne hle ?_⟩
    rintro rfl
    exact hnot h.1
  · refine isPersistentRegularizedMinimizer_of_lt_criticalRoots (by norm_num)
      h₀ h.1 fun r hr => ?_
    rw [hR] at hr
    rcases hr with rfl | rfl
    · exact h.2
    · exact h.2.trans (by norm_num)

/-! ### A transient minimizer curve of an AR2 model -/

/-- Reflection: the local minimizers of the regularized model of $\alpha \mapsto f(-\alpha)$ are the
negatives of those of $f$. -/
theorem isLocalMin_regularized_comp_neg_iff (f : ℝ → ℝ) (p : ℕ) (σ α : ℝ) :
    IsLocalMin (regularized (fun x => f (-x)) p σ) α ↔ IsLocalMin (regularized f p σ) (-α) := by
  have h : regularized (fun x => f (-x)) p σ = regularized f p σ ∘ fun x => -x := by
    funext x
    simp [regularized_def, norm_neg]
  rw [h]
  constructor
  · intro hmin
    have := (show IsLocalMin (regularized f p σ ∘ fun x => -x) (-(-α)) by
      rwa [neg_neg]).comp_continuous (g := fun x : ℝ => -x) (b := -α) continuous_neg.continuousAt
    simpa [Function.comp_def] using this
  · intro hmin
    exact hmin.comp_continuous continuous_neg.continuousAt

/-- The polynomial $t(\alpha) = -\alpha - \alpha^2/2$ of the AR2 example with a transient curve. -/
def ar2TransientPoly : ℝ[X] := -X - C (1 / 2) * X ^ 2

/-- The reflected polynomial $\tilde t(\beta) = t(-\beta) = \beta - \beta^2/2$. -/
def ar2TransientPolyReflected : ℝ[X] := X - C (1 / 2) * X ^ 2

section AR2

local notation "u" => ar2TransientPolyReflected

private theorem ar2TransientPoly_eval_eq (α : ℝ) :
    ar2TransientPoly.eval α = ar2TransientPolyReflected.eval (-α) := by
  simp [ar2TransientPoly, ar2TransientPolyReflected]

private theorem eval_derivative_ar2TransientPoly (α : ℝ) :
    (derivative ar2TransientPoly).eval α = -1 - α := by
  simp [ar2TransientPoly, derivative_mul]; ring

private theorem eval_persistenceTest_ar2TransientPoly (α : ℝ) :
    (persistenceTest ar2TransientPoly 2).eval α = α + 2 := by
  simp [persistenceTest, ar2TransientPoly, derivative_mul]; ring

private theorem eval_derivative_ar2Reflected (β : ℝ) : (derivative u).eval β = 1 - β := by
  simp [ar2TransientPolyReflected, derivative_mul]; ring

private theorem eval_persistenceTest_ar2Reflected (β : ℝ) :
    (persistenceTest u 2).eval β = β - 2 := by
  simp [persistenceTest, ar2TransientPolyReflected, derivative_mul]; ring

private theorem stationaryWeight_ar2Reflected {β : ℝ} (hβ : 0 < β) :
    stationaryWeight u 2 β = (β - 1) / β ^ 2 := by
  rw [stationaryWeight_of_pos (by norm_num) hβ, eval_derivative_ar2Reflected]; ring

private theorem strictMonoOn_stationaryWeight_ar2Reflected :
    StrictMonoOn (stationaryWeight u 2) (Ioc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    ((continuousOn_stationaryWeight (by norm_num)).mono Ioc_subset_Ioi_self) fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_stationaryWeight (by norm_num) hx.1).deriv,
    eval_persistenceTest_ar2Reflected]
  exact div_pos (by linarith [hx.2]) (pow_pos hx.1 _)

private theorem strictAntiOn_stationaryWeight_ar2Reflected :
    StrictAntiOn (stationaryWeight u 2) (Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    ((continuousOn_stationaryWeight (by norm_num)).mono fun x hx =>
      (show (0 : ℝ) < 2 by norm_num).trans_le hx) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx0 : (0 : ℝ) < x := (show (0 : ℝ) < 2 by norm_num).trans hx
  rw [(hasDerivAt_stationaryWeight (by norm_num) hx0).deriv, eval_persistenceTest_ar2Reflected]
  exact div_neg_of_neg_of_pos (by linarith [mem_Ioi.1 hx]) (pow_pos hx0 _)

/-- For $\beta > 0$ and $\sigma \ge 0$, $\beta$ is a local minimizer of the model of
$\tilde t(\beta) = \beta - \beta^2/2$ iff $\beta > 2$ and $\sigma = (\beta - 1)/\beta^2$. -/
theorem isLocalMin_ar2Reflected_iff {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) :
    IsLocalMin (regularized (fun β => ar2TransientPolyReflected.eval β) 2 σ) β ↔
      2 < β ∧ σ = stationaryWeight u 2 β := by
  constructor
  · intro hmin
    obtain ⟨hσβ, -, hq⟩ := conditions_of_isLocalMin_regularized_of_pos (by norm_num) hσ hβ hmin
    rw [← stationaryWeight_of_pos (by norm_num) hβ] at hσβ
    refine ⟨?_, hσβ⟩
    rw [eval_persistenceTest_ar2Reflected] at hq
    rcases (show (2 : ℝ) ≤ β by linarith).lt_or_eq with h | h
    · exact h
    · subst h
      rw [hσβ] at hmin
      refine absurd hmin (not_isLocalMin_of_stationaryWeight_lt_left (by norm_num)
        (show (0 : ℝ) < 1 by norm_num) (by norm_num) fun x hx => ?_)
      have hx0 : 0 < x := by linarith [hx.1]
      exact strictMonoOn_stationaryWeight_ar2Reflected ⟨hx0, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2
  · rintro ⟨h2, rfl⟩
    have := (isStrictLocalMin_regularized_of_pos (t := u) (p := 2) (by norm_num) hβ
      (by rw [eval_derivative_ar2Reflected]; linarith)
      (by rw [eval_persistenceTest_ar2Reflected]; linarith)).2
    exact isLocalMinOn_univ_iff.1 this.isLocalMinOn

/-- For $\beta > 0$ and $\sigma \ge 0$, $\beta$ is a local minimizer of the model of
$\tilde t(\beta) = \beta - \beta^2/2$ iff $0 < \sigma < 1/4$ and
$\beta = (1 + \sqrt{1 - 4\sigma})/(2\sigma)$. -/
theorem isLocalMin_ar2Reflected_iff' {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) :
    IsLocalMin (regularized (fun β => ar2TransientPolyReflected.eval β) 2 σ) β ↔
      σ ∈ Ioo 0 (1 / 4) ∧ β = (1 + √(1 - 4 * σ)) / (2 * σ) := by
  rw [isLocalMin_ar2Reflected_iff hσ hβ, stationaryWeight_ar2Reflected hβ]
  constructor
  · rintro ⟨h2, rfl⟩
    have hβ2 : 0 < β ^ 2 := by positivity
    have hσ0 : 0 < (β - 1) / β ^ 2 := div_pos (by linarith) hβ2
    refine ⟨⟨hσ0, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ hβ2]; nlinarith [sq_nonneg (β - 2)]
    · have hsq : √(1 - 4 * ((β - 1) / β ^ 2)) = (β - 2) / β := by
        rw [show 1 - 4 * ((β - 1) / β ^ 2) = ((β - 2) / β) ^ 2 by field_simp; ring]
        exact Real.sqrt_sq (div_nonneg (by linarith) hβ.le)
      rw [hsq]
      have hb1 : β - 1 ≠ 0 := by linarith
      field_simp
      ring
  · rintro ⟨⟨hσ0, hσ1⟩, rfl⟩
    set r := √(1 - 4 * σ)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = 1 - 4 * σ := Real.sq_sqrt (by linarith)
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]; nlinarith
    · field_simp
      nlinarith

/-- For $\sigma \ge 0$ and $\alpha < 0$, $\alpha$ is a local minimizer of the model of
$t(\alpha) = -\alpha - \alpha^2/2$ iff $0 < \sigma < 1/4$ and
$\alpha = -(1 + \sqrt{1 - 4\sigma})/(2\sigma)$. -/
theorem isLocalMin_ar2TransientPoly_neg_iff {σ α : ℝ} (hσ : 0 ≤ σ) (hα : α < 0) :
    IsLocalMin (regularized (fun α => ar2TransientPoly.eval α) 2 σ) α ↔
      σ ∈ Ioo 0 (1 / 4) ∧ α = -(1 + √(1 - 4 * σ)) / (2 * σ) := by
  have h : (fun x => ar2TransientPoly.eval x) = fun x => ar2TransientPolyReflected.eval (-x) :=
    funext ar2TransientPoly_eval_eq
  rw [h, isLocalMin_regularized_comp_neg_iff (fun β => ar2TransientPolyReflected.eval β),
    isLocalMin_ar2Reflected_iff' hσ (neg_pos.2 hα),
    neg_div, neg_eq_iff_eq_neg]

/-- The model of $t(\alpha) = -\alpha - \alpha^2/2$ with weight $0$, that is $t$ itself, has no
local minimizer. -/
theorem not_isLocalMin_ar2TransientPoly (α : ℝ) :
    ¬ IsLocalMin (regularized (fun α => ar2TransientPoly.eval α) 2 0) α := by
  intro hmin
  have hα0 : α ≠ 0 := ne_zero_of_isLocalMin_regularized_eval (by norm_num)
    (by rw [eval_derivative_ar2TransientPoly]; norm_num) hmin
  rcases hα0.lt_or_gt with hα | hα
  · exact (lt_irrefl _ ((isLocalMin_ar2TransientPoly_neg_iff le_rfl hα).1 hmin).1.1)
  · have h := (conditions_of_isLocalMin_regularized_of_pos (by norm_num) le_rfl hα hmin).1
    rw [eval_derivative_ar2TransientPoly] at h
    have : 0 < -(-1 - α) / α ^ 2 := div_pos (by linarith) (by positivity)
    linarith

/-- A bounded open interval is not persistent. -/
theorem not_isPersistent_Ioo (a b : ℝ) : ¬ IsPersistent (Ioo a b) := by
  rintro ⟨c, hc⟩
  have := (hc (show max c b + 1 ∈ Ioi c by rw [mem_Ioi]; linarith [le_max_left c b])).2
  linarith [le_max_right c b]

/-- **Section 4.2** of [cartis2026efficient]: "in the AR2 subproblem, there can be more than one
maximal minimizer curve, and some of these curves can indeed be transient". Let
$t(\alpha) = -\alpha - \alpha^2/2$ on $\mathbb{R}$, with order $p = 2$. Then:
1. $\sigma \mapsto -(1 + \sqrt{1 - 4\sigma})/(2\sigma)$ on $(0, 1/4)$ is a maximal minimizer
   curve of $t$, and it is transient;
2. $\sigma \mapsto (1 + \sqrt{1 + 4\sigma})/(2\sigma)$ on $(0, \infty)$ is a maximal minimizer
   curve of $t$, and it is globally persistent;
3. for $\sigma \ge 0$ and $\alpha < 0$, $\alpha$ is a local minimizer of $m_\sigma$ iff
   $0 < \sigma < 1/4$ and $\alpha = -(1 + \sqrt{1 - 4\sigma})/(2\sigma)$.

The transience in item 1 and the global persistence in item 2 hold by the form of the domains,
$(0, 1/4)$ and $(0, \infty)$. The source gives no example; this one is chosen here. -/
theorem ar2_transient_curve :
    IsMaximalMinimizerCurve (fun α => ar2TransientPoly.eval α) 2 (Ioo 0 (1 / 4))
      (fun σ => -(1 + √(1 - 4 * σ)) / (2 * σ)) ∧ ¬ IsPersistent (Ioo (0 : ℝ) (1 / 4)) ∧
    IsMaximalMinimizerCurve (fun α => ar2TransientPoly.eval α) 2 (Ioi 0)
      (fun σ => (1 + √(1 + 4 * σ)) / (2 * σ)) ∧ PersistsFrom (Ioi 0) 0 ∧
    ∀ σ, 0 ≤ σ → ∀ α < 0,
      (IsLocalMin (regularized (fun α => ar2TransientPoly.eval α) 2 σ) α ↔
        σ ∈ Ioo 0 (1 / 4) ∧ α = -(1 + √(1 - 4 * σ)) / (2 * σ)) := by
  set ψm : ℝ → ℝ := fun σ => -(1 + √(1 - 4 * σ)) / (2 * σ)
  set ψp : ℝ → ℝ := fun σ => (1 + √(1 + 4 * σ)) / (2 * σ)
  have hψm_neg : ∀ σ ∈ Ioo (0 : ℝ) (1 / 4), ψm σ < 0 := fun σ hσ =>
    div_neg_of_neg_of_pos (by linarith [Real.sqrt_nonneg (1 - 4 * σ)]) (by linarith [hσ.1])
  have hcurve_m : IsMinimizerCurve (fun α => ar2TransientPoly.eval α) 2 (Ioo 0 (1 / 4)) ψm := by
    refine ⟨nonempty_Ioo.2 (by norm_num), ordConnected_Ioo, fun σ hσ => mem_Ici.2 (le_of_lt hσ.1),
      ?_,
      fun σ hσ => (isLocalMin_ar2TransientPoly_neg_iff hσ.1.le (hψm_neg σ hσ)).2 ⟨hσ, rfl⟩⟩
    refine ContinuousOn.div (f := fun σ => -(1 + √(1 - 4 * σ))) (g := fun σ => 2 * σ)
      (by fun_prop) (by fun_prop) fun σ hσ => ?_
    exact (mul_pos two_pos hσ.1).ne'
  have hcurve_p : IsMinimizerCurve (fun α => ar2TransientPoly.eval α) 2 (Ioi 0) ψp := by
    refine ⟨nonempty_Ioi, ordConnected_Ioi, fun σ hσ => mem_Ici.2 (le_of_lt hσ), ?_,
      fun σ hσ => ?_⟩
    · refine ContinuousOn.div (f := fun σ => 1 + √(1 + 4 * σ)) (g := fun σ => 2 * σ)
        (by fun_prop) (by fun_prop) fun σ hσ => ?_
      exact (mul_pos two_pos hσ).ne'
    · have hσ0 : 0 < σ := hσ
      set r := √(1 + 4 * σ)
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have hr2 : r ^ 2 = 1 + 4 * σ := Real.sq_sqrt (by linarith)
      have hpos : 0 < ψp σ := div_pos (by linarith) (by linarith)
      have hw : stationaryWeight ar2TransientPoly 2 (ψp σ) = σ := by
        rw [stationaryWeight_of_pos (by norm_num) hpos, eval_derivative_ar2TransientPoly,
          div_eq_iff (by positivity)]
        simp only [ψp]
        field_simp
        nlinarith
      have := (isStrictLocalMin_regularized_of_pos (t := ar2TransientPoly) (p := 2) (by norm_num)
        hpos (by rw [eval_derivative_ar2TransientPoly]; linarith)
        (by rw [eval_persistenceTest_ar2TransientPoly]; linarith)).2
      rw [hw] at this
      exact isLocalMinOn_univ_iff.1 this.isLocalMinOn
  refine ⟨⟨hcurve_m, fun J ψ' hJ hsub heq => ?_⟩, not_isPersistent_Ioo _ _,
    ⟨hcurve_p, fun J ψ' hJ hsub heq => ?_⟩, subset_rfl,
    fun σ hσ α hα => isLocalMin_ar2TransientPoly_neg_iff hσ hα⟩
  · refine subset_antisymm (fun σ hσ => ?_) hsub
    have hσ0 : 0 < σ := by
      rcases (mem_Ici.1 (hJ.subset_Ici hσ)).lt_or_eq with h | h
      · exact h
      · subst h
        exact absurd (hJ.isLocalMin _ hσ) (not_isLocalMin_ar2TransientPoly _)
    refine ⟨hσ0, lt_of_not_ge fun hσ1 => ?_⟩
    have h18 : (1 / 8 : ℝ) ∈ J := hsub ⟨by norm_num, by norm_num⟩
    have h14 : (1 / 4 : ℝ) ∈ J := hJ.ordConnected.out h18 hσ ⟨by norm_num, hσ1⟩
    have hle : ψ' (1 / 4) ≤ 0 := by
      have hc : Tendsto ψ' (𝓝[<] (1 / 4)) (𝓝 (ψ' (1 / 4))) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT (show (0 : ℝ) < 1 / 4 by norm_num)]
        exact (hJ.continuousOn _ h14).mono hsub
      refine le_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
      rw [heq hx]
      exact (hψm_neg x hx).le
    have hmin := hJ.isLocalMin _ h14
    have hne : ψ' (1 / 4) ≠ 0 := ne_zero_of_isLocalMin_regularized_eval (by norm_num)
      (by rw [eval_derivative_ar2TransientPoly]; norm_num) hmin
    have := ((isLocalMin_ar2TransientPoly_neg_iff (by norm_num)
      (lt_of_le_of_ne hle hne)).1 hmin).1.2
    exact lt_irrefl _ this
  · refine subset_antisymm (fun σ hσ => ?_) hsub
    rcases (mem_Ici.1 (hJ.subset_Ici hσ)).lt_or_eq with h | h
    · exact h
    · subst h
      exact absurd (hJ.isLocalMin _ hσ) (not_isLocalMin_ar2TransientPoly _)

end AR2

end CartisHauserLiuWelzelZhu
