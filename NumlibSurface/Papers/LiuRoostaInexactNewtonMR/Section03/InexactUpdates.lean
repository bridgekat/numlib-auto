/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.RangeInvariant
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section03.ExactUpdates

/-!
# Liu and Roosta, Section 3.2.2: Inexact updates

This module formalizes Section 3.2.2 of [liu2021convergence]: Algorithm 3.1 with inexact
directions $p_k$ satisfying (3.3) with tolerance $\theta$, computed as MINRES-QLP iterates (3.7)
over the range-invariant Krylov subspace (Definition 3.15). Condition 2, $1 - \tilde\nu \le \theta
< 1$, makes the exact direction admissible. Lemma 3.11 bounds $\|\tilde Hp\|$ and the residual
$\|\tilde Hp + g\| \le \sqrt\theta\|g\|$; Lemmas 3.12–3.14 bound $\|p\|$; Theorems 3.16 and 3.18
are the analogues of Theorems 3.4 and 3.8. The proofs specialize
`Numlib.NumericalLinearAlgebra.Krylov.RangeInvariant` and
`Numlib.Optimization.NewtonMR.InexactHessian`.

Lemmas 3.12 and 3.13 are false as printed and are proved in corrected form. Lemma 3.14 is false
over the Krylov subspace $\mathcal{K}_t(\tilde H, g)$ when $g \notin \operatorname{range}\tilde H$,
which (3.7) as printed allows; over the range-invariant subspace of Definition 3.15 it is proved
in the acute case and open in general. Its printed proof rests on Lemma 3.12; no proof or
counterexample of the general case is known, and numerical searches found no violation. It is
stated as a proposition, `LiuRoostaInexactNewtonMR.lemma_3_14`. Theorems 3.16 and 3.18 use it
only through the bound $\|p_k\| \le \|g_k\|/\tilde\gamma$; each is stated with this bound as a
hypothesis (proved), in the acute case (proved), and as printed with Lemma 3.14 as a hypothesis.

## Main definitions

* Condition 2, `LiuRoostaInexactNewtonMR.Condition2`: $1 - \tilde\nu \le \theta < 1$.
* Definition 3.15, `LiuRoostaInexactNewtonMR.definition_3_15`: the range-invariant Krylov
  subspace.
* (3.7), `LiuRoostaInexactNewtonMR.eq_3_7`: the MINRES-QLP iterate over the range-invariant
  Krylov subspace.
* Algorithm 3.1, `LiuRoostaInexactNewtonMR.MinresQLPUpdate`: the direction rule (3.3) with
  MINRES-QLP iterates (3.7).
* Lemma 3.12, `LiuRoostaInexactNewtonMR.lemma_3_12_printed`: the printed statement (false).
* Lemma 3.13, `LiuRoostaInexactNewtonMR.lemma_3_13_printed`: the printed statement (false).
* Lemma 3.14, `LiuRoostaInexactNewtonMR.lemma_3_14`: the bound with the general $\tilde\gamma$
  over the range-invariant Krylov subspace (open).
* Lemma 3.14, `LiuRoostaInexactNewtonMR.lemma_3_14_acute_printed`: the acute case over the Krylov
  subspaces of (3.7) as printed (false).

## Main results

* Condition 2, `LiuRoostaInexactNewtonMR.eq_3_3_of_condition2`: the exact direction satisfies
  (3.3) for $\theta \ge 1 - \tilde\nu$.
* Lemma 3.11, `LiuRoostaInexactNewtonMR.lemma_3_11`: (3.8).
* Lemma 3.12, `LiuRoostaInexactNewtonMR.lemma_3_12_printed_counterexample` and
  `LiuRoostaInexactNewtonMR.lemma_3_12`: the counterexample and the corrected decoupling.
* Lemma 3.13, `LiuRoostaInexactNewtonMR.lemma_3_13_printed_counterexample` and
  `LiuRoostaInexactNewtonMR.lemma_3_13`: the counterexample and the corrected bound.
* Lemma 3.14, `LiuRoostaInexactNewtonMR.lemma_3_14_acute_printed_counterexample`: the acute bound
  fails over $\mathcal{K}_t(\tilde H, g)$ for $g \notin \operatorname{range}\tilde H$.
* Lemma 3.14, `LiuRoostaInexactNewtonMR.lemma_3_14_acute`: the acute case over the
  range-invariant Krylov subspace.
* Theorem 3.16, `LiuRoostaInexactNewtonMR.theorem_3_16_of_norm_le`,
  `LiuRoostaInexactNewtonMR.theorem_3_16_acute` and `LiuRoostaInexactNewtonMR.theorem_3_16`
  (with Lemma 3.14 as a hypothesis): $\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2$.
* Remark 3.17, `LiuRoostaInexactNewtonMR.remark_3_17`: with $\theta = 1 - \tilde\nu$ the rates of
  Theorems 3.16 and 3.4 agree.
* Theorem 3.18, `LiuRoostaInexactNewtonMR.theorem_3_18_of_norm_le`,
  `LiuRoostaInexactNewtonMR.theorem_3_18_acute` and `LiuRoostaInexactNewtonMR.theorem_3_18`
  (with Lemma 3.14 as a hypothesis): the unit-step recursion.
* Remark 3.19, `LiuRoostaInexactNewtonMR.remark_3_19`: with $\theta = 1 - \tilde\nu$ the constants
  of Theorems 3.18 and 3.8 agree.

## Conventions

* The standing hypotheses of Theorem 3.16 are those of Theorem 3.4
  (`LiuRoostaInexactNewtonMR.StandingHypotheses`) with the direction rule
  `LiuRoostaInexactNewtonMR.MinresQLPUpdate θ`, the hypotheses of Lemma 2.4 ($\tilde\nu > 0$), and
  Condition 2.
* Theorem 3.18 is stated for one step $x_{k+1} = x_k + p_k$.

## Deviations from the source

* (3.7) and Lemma 3.14 (correction). (3.7) allows $\mathcal{K}_t(\tilde H, g)$ also when
  $g \notin \operatorname{range}\tilde H$, and there the acute bound of Lemma 3.14 is false
  (`LiuRoostaInexactNewtonMR.lemma_3_14_acute_printed_counterexample`). The iterates are taken
  over the range-invariant Krylov subspace of Definition 3.15, as the source assumes from
  Definition 3.15 on.
* Lemma 3.11 (typo). In "$\langle p, H(Hp + g)\rangle = 0$" of the proof, $H$ is $\tilde H$.
* Lemma 3.12 (correction). The decoupling is false for Krylov subspaces; the corrected statement
  assumes that the subspace is invariant under the projections and lies in
  $\operatorname{range} A$.
* Lemma 3.13 (correction). The bound is false as printed; the corrected statement assumes
  $\operatorname{range} P \subseteq \operatorname{range} A$ and holds for every subspace.
* Theorems 3.16 and 3.18 (correction). Their printed proofs rest on Lemma 3.14, which is open in
  general; `LiuRoostaInexactNewtonMR.theorem_3_16` and `LiuRoostaInexactNewtonMR.theorem_3_18`
  take it as a hypothesis, and the variants with the bound of Lemma 3.14 as a hypothesis and the
  acute variants are unconditional.
* Condition 2 (typo). The text before Condition 2 says "$\theta \le 1 - \tilde\nu$"; the condition
  itself, $1 - \tilde\nu \le \theta$, is the correct one.
* Theorem 3.16 (reading). As for Theorem 3.4: the hypotheses of Lemma 2.4 ($\tilde\nu > 0$),
  $g(x_0) \ne 0$, and the idealized largest admissible step of `NewtonMR.IsLineSearchStep`.
* Theorem 3.18 (reading). $f$ is of class $C^2$ with (1.4b).
* Theorem 3.18 (generalization). Neither the hypotheses of Lemma 2.4 nor Condition 2 are
  needed, only $\varepsilon < \gamma$; the acute case needs neither Assumption 4 nor Assumption 5
  nor $\varepsilon > 0$, and holds for every $t$.
-/

universe u

open Set
open scoped RealInnerProductSpace

namespace LiuRoostaInexactNewtonMR

open Optimization (hessianOperator)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Condition 2 and the MINRES-QLP iterates -/

/-- **Condition 2** of [liu2021convergence] (inexactness tolerance): $1 - \tilde\nu \le \theta < 1$,
with $\tilde\nu$ = `nuTilde acute γ ν ε` of Lemma 2.4.

**Typo.** The sentence before Condition 2 in the source reads $\theta \le 1 - \tilde\nu$. The
condition itself, $1 - \tilde\nu \le \theta$, is the one that makes the exact direction satisfy
(3.3) (`LiuRoostaInexactNewtonMR.eq_3_3_of_condition2`), and it is stated here. -/
def Condition2 (acute : Bool) (γ ν ε θ : ℝ) : Prop :=
  1 - nuTilde acute γ ν ε ≤ θ ∧ θ < 1

/-- **The exact direction satisfies (3.3)** ([liu2021convergence], display before Condition 2).
Let $H, \tilde H$ be symmetric, $\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$,
$\|g - Pg\|^2 \le (1 - \nu)\|g\|^2$ with $P = P_{\operatorname{range} H}$ and $\nu \le 1$, and
(2.1) with $0 \le \varepsilon < \gamma$ (the hypotheses of Lemma 2.4). Then the exact direction
$p = -\tilde H^\dagger g$ satisfies
$$\langle g, \tilde Hp + g\rangle \le (1 - \tilde\nu)\|g\|^2 ,$$
hence (3.3) for every $\theta \ge 1 - \tilde\nu$.

**Typo.** The text of the source concludes that (3.3) holds for $\theta \le 1 - \tilde\nu$; the
display gives it for $\theta \ge 1 - \tilde\nu$, as stated here and in Condition 2. -/
theorem eq_3_3_of_condition2 (acute : Bool) {H H' : E →L[ℝ] E} {γ ν ε : ℝ}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hγ : ∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) {g : E}
    (hν : ‖g - rangeProj H g‖ ^ 2 ≤ (1 - ν) * ‖g‖ ^ 2) (hν1 : ν ≤ 1) (hε : eq_2_1 H H' ε)
    (hε0 : 0 ≤ ε) (hεγ : ε < γ) :
    ⟪g, H' (NewtonMR.exactDirection H' g) + g⟫ ≤ (1 - nuTilde acute γ ν ε) * ‖g‖ ^ 2 ∧
      ∀ θ, 1 - nuTilde acute γ ν ε ≤ θ → eq_3_3 H' g θ (NewtonMR.exactDirection H' g) := by
  obtain ⟨h1, -, -⟩ := lemma_2_4 acute hH hH' hγ hν hν1 hε hε0 hεγ
  obtain ⟨-, hinner, -⟩ := NewtonMR.exactDirection_spec hH' g
  have hsym : ⟪g, H' (NewtonMR.exactDirection H' g)⟫ = ⟪NewtonMR.exactDirection H' g, H' g⟫ := by
    rw [real_inner_comm (H' g)]
    exact (hH' g _).symm
  refine ⟨?_, fun θ hθ => eq_3_3_of_exactDirection hH' ?_⟩
  · rw [inner_add_right, hsym, hinner, real_inner_self_eq_norm_sq]
    linarith
  · nlinarith [sq_nonneg ‖g‖]

/-- **Definition 3.15** of [liu2021convergence] (range-invariant Krylov subspace): for an operator
$A$, $b \in E$ and $t \in \mathbb{N}$, the Krylov subspace $\mathcal{K}_t(A, b)$ if
$b \in \operatorname{range} A$ (MINRES), and $\mathcal{K}_t(A, Ab)$ otherwise (MR-II)
(`Krylov.rangeInvariantSubspace`). It lies in $\operatorname{range} A$
(`Krylov.rangeInvariantSubspace_le_range`). -/
noncomputable abbrev definition_3_15 (A : E →L[ℝ] E) (b : E) (t : ℕ) : Submodule ℝ E :=
  Krylov.rangeInvariantSubspace (A : E →ₗ[ℝ] E) b t

/-- **(3.7)** of [liu2021convergence] (MINRES-QLP iterate): $p$ is the $t$-th MINRES-QLP iterate
for $(\tilde H, g)$ if it minimizes $\|\tilde Hp + g\|$ over the range-invariant Krylov subspace
$\mathcal{K}_t$ of $(\tilde H, -g)$ (Definition 3.15): $\mathcal{K}_t(\tilde H, g)$ if
$g \in \operatorname{range}\tilde H$ and $\mathcal{K}_t(\tilde H, \tilde H g)$ otherwise. That is,
$p$ satisfies the minimal-residual condition `IsMinResidual` for $\tilde Hp = -g$ over
$\mathcal{K}_t$. Since $\tilde H$ is injective on $\mathcal{K}_t \subseteq
\operatorname{range}\tilde H$, the minimizer is unique, so the least-norm selection in (3.7) is
automatic.

**Correction.** The source allows either $\mathcal{K}_t(\tilde H, g)$ or
$\mathcal{K}_t(\tilde H, \tilde Hg)$, also when $g \notin \operatorname{range}\tilde H$. Then
$\mathcal{K}_t(\tilde H, g) \not\subseteq \operatorname{range}\tilde H$, and Lemma 3.14 fails even
for acute perturbations (`LiuRoostaInexactNewtonMR.lemma_3_14_acute_printed_counterexample`). The
source restricts to the range-invariant subspaces of Definition 3.15 after that definition, for
Theorems 3.16 and 3.18; here the restriction is part of (3.7). -/
def eq_3_7 (H' : E →L[ℝ] E) (g : E) (t : ℕ) (p : E) : Prop :=
  IsMinResidual (H' : E →ₗ[ℝ] E) (-g) 0 (definition_3_15 H' (-g) t) p

/-- The **inexact update** of Algorithm 3.1 of [liu2021convergence] computed by MINRES-QLP: the
direction $p$ satisfies (3.3) with tolerance $\theta$ and is the $t$-th MINRES-QLP iterate (3.7)
for some $1 \le t \le \operatorname{rank}\tilde H$. -/
def MinresQLPUpdate (θ : ℝ) (H' : E →L[ℝ] E) (g p : E) : Prop :=
  eq_3_3 H' g θ p ∧ ∃ t, 1 ≤ t ∧ t ≤ rank H' ∧ eq_3_7 H' g t p

omit [FiniteDimensional ℝ E] in
/-- **Lemma 3.11** of [liu2021convergence]. Let $\tilde H$ be symmetric and let $p$ be a
MINRES-QLP iterate (3.7) for $(\tilde H, g)$ satisfying (3.3) with tolerance $\theta$. Then
$$\|\tilde Hp\| \le \|g\| \quad (3.8a), \qquad \|\tilde Hp + g\| \le \sqrt\theta\,\|g\|
  \quad (3.8b).$$

**Typo.** The printed proof writes $\langle p, H(Hp + g)\rangle = 0$; the operator is
$\tilde H$.

The printed proof uses the monotonicity of $\|\tilde Hp^{(t)}\|$ in $t$. The proof here uses only
that the residual $-g - \tilde Hp$ is orthogonal to $\tilde Hp$
(`IsMinResidual.norm_apply_le`, `IsMinResidual.norm_residual_sq_eq_re_inner`), so it holds for
minimizers over any subspace. -/
theorem lemma_3_11 {H' : E →L[ℝ] E} (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric) {g : E} {θ : ℝ}
    {t : ℕ} {p : E} (hp : eq_3_7 H' g t p) (hθ : eq_3_3 H' g θ p) :
    ‖H' p‖ ≤ ‖g‖ ∧ ‖H' p + g‖ ≤ √θ * ‖g‖ := by
  refine ⟨by simpa using hp.norm_apply_le, norm_le_sqrt_mul_of_sq_le ?_⟩
  have h := hp.norm_residual_sq_eq_re_inner
  have e1 : -g - (H' : E →ₗ[ℝ] E) p = -(H' p + g) := by
    rw [ContinuousLinearMap.coe_coe]
    abel
  have hsym : ⟪g, H' p⟫ = ⟪p, H' g⟫ := by
    rw [real_inner_comm (H' g)]
    exact (hH' g p).symm
  rw [e1, norm_neg, inner_neg_neg, RCLike.re_to_real, inner_add_right, hsym,
    real_inner_self_eq_norm_sq] at h
  rw [h]
  linarith [hθ.2]

/-! ### Lemma 3.12 -/

section Counterexample

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "𝕖" => fun (i : Fin 2) => EuclideanSpace.single i (1 : ℝ)

/-- **Lemma 3.12** of [liu2021convergence] as printed. Let $A$ be symmetric, $b \in E$,
$\mathcal{K}_t = \mathcal{K}_t(A, b)$, and let $V_1, V_2$ be orthogonal $A$-invariant subspaces
with $\operatorname{range} A = V_1 \oplus V_2$ and orthogonal projections $P_1, P_2$. Then the
least-norm minimizer $x^\star$ of $\|Ax - b\|$ over $\mathcal{K}_t$ is $x^\star = x_1 + x_2$ with
$x_i$ a minimizer of $\|Ax_i - P_ib\|$ over $P_i\mathcal{K}_t$ (3.10). It is false
(`LiuRoostaInexactNewtonMR.lemma_3_12_printed_counterexample`); the corrected statement is
`LiuRoostaInexactNewtonMR.lemma_3_12`. -/
def lemma_3_12_printed : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (b : E) (t : ℕ) (V₁ V₂ : Submodule ℝ E) (x : E),
    A.IsSymmetric → V₁ ∈ Module.End.invtSubmodule A → V₂ ∈ Module.End.invtSubmodule A →
    V₁ ⟂ V₂ → LinearMap.range A = V₁ ⊔ V₂ →
    IsMinResidual A b 0 (Krylov.subspace A b t) x → x ∈ (LinearMap.ker A)ᗮ →
    ∃ x₁ x₂, x = x₁ + x₂ ∧
      IsMinResidual A (V₁.starProjection b) 0
        ((Krylov.subspace A b t).map (V₁.starProjection : E →ₗ[ℝ] E)) x₁ ∧
      IsMinResidual A (V₂.starProjection b) 0
        ((Krylov.subspace A b t).map (V₂.starProjection : E →ₗ[ℝ] E)) x₂

/-- The first Krylov subspace: $\mathcal{K}_1(A, b) = \operatorname{span}\{b\}$. -/
theorem krylov_subspace_one {M : Type*} [AddCommGroup M] [Module ℝ M] (A : M →ₗ[ℝ] M) (b : M) :
    Krylov.subspace A b 1 = ℝ ∙ b := by
  simp [Krylov.subspace, Set.range_unique]

/-- **Lemma 3.12** of [liu2021convergence] as printed is false. Let $A = \operatorname{diag}(1, 2)$
on $\mathbb{R}^2$, $b = (1, 1) \in \operatorname{range} A$, $t = 1$, so
$\mathcal{K}_1 = \operatorname{span}\{b\}$, and $V_i = \operatorname{span}\{e_i\}$. The minimizer
over $\mathcal{K}_1$ is $x^\star = \frac35(1, 1)$, while the decoupled problems give
$x_1 + x_2 = (1, \frac12)$. -/
theorem lemma_3_12_printed_counterexample : ¬ lemma_3_12_printed := by
  intro h
  set A : ℝ² →ₗ[ℝ] ℝ² := ((diagOp ![1, 2] : ℝ² →L[ℝ] ℝ²) : ℝ² →ₗ[ℝ] ℝ²)
  set b : ℝ² := 𝕖 0 + 𝕖 1
  set x : ℝ² := (3 / 5 : ℝ) • b
  have hA : ∀ i, A (𝕖 i) = (![1, 2] : Fin 2 → ℝ) i • 𝕖 i := fun i => diagOp_single _ i
  have htop : ∀ v : ℝ², v = v 0 • 𝕖 0 + v 1 • 𝕖 1 := by
    intro v; ext i; fin_cases i <;> simp
  have hrange : LinearMap.range A = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ⟨v 0 • 𝕖 0 + (v 1 / 2) • 𝕖 1, ?_⟩
    rw [map_add, map_smul, map_smul, hA, hA, htop v]
    ext i; fin_cases i <;> simp
  have hsup : (ℝ ∙ 𝕖 0) ⊔ (ℝ ∙ 𝕖 1) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [htop v]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hinv : ∀ i, (ℝ ∙ 𝕖 i) ∈ Module.End.invtSubmodule A := by
    intro i
    refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem A).2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, hA]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hortho : (ℝ ∙ 𝕖 0) ⟂ (ℝ ∙ 𝕖 1) := by
    rw [Submodule.isOrtho_span]
    intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv
    subst hu hv
    simp [EuclideanSpace.inner_single_left]
  have hsym : A.IsSymmetric := diagOp_isSymmetric _
  have hK := krylov_subspace_one A b
  have hmin : IsMinResidual A b 0 (Krylov.subspace A b 1) x := by
    refine IsMinResidual.iff_isPetrovGalerkin.2 ⟨?_, ?_⟩
    · rw [sub_zero, hK]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [hK, Submodule.map_span, Set.image_singleton,
        Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [x, b, map_add, map_smul, hA]
      simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_sub_right, EuclideanSpace.inner_single_left]
      norm_num
  have hker : x ∈ (LinearMap.ker A)ᗮ := by
    rw [← hsym.range_eq_orthogonal_ker, hrange]; trivial
  obtain ⟨x₁, x₂, hx, h₁, h₂⟩ :=
    h ℝ² A b 1 _ _ x hsym (hinv 0) (hinv 1) hortho (by rw [hrange, hsup]) hmin hker
  have hP : ∀ i, (ℝ ∙ 𝕖 i).starProjection b = 𝕖 i := by
    intro i
    rw [Submodule.starProjection_singleton]
    fin_cases i <;> simp [b, EuclideanSpace.inner_single_left]
  have hmemP : ∀ i {y}, y ∈ (Krylov.subspace A b 1).map ((ℝ ∙ 𝕖 i).starProjection : ℝ² →ₗ[ℝ] ℝ²) →
      ∃ c : ℝ, y = c • 𝕖 i := by
    intro i y hy
    rw [hK] at hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨c, by simp [hP]⟩
  obtain ⟨c₁, rfl⟩ := hmemP 0 (by simpa using h₁.mem)
  obtain ⟨c₂, rfl⟩ := hmemP 1 (by simpa using h₂.mem)
  have hc : c₁ = 3 / 5 := by
    have := congrArg (fun v : ℝ² => v 0) hx
    simp [x, b] at this
    linarith
  have hbK : b ∈ Krylov.subspace A b 1 := by rw [hK]; exact Submodule.mem_span_singleton_self _
  have hbK' : (ℝ ∙ 𝕖 0).starProjection b ∈
      (Krylov.subspace A b 1).map ((ℝ ∙ 𝕖 0).starProjection : ℝ² →ₗ[ℝ] ℝ²) :=
    Submodule.mem_map_of_mem hbK
  have := h₁.min _ (by rw [sub_zero]; exact hbK')
  rw [hP 0, map_smul, hA, hc] at this
  have h0 := congrArg (fun v : ℝ² => v 0)
    (sub_eq_zero.1 (norm_le_zero_iff.1 (this.trans_eq (by simp))))
  norm_num at h0

end Counterexample

/-- **Lemma 3.12** of [liu2021convergence], corrected. Let $A$ be symmetric, let $V_1, V_2$ be
orthogonal $A$-invariant subspaces with $\operatorname{range} A = V_1 \oplus V_2$ and orthogonal
projections $P_1, P_2$, and let $\mathcal{K} \subseteq \operatorname{range} A$ be a subspace with
$P_i\mathcal{K} \subseteq \mathcal{K}$. Then $x$ minimizes $\|Ax - b\|$ over $\mathcal{K}$ if and
only if $x = x_1 + x_2$ with $x_i$ a minimizer of $\|Ax_i - P_ib\|$ over $P_i\mathcal{K}$ (3.10).
Since $A$ is injective on $\mathcal{K} \subseteq \operatorname{range} A$, the minimizer is unique,
hence also the least-norm one.

**Correction.** The source states the decoupling for $\mathcal{K} = \mathcal{K}_t(A, b)$, which in
general is not invariant under $P_1$ and $P_2$; the statement is then false
(`LiuRoostaInexactNewtonMR.lemma_3_12_printed_counterexample`). The corrected statement assumes
$P_i\mathcal{K} \subseteq \mathcal{K}$ and $\mathcal{K} \subseteq \operatorname{range} A$.

This is `IsMinResidual.iff_of_orthogonal_split`. -/
theorem lemma_3_12 {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {V₁ V₂ : Submodule ℝ E}
    (hV₁ : V₁ ∈ Module.End.invtSubmodule A) (hV₂ : V₂ ∈ Module.End.invtSubmodule A)
    (h₁₂ : V₁ ⟂ V₂) (hrange : LinearMap.range A = V₁ ⊔ V₂) {K : Submodule ℝ E}
    (hK : K ≤ LinearMap.range A) (hK₁ : K.map (V₁.starProjection : E →ₗ[ℝ] E) ≤ K)
    (hK₂ : K.map (V₂.starProjection : E →ₗ[ℝ] E) ≤ K) {b x : E} :
    IsMinResidual A b 0 K x ↔ ∃ x₁ x₂, x = x₁ + x₂ ∧
      IsMinResidual A (V₁.starProjection b) 0 (K.map (V₁.starProjection : E →ₗ[ℝ] E)) x₁ ∧
      IsMinResidual A (V₂.starProjection b) 0 (K.map (V₂.starProjection : E →ₗ[ℝ] E)) x₂ :=
  IsMinResidual.iff_of_orthogonal_split h₁₂
    (hA.apply_starProjection_of_mem_invtSubmodule hV₁)
    (hA.apply_starProjection_of_mem_invtSubmodule hV₂) (hrange ▸ hK) hK₁ hK₂

/-! ### Lemma 3.13 -/

/-- **Lemma 3.13** of [liu2021convergence] as printed. Let $A$ be symmetric, $b \in E$, $P$ the
orthogonal projection onto an $A$-invariant subspace $V$, $\mathcal{K}_t = \mathcal{K}_t(A, b)$ or
$\mathcal{K}_t(A, Ab)$ with $1 \le t \le \operatorname{rank}(AP)$. Then every minimizer
$x^\star$ of $\|Ax - Pb\|$ over $P\mathcal{K}_t$ satisfies
$$\|x^\star\| \le \|Pb\|\,\|(AP)^\dagger\| \quad (3.11).$$
It is false (`LiuRoostaInexactNewtonMR.lemma_3_13_printed_counterexample`); the corrected
statement is `LiuRoostaInexactNewtonMR.lemma_3_13`. -/
def lemma_3_13_printed : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (b : E) (V K : Submodule ℝ E) (t : ℕ) (x : E),
    A.IsSymmetric → V ∈ Module.End.invtSubmodule A → 1 ≤ t →
    t ≤ Module.finrank ℝ (LinearMap.range (A ∘ₗ (V.starProjection : E →ₗ[ℝ] E))) →
    (K = Krylov.subspace A b t ∨ K = Krylov.subspace A (A b) t) →
    IsMinResidual A (V.starProjection b) 0 (K.map (V.starProjection : E →ₗ[ℝ] E)) x →
    ‖x‖ ≤ ‖V.starProjection b‖ *
      ‖LinearMap.toContinuousLinearMap (A ∘ₗ (V.starProjection : E →ₗ[ℝ] E)).pinv‖

section Counterexample

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕗" => fun (i : Fin 3) => EuclideanSpace.single i (1 : ℝ)

/-- The kernel of $A = \operatorname{diag}(1, 2, 0)$ on $\mathbb{R}^3$ is spanned by $e_3$. -/
private theorem diag120_ker_le :
    LinearMap.ker ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³) ≤ ℝ ∙ 𝕗 2 := by
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have h0 := congrArg (fun v : ℝ³ => v 0) hz
  have h1 := congrArg (fun v : ℝ³ => v 1) hz
  simp at h0 h1
  refine Submodule.mem_span_singleton.2 ⟨z 2, ?_⟩
  ext i; fin_cases i <;> simp [h0, h1]

/-- The range of $A = \operatorname{diag}(1, 2, 0)$ on $\mathbb{R}^3$ has dimension at least
$2$. -/
private theorem diag120_two_le_rank :
    2 ≤ Module.finrank ℝ (LinearMap.range ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³)
  have h2 : Module.finrank ℝ
      (LinearMap.ker ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³)) ≤ 1 :=
    (Submodule.finrank_mono diag120_ker_le).trans ((finrank_span_le_card _).trans (by simp))
  rw [finrank_euclideanSpace_fin] at h1
  omega

/-- For $A = \operatorname{diag}(1, 2, 0)$ on $\mathbb{R}^3$: $\|z\| \le \|Az\|$ for
$z \in (\ker A)^\perp$. -/
private theorem diag120_norm_le {z : ℝ³}
    (hz : z ∈ (LinearMap.ker ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³))ᗮ) :
    ‖z‖ ≤ ‖diagOp ![1, 2, 0] z‖ := by
  have hz2 : z 2 = 0 := by
    have := (Submodule.mem_orthogonal' _ _).1 hz (𝕗 2)
      (LinearMap.mem_ker.2 (by rw [ContinuousLinearMap.coe_coe, diagOp_single]; simp))
    rw [real_inner_comm, EuclideanSpace.inner_single_left] at this
    simpa using this
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_diagOp_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, hz2]
  nlinarith [sq_nonneg (z 1)]

/-- For $A = \operatorname{diag}(1, 2, 0)$ and $b = (1, 1, 1)$ on $\mathbb{R}^3$, the vector
$x = (1, \frac12, \frac32)$ minimizes $\|b - Ax\|$ over
$\mathcal{K}_2(A, b) = \operatorname{span}\{(1, 1, 1), (1, 2, 0)\}$, with residual $e_3$. -/
private theorem diag120_isMinResidual :
    IsMinResidual ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³) (𝕗 0 + 𝕗 1 + 𝕗 2) 0
      (Krylov.subspace ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³) (𝕗 0 + 𝕗 1 + 𝕗 2) 2)
      (𝕗 0 + (1 / 2 : ℝ) • 𝕗 1 + (3 / 2 : ℝ) • 𝕗 2) := by
  set A : ℝ³ →ₗ[ℝ] ℝ³ := ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³)
  set b : ℝ³ := 𝕗 0 + 𝕗 1 + 𝕗 2
  set x : ℝ³ := 𝕗 0 + (1 / 2 : ℝ) • 𝕗 1 + (3 / 2 : ℝ) • 𝕗 2
  have hA : ∀ i, A (𝕗 i) = (![1, 2, 0] : Fin 3 → ℝ) i • 𝕗 i := fun i => diagOp_single _ i
  have hK : ∀ i : Fin 2, (A ^ (i : ℕ)) b ∈ Krylov.subspace A b 2 :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  refine IsMinResidual.iff_isPetrovGalerkin.2 ⟨?_, ?_⟩
  · have hx : x = (3 / 2 : ℝ) • (A ^ ((0 : Fin 2) : ℕ)) b -
        (1 / 2 : ℝ) • (A ^ ((1 : Fin 2) : ℕ)) b := by
      simp only [x, b, Fin.val_zero, Fin.val_one, pow_zero, pow_one, Module.End.one_apply,
        map_add, hA]
      ext i; fin_cases i <;> simp <;> norm_num
    rw [sub_zero, hx]
    exact sub_mem (Submodule.smul_mem _ _ (hK 0)) (Submodule.smul_mem _ _ (hK 1))
  · have hr : b - A x = 𝕗 2 := by
      ext i; fin_cases i <;> simp [A, b, x]
    rw [hr, Krylov.subspace, Submodule.map_span, Submodule.mem_orthogonal_span]
    rintro _ ⟨w, -, rfl⟩
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp [A]

/-- **Lemma 3.13** of [liu2021convergence] as printed is false. Let $A = \operatorname{diag}(1, 2,
0)$ on $\mathbb{R}^3$, $P = I$, $b = (1, 1, 1)$ and $t = 2 \le \operatorname{rank} A$. The
minimizer over $\mathcal{K}_2(A, b) = \operatorname{span}\{(1, 1, 1), (1, 2, 0)\}$ is
$x^\star = (1, \frac12, \frac32)$ with residual $e_3 \perp A\mathcal{K}_2$, and
$\|x^\star\| = \sqrt{7/2} > \sqrt3 \ge \|b\|\,\|A^\dagger\|$, since $\|A^\dagger\| = 1$.
The Krylov subspace meets $\ker A$ only in $0$ but is not contained in $\operatorname{range} A$. -/
theorem lemma_3_13_printed_counterexample : ¬ lemma_3_13_printed := by
  intro h
  set A : ℝ³ →ₗ[ℝ] ℝ³ := ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³)
  set b : ℝ³ := 𝕗 0 + 𝕗 1 + 𝕗 2
  set x : ℝ³ := 𝕗 0 + (1 / 2 : ℝ) • 𝕗 1 + (3 / 2 : ℝ) • 𝕗 2
  have hAP : A ∘ₗ ((⊤ : Submodule ℝ ℝ³).starProjection : ℝ³ →ₗ[ℝ] ℝ³) = A := by
    rw [Submodule.starProjection_top]; rfl
  have hPb : (⊤ : Submodule ℝ ℝ³).starProjection b = b := by
    rw [Submodule.starProjection_top]; rfl
  have hmapP : ∀ K : Submodule ℝ ℝ³,
      K.map ((⊤ : Submodule ℝ ℝ³).starProjection : ℝ³ →ₗ[ℝ] ℝ³) = K := by
    intro K
    rw [Submodule.starProjection_top]
    exact Submodule.map_id K
  have hmin : IsMinResidual A b 0 (Krylov.subspace A b 2) x := diag120_isMinResidual
  have hpinv : ‖LinearMap.toContinuousLinearMap A.pinv‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [LinearMap.coe_toContinuousLinearMap']
    refine (A.norm_pinv_apply_le_iff zero_le_one).2 (fun z hz => ?_) y
    rw [one_mul]
    exact diag120_norm_le hz
  have := h ℝ³ A b ⊤ _ 2 x (diagOp_isSymmetric _) (by simp) one_le_two
    (by rw [hAP]; exact diag120_two_le_rank) (Or.inl rfl) (by rw [hPb, hmapP]; exact hmin)
  rw [hPb, hAP] at this
  have hb : ‖b‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [b, Fin.sum_univ_three]
    norm_num
  have hx : ‖x‖ ^ 2 = 7 / 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [x, Fin.sum_univ_three]
    norm_num
  have h1 : ‖x‖ ≤ ‖b‖ := this.trans (by
    calc ‖b‖ * _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left hpinv (norm_nonneg _)
      _ = ‖b‖ := mul_one _)
  have := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [hb, hx] at this
  norm_num at this

end Counterexample

/-- **Lemma 3.13** of [liu2021convergence], corrected. Let $A$ be symmetric, $P$ the orthogonal
projection onto an $A$-invariant subspace $V \subseteq \operatorname{range} A$, and let
$\mathcal{K}$ be any subspace. Then every minimizer $x^\star$ of $\|Ax - Pb\|$ over
$P\mathcal{K}$ satisfies
$$\|x^\star\| \le \|Pb\|\,\|(AP)^\dagger\| .$$

**Correction.** The source assumes $\mathcal{K} = \mathcal{K}_t(A, b)$ or $\mathcal{K}_t(A, Ab)$
with $1 \le t \le \operatorname{rank}(AP)$, but not $V \subseteq \operatorname{range} A$; the
statement is then false (`LiuRoostaInexactNewtonMR.lemma_3_13_printed_counterexample`). The
corrected statement assumes $V \subseteq \operatorname{range} A$ and holds for every subspace
$\mathcal{K}$.

Proof: $x^\star \in V$ lies in $(\ker AP)^\perp$, so $\|x^\star\| \le
\|(AP)^\dagger\|\,\|APx^\star\|$, and $\|Ax^\star\| \le \|Pb\|$ (`IsMinResidual.norm_apply_le`);
this replaces the Lanczos argument of the source. -/
theorem lemma_3_13 {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {V : Submodule ℝ E}
    (hVA : V ≤ LinearMap.range A) (K : Submodule ℝ E) {b x : E}
    (hx : IsMinResidual A (V.starProjection b) 0 (K.map (V.starProjection : E →ₗ[ℝ] E)) x) :
    ‖x‖ ≤ ‖V.starProjection b‖ *
      ‖LinearMap.toContinuousLinearMap (A ∘ₗ (V.starProjection : E →ₗ[ℝ] E)).pinv‖ := by
  set T := A ∘ₗ (V.starProjection : E →ₗ[ℝ] E)
  have hxV : x ∈ V := by
    have hxK : x ∈ K.map (V.starProjection : E →ₗ[ℝ] E) := by simpa using hx.mem
    obtain ⟨z, -, rfl⟩ := Submodule.mem_map.1 hxK
    exact V.starProjection_apply_mem z
  have hPx : V.starProjection x = x := Submodule.starProjection_eq_self_iff.2 hxV
  have hTx : T x = A x := by
    simp only [T, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hPx]
  have hxT : x ∈ (LinearMap.ker T)ᗮ := by
    refine (Submodule.mem_orthogonal' _ _).2 fun u hu => ?_
    have hPu : V.starProjection u ∈ LinearMap.ker A := by
      simpa [T] using hu
    have hxA : x ∈ (LinearMap.ker A)ᗮ := hA.range_eq_orthogonal_ker ▸ hVA hxV
    rw [← Submodule.inner_starProjection_right hxV u]
    exact Submodule.inner_left_of_mem_orthogonal hPu hxA
  have h1 : ‖x‖ ≤ ‖LinearMap.toContinuousLinearMap T.pinv‖ * ‖T x‖ := by
    have := (LinearMap.toContinuousLinearMap T.pinv).le_opNorm (T x)
    rwa [LinearMap.coe_toContinuousLinearMap', T.pinv_apply_apply_of_mem hxT] at this
  rw [hTx] at h1
  rw [mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left hx.norm_apply_le (norm_nonneg _))

/-! ### Lemma 3.14 -/

/-- **Lemma 3.14** of [liu2021convergence], general case, as a proposition whose proof is
**open**. The proposition states: for every finite-dimensional real inner product space $E$,
symmetric $H, \tilde H$ on $E$, reals $\gamma, \nu, \varepsilon, C$, $g \in E$ and
$t \in \mathbb{N}$, if $\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$,
$0 < \nu \le 1$, $\|g - Pg\|^2 \le (1 - \nu)\|g\|^2$ with $P = P_{\operatorname{range} H}$, (2.1)
with $0 < \varepsilon < \gamma$, $\tilde H$ satisfies Assumption 5 with constant $C$, and
$1 \le t \le \operatorname{rank}\tilde H$, then the MINRES-QLP iterate (3.7) $p^{(t)}$ for
$(\tilde H, g)$, a minimizer of $\|\tilde Hp + g\|$ over the range-invariant Krylov subspace
$\mathcal{K}_t$ of Definition 3.15, satisfies
$$\|p^{(t)}\| \le \frac{\|g\|}{\tilde\gamma}, \qquad \tilde\gamma = \Bigl(\frac{1}{\gamma -
  \varepsilon} + C\Bigl(\frac{2}{\gamma} + \frac{\sqrt{1 - \nu}}{\varepsilon}\Bigr)\Bigr)^{-1} .$$
Its hypotheses are those of Lemma 3.1, with Assumptions 3–5 at one point.

**Correction.** The source takes the iterates of (3.7) as printed, over $\mathcal{K}_t(\tilde H, g)$
or $\mathcal{K}_t(\tilde H, \tilde Hg)$ whether or not $g \in \operatorname{range}\tilde H$. With
$\mathcal{K}_t(\tilde H, g)$ and $g \notin \operatorname{range}\tilde H$ the acute case of the
lemma is false (`LiuRoostaInexactNewtonMR.lemma_3_14_acute_printed_counterexample`), so the
proposition uses the range-invariant subspace (`LiuRoostaInexactNewtonMR.eq_3_7`).

The proposition covers only the constant $\tilde\gamma$ of general perturbations; the acute
constant $\tilde\gamma = \gamma - \varepsilon$ is proved separately as
`LiuRoostaInexactNewtonMR.lemma_3_14_acute`. The printed proof decouples the minimization along
$\operatorname{range}\tilde H = R_1 \oplus R_2$ by Lemma 3.12, which is false for Krylov
subspaces. No proof or counterexample is known; numerical searches found no violation.
Theorems 3.16 and 3.18 take this proposition as a hypothesis
(`LiuRoostaInexactNewtonMR.theorem_3_16`, `LiuRoostaInexactNewtonMR.theorem_3_18`). -/
def lemma_3_14 : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H H' : E →L[ℝ] E) (γ ν ε C : ℝ) (g : E) (t : ℕ) (p : E),
    (H : E →ₗ[ℝ] E).IsSymmetric → (H' : E →ₗ[ℝ] E).IsSymmetric →
    (∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) → 0 < ν → ν ≤ 1 →
    ‖g - rangeProj H g‖ ^ 2 ≤ (1 - ν) * ‖g‖ ^ 2 → eq_2_1 H H' ε → 0 < ε → ε < γ →
    Assumption5 H' ε C → 1 ≤ t → t ≤ rank H' → eq_3_7 H' g t p →
    ‖p‖ ≤ ‖g‖ / gammaTilde false γ ν ε C

section Counterexample

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕗" => fun (i : Fin 3) => EuclideanSpace.single i (1 : ℝ)

/-- **Lemma 3.14** of [liu2021convergence] as printed, acute case, with the Krylov subspaces of
(3.7) as printed. Let $H, \tilde H$ be symmetric on a finite-dimensional real inner product space,
$\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$, $0 < \nu \le 1$,
$\|g - Pg\|^2 \le (1 - \nu)\|g\|^2$ with $P = P_{\operatorname{range} H}$, (2.1) with
$0 < \varepsilon < \gamma$, Assumption 5 with constant $C$, and
$\operatorname{rank}\tilde H = \operatorname{rank} H$. Let
$1 \le t \le \operatorname{rank}\tilde H$, let $\mathcal{K}_t = \mathcal{K}_t(\tilde H, g)$ or
$\mathcal{K}_t(\tilde H, \tilde Hg)$, and let $p^{(t)}$ be the least-norm minimizer of
$\|\tilde Hp + g\|$ over $\mathcal{K}_t$ (3.7). Then
$$\|p^{(t)}\| \le \frac{\|g\|}{\gamma - \varepsilon} .$$
This proposition is false (`LiuRoostaInexactNewtonMR.lemma_3_14_acute_printed_counterexample`).
Over the range-invariant Krylov subspace of Definition 3.15 the bound holds
(`LiuRoostaInexactNewtonMR.lemma_3_14_acute`). -/
def lemma_3_14_acute_printed : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H H' : E →L[ℝ] E) (γ ν ε C : ℝ) (g : E) (t : ℕ) (K : Submodule ℝ E) (p : E),
    (H : E →ₗ[ℝ] E).IsSymmetric → (H' : E →ₗ[ℝ] E).IsSymmetric →
    (∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) → 0 < ν → ν ≤ 1 →
    ‖g - rangeProj H g‖ ^ 2 ≤ (1 - ν) * ‖g‖ ^ 2 → eq_2_1 H H' ε → 0 < ε → ε < γ →
    Assumption5 H' ε C → rank H' = rank H → 1 ≤ t → t ≤ rank H' →
    (K = Krylov.subspace (H' : E →ₗ[ℝ] E) g t ∨
      K = Krylov.subspace (H' : E →ₗ[ℝ] E) (H' g) t) →
    IsMinResidual (H' : E →ₗ[ℝ] E) (-g) 0 K p →
    (∀ q, IsMinResidual (H' : E →ₗ[ℝ] E) (-g) 0 K q → ‖p‖ ≤ ‖q‖) →
    ‖p‖ ≤ ‖g‖ / (γ - ε)

/-- **Lemma 3.14** of [liu2021convergence] as printed is false in the acute case when
$g \notin \operatorname{range}\tilde H$. Let $H = \tilde H = \operatorname{diag}(1, 2, 0)$ on
$\mathbb{R}^3$, $\gamma = 1$, $\varepsilon = 1/20$, $C = 1$, $g = (1, 1, 1)$, $\nu = 2/3$ and
$t = 2 = \operatorname{rank}\tilde H$. All hypotheses hold: $\|g - Pg\|^2 = 1 = (1 - \nu)\|g\|^2$
and $\|\tilde H^\dagger\| = 1 \le C/\varepsilon$. Over
$\mathcal{K}_2(\tilde H, g) = \operatorname{span}\{(1, 1, 1), (1, 2, 0)\}$ the unique minimizer of
$\|\tilde Hp + g\|$ is $p = -(1, \frac12, \frac32)$, with
$\|p\| = \sqrt{7/2} \approx 1.87$, while $\|g\|/(\gamma - \varepsilon) = 20\sqrt3/19 \approx 1.82$.
The same data violate the bound for every $\varepsilon < 1 - \sqrt{6/7} \approx 0.074$. They are
those of `LiuRoostaInexactNewtonMR.lemma_3_13_printed_counterexample`. -/
theorem lemma_3_14_acute_printed_counterexample : ¬ lemma_3_14_acute_printed := by
  intro h
  set A : ℝ³ →ₗ[ℝ] ℝ³ := ((diagOp ![1, 2, 0] : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³)
  set b : ℝ³ := 𝕗 0 + 𝕗 1 + 𝕗 2
  set x : ℝ³ := 𝕗 0 + (1 / 2 : ℝ) • 𝕗 1 + (3 / 2 : ℝ) • 𝕗 2
  have hsym : A.IsSymmetric := diagOp_isSymmetric _
  have hmin : IsMinResidual A b 0 (Krylov.subspace A b 2) x := diag120_isMinResidual
  have hb : ‖b‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [b, Fin.sum_univ_three]
    norm_num
  have hx : ‖-x‖ ^ 2 = 7 / 2 := by
    rw [norm_neg, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [x, Fin.sum_univ_three]
    norm_num
  -- Assumption 3 with `γ = 1`
  have hγ : ∀ v ∈ LinearMap.range A, (1 : ℝ) * ‖v‖ ≤ ‖diagOp ![1, 2, 0] v‖ := by
    intro v hv
    rw [one_mul]
    exact diag120_norm_le (hsym.range_eq_orthogonal_ker ▸ hv)
  -- (1.9b) with `ν = 2 / 3`: `‖b - P b‖ ≤ ‖b - (1, 1, 0)‖ = 1`
  have hν : ‖b - rangeProj (diagOp ![1, 2, 0]) b‖ ^ 2 ≤ (1 - 2 / 3) * ‖b‖ ^ 2 := by
    have hy : 𝕗 0 + 𝕗 1 ∈ LinearMap.range A :=
      ⟨𝕗 0 + (1 / 2 : ℝ) • 𝕗 1, by ext i; fin_cases i <;> simp [A]⟩
    have hP : ‖b - rangeProj (diagOp ![1, 2, 0]) b‖ ≤ ‖b - (𝕗 0 + 𝕗 1)‖ := by
      simp only [rangeProj]
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
        (⟨_, hy⟩ : LinearMap.range A)
    have h1 : b - (𝕗 0 + 𝕗 1) = 𝕗 2 := by simp only [b]; abel
    have h2 : ‖(𝕗 2 : ℝ³)‖ = 1 := by simp
    rw [h1, h2] at hP
    rw [hb]
    nlinarith [norm_nonneg (b - rangeProj (diagOp ![1, 2, 0]) b)]
  -- the minimizer over `𝒦₂(A, b)` for the right-hand side `-b` is `-x`
  have hmin' : IsMinResidual A (-b) 0 (Krylov.subspace A b 2) (-x) := by
    refine ⟨by rw [sub_zero]; exact neg_mem (by simpa using hmin.mem), fun y hy => ?_⟩
    have := hmin.min (-y) (by rw [sub_zero] at hy ⊢; exact neg_mem hy)
    calc ‖-b - A (-x)‖ = ‖b - A x‖ := by rw [map_neg, ← norm_neg]; congr 1; abel
      _ ≤ ‖b - A (-y)‖ := this
      _ = ‖-b - A y‖ := by rw [map_neg, ← norm_neg]; congr 1; abel
  -- it is the only minimizer, hence the least-norm one
  have hleast : ∀ q, IsMinResidual A (-b) 0 (Krylov.subspace A b 2) q → ‖-x‖ ≤ ‖q‖ := by
    intro q hq
    have hqK : q ∈ Krylov.subspace A b 2 := by simpa using hq.mem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hqK
    have hq0 : q 0 = c 0 + c 1 := by rw [← hc]; simp [Fin.sum_univ_two, A, b]
    have hq1 : q 1 = c 0 + 2 * c 1 := by rw [← hc]; simp [Fin.sum_univ_two, A, b]; ring
    have hq2 : q 2 = c 0 := by rw [← hc]; simp [Fin.sum_univ_two, A, b]
    have hm := hq.min (-x) (by simpa using neg_mem hmin.mem)
    have hm2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)] at hm2
    have hm3 : (1 + q 0) ^ 2 + (1 + 2 * q 1) ^ 2 ≤ 0 := by
      simp [Fin.sum_univ_three, A, b, x] at hm2
      nlinarith [hm2]
    have e0 : (1 + q 0) ^ 2 = 0 := by nlinarith [sq_nonneg (1 + q 0), sq_nonneg (1 + 2 * q 1)]
    have e1 : (1 + 2 * q 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 + q 0), sq_nonneg (1 + 2 * q 1)]
    have e0' := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 e0
    have e1' := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 e1
    have hq : ‖q‖ ^ 2 = 7 / 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have : q 2 = -3 / 2 := by linarith
      rw [this, show q 0 = -1 by linarith, show q 1 = -1 / 2 by linarith]
      norm_num
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by rw [hx, hq])
  have h5 : Assumption5 (diagOp ![1, 2, 0]) (1 / 20) 1 := by
    refine ⟨le_rfl, fun y => ?_⟩
    have := (A.norm_pinv_apply_le_iff zero_le_one).2
      (fun z hz => by rw [one_mul]; exact diag120_norm_le hz) y
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  have := h ℝ³ (diagOp ![1, 2, 0]) (diagOp ![1, 2, 0]) 1 (2 / 3) (1 / 20) 1 b 2 _ (-x)
    hsym hsym hγ (by norm_num) (by norm_num) hν (fun v => by simp) (by norm_num)
    (by norm_num) h5 rfl one_le_two diag120_two_le_rank (Or.inl rfl) hmin' hleast
  have := pow_le_pow_left₀ (norm_nonneg _) this 2
  rw [div_pow, hb, hx] at this
  norm_num at this

end Counterexample

/-- **Lemma 3.14** of [liu2021convergence] in the acute case. Let $H, \tilde H$ be symmetric, let
$\gamma\|v\| \le \|Hv\|$ for $v \in \operatorname{range} H$, (2.1) with
$0 \le \varepsilon < \gamma$, and $\operatorname{rank}\tilde H = \operatorname{rank} H$. Then for
every $t$, every MINRES-QLP iterate (3.7) $p^{(t)}$ for $(\tilde H, g)$ satisfies
$$\|p^{(t)}\| \le \frac{\|g\|}{\gamma - \varepsilon} .$$

**Correction.** The iterates are taken over the range-invariant Krylov subspace of
Definition 3.15 (`LiuRoostaInexactNewtonMR.eq_3_7`). Over $\mathcal{K}_t(\tilde H, g)$ with
$g \notin \operatorname{range}\tilde H$, which (3.7) as printed allows, the bound is false
(`LiuRoostaInexactNewtonMR.lemma_3_14_acute_printed_counterexample`).

**Generalization.** Assumptions 4 and 5 and the range $1 \le t \le \operatorname{rank}\tilde H$
are not needed, and $\varepsilon = 0$ is allowed.

Proof: $(\gamma - \varepsilon)\|v\| \le \|\tilde Hv\|$ on $\operatorname{range}\tilde H$ (the
acute case of Lemma 3.1), and `Krylov.IsMinResidual.norm_le_of_rangeInvariant`. -/
theorem lemma_3_14_acute {H H' : E →L[ℝ] E} {γ ε : ℝ} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hγ : ∀ v ∈ LinearMap.range (H : E →ₗ[ℝ] E), γ * ‖v‖ ≤ ‖H v‖) (hε : eq_2_1 H H' ε)
    (hε0 : 0 ≤ ε) (hεγ : ε < γ) (hr : rank H' = rank H) {g : E} {t : ℕ} {p : E}
    (hp : eq_3_7 H' g t p) : ‖p‖ ≤ ‖g‖ / (γ - ε) := by
  have hγε : 0 < γ - ε := sub_pos.2 hεγ
  have hpinv : ∀ y, ‖(H' : E →ₗ[ℝ] E).pinv y‖ ≤ 1 / (γ - ε) * ‖y‖ := fun y => by
    rw [one_div_mul_eq_div]
    exact hH.norm_pinv_apply_le_of_finrank_eq hH' hγ (eq_2_1.toLinearMap hε) hε0 hεγ hr y
  have hlow : ∀ v ∈ LinearMap.range (H' : E →ₗ[ℝ] E),
      (γ - ε) * ‖v‖ ≤ ‖(H' : E →ₗ[ℝ] E) v‖ := by
    intro v hv
    have := (hH'.norm_pinv_apply_le_iff (by positivity)).1 hpinv v hv
    rw [one_div_mul_eq_div, le_div_iff₀ hγε, mul_comm] at this
    exact this
  simpa using Krylov.IsMinResidual.norm_le_of_rangeInvariant hH' hγε hlow hp

/-! ### Theorem 3.16 -/

/-- **Theorem 3.16** of [liu2021convergence] with the conclusion of Lemma 3.14 as a hypothesis.
Under the standing hypotheses (`LiuRoostaInexactNewtonMR.StandingHypotheses`) for a run whose
direction rule implies (3.3) with tolerance $\theta$, the hypotheses of Lemma 2.4
($\tilde\nu > 0$) and Condition 2, if every direction satisfies $\|p_k\| \le \|g_k\|/\tilde\gamma$,
then for every $k$,
$$\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2, \qquad \eta = \max\Bigl\{0,
  \frac{4\rho\tilde\gamma^2(1 - \theta)}{L(x_0)}\Bigl((1 - \rho)(1 - \theta) -
  \frac{\varepsilon}{\tilde\gamma}\Bigr)\Bigr\} \in [0, 1].$$

**Correction.** The printed proof obtains $\|p_k\| \le \|g_k\|/\tilde\gamma$ from Lemma 3.14, which
is open in general (`LiuRoostaInexactNewtonMR.lemma_3_14`); here the bound is a hypothesis.

**Reading.** As in Theorem 3.4 (`LiuRoostaInexactNewtonMR.theorem_3_4`): the hypotheses of
Lemma 2.4 are $\tilde\nu > 0$, $g(x_0) \ne 0$ is assumed (it is needed for $\eta \le 1$), and the
step is the idealized largest admissible step of `NewtonMR.IsLineSearchStep`.

The rate $\eta$ is `NewtonMR.decreaseRate ρ (1 - θ) γ̃ (L x0) ε`. The proof is
`NewtonMR.IsRun.norm_gradient_sq_le` with sufficient-descent constant $a = 1 - \theta \le
\tilde\nu$. As for Theorem 3.4, the printed proof takes $\alpha_k \ge \hat\alpha$ although
$\hat\alpha$ may exceed $1$; `NewtonMR.norm_gradient_sq_step_le` closes this gap. -/
theorem theorem_3_16_of_norm_le {acute : Bool} {dir : (E →L[ℝ] E) → E → E → Prop} {f : E → ℝ}
    {L : E → ℝ} {γ ν ε C ρ θ : ℝ} {xs ps : ℕ → E} {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E}
    (hs : StandingHypotheses acute dir f L γ ν ε C ρ xs ps αs Hs)
    (hdir : ∀ H' g p, dir H' g p → eq_3_3 H' g θ p) (hν : 0 < nuTilde acute γ ν ε)
    (hθ : Condition2 acute γ ν ε θ)
    (hnorm : ∀ k, ‖ps k‖ ≤ ‖gradient f (xs k)‖ / gammaTilde acute γ ν ε C) (k : ℕ) :
    ‖gradient f (xs (k + 1))‖ ^ 2 ≤ (1 - NewtonMR.decreaseRate ρ (1 - θ)
        (gammaTilde acute γ ν ε C) (L (xs 0)) ε) * ‖gradient f (xs k)‖ ^ 2 ∧
      NewtonMR.decreaseRate ρ (1 - θ) (gammaTilde acute γ ν ε C) (L (xs 0)) ε ∈ Icc 0 1 := by
  obtain ⟨hgt, -, hntν, hν1, haL⟩ := hs.constants hν
  have ha : 0 < 1 - θ := by linarith [hθ.2]
  have haν : 1 - θ ≤ nuTilde acute γ ν ε := by linarith [hθ.1]
  have ha1 : 1 - θ ≤ 1 := haν.trans (hntν.trans hν1)
  have haL' : (1 - θ) * gammaTilde acute γ ν ε C ^ 2 ≤ L (xs 0) :=
    (mul_le_mul_of_nonneg_right haν (sq_nonneg _)).trans haL
  exact hs.norm_gradient_sq_succ_le ha ha1 hgt haL'
    (fun k => (hdir _ _ _ (hs.run.dir_spec k)).2) hnorm k

/-- **Theorem 3.16** of [liu2021convergence] (Algorithm 3.1 with inexact updates), with
Lemma 3.14 as a hypothesis (`LiuRoostaInexactNewtonMR.lemma_3_14`, open). Under the standing
hypotheses for a run with MINRES-QLP directions (`LiuRoostaInexactNewtonMR.MinresQLPUpdate θ`),
general perturbations, the hypotheses of Lemma 2.4 ($\tilde\nu > 0$) and Condition 2: for every
$k$, $\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2$ with
$$\eta = \max\Bigl\{0, \frac{4\rho\tilde\gamma^2(1 - \theta)}{L(x_0)}\Bigl((1 - \rho)(1 - \theta) -
  \frac{\varepsilon}{\tilde\gamma}\Bigr)\Bigr\} \in [0, 1]$$
and the general $\tilde\gamma$ of Lemma 3.1.

**Correction.** The printed proof rests on Lemma 3.14, which is open in general; the statement
takes it as a hypothesis. The acute case is unconditional
(`LiuRoostaInexactNewtonMR.theorem_3_16_acute`).

**Reading.** As in Theorem 3.4: the hypotheses of Lemma 2.4 are $\tilde\nu > 0$, $g(x_0) \ne 0$
is assumed, and the step is the idealized largest admissible step.

Proof: `LiuRoostaInexactNewtonMR.theorem_3_16_of_norm_le` with the bound of Lemma 3.14. -/
theorem theorem_3_16 (h : lemma_3_14.{u}) {f : E → ℝ} {L : E → ℝ} {γ ν ε C ρ θ : ℝ}
    {xs ps : ℕ → E} {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E}
    (hs : StandingHypotheses false (MinresQLPUpdate θ) f L γ ν ε C ρ xs ps αs Hs)
    (hν : 0 < nuTilde false γ ν ε) (hθ : Condition2 false γ ν ε θ) (k : ℕ) :
    ‖gradient f (xs (k + 1))‖ ^ 2 ≤ (1 - NewtonMR.decreaseRate ρ (1 - θ)
        (gammaTilde false γ ν ε C) (L (xs 0)) ε) * ‖gradient f (xs k)‖ ^ 2 ∧
      NewtonMR.decreaseRate ρ (1 - θ) (gammaTilde false γ ν ε C) (L (xs 0)) ε ∈ Icc 0 1 := by
  refine theorem_3_16_of_norm_le hs (fun _ _ _ hp => hp.1) hν hθ (fun k => ?_) k
  obtain ⟨-, t, ht1, ht2, hp⟩ := hs.run.dir_spec k
  exact h E _ _ γ ν ε C _ t _ (hs.assumption1.isSymmetric (xs k)) (hs.run.isSymmetric k)
    (hs.assumption3.2 (xs k)) hs.assumption4.pos hs.assumption4.le_one
    (lemma_1_1 hs.assumption4 (xs k)).2 (hs.eq_2_1 k) hs.eps_pos
    (hs.eps_lt hν) (hs.assumption5 k) ht1 ht2 hp

/-- **Theorem 3.16** of [liu2021convergence] for acute perturbations. Under the standing
hypotheses for a run with MINRES-QLP directions (`LiuRoostaInexactNewtonMR.MinresQLPUpdate θ`)
and $\operatorname{rank}\tilde H_k = \operatorname{rank} H(x_k)$ for every $k$, the hypotheses of
Lemma 2.4 ($\tilde\nu = \nu - 2\varepsilon/\gamma > 0$) and Condition 2: for every $k$,
$\|g_{k+1}\|^2 \le (1 - \eta)\|g_k\|^2$ with the rate of Theorem 3.16 for
$\tilde\gamma = \gamma - \varepsilon$, and $\eta \in [0, 1]$.

**Reading.** As in Theorem 3.4: $g(x_0) \ne 0$ is assumed, and the step is the idealized largest
admissible step.

Proof: `LiuRoostaInexactNewtonMR.theorem_3_16_of_norm_le` and
`LiuRoostaInexactNewtonMR.lemma_3_14_acute`; it does not depend on the open general case of
Lemma 3.14. -/
theorem theorem_3_16_acute {f : E → ℝ} {L : E → ℝ} {γ ν ε C ρ θ : ℝ} {xs ps : ℕ → E}
    {αs : ℕ → ℝ} {Hs : ℕ → E →L[ℝ] E}
    (hs : StandingHypotheses true (MinresQLPUpdate θ) f L γ ν ε C ρ xs ps αs Hs)
    (hν : 0 < nuTilde true γ ν ε) (hθ : Condition2 true γ ν ε θ) (k : ℕ) :
    ‖gradient f (xs (k + 1))‖ ^ 2 ≤
        (1 - NewtonMR.decreaseRate ρ (1 - θ) (γ - ε) (L (xs 0)) ε) * ‖gradient f (xs k)‖ ^ 2 ∧
      NewtonMR.decreaseRate ρ (1 - θ) (γ - ε) (L (xs 0)) ε ∈ Icc 0 1 := by
  refine theorem_3_16_of_norm_le hs (fun _ _ _ hp => hp.1) hν hθ (fun k => ?_) k
  obtain ⟨-, t, -, -, hp⟩ := hs.run.dir_spec k
  exact lemma_3_14_acute (hs.assumption1.isSymmetric (xs k)) (hs.run.isSymmetric k)
    (hs.assumption3.2 (xs k)) (hs.eq_2_1 k) hs.eps_pos.le (hs.eps_lt hν) (hs.rank_eq rfl k) hp

/-- **Remark 3.17** of [liu2021convergence]. With $\theta = 1 - \tilde\nu$, the rate of
Theorem 3.16 equals the rate of Theorem 3.4:
`NewtonMR.decreaseRate ρ (1 - θ) γ̃ L ε = NewtonMR.decreaseRate ρ ν̃ γ̃ L ε`. -/
theorem remark_3_17 {ρ θ ν' γ' L ε : ℝ} (hθ : θ = 1 - ν') :
    NewtonMR.decreaseRate ρ (1 - θ) γ' L ε = NewtonMR.decreaseRate ρ ν' γ' L ε := by
  rw [hθ, sub_sub_cancel]

/-! ### Theorem 3.18 -/

/-- **Theorem 3.18** of [liu2021convergence] with the conclusion of Lemma 3.14 as a hypothesis.
Let $f$ be of class $C^2$ with a Lipschitz Hessian (1.4b) with constant $L_H$, let $\tilde H$ be
a symmetric approximation of $H(x)$ with (2.1), $\varepsilon \ge 0$, let $\tilde\gamma > 0$, and
let $p$ be a MINRES-QLP iterate (3.7) for $(\tilde H, g(x))$ satisfying (3.3) with tolerance
$\theta$ and $\|p\| \le \|g(x)\|/\tilde\gamma$. Then
$$\|g(x + p)\| \le \frac{L_H}{2\tilde\gamma^2}\|g(x)\|^2 + \Bigl(\frac{\varepsilon}{\tilde\gamma} +
  \sqrt\theta\Bigr)\|g(x)\| .$$

**Correction.** The printed proof obtains $\|p\| \le \|g(x)\|/\tilde\gamma$ from Lemma 3.14, which
is open in general; here the bound is a hypothesis.

**Reading.** "Assumption 2 replaced with (1.4b)" is read as: $f$ is of class $C^2$ and (1.4b)
holds; the proof uses a Taylor bound in place of the integral mean-value form.

Proof: (3.8b) from `LiuRoostaInexactNewtonMR.lemma_3_11` and `NewtonMR.norm_gradient_add_le`. -/
theorem theorem_3_18_of_norm_le {f : E → ℝ} {LH ε θ γ' : ℝ} (hf : ContDiff ℝ 2 f)
    (hLH : eq_1_4b f LH) {x : E} {H' : E →L[ℝ] E} (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hε : eq_2_1 (hessianOperator f x) H' ε) (hε0 : 0 ≤ ε) (hγ' : 0 < γ') {t : ℕ} {p : E}
    (hp7 : eq_3_7 H' (gradient f x) t p) (hp3 : eq_3_3 H' (gradient f x) θ p)
    (hnorm : ‖p‖ ≤ ‖gradient f x‖ / γ') :
    ‖gradient f (x + p)‖ ≤
      LH / (2 * γ' ^ 2) * ‖gradient f x‖ ^ 2 + (ε / γ' + √θ) * ‖gradient f x‖ :=
  NewtonMR.norm_gradient_add_le (fun _ _ => hf.contDiffAt) (fun y _ => hLH.2 y x) hLH.1 hε hε0
    hγ' hnorm (by rw [add_comm]; exact (lemma_3_11 hH' hp7 hp3).2)

/-- **Theorem 3.18** of [liu2021convergence] (unit step, inexact updates), with Lemma 3.14 as a
hypothesis (`LiuRoostaInexactNewtonMR.lemma_3_14`, open). Let $f$ be of class $C^2$ with
Assumptions 3 and 4 and a Lipschitz Hessian (1.4b), let $\tilde H$ be a symmetric approximation
of $H(x)$ with (2.1), $0 < \varepsilon < \gamma$, and Assumption 5, and let $p$ be the $t$-th
MINRES-QLP iterate (3.7), $1 \le t \le \operatorname{rank}\tilde H$, satisfying (3.3) with
tolerance $\theta$. Then with the general $\tilde\gamma$ of Lemma 3.1,
$$\|g(x + p)\| \le \frac{L_H}{2\tilde\gamma^2}\|g(x)\|^2 + \Bigl(\frac{\varepsilon}{\tilde\gamma} +
  \sqrt\theta\Bigr)\|g(x)\| .$$

**Correction.** The printed proof rests on Lemma 3.14, which is open in general; the statement
takes it as a hypothesis. The acute case is unconditional
(`LiuRoostaInexactNewtonMR.theorem_3_18_acute`).

**Reading.** "Assumption 2 replaced with (1.4b)" is read as: $f$ is of class $C^2$ and (1.4b)
holds.

**Generalization.** The source assumes the hypotheses of Theorem 3.16, including those of
Lemma 2.4 and Condition 2. Here only $\varepsilon < \gamma$ is assumed, and $\theta$ is
arbitrary. -/
theorem theorem_3_18 (h : lemma_3_14.{u}) {f : E → ℝ} {LH γ ν ε C θ : ℝ} (hf : ContDiff ℝ 2 f)
    (hLH : eq_1_4b f LH) (h3 : Assumption3 f γ) (h4 : Assumption4 f ν) {x : E}
    {H' : E →L[ℝ] E} (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (hε : eq_2_1 (hessianOperator f x) H' ε) (hε0 : 0 < ε) (hεγ : ε < γ)
    (h5 : Assumption5 H' ε C) {t : ℕ} {p : E} (ht1 : 1 ≤ t) (ht2 : t ≤ rank H')
    (hp7 : eq_3_7 H' (gradient f x) t p) (hp3 : eq_3_3 H' (gradient f x) θ p) :
    ‖gradient f (x + p)‖ ≤ LH / (2 * gammaTilde false γ ν ε C ^ 2) * ‖gradient f x‖ ^ 2 +
      (ε / gammaTilde false γ ν ε C + √θ) * ‖gradient f x‖ := by
  have hH := Optimization.hessianOperator_isSymmetric (hf.contDiffAt (x := x))
  obtain ⟨hgt, -⟩ := gammaTilde_pos_le false (ν := ν) hε0 hεγ (zero_le_one.trans h5.1)
  exact theorem_3_18_of_norm_le hf hLH hH' hε hε0.le hgt hp7 hp3
    (h E _ _ γ ν ε C _ t p hH hH' (h3.2 x) h4.pos h4.le_one (lemma_1_1 h4 x).2 hε hε0 hεγ h5
      ht1 ht2 hp7)

/-- **Theorem 3.18** of [liu2021convergence] for acute perturbations. Let $f$ be of class $C^2$
with Assumption 3 and a Lipschitz Hessian (1.4b) with constant $L_H$, let $\tilde H$ be a
symmetric approximation of $H(x)$ with (2.1), $0 \le \varepsilon < \gamma$, and
$\operatorname{rank}\tilde H = \operatorname{rank} H(x)$, and let $p$ be a MINRES-QLP iterate
(3.7) for $(\tilde H, g(x))$, for any $t$, satisfying (3.3) with tolerance $\theta$. Then
$$\|g(x + p)\| \le \frac{L_H}{2(\gamma - \varepsilon)^2}\|g(x)\|^2 +
  \Bigl(\frac{\varepsilon}{\gamma - \varepsilon} + \sqrt\theta\Bigr)\|g(x)\| .$$

**Reading.** "Assumption 2 replaced with (1.4b)" is read as: $f$ is of class $C^2$ and (1.4b)
holds.

**Generalization.** The source assumes the hypotheses of Theorem 3.16: Assumptions 1–5,
$\varepsilon > 0$, the hypotheses of Lemma 2.4, Condition 2, and
$1 \le t \le \operatorname{rank}\tilde H$. Here Assumptions 4 and 5, the hypotheses of Lemma 2.4,
Condition 2 and the range of $t$ are dropped, and $\varepsilon = 0$ is allowed.

Proof: `LiuRoostaInexactNewtonMR.theorem_3_18_of_norm_le` and
`LiuRoostaInexactNewtonMR.lemma_3_14_acute`; it does not depend on the open general case of
Lemma 3.14. -/
theorem theorem_3_18_acute {f : E → ℝ} {LH γ ε θ : ℝ} (hf : ContDiff ℝ 2 f)
    (hLH : eq_1_4b f LH) (h3 : Assumption3 f γ) {x : E} {H' : E →L[ℝ] E}
    (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric) (hε : eq_2_1 (hessianOperator f x) H' ε)
    (hε0 : 0 ≤ ε) (hεγ : ε < γ) (hacute : rank H' = rank (hessianOperator f x)) {t : ℕ} {p : E}
    (hp7 : eq_3_7 H' (gradient f x) t p) (hp3 : eq_3_3 H' (gradient f x) θ p) :
    ‖gradient f (x + p)‖ ≤ LH / (2 * (γ - ε) ^ 2) * ‖gradient f x‖ ^ 2 +
      (ε / (γ - ε) + √θ) * ‖gradient f x‖ := by
  have hH := Optimization.hessianOperator_isSymmetric (hf.contDiffAt (x := x))
  exact theorem_3_18_of_norm_le hf hLH hH' hε hε0 (sub_pos.2 hεγ) hp7 hp3
    (lemma_3_14_acute hH hH' (h3.2 x) hε hε0 hεγ hacute hp7)

/-- **Remark 3.19** of [liu2021convergence]. With $\theta = 1 - \tilde\nu$, the constant
$c_2 = \varepsilon/\tilde\gamma + \sqrt\theta$ of Theorem 3.18 equals the constant
$\varepsilon/\tilde\gamma + \sqrt{1 - \tilde\nu}$ of Theorem 3.8 (and $c_1 = L_H/(2\tilde\gamma^2)$
is the same in both). -/
theorem remark_3_19 {θ ν' γ' ε : ℝ} (hθ : θ = 1 - ν') :
    ε / γ' + √θ = ε / γ' + √(1 - ν') := by
  rw [hθ]

end LiuRoostaInexactNewtonMR
