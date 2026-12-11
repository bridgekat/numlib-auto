/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.GeneralizedInverse.MoorePenrose
import Numlib.Optimization.LineSearch.Backtracking
import Numlib.Optimization.Optimality.Approximate

/-!
# Newton-MR: the auxiliary objective, the assumptions and the iteration

Let $E$ be a real Hilbert space, finite-dimensional where the pseudoinverse appears, and let
$f : E \to \mathbb{R}$. Write $g(x) = \nabla f(x)$ and $H(x)$ = `Optimization.hessianOperator f x`.
Newton-MR [roosta2022newton] minimizes the auxiliary objective $h(x) = \frac12\|g(x)\|^2$, whose
gradient is $H(x) g(x)$, along the minimum-norm solution $p = -H^\dagger g$ of the least-squares
problem $\min_p \|H p + g\|$, or along an inexact solution of it, with an Armijo line search on
$\|g\|^2$. Every object of this module takes an arbitrary operator $\tilde H$ in place of $H(x)$,
so that the exact method ($\tilde H = H(x)$) and the inexact-Hessian method of
[liu2021convergence] are one method; the convergence theory is in
`Numlib.Optimization.NewtonMR.InexactHessian`. The module fixes the vocabulary of
[roosta2022newton] in the notation of Sections 1 and 3.1 of [liu2021convergence]:

* the assumptions: moral smoothness (1.5), pseudoinverse regularity (1.6), equivalently (1.7),
  and the gradient–Hessian null-space property (1.8) with its consequence (1.9);
* the exact direction $p = -\tilde H^\dagger g$ (3.1), the inexactness condition (3.3), the
  Armijo condition (3.4) on $\|g\|^2$ and line-search steps;
* the iteration (Algorithm 3.1 of [liu2021convergence]) as a predicate on sequences;
* the two analytic facts that every convergence proof uses: the descent bound (3.5) for
  $\|g\|^2$ and the lower bound $\nu\gamma^2 \le L$ on the moral-smoothness constant
  (Remark 5 of [roosta2022newton]).

This variant of Newton-MR is the one for invex problems. The variant of [liu2023newton] for
nonconvex problems decreases $f$ itself and uses directions of nonpositive curvature found by
MINRES.

## Main definitions

* `NewtonMR.auxObjective`: the auxiliary objective $h = \frac12\|\nabla f\|^2$, (1.3).
* `NewtonMR.IsMorallySmooth`: moral smoothness (1.5) at $x_0$ with constant $L$.
* `NewtonMR.IsPseudoinverseRegular`: pseudoinverse regularity (1.6) with constant $\gamma$.
* `NewtonMR.HasGradientHessianNullSpace`: the gradient–Hessian null-space property (1.8).
* `NewtonMR.exactDirection`: the exact direction $-\tilde H^\dagger g$, (3.1).
* `NewtonMR.IsInexactDirection`: the inexactness condition (3.3).
* `NewtonMR.IsArmijo` and `NewtonMR.IsLineSearchStep`: the Armijo condition (3.4) and the steps
  that a line search for it returns.
* `NewtonMR.IsRun`: a run of Algorithm 3.1 of [liu2021convergence].

## Main results

* `NewtonMR.hasGradientAt_auxObjective`: $\nabla h(x) = H(x) g(x)$ for twice differentiable $f$.
* `NewtonMR.isMorallySmooth_of_lipschitz`: Lipschitz gradient and Hessian give moral smoothness
  with constant $L_g^2 + L_H \|g(x_0)\|$.
* `NewtonMR.isPseudoinverseRegular_iff_norm_pinv_le`: (1.6) is equivalent to
  $\|H(x)^\dagger\| \le 1/\gamma$, (1.7).
* `NewtonMR.HasGradientHessianNullSpace.norm_sq_le`: (1.9), Lemma 1.1 of [liu2021convergence].
* `NewtonMR.exactDirection_spec`: $p = -\tilde H^\dagger g$ lies in the range of $\tilde H$, and
  $\langle p, \tilde H g\rangle = -\|\tilde P g\|^2$ and $g + \tilde H p = g - \tilde P g$.
* `NewtonMR.exactDirection_isMinNormLeastSquaresSolution`: $p = -\tilde H^\dagger g$ is the
  minimum-norm minimizer of $\|\tilde H p + g\|$, (3.2).
* `NewtonMR.exists_isLineSearchStep` and `NewtonMR.exists_isRun`: line-search steps and runs
  exist when the gradient is continuous.
* `NewtonMR.isInexactDirection_exactDirection`: the exact direction satisfies (3.3).
* `NewtonMR.norm_gradient_sq_le_of_isMorallySmooth`: the descent bound (3.5).
* `NewtonMR.mul_sq_le_of_isMorallySmooth`: $\nu \gamma^2 \le L$.

## Implementation notes

* "Twice differentiable" (Assumption 1 of [liu2021convergence]) is `Differentiable ℝ f` together
  with `Differentiable ℝ (gradient f)`; no continuity of the Hessian is assumed. The Hessian is
  then symmetric by `Optimization.hessianOperator_isSymmetric_of_differentiable`.
* Approximate Hessians are continuous linear maps `H' : E →L[ℝ] E`, along a run a family
  `ℕ → E →L[ℝ] E`. The pseudoinverse is `LinearMap.pinv` of
  `Numlib.LinearAlgebra.GeneralizedInverse.MoorePenrose`, applied to the underlying linear map.
* The orthogonal projection onto $\operatorname{range} H(x)$ is `NewtonMR.rangeProj f x`, the
  projection `Submodule.starProjection` of the range.
* `NewtonMR.IsArmijo` is `LineSearch.Armijo` for the auxiliary objective with the model slope
  $p \mapsto \langle \tilde H g(x), p\rangle$ in place of $h'(x)$, so that (3.4) reads
  $h(x + \alpha p) \le h(x) + \rho \alpha \langle p, \tilde H g(x)\rangle$; `NewtonMR.isArmijo_iff`
  gives the form on $\|g\|^2$.
* A line-search step $\alpha$ for $(x, p)$ satisfies $0 \le \alpha \le 1$ and (3.4), and is at
  least every $\beta \in [0, 1]$ such that (3.4) holds on all of $[0, \beta]$. This models "find
  $\alpha_k$ such that (3.4) holds" as the analysis of the source uses it. The largest admissible
  step in $(0, 1]$ is such a step; backtracking with a factor $\zeta$ would add a factor $\zeta$ to
  the step bounds.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace NewtonMR

open Optimization (hessianOperator hessianOperator_isSymmetric_of_differentiable)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x x₀ : E} {L : ℝ}

/-! ### The auxiliary objective -/

/-- The **auxiliary objective** of Newton-MR, (1.3) of [liu2021convergence]: for
$f : E \to \mathbb{R}$,
$$h(x) = \frac12 \|\nabla f(x)\|^2 .$$
Its global minimizers are the stationary points of $f$. -/
noncomputable def auxObjective (f : E → ℝ) (x : E) : ℝ := ‖gradient f x‖ ^ 2 / 2

/-- The auxiliary objective is $h(x) = \frac12 \|\nabla f(x)\|^2$. -/
theorem auxObjective_apply (f : E → ℝ) (x : E) : auxObjective f x = ‖gradient f x‖ ^ 2 / 2 := rfl

/-- **Gradient of the auxiliary objective.** Let $f : E \to \mathbb{R}$ be differentiable at every
point of a neighbourhood of $x$, with the gradient $g = \nabla f$ differentiable at $x$. Then the
auxiliary objective $h = \frac12\|g\|^2$ has at $x$ the gradient
$$\nabla h(x) = H(x)\, g(x),$$
where $H(x)$ = `Optimization.hessianOperator f x`. The Hessian is symmetric by
`Optimization.hessianOperator_isSymmetric_of_differentiable`, so $H(x)^* g(x) = H(x) g(x)$. -/
theorem hasGradientAt_auxObjective (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) x) :
    HasGradientAt (auxObjective f) (hessianOperator f x (gradient f x)) x := by
  have hH := hessianOperator_isSymmetric_of_differentiable hf hg
  have h := (hg.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  · funext y
    simp [auxObjective_apply, div_eq_inv_mul]
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply, smul_eq_mul]
    rw [← hessianOperator]
    have := hH (gradient f x) v
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this]
    ring

/-- If $f$ and its gradient are differentiable everywhere, then the gradient of the auxiliary
objective is $\nabla h(y) = H(y)\, g(y)$ at every $y$. -/
theorem gradient_auxObjective (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (y : E) : gradient (auxObjective f) y = hessianOperator f y (gradient f y) :=
  (hasGradientAt_auxObjective (Eventually.of_forall hf) (hg y)).gradient

/-! ### The assumptions on the objective -/

/-- **Moral smoothness** at $x_0$ with constant $L$, (1.5) of [liu2021convergence]: for every $x$
in the sublevel set $\mathcal{X}_0 = \{x : \|g(x)\| \le \|g(x_0)\|\}$ and every $y \in E$,
$$\|H(y) g(y) - H(x) g(x)\| \le L \|y - x\|,$$
where $g = \nabla f$ and $H$ = `Optimization.hessianOperator f`. -/
def IsMorallySmooth (f : E → ℝ) (x₀ : E) (L : ℝ) : Prop :=
  ∀ x, ‖gradient f x‖ ≤ ‖gradient f x₀‖ → ∀ y,
    ‖hessianOperator f y (gradient f y) - hessianOperator f x (gradient f x)‖ ≤ L * ‖y - x‖

/-- Moral smoothness is monotone in the constant: if $f$ is morally smooth at $x_0$ with constant
$L$ and $L \le L'$, then also with constant $L'$. -/
theorem IsMorallySmooth.mono {L' : ℝ} (h : IsMorallySmooth f x₀ L) (hL : L ≤ L') :
    IsMorallySmooth f x₀ L' := fun x hx y =>
  (h x hx y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- On a nontrivial space, the constant of moral smoothness is nonnegative. -/
theorem IsMorallySmooth.nonneg [Nontrivial E] (h : IsMorallySmooth f x₀ L) : 0 ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h1 := h x₀ le_rfl (x₀ + v)
  rw [add_sub_cancel_left] at h1
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (norm_pos_iff.2 hv)

/-- **Lipschitz gradient and Hessian give moral smoothness** (Lemma 1 of [roosta2022newton]). Let
$f : E \to \mathbb{R}$ have an $L_g$-Lipschitz gradient, (1.4a) of [liu2021convergence], with
$L_g \ge 0$, and an $L_H$-Lipschitz Hessian operator, (1.4b):
$$\|g(x) - g(y)\| \le L_g \|x - y\|, \qquad \|H(x) - H(y)\| \le L_H \|x - y\|$$
for all $x, y$. Then $f$ is morally smooth at every $x_0$ with constant
$L_g^2 + L_H \|g(x_0)\|$.

No differentiability is assumed: the Hessian operator is the derivative of the gradient, which
has norm at most $L_g$ wherever it exists, and is $0$ elsewhere. -/
theorem isMorallySmooth_of_lipschitz {Lg LH : ℝ} (hLg : 0 ≤ Lg)
    (hg : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lg * ‖x - y‖)
    (hH : ∀ x y, ‖hessianOperator f x - hessianOperator f y‖ ≤ LH * ‖x - y‖) (x₀ : E) :
    IsMorallySmooth f x₀ (Lg ^ 2 + LH * ‖gradient f x₀‖) := by
  intro x hx y
  have hHy : ‖hessianOperator f y‖ ≤ Lg :=
    norm_fderiv_le_of_lip' ℝ hLg (Eventually.of_forall fun z => hg z y)
  have h1 : ‖hessianOperator f y (gradient f y - gradient f x)‖ ≤ Lg * (Lg * ‖y - x‖) :=
    (ContinuousLinearMap.le_of_opNorm_le _ hHy _).trans
      (mul_le_mul_of_nonneg_left (hg y x) hLg)
  have h2 : ‖(hessianOperator f y - hessianOperator f x) (gradient f x)‖ ≤
      LH * ‖y - x‖ * ‖gradient f x₀‖ :=
    (ContinuousLinearMap.le_of_opNorm_le _ (hH y x) _).trans
      (mul_le_mul_of_nonneg_left hx ((norm_nonneg _).trans (hH y x)))
  have hsplit : hessianOperator f y (gradient f y) - hessianOperator f x (gradient f x) =
      hessianOperator f y (gradient f y - gradient f x) +
        (hessianOperator f y - hessianOperator f x) (gradient f x) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Lg * (Lg * ‖y - x‖) + LH * ‖y - x‖ * ‖gradient f x₀‖ := add_le_add h1 h2
    _ = _ := by ring

/-- **Pseudoinverse regularity** with constant $\gamma$, (1.6) of [liu2021convergence]: for every
$x$ and every $p \in \operatorname{range} H(x)$,
$$\gamma \|p\| \le \|H(x) p\|,$$
where $H$ = `Optimization.hessianOperator f`. -/
def IsPseudoinverseRegular (f : E → ℝ) (γ : ℝ) : Prop :=
  ∀ x, ∀ p ∈ LinearMap.range (hessianOperator f x : E →ₗ[ℝ] E),
    γ * ‖p‖ ≤ ‖hessianOperator f x p‖

/-- Pseudoinverse regularity is antitone in the constant: if $f$ is pseudoinverse regular with
constant $\gamma$ and $\gamma' \le \gamma$, then also with constant $\gamma'$. -/
theorem IsPseudoinverseRegular.mono {γ γ' : ℝ} (h : IsPseudoinverseRegular f γ) (hγ : γ' ≤ γ) :
    IsPseudoinverseRegular f γ' := fun x p hp =>
  (mul_le_mul_of_nonneg_right hγ (norm_nonneg p)).trans (h x p hp)

section NullSpace

variable [FiniteDimensional ℝ E]

/-- The orthogonal projection $P_x$ of $E$ onto the range of the Hessian $H(x)$. -/
noncomputable abbrev rangeProj (f : E → ℝ) (x : E) : E →L[ℝ] E :=
  (LinearMap.range (hessianOperator f x : E →ₗ[ℝ] E)).starProjection

/-- The **gradient–Hessian null-space property** with constant $\nu$, (1.8) of
[liu2021convergence]: $0 < \nu \le 1$, and for every $x$, with $P$ the orthogonal projection onto
$\operatorname{range} H(x)$ and $g = \nabla f(x)$,
$$\|g - P g\|^2 \le \frac{1 - \nu}{\nu} \|P g\|^2 .$$
The source writes $\|U^\top g\|$ and $\|U_\perp^\top g\|$ for orthonormal bases $U$, $U_\perp$ of
$\operatorname{range} H(x)$ and its orthogonal complement; these are $\|P g\|$ and $\|g - P g\|$. -/
structure HasGradientHessianNullSpace (f : E → ℝ) (ν : ℝ) : Prop where
  /-- The constant is positive. -/
  pos : 0 < ν
  /-- The constant is at most $1$. -/
  le_one : ν ≤ 1
  /-- The inequality (1.8) at every point. -/
  norm_sub_sq_le : ∀ x, ‖gradient f x - rangeProj f x (gradient f x)‖ ^ 2 ≤
    (1 - ν) / ν * ‖rangeProj f x (gradient f x)‖ ^ 2

/-- Pythagoras for the projection onto the range of the Hessian:
$\|g\|^2 = \|P g\|^2 + \|g - P g\|^2$. -/
theorem norm_sq_eq_rangeProj (f : E → ℝ) (x v : E) :
    ‖v‖ ^ 2 = ‖rangeProj f x v‖ ^ 2 + ‖v - rangeProj f x v‖ ^ 2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection v
    (LinearMap.range (hessianOperator f x : E →ₗ[ℝ] E))
  rw [Submodule.starProjection_orthogonal_val] at h
  simpa [rangeProj] using h

/-- **Lemma 1.1** of [liu2021convergence] (Lemma 4 of [roosta2022newton]). Under the
gradient–Hessian null-space property with constant $\nu$, for every $x$, with $P$ the orthogonal
projection onto $\operatorname{range} H(x)$ and $g = \nabla f(x)$,
$$\|P g\|^2 \ge \nu \|g\|^2, \qquad \|g - P g\|^2 \le (1 - \nu) \|g\|^2 ,$$
which are (1.9a) and (1.9b). The converse is `NewtonMR.hasGradientHessianNullSpace_iff`. -/
theorem HasGradientHessianNullSpace.norm_sq_le {ν : ℝ} (h : HasGradientHessianNullSpace f ν)
    (x : E) :
    ν * ‖gradient f x‖ ^ 2 ≤ ‖rangeProj f x (gradient f x)‖ ^ 2 ∧
      ‖gradient f x - rangeProj f x (gradient f x)‖ ^ 2 ≤ (1 - ν) * ‖gradient f x‖ ^ 2 := by
  have hP := norm_sq_eq_rangeProj f x (gradient f x)
  have h1 := h.norm_sub_sq_le x
  have hν := h.pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hν] at h1
  constructor <;> nlinarith

/-- For $0 < \nu \le 1$, the gradient–Hessian null-space property (1.8) of [liu2021convergence]
holds with constant $\nu$ if and only if $\nu \|g(x)\|^2 \le \|P_x g(x)\|^2$ for every $x$, where
$P_x$ is the orthogonal projection onto $\operatorname{range} H(x)$, that is, (1.9a). -/
theorem hasGradientHessianNullSpace_iff {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    HasGradientHessianNullSpace f ν ↔
      ∀ x, ν * ‖gradient f x‖ ^ 2 ≤ ‖rangeProj f x (gradient f x)‖ ^ 2 := by
  refine ⟨fun h x => (h.norm_sq_le x).1, fun h => ⟨hν, hν1, fun x => ?_⟩⟩
  have hP := norm_sq_eq_rangeProj f x (gradient f x)
  have h1 := h x
  rw [div_mul_eq_mul_div, le_div_iff₀ hν]
  nlinarith

end NullSpace

/-! ### Directions, the Armijo condition and the line search -/

/-- The **inexactness condition** (3.3) of [liu2021convergence] with tolerance $\theta$, for an
approximate Hessian $\tilde H$ and a gradient $g$: the direction $p$ satisfies
$$p \in \operatorname{range} \tilde H, \qquad
  \langle p, \tilde H g \rangle \le -(1 - \theta) \|g\|^2 .$$
-/
def IsInexactDirection (H' : E →L[ℝ] E) (g : E) (θ : ℝ) (p : E) : Prop :=
  p ∈ LinearMap.range (H' : E →ₗ[ℝ] E) ∧ ⟪p, H' g⟫ ≤ -(1 - θ) * ‖g‖ ^ 2

omit [CompleteSpace E] in
/-- A direction satisfying the inexactness condition (3.3) lies in the range of $\tilde H$. -/
theorem IsInexactDirection.mem_range {H' : E →L[ℝ] E} {g p : E} {θ : ℝ}
    (h : IsInexactDirection H' g θ p) : p ∈ LinearMap.range (H' : E →ₗ[ℝ] E) :=
  h.1

omit [CompleteSpace E] in
/-- A direction satisfying the inexactness condition (3.3) has sufficient descent:
$\langle p, \tilde H g\rangle \le -(1 - \theta)\|g\|^2$. -/
theorem IsInexactDirection.inner_le {H' : E →L[ℝ] E} {g p : E} {θ : ℝ}
    (h : IsInexactDirection H' g θ p) : ⟪p, H' g⟫ ≤ -(1 - θ) * ‖g‖ ^ 2 :=
  h.2

/-- The **Armijo condition** (3.4) of [liu2021convergence] on $\|g\|^2$, with parameter $\rho$,
approximate Hessian $\tilde H$, point $x$, direction $p$ and step $\alpha$:
$$\|g(x + \alpha p)\|^2 \le \|g(x)\|^2 + 2 \rho \alpha \langle p, \tilde H g(x) \rangle,$$
where $g = \nabla f$. It is the Armijo condition `LineSearch.Armijo` for the auxiliary objective
$h = \frac12 \|g\|^2$ with the model slope $p \mapsto \langle \tilde H g(x), p \rangle$ in place of
the derivative $h'(x)$; `NewtonMR.isArmijo_iff` gives the displayed form. -/
def IsArmijo (f : E → ℝ) (H' : E →L[ℝ] E) (ρ : ℝ) (x p : E) (α : ℝ) : Prop :=
  LineSearch.Armijo (auxObjective f) (fun _ => innerSL ℝ (H' (gradient f x))) ρ x p α

/-- The Armijo condition (3.4) of [liu2021convergence] in the form
$\|g(x + \alpha p)\|^2 \le \|g(x)\|^2 + 2 \rho \alpha \langle p, \tilde H g(x) \rangle$. -/
theorem isArmijo_iff {H' : E →L[ℝ] E} {ρ α : ℝ} {p : E} :
    IsArmijo f H' ρ x p α ↔
      ‖gradient f (x + α • p)‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 + 2 * ρ * α * ⟪p, H' (gradient f x)⟫ := by
  rw [IsArmijo, LineSearch.Armijo, auxObjective_apply, auxObjective_apply, innerSL_apply_apply,
    real_inner_comm]
  constructor <;> intro h <;> linarith

/-- A **line-search step** for the Armijo condition (3.4) of [liu2021convergence]: a step
$\alpha$ with $0 \le \alpha \le 1$ that satisfies (3.4), and that is at least every
$\beta \in [0, 1]$ such that (3.4) holds for all steps in $[0, \beta]$.

This models "find $\alpha_k$ such that (3.4) holds" of Algorithm 3.1 as its analysis uses it: the
step is not shorter than any interval of admissible steps starting at $0$. -/
structure IsLineSearchStep (f : E → ℝ) (H' : E →L[ℝ] E) (ρ : ℝ) (x p : E) (α : ℝ) : Prop where
  /-- The step is nonnegative. -/
  nonneg : 0 ≤ α
  /-- The step is at most $1$. -/
  le_one : α ≤ 1
  /-- The step satisfies the Armijo condition (3.4). -/
  isArmijo : IsArmijo f H' ρ x p α
  /-- The step is at least every $\beta \in [0, 1]$ such that (3.4) holds on $[0, \beta]$. -/
  le_of_forall : ∀ β ∈ Icc (0 : ℝ) 1, (∀ α' ∈ Icc 0 β, IsArmijo f H' ρ x p α') → β ≤ α

/-- The Armijo condition (3.4) holds at the step $0$. -/
theorem isArmijo_zero {H' : E →L[ℝ] E} {ρ : ℝ} {p : E} : IsArmijo f H' ρ x p 0 := by
  rw [isArmijo_iff]
  simp

/-- If the gradient is continuous, the set of steps $\alpha$ satisfying the Armijo condition (3.4)
is closed. -/
theorem isClosed_setOf_isArmijo (hg : Continuous (gradient f)) (H' : E →L[ℝ] E) (ρ : ℝ)
    (x p : E) : IsClosed {α : ℝ | IsArmijo f H' ρ x p α} := by
  simp only [isArmijo_iff]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- **Existence of line-search steps.** Let the gradient $g = \nabla f$ be continuous. Then for
every approximate Hessian $\tilde H$, parameter $\rho$, point $x$ and direction $p$ there is a
line-search step (`NewtonMR.IsLineSearchStep`): the supremum of the $\beta \in [0, 1]$ such that
the Armijo condition (3.4) holds on $[0, \beta]$. It satisfies (3.4) since the set of admissible
steps is closed (`NewtonMR.isClosed_setOf_isArmijo`). -/
theorem exists_isLineSearchStep (hg : Continuous (gradient f)) (H' : E →L[ℝ] E) (ρ : ℝ)
    (x p : E) : ∃ α, IsLineSearchStep f H' ρ x p α := by
  set S := {β ∈ Icc (0 : ℝ) 1 | ∀ α' ∈ Icc 0 β, IsArmijo f H' ρ x p α'}
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun α' hα' => by
    rw [le_antisymm hα'.2 hα'.1]; exact isArmijo_zero⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove S := ⟨1, fun β hβ => hβ.1.2⟩
  set α := sSup S
  have hα0 : 0 ≤ α := le_csSup hbdd h0
  have hα1 : α ≤ 1 := csSup_le hne fun β hβ => hβ.1.2
  have hlt : ∀ α' ∈ Ico 0 α, IsArmijo f H' ρ x p α' := by
    intro α' hα'
    obtain ⟨β, hβ, hαβ⟩ := (lt_csSup_iff hbdd hne).1 hα'.2
    exact hβ.2 α' ⟨hα'.1, hαβ.le⟩
  have hαA : IsArmijo f H' ρ x p α := by
    rcases hα0.eq_or_lt with h | h
    · rw [← h]; exact isArmijo_zero
    · have hcl := isClosed_setOf_isArmijo hg H' ρ x p
      have hsub : Ico 0 α ⊆ {α' : ℝ | IsArmijo f H' ρ x p α'} := hlt
      have := hcl.closure_subset_iff.2 hsub
      rw [closure_Ico h.ne] at this
      exact this ⟨hα0, le_rfl⟩
  exact ⟨α, ⟨hα0, hα1, hαA, fun β hβ hall => le_csSup hbdd ⟨hβ, hall⟩⟩⟩

/-- A **run of Algorithm 3.1** of [liu2021convergence] (Newton-MR with inexact Hessian
information), as a predicate on sequences of iterates $x_k$, directions $p_k$, steps $\alpha_k$
and approximate Hessians $\tilde H_k$, for a direction rule `dir` and a line-search parameter
$0 < \rho < 1$: each $\tilde H_k$ is symmetric, `dir (H' k) (gradient f (x k)) (p k)` holds,
$\alpha_k$ is a line-search step (`NewtonMR.IsLineSearchStep`) for $(x_k, p_k)$, and
$$x_{k+1} = x_k + \alpha_k p_k .$$

The direction rule is the exact rule $p = -\tilde H^\dagger g$ or the inexactness condition
`NewtonMR.IsInexactDirection · · θ`. The stopping test $\|g_k\| \le \tau$ is not part of the
predicate: the convergence results are statements about each iteration. -/
structure IsRun (f : E → ℝ) (dir : (E →L[ℝ] E) → E → E → Prop) (ρ : ℝ) (x p : ℕ → E)
    (α : ℕ → ℝ) (H' : ℕ → E →L[ℝ] E) : Prop where
  /-- The line-search parameter is positive. -/
  rho_pos : 0 < ρ
  /-- The line-search parameter is less than $1$. -/
  rho_lt_one : ρ < 1
  /-- Each approximate Hessian is symmetric. -/
  isSymmetric : ∀ k, (H' k : E →ₗ[ℝ] E).IsSymmetric
  /-- Each direction satisfies the direction rule. -/
  dir_spec : ∀ k, dir (H' k) (gradient f (x k)) (p k)
  /-- Each step is a line-search step. -/
  isLineSearchStep : ∀ k, IsLineSearchStep f (H' k) ρ (x k) (p k) (α k)
  /-- The update $x_{k+1} = x_k + \alpha_k p_k$. -/
  succ : ∀ k, x (k + 1) = x k + α k • p k

/-- **Existence of runs.** Let the gradient $g = \nabla f$ be continuous, let $0 < \rho < 1$, let
$x \mapsto \tilde H(x)$ assign a symmetric approximate Hessian to every point, and let the
direction rule `dir` admit a direction for $(\tilde H(x), g(x))$ at every $x$. Then from every
$x_0$ there is a run of Algorithm 3.1 (`NewtonMR.IsRun`) with $\tilde H_k = \tilde H(x_k)$. So the
convergence theorems about runs are not vacuous. -/
theorem exists_isRun (hg : Continuous (gradient f)) {dir : (E →L[ℝ] E) → E → E → Prop} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (H' : E → E →L[ℝ] E)
    (hH' : ∀ y, (H' y : E →ₗ[ℝ] E).IsSymmetric) (hdir : ∀ y, ∃ q, dir (H' y) (gradient f y) q)
    (x₀ : E) :
    ∃ (x p : ℕ → E) (α : ℕ → ℝ), x 0 = x₀ ∧ IsRun f dir ρ x p α (fun k => H' (x k)) := by
  choose d hd using hdir
  choose s hs using fun y => exists_isLineSearchStep hg (H' y) ρ y (d y)
  let x : ℕ → E := fun k => Nat.rec x₀ (fun _ y => y + s y • d y) k
  exact ⟨x, fun k => d (x k), fun k => s (x k), rfl,
    ⟨hρ0, hρ1, fun k => hH' (x k), fun k => hd (x k), fun k => hs (x k), fun k => rfl⟩⟩

/-- Along a run whose direction rule implies the inexactness condition (3.3) with tolerance
$\theta$, every direction has sufficient descent:
$\langle p_k, \tilde H_k g(x_k)\rangle \le -(1 - \theta)\|g(x_k)\|^2$. This is the descent
hypothesis of `NewtonMR.IsRun.norm_gradient_sq_le` with $a = 1 - \theta$. -/
theorem IsRun.inner_le_of_isInexactDirection {dir : (E →L[ℝ] E) → E → E → Prop} {ρ θ : ℝ}
    {x p : ℕ → E} {α : ℕ → ℝ} {H' : ℕ → E →L[ℝ] E} (hrun : IsRun f dir ρ x p α H')
    (hdir : ∀ H g q, dir H g q → IsInexactDirection H g θ q) (k : ℕ) :
    ⟪p k, H' k (gradient f (x k))⟫ ≤ -(1 - θ) * ‖gradient f (x k)‖ ^ 2 :=
  (hdir _ _ _ (hrun.dir_spec k)).inner_le

/-! ### The descent bound -/

/-- The **descent bound** (3.5) of [liu2021convergence]. Let $f : E \to \mathbb{R}$ and its
gradient $g = \nabla f$ be differentiable everywhere, let $f$ be morally smooth at $x_0$ with
constant $L$, and let $\|g(x)\| \le \|g(x_0)\|$. Then for every $p \in E$ and every
$\alpha \in \mathbb{R}$,
$$\|g(x + \alpha p)\|^2 \le \|g(x)\|^2 + 2 \alpha \langle p, H(x) g(x) \rangle
  + \alpha^2 L \|p\|^2 .$$

The proof applies the descent lemma on a segment,
`LineSearch.le_add_inner_add_of_norm_gradient_sub_le_segment`, to the auxiliary objective, whose
gradient is $H g$ (`NewtonMR.gradient_auxObjective`). -/
theorem norm_gradient_sq_le_of_isMorallySmooth (hL : IsMorallySmooth f x₀ L)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (hx : ‖gradient f x‖ ≤ ‖gradient f x₀‖) (p : E) (α : ℝ) :
    ‖gradient f (x + α • p)‖ ^ 2 ≤
      ‖gradient f x‖ ^ 2 + 2 * α * ⟪p, hessianOperator f x (gradient f x)⟫ +
        α ^ 2 * L * ‖p‖ ^ 2 := by
  have hgr := gradient_auxObjective hf hg
  have hdiff : ∀ y, DifferentiableAt ℝ (auxObjective f) y := fun y =>
    (hasGradientAt_auxObjective (Eventually.of_forall hf) (hg y)).differentiableAt
  have key := LineSearch.le_add_inner_add_of_norm_gradient_sub_le_segment (L := L)
    (h := auxObjective f) (x := x) (z := x + α • p) (fun y _ => hdiff y)
    (fun y _ => by rw [hgr, hgr]; exact hL x hx y) (right_mem_segment ℝ x (x + α • p))
  rw [add_sub_cancel_left, hgr, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm, auxObjective_apply, auxObjective_apply] at key
  linarith

/-! ### The exact direction and the pseudoinverse -/

section Pseudoinverse

variable [FiniteDimensional ℝ E]

/-- The **exact Newton-MR direction** $p = -\tilde H^\dagger g$ for an approximate Hessian
$\tilde H$ and a gradient $g$, (3.1) of [liu2021convergence] with $\tilde H$ in place of $H$. The
pseudoinverse is `LinearMap.pinv`. -/
noncomputable def exactDirection (H' : E →L[ℝ] E) (g : E) : E :=
  -(H' : E →ₗ[ℝ] E).pinv g

omit [CompleteSpace E] in
/-- The exact direction is $-\tilde H^\dagger g$. -/
theorem exactDirection_apply (H' : E →L[ℝ] E) (g : E) :
    exactDirection H' g = -(H' : E →ₗ[ℝ] E).pinv g := rfl

omit [CompleteSpace E] in
/-- **Properties of the exact direction.** Let $\tilde H$ be a symmetric operator on $E$, let
$g \in E$, let $\tilde P$ be the orthogonal projection onto $\operatorname{range} \tilde H$, and let
$p = -\tilde H^\dagger g$ (`NewtonMR.exactDirection`). Then
$$p \in \operatorname{range} \tilde H, \qquad \langle p, \tilde H g \rangle = -\|\tilde P g\|^2,
  \qquad g + \tilde H p = g - \tilde P g .$$
In particular $\langle p, \tilde H g \rangle \le 0$ (`NewtonMR.inner_exactDirection_nonpos`):
the exact direction is a descent direction for the model of (3.4) of [liu2021convergence]. -/
theorem exactDirection_spec {H' : E →L[ℝ] E} (hH : (H' : E →ₗ[ℝ] E).IsSymmetric) (g : E) :
    exactDirection H' g ∈ LinearMap.range (H' : E →ₗ[ℝ] E) ∧
      ⟪exactDirection H' g, H' g⟫ =
        -‖(LinearMap.range (H' : E →ₗ[ℝ] E)).starProjection g‖ ^ 2 ∧
      g + H' (exactDirection H' g) =
        g - (LinearMap.range (H' : E →ₗ[ℝ] E)).starProjection g := by
  have happ : H' (exactDirection H' g) =
      -(LinearMap.range (H' : E →ₗ[ℝ] E)).starProjection g := by
    rw [exactDirection_apply, map_neg]
    exact congrArg Neg.neg ((H' : E →ₗ[ℝ] E).apply_pinv_apply g)
  refine ⟨?_, ?_, ?_⟩
  · rw [exactDirection_apply, ← hH.range_pinv]
    exact Submodule.neg_mem _ (LinearMap.mem_range_self _ g)
  · have h := hH (exactDirection H' g) g
    simp only [ContinuousLinearMap.coe_coe] at h
    set K := LinearMap.range (H' : E →ₗ[ℝ] E)
    have h0 := K.starProjection_inner_eq_zero g (K.starProjection g) (K.starProjection_apply_mem g)
    rw [inner_sub_left, real_inner_comm, sub_eq_zero] at h0
    rw [← h, happ, inner_neg_left, h0, real_inner_self_eq_norm_sq]
  · rw [happ, sub_eq_add_neg]

omit [CompleteSpace E] in
/-- For a symmetric $\tilde H$, the exact direction $p = -\tilde H^\dagger g$ satisfies
$\langle p, \tilde H g \rangle \le 0$. -/
theorem inner_exactDirection_nonpos {H' : E →L[ℝ] E} (hH : (H' : E →ₗ[ℝ] E).IsSymmetric)
    (g : E) : ⟪exactDirection H' g, H' g⟫ ≤ 0 := by
  rw [(exactDirection_spec hH g).2.1]
  exact neg_nonpos.mpr (sq_nonneg _)

omit [CompleteSpace E] in
/-- **The exact direction satisfies the inexactness condition** ((3.2) implies (3.3) in
[liu2021convergence]). Let $\tilde H$ be symmetric, $\tilde P$ the orthogonal projection onto
$\operatorname{range}\tilde H$, and $(1 - \theta)\|g\|^2 \le \|\tilde P g\|^2$. Then
$-\tilde H^\dagger g$ satisfies (3.3) with tolerance $\theta$. -/
theorem isInexactDirection_exactDirection {H' : E →L[ℝ] E} (hH : (H' : E →ₗ[ℝ] E).IsSymmetric)
    {g : E} {θ : ℝ}
    (hθ : (1 - θ) * ‖g‖ ^ 2 ≤ ‖(LinearMap.range (H' : E →ₗ[ℝ] E)).starProjection g‖ ^ 2) :
    IsInexactDirection H' g θ (exactDirection H' g) := by
  obtain ⟨hmem, hinner, -⟩ := exactDirection_spec hH g
  exact ⟨hmem, by rw [hinner]; linarith⟩

omit [CompleteSpace E] in
/-- **The exact direction is the minimum-norm least-squares direction**, (3.2) of
[liu2021convergence]. Let $\tilde H$ be an operator on $E$ and $g \in E$. Then
$p = -\tilde H^\dagger g$ (`NewtonMR.exactDirection`) is the minimizer of
$\|\tilde H p + g\|$ of least norm: it is the minimum-norm least-squares solution of
$\tilde H p = -g$.

The source assumes $\tilde H$ symmetric; the statement holds without it. It is
`LinearMap.isMinNormLeastSquaresSolution_pinv_apply` at $-g$, since
$-\tilde H^\dagger g = \tilde H^\dagger (-g)$. -/
theorem exactDirection_isMinNormLeastSquaresSolution (H' : E →L[ℝ] E) (g : E) :
    LinearMap.IsMinNormLeastSquaresSolution (H' : E →ₗ[ℝ] E) (-g) (exactDirection H' g) := by
  rw [exactDirection_apply, ← map_neg]
  exact (H' : E →ₗ[ℝ] E).isMinNormLeastSquaresSolution_pinv_apply (-g)

/-- **Equivalence of (1.6) and (1.7)** of [liu2021convergence]. Let every Hessian $H(x)$ of
$f : E \to \mathbb{R}$ be symmetric (for instance, $f$ and its gradient differentiable everywhere,
`Optimization.hessianOperator_isSymmetric_of_differentiable`), and let $\gamma > 0$. Then $f$ is
pseudoinverse regular with constant $\gamma$ (`NewtonMR.IsPseudoinverseRegular`) if and only if
$$\|H(x)^\dagger\| \le \frac{1}{\gamma} \qquad \text{for every } x .$$
The operator norm is that of `LinearMap.toContinuousLinearMap` applied to `LinearMap.pinv`. -/
theorem isPseudoinverseRegular_iff_norm_pinv_le {γ : ℝ} (hγ : 0 < γ)
    (hH : ∀ x, (hessianOperator f x : E →ₗ[ℝ] E).IsSymmetric) :
    IsPseudoinverseRegular f γ ↔
      ∀ x, ‖LinearMap.toContinuousLinearMap (hessianOperator f x : E →ₗ[ℝ] E).pinv‖ ≤ 1 / γ := by
  refine forall_congr' fun x => ?_
  rw [LinearMap.IsSymmetric.norm_toContinuousLinearMap_pinv_le_iff (hH x) (by positivity)]
  refine forall₂_congr fun p _ => ?_
  rw [ContinuousLinearMap.coe_coe, one_div, inv_mul_eq_div, le_div_iff₀ hγ, mul_comm]

/-- **Lower bound on the moral-smoothness constant** (Remark 5 of [roosta2022newton]). Let
$f : E \to \mathbb{R}$ and its gradient $g$ be differentiable everywhere, let $f$ be morally smooth
at $x_0$ with constant $L$ and pseudoinverse regular with constant $\gamma > 0$, and let
$\nu \|g(x_0)\|^2 \le \|P g(x_0)\|^2$ with $g(x_0) \ne 0$, where $P$ is the orthogonal projection
onto $\operatorname{range} H(x_0)$ (`NewtonMR.rangeProj`). Then
$$\nu \gamma^2 \le L .$$

The proof applies the descent bound (3.5) at $x_0$ along the exact direction
$p = -H(x_0)^\dagger g(x_0)$, for which $\langle p, H g \rangle = -\|P g\|^2$ and
$\gamma^2 \|p\|^2 \le \|P g\|^2$, with the step $1/\nu$; the left-hand side
$\|g(x_0 + p/\nu)\|^2$ is nonnegative. -/
theorem mul_sq_le_of_isMorallySmooth {γ ν : ℝ} (hL : IsMorallySmooth f x₀ L)
    (hreg : IsPseudoinverseRegular f γ) (hγ : 0 < γ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f))
    (hν : ν * ‖gradient f x₀‖ ^ 2 ≤ ‖rangeProj f x₀ (gradient f x₀)‖ ^ 2)
    (hg0 : gradient f x₀ ≠ 0) : ν * γ ^ 2 ≤ L := by
  set H := hessianOperator f x₀
  set g := gradient f x₀
  set p := exactDirection H g
  set Q := ‖(LinearMap.range (H : E →ₗ[ℝ] E)).starProjection g‖ ^ 2
  have hHsym := hessianOperator_isSymmetric_of_differentiable (Eventually.of_forall hf) (hg x₀)
  obtain ⟨hpr, hinner, -⟩ := exactDirection_spec hHsym g
  have hHp : H p = -(LinearMap.range (H : E →ₗ[ℝ] E)).starProjection g := by
    simp only [p, exactDirection_apply, map_neg]
    exact congrArg Neg.neg ((H : E →ₗ[ℝ] E).apply_pinv_apply g)
  have hpQ : γ ^ 2 * ‖p‖ ^ 2 ≤ Q := by
    have h := hreg x₀ p hpr
    rw [hHp, norm_neg] at h
    have h0 : 0 ≤ γ * ‖p‖ := by positivity
    calc γ ^ 2 * ‖p‖ ^ 2 = (γ * ‖p‖) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ h0 h 2
  have hG : 0 < ‖g‖ ^ 2 := by positivity
  rcases le_or_gt ν 0 with hν0 | hν0
  · -- `L ≥ 0`, from moral smoothness at `x₀` and the point `x₀ + g`
    have h := hL x₀ le_rfl (x₀ + g)
    rw [add_sub_cancel_left] at h
    have : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (norm_pos_iff.2 hg0)
    nlinarith [sq_nonneg γ]
  by_contra hlt
  push Not at hlt
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hν
  have hdesc := norm_gradient_sq_le_of_isMorallySmooth hL hf hg (le_refl ‖g‖) p ν⁻¹
  rw [hinner] at hdesc
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hinv : 0 < ν⁻¹ := inv_pos.2 hν0
  -- `γ² L ‖p‖² < ν γ² Q`
  have hLp : γ ^ 2 * (L * ‖p‖ ^ 2) < ν * γ ^ 2 * Q := by
    rcases le_or_gt L 0 with hL0 | hL0
    · have : L * ‖p‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL0 (sq_nonneg _)
      have h5 := mul_nonpos_of_nonneg_of_nonpos hγ2.le this
      have h6 := mul_pos (mul_pos hν0 hγ2) hQ
      linarith
    · calc γ ^ 2 * (L * ‖p‖ ^ 2) = L * (γ ^ 2 * ‖p‖ ^ 2) := by ring
        _ ≤ L * Q := mul_le_mul_of_nonneg_left hpQ hL0.le
        _ < ν * γ ^ 2 * Q := mul_lt_mul_of_pos_right hlt hQ
  have h1 : 0 ≤ ‖g‖ ^ 2 + 2 * ν⁻¹ * -Q + ν⁻¹ ^ 2 * L * ‖p‖ ^ 2 :=
    (sq_nonneg _).trans hdesc
  have h2 : ν⁻¹ ^ 2 * (γ ^ 2 * (L * ‖p‖ ^ 2)) < ν⁻¹ ^ 2 * (ν * γ ^ 2 * Q) :=
    mul_lt_mul_of_pos_left hLp (by positivity)
  have h3 : ν⁻¹ ^ 2 * (ν * γ ^ 2 * Q) = ν⁻¹ * γ ^ 2 * Q := by field_simp
  have h4 : ‖g‖ ^ 2 ≤ ν⁻¹ * Q := by
    rw [inv_mul_eq_div, le_div_iff₀ hν0, mul_comm]; exact hν
  nlinarith

/-- **The constants of the convergence theorems.** Under the hypotheses of
`NewtonMR.mul_sq_le_of_isMorallySmooth`, if $0 \le a \le \nu$ and $0 \le \tilde\gamma \le \gamma$,
then $a\tilde\gamma^2 \le L$. This discharges the hypothesis $a\tilde\gamma^2 \le L$ of
`NewtonMR.norm_gradient_sq_step_le` and `NewtonMR.IsRun.norm_gradient_sq_le`. -/
theorem mul_sq_le_of_isMorallySmooth_of_le {γ ν a γ' : ℝ} (hL : IsMorallySmooth f x₀ L)
    (hreg : IsPseudoinverseRegular f γ) (hγ : 0 < γ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (gradient f))
    (hν : ν * ‖gradient f x₀‖ ^ 2 ≤ ‖rangeProj f x₀ (gradient f x₀)‖ ^ 2)
    (hg0 : gradient f x₀ ≠ 0) (ha0 : 0 ≤ a) (ha : a ≤ ν) (hγ'0 : 0 ≤ γ') (hγ' : γ' ≤ γ) :
    a * γ' ^ 2 ≤ L :=
  calc a * γ' ^ 2 ≤ ν * γ ^ 2 :=
        mul_le_mul ha (pow_le_pow_left₀ hγ'0 hγ' 2) (sq_nonneg _) (ha0.trans ha)
    _ ≤ L := mul_sq_le_of_isMorallySmooth hL hreg hγ hf hg hν hg0

end Pseudoinverse

end NewtonMR
