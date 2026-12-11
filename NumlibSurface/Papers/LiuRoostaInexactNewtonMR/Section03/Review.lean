/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR.Section02

/-!
# Liu and Roosta, Section 3.1: Newton-MR algorithm: review

This module formalizes Section 3.1 of [liu2021convergence]: the exact Newton-MR direction
$p = -\tilde H^\dagger g$ (3.1) and its characterization as the least-norm solution of the
least-squares problem $\min_p \|\tilde H p + g\|$ (3.2), the inexactness condition (3.3), the
Armijo condition (3.4) on $\|g\|^2$, and Algorithm 3.1 (Newton-MR with inexact Hessian
information). As in the source, (3.2)–(3.4) are stated with an arbitrary symmetric operator
$\tilde H$ in place of the Hessian. The statements are restatements of
`Numlib.Optimization.NewtonMR.Basic`.

## Main definitions

* (3.3), `LiuRoostaInexactNewtonMR.eq_3_3`: $p \in \operatorname{range}\tilde H$ and
  $\langle p, \tilde H g\rangle \le -(1 - \theta)\|g\|^2$.
* (3.4), `LiuRoostaInexactNewtonMR.eq_3_4`: the Armijo condition on $\|g\|^2$.
* Algorithm 3.1, `LiuRoostaInexactNewtonMR.ExactUpdate` and
  `LiuRoostaInexactNewtonMR.InexactUpdate`: the direction rules (3.2) and (3.3).
* Algorithm 3.1, `LiuRoostaInexactNewtonMR.algorithm_3_1`: a run of Algorithm 3.1.

## Main results

* (3.1)–(3.2), `LiuRoostaInexactNewtonMR.eq_3_1`: $-\tilde H^\dagger g$ is the least-norm
  minimizer of $\|\tilde H p + g\|$, and $\langle p, \tilde H g\rangle = -\|\tilde P g\|^2 \le 0$.
* (3.3), `LiuRoostaInexactNewtonMR.eq_3_3_of_exactDirection`: (3.2) implies (3.3) for
  $\theta \ge 1 - \|\tilde P g\|^2/\|g\|^2$.
* (3.4), `LiuRoostaInexactNewtonMR.eq_3_4_iff`: the Armijo condition in the printed form.

## Deviations from the source

* Algorithm 3.1 (reading). A run is an infinite sequence satisfying the update rules
  (`NewtonMR.IsRun`); the stopping test $\|g_k\| \le \tau$ only truncates it, and every result of
  Section 3 is about one iteration. "Find $\alpha_k$ such that (3.4) holds" is a line-search step
  (`NewtonMR.IsLineSearchStep`): $0 \le \alpha_k \le 1$, (3.4) holds, and $\alpha_k$ is at least
  every $\beta \le 1$ for which (3.4) holds on $[0, \beta]$, the property the proofs of
  Theorems 3.4 and 3.16 use. This is the idealized largest admissible step, not an arbitrary
  backtracking step; it exists when $\nabla f$ is continuous (`NewtonMR.exists_isLineSearchStep`),
  and so do runs (`NewtonMR.exists_isRun`).
-/

open scoped RealInnerProductSpace

namespace LiuRoostaInexactNewtonMR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(3.1)–(3.2)** of [liu2021convergence]. Let $\tilde H$ be symmetric, let $g \in E$, and let
$p = -\tilde H^\dagger g$ (`NewtonMR.exactDirection`). Then $p$ is the least-norm solution of the
least-squares problem
$$\min_{p}\|p\| \quad\text{subject to}\quad p \in \operatorname*{Arg\,min}_{\hat p}
  \|\tilde H\hat p + g\| ,$$
(3.2), stated as `LinearMap.IsMinNormLeastSquaresSolution` of $\tilde H p = -g$ (whose residual
$-g - \tilde H p$ has the norm $\|\tilde H p + g\|$); and with
$\tilde P = P_{\operatorname{range}\tilde H}$,
$$\langle p, \tilde H g\rangle = -\|\tilde P g\|^2 \le 0 ,$$
so $p$ is a descent direction for $\|g\|^2$. -/
theorem eq_3_1 {H' : E →L[ℝ] E} (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric) (g : E) :
    (H' : E →ₗ[ℝ] E).IsMinNormLeastSquaresSolution (-g) (NewtonMR.exactDirection H' g) ∧
      ⟪NewtonMR.exactDirection H' g, H' g⟫ = -‖rangeProj H' g‖ ^ 2 ∧
      ⟪NewtonMR.exactDirection H' g, H' g⟫ ≤ 0 := by
  obtain ⟨-, hinner, -⟩ := NewtonMR.exactDirection_spec hH' g
  exact ⟨NewtonMR.exactDirection_isMinNormLeastSquaresSolution H' g, hinner,
    NewtonMR.inner_exactDirection_nonpos hH' g⟩

/-- **(3.3)** of [liu2021convergence] (inexactness condition) with tolerance $\theta$: the
direction $p$ satisfies
$$p \in \operatorname{range}\tilde H, \qquad \langle p, \tilde H g\rangle \le -(1 - \theta)
  \|g\|^2$$
(`NewtonMR.IsInexactDirection`). The source requires $\theta < 1$; this is a separate hypothesis
wherever it is used. -/
abbrev eq_3_3 (H' : E →L[ℝ] E) (g : E) (θ : ℝ) (p : E) : Prop :=
  NewtonMR.IsInexactDirection H' g θ p

/-- **(3.2) implies (3.3)** ([liu2021convergence], §3.1): for a symmetric $\tilde H$, the exact
direction $p = -\tilde H^\dagger g$ satisfies (3.3) for every $\theta$ with
$(1 - \theta)\|g\|^2 \le \|\tilde P g\|^2$, $\tilde P = P_{\operatorname{range}\tilde H}$. -/
theorem eq_3_3_of_exactDirection {H' : E →L[ℝ] E} (hH' : (H' : E →ₗ[ℝ] E).IsSymmetric) {g : E}
    {θ : ℝ} (hθ : (1 - θ) * ‖g‖ ^ 2 ≤ ‖rangeProj H' g‖ ^ 2) :
    eq_3_3 H' g θ (NewtonMR.exactDirection H' g) :=
  NewtonMR.isInexactDirection_exactDirection hH' hθ

/-- **(3.4)** of [liu2021convergence] (Armijo condition) with parameter $\rho$, approximate
Hessian $\tilde H$, point $x$, direction $p$ and step $\alpha$:
$$\|g(x + \alpha p)\|^2 \le \|g(x)\|^2 + 2\rho\alpha\langle p, \tilde H g(x)\rangle$$
(`NewtonMR.IsArmijo`, in this form by `LiuRoostaInexactNewtonMR.eq_3_4_iff`). -/
abbrev eq_3_4 (f : E → ℝ) (H' : E →L[ℝ] E) (ρ : ℝ) (x p : E) (α : ℝ) : Prop :=
  NewtonMR.IsArmijo f H' ρ x p α

/-- The Armijo condition (3.4) of [liu2021convergence] in the printed form
$\|g(x + \alpha p)\|^2 \le \|g(x)\|^2 + 2\rho\alpha\langle p, \tilde H g(x)\rangle$. -/
theorem eq_3_4_iff {f : E → ℝ} {H' : E →L[ℝ] E} {ρ α : ℝ} {x p : E} :
    eq_3_4 f H' ρ x p α ↔
      ‖gradient f (x + α • p)‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 + 2 * ρ * α * ⟪p, H' (gradient f x)⟫ :=
  NewtonMR.isArmijo_iff

/-- The **exact update** (3.2) of Algorithm 3.1 of [liu2021convergence]: the direction for the
approximate Hessian $\tilde H$ and the gradient $g$ is $p = -\tilde H^\dagger g$
(`NewtonMR.exactDirection`), the least-norm solution of (3.2) by
`LiuRoostaInexactNewtonMR.eq_3_1`. -/
def ExactUpdate (H' : E →L[ℝ] E) (g p : E) : Prop :=
  p = NewtonMR.exactDirection H' g

/-- The **inexact update** (3.3) of Algorithm 3.1 of [liu2021convergence] with tolerance
$\theta$: the direction $p$ satisfies (3.3). -/
def InexactUpdate (θ : ℝ) (H' : E →L[ℝ] E) (g p : E) : Prop :=
  eq_3_3 H' g θ p

/-- **Algorithm 3.1** of [liu2021convergence] (Newton-MR with inexact Hessian information). A run
with direction rule `dir` (`LiuRoostaInexactNewtonMR.ExactUpdate` for (3.2),
`LiuRoostaInexactNewtonMR.InexactUpdate θ` for (3.3)) and line-search parameter $0 < \rho < 1$ is
a sequence of iterates $x_k$, directions $p_k$, steps $\alpha_k$ and symmetric approximate
Hessians $\tilde H_k$ such that, for every $k$, $p_k$ satisfies the direction rule for
$(\tilde H_k, g(x_k))$, $\alpha_k$ is a line-search step for (3.4) (`NewtonMR.IsLineSearchStep`),
and
$$x_{k+1} = x_k + \alpha_k p_k$$
(`NewtonMR.IsRun`).

**Reading.** The source stops when $\|g_k\| \le \tau$; here a run is infinite and the stopping
test only truncates it. "Find $\alpha_k$ such that (3.4) holds" is read as the idealized largest
admissible step: $0 \le \alpha_k \le 1$, (3.4) holds, and $\alpha_k$ is at least every
$\beta \le 1$ for which (3.4) holds on $[0, \beta]$, the property that the proofs of Theorems 3.4
and 3.16 use. Such steps exist when $\nabla f$ is continuous (`NewtonMR.exists_isLineSearchStep`),
and so do runs (`NewtonMR.exists_isRun`). -/
abbrev algorithm_3_1 (f : E → ℝ) (dir : (E →L[ℝ] E) → E → E → Prop) (ρ : ℝ) (x p : ℕ → E)
    (α : ℕ → ℝ) (H' : ℕ → E →L[ℝ] E) : Prop :=
  NewtonMR.IsRun f dir ρ x p α H'

end LiuRoostaInexactNewtonMR
