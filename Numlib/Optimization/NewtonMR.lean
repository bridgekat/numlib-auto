/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.NewtonMR.Basic
import Numlib.Optimization.NewtonMR.Complexity
import Numlib.Optimization.NewtonMR.InexactHessian
import Numlib.Optimization.NewtonMR.Nonconvex
import Numlib.Optimization.NewtonMR.Subsolver

/-!
# Newton-MR

Newton-type methods for the unconstrained minimization of a smooth $f : E \to \mathbb{R}$ on a
finite-dimensional real inner product space, whose subproblem
$\min_p \|\nabla^2 f(x)\, p + \nabla f(x)\|$ is a least-squares problem, solved by MINRES or
MINRES-QLP instead of conjugate gradients. This module imports the modules below and adds no
declaration. All modules use the namespace `NewtonMR`.

Two variants share the name.

* **Newton-MR on the gradient norm** [roosta2022newton], [liu2021convergence]: decrease
  $\frac12\|\nabla f\|^2$ along the minimum-norm solution $-H^\dagger \nabla f$, or an inexact
  one, for invex problems.
  * `Numlib.Optimization.NewtonMR.Basic`: the auxiliary objective, moral smoothness,
    pseudoinverse regularity, the gradient–Hessian null-space property, the exact and inexact
    directions, the Armijo condition on $\|\nabla f\|^2$, runs, the descent bound (3.5) of
    [liu2021convergence] and the lower bound on the moral-smoothness constant. Every object takes
    an arbitrary $\tilde H$ in place of the Hessian, so the exact method is the case
    $\tilde H = \nabla^2 f(x)$.
  * `Numlib.Optimization.NewtonMR.InexactHessian`: global linear convergence and the unit-step
    recursion when $\|\tilde H - \nabla^2 f\| \le \varepsilon$ (Theorems 3.4, 3.8, 3.16 and 3.18
    of [liu2021convergence]), for any direction with a sufficient-descent constant and a norm
    bound.
* **Newton-MR with nonpositive curvature directions** [liu2023newton]: decrease $f$ itself, using
  the MINRES iterate while no nonpositive curvature is met and the MINRES residual as a descent
  direction of nonpositive curvature otherwise, for nonconvex problems.
  * `Numlib.Optimization.NewtonMR.Subsolver`: the MINRES subproblem solver (Algorithm 1 of
    [liu2023newton]) from the minimal-residual specification, the properties (8) of its outputs,
    NPC detection (Theorem 1) and its iteration bounds.
  * `Numlib.Optimization.NewtonMR.Nonconvex`: Algorithms 4 and 5, Assumptions 1–4, Corollary 3
    and the decrease Lemmas 7–10.
  * `Numlib.Optimization.NewtonMR.Complexity`: the iteration and operation complexity of
    Algorithms 4 and 5 (Theorems 3–6 and Corollary 4), with random seeds for Algorithm 5.

The pseudoinverse is `LinearMap.pinv` (`Numlib.LinearAlgebra.GeneralizedInverse.MoorePenrose`).
-/
