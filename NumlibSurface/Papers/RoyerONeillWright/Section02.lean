/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.RoyerONeillWright.Section01

/-!
# Royer, O'Neill and Wright, Section 2: Complexity in nonconvex optimization

This module formalizes Section 2 of [royer2020newton], which surveys complexity results for
nonconvex optimization. Its only formal object is the approximate optimality condition (5) used
by the accelerated-gradient methods that the section compares with,
$$\|\nabla f(x)\| \le \epsilon, \qquad \lambda_{\min}(\nabla^2 f(x)) \ge -\sqrt{U_H \epsilon},$$
which is the condition (2) of Section 1 with $\varepsilon_g = \epsilon$ and
$\varepsilon_H = \sqrt{U_H \epsilon}$.

## Main definitions

* Display (5), `RoyerONeillWright.equation_5`: $\|\nabla f(x)\| \le \epsilon$ and
  $\lambda_{\min}(\nabla^2 f(x)) \ge -\sqrt{U_H \epsilon}$.

## Not formalized

* **The complexity bounds of the cited methods.** They are results of other papers.
-/

namespace RoyerONeillWright

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Display (5)** of [royer2020newton]. Let $f : E \to \mathbb{R}$, $x \in E$ and
$U_H, \epsilon \in \mathbb{R}$. The point $x$ satisfies (5) if
$$\|\nabla f(x)\| \le \epsilon, \qquad \lambda_{\min}(\nabla^2 f(x)) \ge -\sqrt{U_H \epsilon}.$$

This is the condition (2), `RoyerONeillWright.equation_2`, with $\varepsilon_g = \epsilon$ and
$\varepsilon_H = \sqrt{U_H \epsilon}$; the square root is `Real.sqrt`, which is $0$ for a
negative argument. `RoyerONeillWright.equation_5_iff` unfolds it. -/
def equation_5 (f : E → ℝ) (x : E) (UH ε : ℝ) : Prop :=
  equation_2 f x ε (Real.sqrt (UH * ε))

/-- The condition (5) of [royer2020newton], unfolded: $\|\nabla f(x)\| \le \epsilon$ and
$\lambda_{\min}(\nabla^2 f(x)) \ge -\sqrt{U_H \epsilon}$. -/
theorem equation_5_iff {f : E → ℝ} {x : E} {UH ε : ℝ} :
    equation_5 f x UH ε ↔
      ‖gradient f x‖ ≤ ε ∧ -Real.sqrt (UH * ε) ≤ minCurvature (iteratedFDeriv ℝ 2 f x) :=
  equation_2_iff

end RoyerONeillWright
