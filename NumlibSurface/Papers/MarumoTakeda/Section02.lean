/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.LineSearch.Backtracking
import NumlibSurface.Papers.MarumoTakeda.Section01

/-!
# Marumo and Takeda, Section 2: Related work

This module formalizes the only numbered result of Section 2 of [marumo2024parameter], Lemma 2.1:
the quadratic upper bound
$$f(x) - f(y) \le \langle \nabla f(y), x - y \rangle + \frac{L_f}{2}\|x - y\|^2$$
for a function with an $L_f$-Lipschitz gradient, on which backtracking with the Armijo rule rests.
The proof specializes `LineSearch.le_add_inner_add_of_lipschitz_gradient` of
`Numlib.Optimization.LineSearch.Backtracking`.

## Main results

* Lemma 2.1, `MarumoTakeda.lemma_2_1`: the quadratic upper bound under Assumption 1.1(a).

## Not formalized

* **Section 2.1 and Table 1.** They survey other methods and contain no mathematical claim.
* **Section 2.2 apart from Lemma 2.1.** It surveys estimation schemes and contains no mathematical
  claim.
-/

open scoped RealInnerProductSpace

namespace MarumoTakeda

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Lf : ℝ}

/-- **Lemma 2.1** of [marumo2024parameter]. Let $f : \mathbb{R}^d \to \mathbb{R}$ satisfy
Assumption 1.1(a) with the constant $L_f$. Then for all $x, y \in \mathbb{R}^d$,
$$f(x) - f(y) \le \langle \nabla f(y), x - y \rangle + \frac{L_f}{2}\|x - y\|^2.$$

The proof is `LineSearch.le_add_inner_add_of_lipschitz_gradient` with the step $x - y$. -/
theorem lemma_2_1 (hf : Assumption_1_1_a f Lf) (x y : EuclideanSpace ℝ (Fin d)) :
    f x - f y ≤ ⟪gradient f y, x - y⟫ + Lf / 2 * ‖x - y‖ ^ 2 := by
  have h := LineSearch.le_add_inner_add_of_lipschitz_gradient hf.differentiable hf.lipschitz y
    (x - y)
  rw [add_sub_cancel] at h
  linarith

end MarumoTakeda
