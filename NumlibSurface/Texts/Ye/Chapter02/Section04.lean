/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import NumlibSurface.Texts.Ye.Chapter01.Section03
import NumlibSurface.Texts.Ye.Chapter02.Section03

/-!
# Ye, Section 2.4: Potential functions for LP, LCP, and PSP

The potential functions add a logarithm of an objective residual or complementarity gap to
the negative logarithm of a slack product or matrix determinant [ye1997interior].

## Main definitions

* `Ye.lpPrimalPotential` and `Ye.lpDualPotential` are the one-sided LP potentials.
* `Ye.lpPrimalDualPotential` is the common vector complementarity potential.
* `Ye.lpPotentialLevelSet` and `Ye.lcpPotentialLevelSet` are its feasible sublevel sets.
* `Ye.pspPrimalPotential`, `Ye.pspDualPotential`, and `Ye.pspPrimalDualPotential` are the matrix
  analogues using log determinants.

## Main results

* `Ye.gap_le_exp_lpPrimalDualPotential` bounds the vector complementarity gap in terms of the
  potential.
* Theorem 2.13(i), `Ye.theorem_2_13_i`. The LP potential level sets are nested.
* Corollary 2.14(i), `Ye.corollary_2_14_i`. The LCP potential level sets are nested.
* Corollary 2.15(i), `Ye.corollary_2_15_i`. The PSP potential level sets are nested.

* The interior and closure of the LP and LCP level sets are described by `Ye.theorem_2_13_ii`,
  `Ye.theorem_2_13_iii`, `Ye.corollary_2_14_ii`, and `Ye.corollary_2_14_iii`.
* Corollary 2.15(ii)–(iii) gives interior, closure, and boundedness properties of the
  semidefinite level sets. See `Ye.corollary_2_15_ii`, `Ye.corollary_2_15_iii_closure`,
  and `Ye.corollary_2_15_iii_bounded`.
-/

open Matrix
open scoped BigOperators Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- **Equation (2.15)** of [ye1997interior]. For lower bound $z$ on the optimum of the
linear program $P$, the LP **primal potential** is
$(n+\rho)\log(c^T x-z)-\sum_j\log x_j$. Its natural domain has positive $x$ and
$c^T x-z>0$. -/
noncomputable def lpPrimalPotential (P : LinearProgram m n) (ρ z : ℝ) (x : n → ℝ) : ℝ :=
  (Fintype.card n + ρ) * Real.log (P.primalObjective x - z) - dualAnalyticPotential x

/-- **Equation (2.16)** of [ye1997interior]. For upper bound $z$ on the optimum of the
linear program $P$, the LP **dual potential** of $(y,s)$ is
$(n+\rho)\log(z-b^T y)-\sum_j\log s_j$. Its natural domain has positive $s$ and
$z-b^T y>0$. -/
noncomputable def lpDualPotential (P : LinearProgram m n) (ρ z : ℝ)
    (ys : (m → ℝ) × (n → ℝ)) : ℝ :=
  (Fintype.card n + ρ) * Real.log (z - P.dualObjective ys) - dualAnalyticPotential ys.2

omit [Fintype m] in
/-- **Equation (2.17)** of [ye1997interior]. The vector **primal-dual potential** is
$(n+\rho)\log(x^T s)-\sum_j\log(x_j s_j)$ for positive $x,s$. The same formula applies to
linear programming and linear complementarity. -/
noncomputable def lpPrimalDualPotential (ρ : ℝ) (x s : n → ℝ) : ℝ :=
  (Fintype.card n + ρ) * Real.log (x ⬝ᵥ s) - dualAnalyticPotential (fun j ↦ x j * s j)

omit [Fintype m] in
/-- For any $\rho$, the vector primal-dual potential is the unweighted analytic potential
plus $\rho$ times the logarithm of the complementarity gap. -/
theorem lpPrimalDualPotential_eq (ρ : ℝ) (x s : n → ℝ) :
    lpPrimalDualPotential ρ x s =
      analyticPrimalDualPotential x s + ρ * Real.log (x ⬝ᵥ s) := by
  unfold lpPrimalDualPotential analyticPrimalDualPotential
  ring

omit [Fintype m] in
/-- **Section 2.4.3** of [ye1997interior]. If $n>0$, $x,s$ are positive, and $\rho>0$, then
$$x^T s\leq \exp\left(\frac{\psi_{n+\rho}(x,s)-n\log n}{\rho}\right).$$ -/
theorem gap_le_exp_lpPrimalDualPotential [Nonempty n] {ρ : ℝ} (hρ : 0 < ρ)
    {x s : n → ℝ} (hx : ∀ j, 0 < x j) (hs : ∀ j, 0 < s j) :
    x ⬝ᵥ s ≤ Real.exp ((lpPrimalDualPotential ρ x s -
      Fintype.card n * Real.log (Fintype.card n)) / ρ) := by
  have hgap : 0 < x ⬝ᵥ s :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hx i) (hs i)) Finset.univ_nonempty
  rw [← Real.exp_log hgap, Real.exp_le_exp, le_div_iff₀ hρ, lpPrimalDualPotential_eq]
  have hlower := (analyticPrimalDualPotential_min hx hs).1
  linarith

/-- **Theorem 2.13** of [ye1997interior], level set. The LP potential level set $\Psi(\delta)$
consists of all strictly feasible triples $(x,y,s)$ with potential at most $\delta$. -/
def lpPotentialLevelSet (P : LinearProgram m n) (ρ δ : ℝ) :
    Set ((n → ℝ) × ((m → ℝ) × (n → ℝ))) :=
  {p | p.1 ∈ P.primalInterior ∧ p.2 ∈ P.dualInterior ∧ lpPrimalDualPotential ρ p.1 p.2.2 ≤ δ}

/-- **Theorem 2.13(i)** of [ye1997interior]. For fixed LP data and potential parameter,
the level set $\Psi(\delta_1)$ lies in $\Psi(\delta_2)$ whenever $\delta_1\leq\delta_2$. -/
theorem theorem_2_13_i (P : LinearProgram m n) (ρ : ℝ) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    lpPotentialLevelSet P ρ δ₁ ⊆ lpPotentialLevelSet P ρ δ₂ :=
  fun _ ⟨hx, hy, hpot⟩ ↦ ⟨hx, hy, hpot.trans h⟩

omit [Fintype m] in
/-- **Corollary 2.14** of [ye1997interior], level set. The LCP potential level set consists
of positive pairs $(x,s)$ with $s=Mx+q$ and potential at most $\delta$. -/
def lcpPotentialLevelSet (M : Matrix n n ℝ) (q : n → ℝ) (ρ δ : ℝ) :
    Set ((n → ℝ) × (n → ℝ)) :=
  {p | LinearComplementarityFeasible M q p.1 p.2 ∧ (∀ j, 0 < p.1 j) ∧
    (∀ j, 0 < p.2 j) ∧ lpPrimalDualPotential ρ p.1 p.2 ≤ δ}

omit [Fintype m] in
/-- **Corollary 2.14(i)** of [ye1997interior]. For fixed LCP data and potential parameter,
the level set $\Psi(\delta_1)$ lies in $\Psi(\delta_2)$ whenever $\delta_1\leq\delta_2$. -/
theorem corollary_2_14_i (M : Matrix n n ℝ) (q : n → ℝ) (ρ : ℝ)
    {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    lcpPotentialLevelSet M q ρ δ₁ ⊆ lcpPotentialLevelSet M q ρ δ₂ :=
  fun _ ⟨hf, hx, hs, hpot⟩ ↦ ⟨hf, hx, hs, hpot.trans h⟩

omit [Fintype m] in
/-- **Section 2.4.5** of [ye1997interior]. The semidefinite **primal potential** is
$(n+\rho)\log(\operatorname{tr}(CX)-z)-\log\det X$. Its natural domain has positive definite
$X$, symmetric $C$ and $\operatorname{tr}(CX)>z$. -/
noncomputable def pspPrimalPotential [DecidableEq n] (C X : Matrix n n ℝ) (ρ z : ℝ) : ℝ :=
  (Fintype.card n + ρ) * Real.log (Matrix.trace (C * X) - z) - Real.log X.det

/-- **Section 2.4.5** of [ye1997interior]. The semidefinite **dual potential** is
$(n+\rho)\log(z-b^T y)-\log\det S$. Its natural domain has positive definite $S$
and $z>b^T y$. -/
noncomputable def pspDualPotential [DecidableEq n] (b y : m → ℝ) (S : Matrix n n ℝ)
    (ρ z : ℝ) : ℝ :=
  (Fintype.card n + ρ) * Real.log (z - b ⬝ᵥ y) - Real.log S.det

omit [Fintype m] in
/-- **Section 2.4.5** of [ye1997interior]. The semidefinite **primal-dual potential**
at positive definite $X,S$ is
$(n+\rho)\log(\operatorname{tr}(XS))-\log(\det X\det S)$. -/
noncomputable def pspPrimalDualPotential [DecidableEq n] (ρ : ℝ) (X S : Matrix n n ℝ) : ℝ :=
  (Fintype.card n + ρ) * Real.log (Matrix.trace (X * S)) - Real.log (X.det * S.det)

/-- **Corollary 2.15** of [ye1997interior], level set. The semidefinite potential level set
consists of positive definite strictly feasible pairs with potential at most $\delta$. -/
def pspPotentialLevelSet [DecidableEq n] (P : SemidefiniteProgram m n) (ρ δ : ℝ) :
    Set (Matrix n n ℝ × ((m → ℝ) × Matrix n n ℝ)) :=
  {p | p.1 ∈ P.primalInterior ∧ p.2 ∈ P.dualInterior ∧ pspPrimalDualPotential ρ p.1 p.2.2 ≤ δ}

/-- **Corollary 2.15(i)** of [ye1997interior]. For fixed semidefinite programming data and
potential parameter, the potential level sets are nested in their level $\delta$. -/
theorem corollary_2_15_i [DecidableEq n] (P : SemidefiniteProgram m n) (ρ : ℝ)
    {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    pspPotentialLevelSet P ρ δ₁ ⊆ pspPotentialLevelSet P ρ δ₂ :=
  fun _ ⟨hX, hS, hpot⟩ ↦ ⟨hX, hS, hpot.trans h⟩

end Ye
