/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Variational.Inequality.Product

/-!
# Nash equilibrium and variational inequalities

In a finite game, a profile is a Nash equilibrium if each player minimizes their cost over
their feasible strategies while the other players' strategies are held fixed. Convexity
and differentiability of the unilateral costs identify Nash equilibria with solutions of
the variational inequality on the product of the strategy sets.

The strategy sets can depend on the profile. The resulting inequality uses the product
evaluated at the candidate equilibrium.
-/

namespace NashGame

variable {ι : Type*} {E : ι → Type*}

/-- The cost of player $i$ at the profile obtained from $x$ by replacing its $i$-th coordinate. -/
def unilateralCost [DecidableEq ι] (cost : ι → PiLp 2 E → ℝ) (i : ι)
    (x : PiLp 2 E) (y : E i) : ℝ :=
  cost i (WithLp.toLp 2 (Function.update x.ofLp i y))

/-- Substituting a player's current strategy leaves their cost unchanged. -/
@[simp] theorem unilateralCost_self [DecidableEq ι] (cost : ι → PiLp 2 E → ℝ) (i : ι)
    (x : PiLp 2 E) : unilateralCost cost i x (x i) = cost i x :=
  congrArg (fun y => cost i (WithLp.toLp 2 y)) (Function.update_eq_self i x.ofLp)

/-- A Nash equilibrium is feasible and minimizes each player's unilateral cost over their
strategy set. The strategy sets may themselves depend on the profile. -/
def IsEquilibrium [DecidableEq ι] (K : PiLp 2 E → ∀ i, Set (E i))
    (cost : ι → PiLp 2 E → ℝ) (x : PiLp 2 E) : Prop :=
  ∀ i, x i ∈ K x i ∧ IsMinOn (unilateralCost cost i x) (K x i) (x i)

variable [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- The vector of the gradients of each player's cost in their own strategy variable. -/
noncomputable def partialGradient (cost : ι → PiLp 2 E → ℝ) (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 fun i => gradient (unilateralCost cost i x) (x i)

/-- For convex, differentiable unilateral costs at $x$, the profile $x$ is a Nash equilibrium
if and only if it solves the standard variational inequality over the product of its strategy
sets, with the vector of partial gradients as defining map. -/
theorem isEquilibrium_iff_isVariationalInequalitySolution
    {K : PiLp 2 E → ∀ i, Set (E i)} {cost : ι → PiLp 2 E → ℝ} {x : PiLp 2 E}
    (hconv : ∀ i, ConvexOn ℝ (K x i) (unilateralCost cost i x))
    (hdiff : ∀ i, ∀ y ∈ K x i, DifferentiableAt ℝ (unilateralCost cost i x) y) :
    IsEquilibrium K cost x ↔
      IsVariationalInequalitySolution (partialGradient cost) 0 0 {y | ∀ i, y i ∈ K x i} x := by
  rw [isVariationalInequalitySolution_zero_zero_pi_iff]
  refine forall_congr' fun i => and_congr_right fun hx => ?_
  have hG : ∀ y ∈ K x i, ∀ d,
      HasLineDerivAt ℝ (unilateralCost cost i x) (fderiv ℝ (unilateralCost cost i x) y d) y d :=
    fun y hy d => (hdiff i y hy).hasFDerivAt.hasLineDerivAt d
  rw [isMinOn_iff_forall_lineDeriv_nonneg (hconv i) hG hx]
  simp only [partialGradient, PiLp.toLp_apply, ← toDual_gradient,
    InnerProductSpace.toDual_apply_apply]

end NashGame
