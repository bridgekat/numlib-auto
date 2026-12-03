/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Numlib.Analysis.Variational.Inequality.Existence
import Numlib.Analysis.Variational.Inequality.Product

/-!
# Nash equilibrium and variational inequalities

In a finite game, a profile is a Nash equilibrium if each player minimizes their cost over
their feasible strategies while the other players' strategies are held fixed. Convexity
and differentiability of the unilateral costs identify Nash equilibria with solutions of
the variational inequality on the product of the strategy sets.

The strategy sets can depend on the profile. The resulting inequality uses the product
evaluated at the candidate equilibrium. For fixed nonempty compact convex strategy sets
and continuously differentiable costs, the equilibrium set is nonempty and compact.

## Main results

* `NashGame.isEquilibrium_iff_isVariationalInequalitySolution` identifies equilibrium profiles
  with solutions of the standard variational inequality.
* `NashGame.continuous_partialGradient` proves continuity of the defining field for jointly
  continuously differentiable costs.
* `NashGame.compact_nonempty_isEquilibrium` gives compact existence on the feasible product.
-/

open Set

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
  [∀ i, InnerProductSpace ℝ (E i)]

private noncomputable def coordInclusion (i : ι) : E i →L[ℝ] PiLp 2 E :=
  ((WithLp.linearEquiv 2 ℝ (∀ i, E i)).symm.toLinearMap.comp
    (LinearMap.single ℝ E i)).mkContinuous 1 (by
      intro z
      rw [one_mul]
      exact (PiLp.norm_single 2 E i z).le)

private theorem coordInclusion_apply (i : ι) (z : E i) :
    coordInclusion i z = PiLp.single 2 i z := rfl

private theorem update_eq_add_coordInclusion (x : PiLp 2 E) (i : ι) (z : E i) :
    WithLp.toLp 2 (Function.update x.ofLp i z) = x + coordInclusion i (z - x i) := by
  ext j
  rw [coordInclusion_apply, PiLp.toLp_apply, PiLp.add_apply]
  by_cases h : j = i
  · subst j
    rw [Function.update_self, PiLp.single_eq_same]
    change z = x i + (z - x i)
    abel
  · rw [Function.update_of_ne h, PiLp.single_eq_of_ne 2 h, add_zero]

private theorem hasFDerivAt_unilateralCost
    {cost : ι → PiLp 2 E → ℝ} {i : ι} {x : PiLp 2 E} {z : E i}
    (h : DifferentiableAt ℝ (cost i) (WithLp.toLp 2 (Function.update x.ofLp i z))) :
    HasFDerivAt (unilateralCost cost i x)
      ((fderiv ℝ (cost i) (WithLp.toLp 2 (Function.update x.ofLp i z))).comp
        (coordInclusion i)) z :=
  h.hasFDerivAt.comp z <| by
    simp_rw [update_eq_add_coordInclusion]
    simpa only [ContinuousLinearMap.comp_id, Function.comp_apply, id_eq] using
      (((coordInclusion i).hasFDerivAt).comp z
        ((hasFDerivAt_id z).sub_const (x i))).const_add x

variable [∀ i, CompleteSpace (E i)]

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

/-- If each cost in a finite game on real Hilbert strategy spaces is continuously differentiable
on the whole profile space, then the vector of own-strategy gradients is continuous. -/
theorem continuous_partialGradient {cost : ι → PiLp 2 E → ℝ}
    (hcost : ∀ i, ContDiff ℝ 1 (cost i)) : Continuous (partialGradient cost) := by
  apply (PiLp.continuous_toLp 2 E).comp
  apply continuous_pi
  intro i
  have heq (x : PiLp 2 E) :
      gradient (unilateralCost cost i x) (x i) =
        (InnerProductSpace.toDual ℝ (E i)).symm
          ((fderiv ℝ (cost i) x).comp (coordInclusion i)) := by
    rw [gradient, (hasFDerivAt_unilateralCost (i := i) (x := x) (z := x i)
      ((hcost i).differentiable one_ne_zero _)).fderiv,
      Function.update_eq_self, WithLp.toLp_ofLp]
  simp only [heq]
  exact (InnerProductSpace.toDual ℝ (E i)).symm.continuous.comp
    (((hcost i).continuous_fderiv one_ne_zero).clm_comp_const (coordInclusion i))

/-- Let the strategy sets of a finite game on real Hilbert spaces be nonempty, compact, and
convex. Suppose that each player's cost is continuously differentiable in the full profile
and convex in their own strategy for every fixed tuple of opponents' strategies. Then the set
of Nash equilibria is nonempty and compact. The vector of own-strategy gradients is the
defining field of the variational inequality on the product of the strategy sets. -/
theorem compact_nonempty_isEquilibrium {K : ∀ i, Set (E i)} {cost : ι → PiLp 2 E → ℝ}
    (hne : ∀ i, (K i).Nonempty) (hc : ∀ i, IsCompact (K i))
    (hconv : ∀ i x, ConvexOn ℝ (K i) (unilateralCost cost i x))
    (hsmooth : ∀ i, ContDiff ℝ 1 (cost i)) :
    {x | IsEquilibrium (fun _ => K) cost x}.Nonempty ∧
      IsCompact {x | IsEquilibrium (fun _ => K) cost x} := by
  let C : Set (PiLp 2 E) := {x | ∀ i, x i ∈ K i}
  have hCne : C.Nonempty := by
    choose y hy using hne
    exact ⟨WithLp.toLp 2 y, hy⟩
  have hCc : IsCompact C :=
    (PiLp.homeomorph 2 E).isCompact_preimage.mpr (isCompact_pi_infinite hc)
  have hCv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab i
    exact (hconv i x).1 (hx i) (hy i) ha hb hab
  have hset : {x | IsEquilibrium (fun _ => K) cost x} =
      {x | IsVariationalInequalitySolution (partialGradient cost) 0 0 C x} := by
    ext x
    exact isEquilibrium_iff_isVariationalInequalitySolution
      (K := fun _ => K) (cost := cost) (x := x) (fun i => hconv i x)
      (fun i y _ => (hasFDerivAt_unilateralCost
        ((hsmooth i).differentiable one_ne_zero _)).differentiableAt)
  rw [hset]
  exact compact_nonempty_setOf_isVariationalInequalitySolution hCne hCc hCv
    (continuous_partialGradient hsmooth).continuousOn

end NashGame
