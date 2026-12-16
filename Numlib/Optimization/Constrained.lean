/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.ToLin
import Numlib.Analysis.Calculus.Deriv.Taylor
import Numlib.Analysis.Convex.Extremum.Lagrangian
import Numlib.Analysis.Convex.Function
import Numlib.Analysis.Convex.Function.Gateaux
import Numlib.Analysis.Convex.LinearInequalities
import Numlib.Analysis.Convex.Extremum.Program

/-!
# Constrained optimization: Lagrange multipliers, Karush–Kuhn–Tucker conditions, penalty methods

This file studies the minimization of $f : E \to \mathbb{R}$ on a real normed space $E$ under
finitely many equality constraints $h_i(x) = 0$, $i \in \iota$, and inequality constraints
$g_j(x) \le 0$, $j \in \kappa$. It follows §7.3 of [quarteroni2000numerical], Chapter 12 of
[nocedal2006numerical], and Chapters 1, 2 and 4 of Bertsekas, *Constrained Optimization and Lagrange
Multiplier Methods*. The derivatives are given as data $f' : E \to (E \to_L \mathbb{R})$ and
$h_i', g_j' : E \to (E \to_L \mathbb{R})$, as in `Numlib.Analysis.Convex.Function.Gateaux`.

The main results are the existence and uniqueness of Lagrange multipliers at a regular local
minimizer, the second-order sufficient condition, the Karush–Kuhn–Tucker necessary conditions under
the linear independence constraint qualification (LICQ), their sufficiency for convex programs, the
Karush–Kuhn–Tucker conditions under Slater's condition, the convergence of the penalty method and of
the method of multipliers, and Debreu's lemma with its application to the Hessian of the augmented
Lagrangian
$$\mathcal{G}_\alpha(x, \lambda) = f(x) + \langle \lambda, h(x) \rangle + \tfrac12 \alpha
  \|h(x)\|^2.$$

## Main definitions

* `Constrained.feasibleEq`, `Constrained.feasible`: the feasible sets of the equality constraints
  and of the mixed constraints.
* `Constrained.IsRegularPoint`: a feasible point at which the gradients of the equality constraints
  are linearly independent ([quarteroni2000numerical] Definition 7.2).
* `Constrained.lagrangian`: the Lagrangian $\mathcal{L}(x, \lambda) = f(x) + \sum_i \lambda_i
  h_i(x)$.
* `Constrained.innerLagrangian`: the Lagrangian $f - \langle y, c \rangle$ of constraints with
  values in an inner product space, with the opposite sign convention for the multipliers.
* `Constrained.activeSet`, `Constrained.IsRegularPointIneq`: the active inequality constraints, and
  regularity of a point of the mixed constraints, which is LICQ ([quarteroni2000numerical]
  Definition 7.3).
* `Constrained.IsKKTPoint`: the Karush–Kuhn–Tucker conditions.
* `Constrained.penalized`, `Constrained.augmented`: the penalized Lagrangian and the augmented
  Lagrangian ([quarteroni2000numerical] (7.53) and (7.55)).

## Main results

* `Constrained.existsUnique_multipliers_of_isLocalMinOn`: at a regular local minimizer of $f$ on the
  equality constraints, the Lagrange multipliers exist and are unique ([quarteroni2000numerical]
  Property 7.11, first part).
* `Constrained.isLocalMin_of_lagrangian_second_order`: the second-order sufficient condition for a
  strict local minimizer ([quarteroni2000numerical] Property 7.11, second part).
* `Constrained.exists_kkt_of_isLocalMinOn`: under LICQ, a local minimizer is a Karush–Kuhn–Tucker
  point ([quarteroni2000numerical] Property 7.12); `Constrained.kkt_multipliers_unique` gives the
  uniqueness of the multipliers.
* `Constrained.exists_contDiff_feasible_arc`: under LICQ, every direction of the linearized cone is
  the velocity of a feasible arc, of class $C^n$ when the constraints are.
* `Constrained.isMinOn_of_lagrangian_convexOn`: the Karush–Kuhn–Tucker conditions are sufficient for
  a convex program ([quarteroni2000numerical] Property 7.15).
* `Constrained.exists_kkt_of_convexOn_of_slater`: a minimizer of a differentiable convex program
  that satisfies Slater's condition is a Karush–Kuhn–Tucker point.
* `Constrained.penalty_clusterPt`, `Constrained.tendsto_penalty_of_unique`,
  `Constrained.augmented_clusterPt`: convergence of the penalty method and of the method of
  multipliers, in the cluster-point form of [quarteroni2000numerical] Property 7.16.
* `Constrained.exists_forall_pos_add_mul_sq_norm_of_pos_on_ker`: **Debreu's lemma**: a bilinear form
  that is positive on the kernel of $A$ becomes positive definite after the addition of
  $\alpha \|A \cdot\|^2$ for large $\alpha$.
* `Constrained.fderiv_fderiv_augmented_apply`: at a feasible point, the Hessian of the augmented
  Lagrangian is $H_{\mathcal{G}_\alpha} = H_{\mathcal{L}} + \alpha J_h^T J_h$.
* `Constrained.exists_forall_pos_fderiv_fderiv_augmented`: at a feasible point where the Hessian of
  the Lagrangian is positive on the tangent space of the constraints, the Hessian of the augmented
  Lagrangian is positive definite for large $\alpha$ ([quarteroni2000numerical] Property 7.17).

## Proof outline

The existence of Lagrange multipliers comes from the Mathlib theorem
`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`, which gives a nontrivial pair
$(\Lambda, \Lambda_0)$; regularity allows the normalization $\Lambda_0 = 1$. The Karush–Kuhn–Tucker
theorem under LICQ is proved, not assumed. By the implicit function theorem applied to the active
constraints, the tangent cone of the feasible set contains the linearized cone. The first-order
condition holds on the tangent cone (`IsLocalMinOn.hasFDerivWithinAt_nonneg`), and Farkas' lemma
`ConvexAnalysis.farkas` turns it into multipliers.

## Implementation notes

* The smooth theory of this file and the convex theory of `Numlib.Analysis.Convex.Extremum.Program`
  meet in two places. The sufficiency theorem `Constrained.isMinOn_of_lagrangian_convexOn` is the
  tangent inequality of `Numlib.Analysis.Convex.Function.Gateaux`, and the Slater theorem
  `Constrained.exists_kkt_of_convexOn_of_slater` is restated from
  `ConvexAnalysis.exists_multipliers_of_slater_eq`.
* Property 7.16 of [quarteroni2000numerical] states that the sequence of penalty minimizers
  converges. Here it is stated for cluster points. Convergence needs a unique constrained minimizer
  and a bounded sequence (`Constrained.tendsto_penalty_of_unique`).
* `Constrained.lagrangian` and `Constrained.augmented` add the multiplier term, and
  `Constrained.innerLagrangian` subtracts it. The conventions agree under $y \mapsto -y$
  (`Constrained.innerLagrangian_apply_eq_lagrangian`,
  `Constrained.innerLagrangian_apply_eq_augmented`).
-/

open Filter Set Topology

namespace Constrained

/-! ### Feasible sets, active constraints and the Lagrangian -/

section Defs

variable {E : Type*} {ι κ : Type*}

/-- The **feasible set** of the equality constraints $h_i(x) = 0$, $i \in \iota$: the set of
$x \in E$ with $h_i(x) = 0$ for all $i$. This is (7.50) of [quarteroni2000numerical]. -/
def feasibleEq (h : ι → E → ℝ) : Set E := {x | ∀ i, h i x = 0}

/-- The **feasible set** of the mixed constraints: the set of $x \in E$ with $h_i(x) = 0$ for all
$i \in \iota$ and $g_j(x) \le 0$ for all $j \in \kappa$. This is (7.51) of
[quarteroni2000numerical]. -/
def feasible (h : ι → E → ℝ) (g : κ → E → ℝ) : Set E := {x | (∀ i, h i x = 0) ∧ ∀ j, g j x ≤ 0}

/-- A point $x$ is in the feasible set of the equality constraints if and only if $h_i(x) = 0$ for
all $i$. -/
@[simp] theorem mem_feasibleEq {h : ι → E → ℝ} {x : E} : x ∈ feasibleEq h ↔ ∀ i, h i x = 0 :=
  Iff.rfl

/-- A point $x$ is in the feasible set of the mixed constraints if and only if $h_i(x) = 0$ for all
$i$ and $g_j(x) \le 0$ for all $j$. -/
@[simp] theorem mem_feasible {h : ι → E → ℝ} {g : κ → E → ℝ} {x : E} :
    x ∈ feasible h g ↔ (∀ i, h i x = 0) ∧ ∀ j, g j x ≤ 0 := Iff.rfl

/-- The **active set** of the inequality constraints at $x$ is
$\mathcal{J}(x) = \{j \in \kappa : g_j(x) = 0\}$. This is from Definition 7.3 of
[quarteroni2000numerical]. -/
def activeSet (g : κ → E → ℝ) (x : E) : Set κ := {j | g j x = 0}

/-- A constraint $j$ is in the active set at $x$ if and only if $g_j(x) = 0$. -/
@[simp] theorem mem_activeSet {g : κ → E → ℝ} {x : E} {j : κ} : j ∈ activeSet g x ↔ g j x = 0 :=
  Iff.rfl

variable [Fintype ι]

/-- The **Lagrangian** of the equality-constrained problem, for finitely many constraints $h_i$ and
multipliers $\lambda \in \mathbb{R}^\iota$:
$$\mathcal{L}(x, \lambda) = f(x) + \sum_i \lambda_i h_i(x).$$
This is the Lagrangian of §7.3 of [quarteroni2000numerical].

It is the real-valued, differentiable form of the Lagrangian `ConvexAnalysis.lagrangian` of
[rockafellar1970convex] for the program with the perturbed constraints $h(x) = u$
(`Constrained.coe_lagrangian_eq`). The convex-analysis Lagrangian takes values in `EReal` and is
defined for an arbitrary perturbation bifunction. -/
def lagrangian (f : E → ℝ) (h : ι → E → ℝ) (x : E) (l : ι → ℝ) : ℝ := f x + ∑ i, l i * h i x

/-- The Lagrangian at $(x, \lambda)$ is $f(x) + \sum_i \lambda_i h_i(x)$. -/
theorem lagrangian_apply (f : E → ℝ) (h : ι → E → ℝ) (x : E) (l : ι → ℝ) :
    lagrangian f h x l = f x + ∑ i, l i * h i x := rfl

/-- Let $x$ be in the feasible set of the equality constraints. Then
$\mathcal{L}(x, \lambda) = f(x)$ for every $\lambda$. -/
theorem lagrangian_eq_of_mem {f : E → ℝ} {h : ι → E → ℝ} {x : E} (hx : x ∈ feasibleEq h)
    (l : ι → ℝ) : lagrangian f h x l = f x := by
  simp [lagrangian, hx _]

/-- **The equality-constrained Lagrangian is the Lagrangian of [rockafellar1970convex], §29.** For a
perturbation bifunction $F$, the Lagrangian of [rockafellar1970convex] is $L(v, x) = \inf_u
(\langle u, v \rangle + F(u, x))$. Take the perturbation $F(u, x) = f(x)$ if $h(x) = u$ and
$F(u, x) = +\infty$ otherwise, which shifts the constraints $h(x) = 0$ to $h(x) = u$, and take
the dot product pairing on $\mathbb{R}^\iota$. Then for every $x$ and $\lambda$,
$L(\lambda, x) = f(x) + \sum_i \lambda_i h_i(x)$, read as an element of $[-\infty, +\infty]$.

The infimum is attained at $u = h(x)$. The Lagrangian of [rockafellar1970convex] is
`ConvexAnalysis.lagrangian` with the pairing `dotProductBilin ℝ ℝ`. -/
theorem coe_lagrangian_eq (f : E → ℝ) (h : ι → E → ℝ) (x : E) (l : ι → ℝ) :
    ((lagrangian f h x l : ℝ) : EReal) =
      ConvexAnalysis.lagrangian (dotProductBilin ℝ ℝ)
        (fun u y => if (fun i => h i y) = u then ((f y : ℝ) : EReal) else ⊤) l x := by
  have hval : ((lagrangian f h x l : ℝ) : EReal) =
      (((dotProductBilin ℝ ℝ (fun i => h i x) l : ℝ)) : EReal) + ((f x : ℝ) : EReal) := by
    rw [← EReal.coe_add, dotProductBilin_apply_apply, lagrangian, dotProduct, add_comm]
    simp only [mul_comm]
  rw [ConvexAnalysis.lagrangian_apply]
  refine le_antisymm (le_iInf fun u => ?_) (iInf_le_of_le (fun i => h i x) ?_)
  · split_ifs with hu
    · rw [← hu, hval]
    · rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · rw [ite_eq_left rfl, hval]

end Defs

/-! ### The Lagrangian with inner-product pairing -/

section InnerLagrangian

variable {E F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **Lagrangian** of the equality constraints $c(x) = 0$ with values in a real inner product
space $F$, as a function of $x$ for a fixed multiplier $y \in F$:
$$\mathcal{L}(\cdot, y) = f - \langle y, c \rangle.$$
This is (1.1.1) of [cartis2022evaluation] and (12.33) of [nocedal2006numerical].

The multipliers enter with a minus sign. `Constrained.lagrangian`, which is
$f + \sum_i \lambda_i h_i$ for an indexed family of real constraints, and
`Constrained.augmented`, which is $f + \langle \lambda, h \rangle + \frac12 \alpha \|h\|^2$, use
a plus sign. The conventions agree under $y \mapsto -y$
(`Constrained.innerLagrangian_apply_eq_lagrangian`,
`Constrained.innerLagrangian_apply_eq_augmented`). The prefix "inner" refers to the pairing
$\langle y, c(x) \rangle$ through the inner product of $F$, as opposed to the indexed sum of
`Constrained.lagrangian`; it does not refer to the inner solvers of two-phase methods. The
definition is reducible, so that statements about `fun z => f z - ⟪y, c z⟫` apply to it. -/
noncomputable abbrev innerLagrangian (f : E → ℝ) (c : E → F) (y : F) : E → ℝ :=
  fun z => f z - inner ℝ y (c z)

/-- The Lagrangian $f - \langle y, c \rangle$ at $x$ is $f(x) - \langle y, c(x) \rangle$. -/
theorem innerLagrangian_apply (f : E → ℝ) (c : E → F) (y : F) (x : E) :
    innerLagrangian f c y x = f x - inner ℝ y (c x) := rfl

/-- **The two sign conventions for the Lagrangian.** Let $\iota$ be finite and let
$c : E \to \mathbb{R}^\iota$ take values in the Euclidean space $\mathbb{R}^\iota$. Then for
every $y \in \mathbb{R}^\iota$ and $x \in E$, the Lagrangian $f(x) - \langle y, c(x) \rangle$
equals $\mathcal{L}(x, -y)$, the Lagrangian `Constrained.lagrangian` of the coordinate
constraints $c_i$ with the multipliers $\lambda = -y$. -/
theorem innerLagrangian_apply_eq_lagrangian [Fintype ι] (f : E → ℝ)
    (c : E → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) (x : E) :
    innerLagrangian f c y x = lagrangian f (fun i z => c z i) x (fun i => -y i) := by
  simp [innerLagrangian, lagrangian, PiLp.inner_apply, sub_eq_add_neg, Finset.sum_neg_distrib,
    mul_comm]

end InnerLagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Regular points and Lagrange multipliers -/

omit [Fintype κ] in
/-- A **regular point** of the equality constraints is a feasible point $x$ at which the gradients
$h_i'(x)$, $i \in \iota$, are linearly independent. This is the linear independence constraint
qualification for equality constraints, Definition 7.2 of [quarteroni2000numerical]. -/
def IsRegularPoint (h : ι → E → ℝ) (h' : ι → E → E →L[ℝ] ℝ) (x : E) : Prop :=
  x ∈ feasibleEq h ∧ LinearIndependent ℝ fun i => h' i x

/-- Let $f$ have the derivative $f'(x)$ at $x$, and let each $h_i$ have the derivative $h_i'(x)$ at
$x$. Then for every $\lambda$, the map $y \mapsto \mathcal{L}(y, \lambda)$ has the derivative
$f'(x) + \sum_i \lambda_i h_i'(x)$ at $x$. -/
theorem lagrangian_hasFDerivAt {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {h : ι → E → ℝ}
    {h' : ι → E → E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f (f' x) x)
    (hh : ∀ i, HasFDerivAt (h i) (h' i x) x) (l : ι → ℝ) :
    HasFDerivAt (fun y => lagrangian f h y l) (f' x + ∑ i, l i • h' i x) x :=
  hf.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hh i).const_mul (l i))

/-! ### Lagrange multipliers at a regular local minimizer -/

/-- **Existence and uniqueness of Lagrange multipliers.** Let $E$ be complete, and let $x$ be a
regular point of the equality constraints that is a local minimizer of $f$ on the feasible set.
Let $f$ and each $h_i$ be strictly differentiable at $x$, with derivatives $f'(x)$ and
$h_i'(x)$. Then there is a unique $\lambda \in \mathbb{R}^\iota$ with
$$f'(x) + \sum_i \lambda_i h_i'(x) = 0,$$
that is, the Lagrangian is stationary in $x$ at $(x, \lambda)$. This is the first part of
Property 7.11 of [quarteroni2000numerical], with the regularity hypothesis that the source
omits; without it, multipliers need not exist, as for $\min x$ subject to $x^2 = 0$.

Existence up to normalization is the Mathlib theorem
`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`, which needs the strict
differentiability and the completeness. Regularity forces the multiplier of $f'(x)$ to be
nonzero, and it gives the uniqueness. -/
theorem existsUnique_multipliers_of_isLocalMinOn [CompleteSpace E] {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ} {x : E}
    (hx : IsRegularPoint h h' x) (hmin : IsLocalMinOn f (feasibleEq h) x)
    (hf : HasStrictFDerivAt f (f' x) x) (hh : ∀ i, HasStrictFDerivAt (h i) (h' i x) x) :
    ∃! l : ι → ℝ, f' x + ∑ i, l i • h' i x = 0 := by
  have hset : feasibleEq h = {y | ∀ i, h i y = h i x} := by
    ext y
    simp only [feasibleEq, Set.mem_ofPred_eq]
    exact forall_congr' fun i => by rw [hx.1 i]
  have hextr : IsLocalExtrOn f {y | ∀ i, h i y = h i x} x := by
    rw [← hset]; exact IsMinFilter.isExtrFilter hmin
  obtain ⟨Λ, Λ₀, hne, hsum⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt hh hf
  have hΛ₀ : Λ₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hsum
    exact hne (Prod.ext (funext fun i => Fintype.linearIndependent_iff.1 hx.2 _ hsum i) rfl)
  have hnorm : f' x + ∑ i, (Λ i / Λ₀) • h' i x = 0 := by
    have h1 : ∑ i, (Λ i / Λ₀) • h' i x = Λ₀⁻¹ • ∑ i, Λ i • h' i x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]
    have h2 : f' x = Λ₀⁻¹ • (Λ₀ • f' x) := by rw [smul_smul, inv_mul_cancel₀ hΛ₀, one_smul]
    rw [h1, h2, ← smul_add, add_comm, hsum, smul_zero]
  refine ⟨fun i => Λ i / Λ₀, hnorm, fun l hl => funext fun i => ?_⟩
  have h2 : ∑ j, (l j - Λ j / Λ₀) • h' j x = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact add_left_cancel (hl.trans hnorm.symm)
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hx.2 _ h2 i)

/-! ### The second-order sufficient condition -/

/-- **The second-order sufficient condition.** Let $E$ be finite-dimensional, let $x$ be in the
feasible set of the equality constraints, and let $\lambda \in \mathbb{R}^\iota$. Let $f$ and
each $h_i$ be differentiable at every point $y$ of a neighbourhood of $x$, with derivatives
$f'(y)$ and $h_i'(y)$. Let the derivative of the Lagrangian
$y \mapsto f'(y) + \sum_i \lambda_i h_i'(y)$ be differentiable at $x$, with derivative $H$ (the
Hessian of the Lagrangian at $(x, \lambda)$). Suppose that the Lagrangian is stationary at $x$,
$f'(x) + \sum_i \lambda_i h_i'(x) = 0$, and that $H$ is positive definite on the tangent space
of the constraints: $H(z, z) > 0$ for every $z \neq 0$ with $h_i'(x) z = 0$ for all $i$. Then
$x$ is a strict local minimizer of $f$ on the feasible set: there is $\delta > 0$ such that
$f(x) < f(y)$ for every feasible $y \neq x$ with $\|y - x\| < \delta$. This is the second part
of Property 7.11 of [quarteroni2000numerical] and Theorem 12.6 of [nocedal2006numerical].

Neither regularity nor the implicit function theorem is needed. Suppose there are feasible
$y_k \to x$ with $y_k \neq x$ and $f(y_k) \le f(x)$. Since $E$ is finite-dimensional, the unit
directions of $y_k - x$ have a cluster point $z$ in the tangent space. The second-order
expansion of the Lagrangian (`isLittleO_taylor_two`), which equals $f$ at feasible points,
forces $H(z, z) \le 0$. -/
theorem isLocalMin_of_lagrangian_second_order [FiniteDimensional ℝ E] {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ} {x : E} {l : ι → ℝ}
    {H : E →L[ℝ] E →L[ℝ] ℝ} (hx : x ∈ feasibleEq h) (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y)
    (hh : ∀ i, ∀ᶠ y in 𝓝 x, HasFDerivAt (h i) (h' i y) y)
    (hH : HasFDerivAt (fun y => f' y + ∑ i, l i • h' i y) H x)
    (hstat : f' x + ∑ i, l i • h' i x = 0)
    (hpos : ∀ z, z ≠ 0 → (∀ i, h' i x z = 0) → 0 < H z z) :
    ∃ δ > 0, ∀ y ∈ feasibleEq h, dist y x < δ → y ≠ x → f x < f y := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ y, y ∈ feasibleEq h ∧ dist y x < 1 / ((n : ℝ) + 1) ∧ y ≠ x ∧
      f y ≤ f x := by
    intro n
    obtain ⟨y, hyS, hyd, hyne, hyf⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨y, hyS, hyd, hyne, hyf⟩
  choose y hyS hyd hyne hyf using hseq
  have hylim : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (hyd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hwne : ∀ n, y n - x ≠ 0 := fun n => sub_ne_zero.2 (hyne n)
  set u : ℕ → E := fun n => ‖y n - x‖⁻¹ • (y n - x) with hu
  have hunorm : ∀ n, ‖u n‖ = 1 := fun n => by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hwne n))]
  obtain ⟨z, hz, φ, hφ, hulim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    fun n => mem_sphere_zero_iff_norm.2 (hunorm n)
  have hz0 : z ≠ 0 := by
    intro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz
    exact zero_ne_one hz
  have hyφ : Tendsto (y ∘ φ) atTop (𝓝 x) := hylim.comp hφ.tendsto_atTop
  -- the cluster direction lies in the tangent space of the constraints
  have htangent : ∀ i, h' i x z = 0 := by
    intro i
    have hd : HasFDerivAt (h i) (h' i x) x := (hh i).self_of_nhds
    have h1 := (hasFDerivAt_iff_tendsto.1 hd).comp hyφ
    have h2 : ∀ n, ‖y (φ n) - x‖⁻¹ * ‖h i (y (φ n)) - h i x - h' i x (y (φ n) - x)‖
        = ‖h' i x (u (φ n))‖ := by
      intro n
      rw [hyS (φ n) i, hx i, sub_self, zero_sub, norm_neg, hu, map_smul, norm_smul, norm_inv,
        norm_norm]
    have h3 : Tendsto (fun n => ‖h' i x (u (φ n))‖) atTop (𝓝 0) := by
      refine h1.congr fun n => ?_
      exact h2 n
    have h4 : Tendsto (fun n => ‖h' i x (u (φ n))‖) atTop (𝓝 ‖h' i x z‖) :=
      (((h' i x).continuous.tendsto z).comp hulim).norm
    exact norm_eq_zero.1 (tendsto_nhds_unique h4 h3)
  -- the second-order expansion of the Lagrangian along the sequence
  set L : E → ℝ := fun y => lagrangian f h y l with hLdef
  set L' : E → E →L[ℝ] ℝ := fun y => f' y + ∑ i, l i • h' i y with hL'def
  have hL : ∀ᶠ y in 𝓝 x, HasFDerivAt L (L' y) y := by
    filter_upwards [hf, eventually_all.2 hh] with y hfy hhy
    exact lagrangian_hasFDerivAt hfy hhy l
  have hpeano := isLittleO_taylor_two hL hH
  have hL'x : L' x = 0 := hstat
  have hr := (hpeano.tendsto_div_nhds_zero).comp hyφ
  have hkey : ∀ n, H (u (φ n)) (u (φ n)) / 2
      ≤ -((L (y (φ n)) - L x - L' x (y (φ n) - x) - H (y (φ n) - x) (y (φ n) - x) / 2)
          / ‖y (φ n) - x‖ ^ 2) := by
    intro n
    have hLy : L (y (φ n)) = f (y (φ n)) := lagrangian_eq_of_mem (hyS _) l
    have hLx : L x = f x := lagrangian_eq_of_mem hx l
    have hn : ‖y (φ n) - x‖ ≠ 0 := norm_ne_zero_iff.2 (hwne _)
    have hnpos : 0 < ‖y (φ n) - x‖ ^ 2 := pow_pos (norm_pos_iff.2 (hwne _)) 2
    have hHu : H (u (φ n)) (u (φ n)) = H (y (φ n) - x) (y (φ n) - x) / ‖y (φ n) - x‖ ^ 2 := by
      simp only [hu, map_smul, smul_apply, smul_eq_mul]
      field_simp
    rw [hHu, hLy, hLx, hL'x, zero_apply, sub_zero]
    have hd : (f (y (φ n)) - f x) / ‖y (φ n) - x‖ ^ 2 ≤ 0 :=
      div_nonpos_iff.2 (Or.inr ⟨by linarith [hyf (φ n)], hnpos.le⟩)
    have hsplit : -((f (y (φ n)) - f x - H (y (φ n) - x) (y (φ n) - x) / 2) / ‖y (φ n) - x‖ ^ 2)
        = H (y (φ n) - x) (y (φ n) - x) / ‖y (φ n) - x‖ ^ 2 / 2
          - (f (y (φ n)) - f x) / ‖y (φ n) - x‖ ^ 2 := by
      field_simp
      ring
    rw [hsplit]
    linarith
  have hlimL : Tendsto (fun n => H (u (φ n)) (u (φ n)) / 2) atTop (𝓝 (H z z / 2)) := by
    have hcont : Continuous fun v : E => H v v :=
      H.continuous₂.comp (continuous_id.prodMk continuous_id)
    exact ((hcont.tendsto z).comp hulim).div_const 2
  have hlimR : Tendsto (fun n => -((L (y (φ n)) - L x - L' x (y (φ n) - x)
      - H (y (φ n) - x) (y (φ n) - x) / 2) / ‖y (φ n) - x‖ ^ 2)) atTop (𝓝 (-0)) := by
    refine Tendsto.neg ?_
    refine hr.congr fun n => ?_
    simp only [Function.comp_apply]
  rw [neg_zero] at hlimR
  have hle := le_of_tendsto_of_tendsto' hlimL hlimR hkey
  have := hpos z hz0 htangent
  linarith

/-! ### Karush–Kuhn–Tucker points -/

/-- A **regular point** of the mixed constraints is a point $x$ with $h_i(x) = 0$ for all $i$ and
$g_j(x) \le 0$ for all $j$, at which the gradients $h_i'(x)$, $i \in \iota$, together with the
gradients $g_j'(x)$ of the active constraints $j \in \mathcal{J}(x)$, are linearly independent.
This is the linear independence constraint qualification (LICQ), Definition 7.3 of
[quarteroni2000numerical].

The family of gradients is indexed by the disjoint union of $\iota$ and the active set. -/
def IsRegularPointIneq (h : ι → E → ℝ) (h' : ι → E → E →L[ℝ] ℝ) (g : κ → E → ℝ)
    (g' : κ → E → E →L[ℝ] ℝ) (x : E) : Prop :=
  (∀ i, h i x = 0) ∧ (∀ j, g j x ≤ 0) ∧
    LinearIndependent ℝ (Sum.elim (fun i => h' i x) fun j : activeSet g x => g' j x)

omit [Fintype ι] [Fintype κ] in
/-- A point $x$ is a regular point of the mixed constraints if and only if it is feasible and the
gradients $h_i'(x)$ together with the active gradients $g_j'(x)$, $j \in \mathcal{J}(x)$, are
linearly independent. -/
theorem isRegularPointIneq_iff {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ} {g : κ → E → ℝ}
    {g' : κ → E → E →L[ℝ] ℝ} {x : E} :
    IsRegularPointIneq h h' g g' x ↔ (∀ i, h i x = 0) ∧ (∀ j, g j x ≤ 0) ∧
      LinearIndependent ℝ (Sum.elim (fun i => h' i x) fun j : activeSet g x => g' j x) :=
  Iff.rfl

omit [Fintype ι] [Fintype κ] in
/-- A regular point of the mixed constraints is in the feasible set of the mixed constraints. -/
theorem IsRegularPointIneq.mem_feasible {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ}
    {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E} (hx : IsRegularPointIneq h h' g g' x) :
    x ∈ feasible h g :=
  ⟨hx.1, hx.2.1⟩

/-- The **Karush–Kuhn–Tucker conditions** for $\min f$ subject to $h = 0$ and $g \le 0$, at a point
$x$ with multipliers $\lambda \in \mathbb{R}^\iota$ and $\mu \in \mathbb{R}^\kappa$: $x$ is
feasible, the Lagrangian $\mathcal{M}(x, \lambda, \mu) = f(x) + \sum_i \lambda_i h_i(x) + \sum_j
\mu_j g_j(x)$ is stationary in $x$,
$$f'(x) + \sum_i \lambda_i h_i'(x) + \sum_j \mu_j g_j'(x) = 0,$$
the inequality multipliers are nonnegative, $\mu_j \ge 0$, and complementary slackness
$\mu_j g_j(x) = 0$ holds for every $j$. These are the conditions of Property 7.12 and §7.3.1 of
[quarteroni2000numerical]. -/
structure IsKKTPoint (f' : E → E →L[ℝ] ℝ) (h : ι → E → ℝ) (h' : ι → E → E →L[ℝ] ℝ)
    (g : κ → E → ℝ) (g' : κ → E → E →L[ℝ] ℝ) (x : E) (l : ι → ℝ) (μ : κ → ℝ) : Prop where
  /-- The equality constraints hold at $x$: $h_i(x) = 0$ for all $i$. -/
  feasible_eq : ∀ i, h i x = 0
  /-- The inequality constraints hold at $x$: $g_j(x) \le 0$ for all $j$. -/
  feasible_ineq : ∀ j, g j x ≤ 0
  /-- Stationarity of the Lagrangian in $x$: $f'(x) + \sum_i \lambda_i h_i'(x) + \sum_j \mu_j
  g_j'(x) = 0$. -/
  stationary : f' x + ∑ i, l i • h' i x + ∑ j, μ j • g' j x = 0
  /-- The inequality multipliers are nonnegative: $\mu_j \ge 0$ for all $j$. -/
  nonneg : ∀ j, 0 ≤ μ j
  /-- Complementary slackness: $\mu_j g_j(x) = 0$ for all $j$. -/
  complementary : ∀ j, μ j * g j x = 0

/-- A Karush–Kuhn–Tucker point is in the feasible set of the mixed constraints. -/
theorem IsKKTPoint.mem_feasible {f' : E → E →L[ℝ] ℝ} {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ}
    {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E} {l : ι → ℝ} {μ : κ → ℝ}
    (hx : IsKKTPoint f' h h' g g' x l μ) : x ∈ feasible h g :=
  ⟨hx.feasible_eq, hx.feasible_ineq⟩

/-- At a Karush–Kuhn–Tucker point $x$ with multipliers $(\lambda, \mu)$, the multiplier $\mu_j$ of a
constraint $j$ that is not active at $x$ is zero. -/
theorem IsKKTPoint.eq_zero_of_notMem_activeSet {f' : E → E →L[ℝ] ℝ} {h : ι → E → ℝ}
    {h' : ι → E → E →L[ℝ] ℝ} {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E} {l : ι → ℝ}
    {μ : κ → ℝ} (hx : IsKKTPoint f' h h' g g' x l μ) {j : κ} (hj : j ∉ activeSet g x) :
    μ j = 0 :=
  (mul_eq_zero.1 (hx.complementary j)).resolve_right hj

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] in
/-- Let $\kappa$ be finite and let $F_j$, $j \in \kappa$, be elements of an additive commutative
monoid with $F_j = 0$ for every $j$ outside the active set $\mathcal{J}(x)$. Then $\sum_{j \in
\kappa} F_j = \sum_{j \in \mathcal{J}(x)} F_j$. -/
theorem sum_eq_sum_activeSet {V : Type*} [AddCommMonoid V] {g : κ → E → ℝ} {x : E}
    [Fintype (activeSet g x)] {F : κ → V} (hF : ∀ j, j ∉ activeSet g x → F j = 0) :
    ∑ j, F j = ∑ j : activeSet g x, F j := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun j => j ∈ activeSet g x)
    (fun j _ hj => by_contra fun hj' => hj (hF j hj'))]
  exact Finset.sum_subtype _ (fun j => by simp) F

/-- **Uniqueness of the Karush–Kuhn–Tucker multipliers.** Let $x$ be a regular point of the mixed
constraints. If $x$ is a Karush–Kuhn–Tucker point with the multipliers $(\lambda, \mu)$ and with
the multipliers $(\lambda', \mu')$, then $\lambda = \lambda'$ and $\mu = \mu'$. This is the
uniqueness ("only two vectors") in Property 7.12 of [quarteroni2000numerical].

Complementary slackness makes the multipliers of the inactive constraints zero. The difference
of the two stationarity equations is then a vanishing combination of the linearly independent
gradients $h_i'(x)$ and active $g_j'(x)$. -/
theorem kkt_multipliers_unique {f' : E → E →L[ℝ] ℝ} {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ}
    {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E} (hx : IsRegularPointIneq h h' g g' x)
    {l l' : ι → ℝ} {μ μ' : κ → ℝ} (h₁ : IsKKTPoint f' h h' g g' x l μ)
    (h₂ : IsKKTPoint f' h h' g g' x l' μ') : l = l' ∧ μ = μ' := by
  classical
  set c : ι ⊕ activeSet g x → ℝ := Sum.elim (fun i => l i - l' i) fun j => μ j - μ' j with hc
  have hsum : ∑ s, c s • Sum.elim (fun i => h' i x) (fun j : activeSet g x => g' j x) s = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [hc, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_eq_sum_activeSet (F := fun j => (μ j - μ' j) • g' j x)
      (fun j hj => by rw [h₁.eq_zero_of_notMem_activeSet hj, h₂.eq_zero_of_notMem_activeSet hj,
        sub_self, zero_smul])]
    have e := congrArg₂ (· - ·) h₁.stationary h₂.stationary
    simp only [sub_zero] at e
    rw [← e]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  have hzero := Fintype.linearIndependent_iff.1 hx.2.2 _ hsum
  refine ⟨funext fun i => sub_eq_zero.1 (hzero (Sum.inl i)), funext fun j => ?_⟩
  by_cases hj : j ∈ activeSet g x
  · exact sub_eq_zero.1 (hzero (Sum.inr ⟨j, hj⟩))
  · rw [h₁.eq_zero_of_notMem_activeSet hj, h₂.eq_zero_of_notMem_activeSet hj]

/-!
### The Karush–Kuhn–Tucker necessary conditions under LICQ

The proof has four steps. (a) A linearly independent family of functionals is jointly surjective
onto $\mathbb{R}^\sigma$. (b) If a map $c$ has a surjective strict derivative $c'$ at $a$, then for
every direction $z$ there is a curve $\gamma$ with $\gamma(0) = a$, $\gamma'(0) = z$ and
$c(\gamma(t)) = c(a) + t\, c'z$; this is the implicit function theorem. (c) Under LICQ the
linearized cone is contained in the positive tangent cone of the feasible set. (d) The first-order
condition `IsLocalMinOn.hasFDerivWithinAt_nonneg` holds on that cone, and Farkas' lemma turns it
into multipliers.
-/

omit [Fintype ι] [Fintype κ] in
/-- Let $\sigma$ be finite and let $\varphi_s$, $s \in \sigma$, be linearly independent continuous
linear functionals on $E$. Then they are jointly surjective: the map
$v \mapsto (\varphi_s(v))_{s \in \sigma}$ from $E$ to $\mathbb{R}^\sigma$ is surjective.

This is the dual form of linear independence, `span_flip_eq_top_iff_linearIndependent`. The map
is `ContinuousLinearMap.pi φ`. -/
theorem _root_.LinearIndependent.range_pi_eq_top {σ : Type*} [Finite σ] {φ : σ → E →L[ℝ] ℝ}
    (hφ : LinearIndependent ℝ φ) : (ContinuousLinearMap.pi φ).range = ⊤ := by
  cases nonempty_fintype σ
  have hφ' : LinearIndependent ℝ fun s => ⇑(φ s) := by
    rw [Fintype.linearIndependent_iff] at hφ ⊢
    intro g hg s
    refine hφ g ?_ s
    ext v
    have := congrFun hg v
    simpa [Finset.sum_apply] using this
  have hspan := span_flip_eq_top_iff_linearIndependent.2 hφ'
  have hrange : Set.range (flip fun s => ⇑(φ s))
      = ((ContinuousLinearMap.pi φ).range : Set (σ → ℝ)) := by
    ext w
    simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, by ext s; rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, by ext s; rfl⟩
  rw [hrange, Submodule.span_eq] at hspan
  exact hspan

omit [Fintype ι] [Fintype κ] in
/-- **Curves through level sets** (implicit function theorem). Let $E$ be complete, let $F$ be a
finite-dimensional normed space, and let $c : E \to F$ be strictly differentiable at $a$ with
surjective derivative $c'$. Then for every direction $z \in E$ there is a curve
$\gamma : \mathbb{R} \to E$ with $\gamma(0) = a$ and $\gamma'(0) = z$, such that
$c(\gamma(t)) = c(a) + t\, c'z$ for all $t$ near $0$. Moreover, for every
$n \in \mathbb{N} \cup \{\infty, \omega\}$, if $c$ is $C^n$ at $a$, then $\gamma$ is $C^n$ at
$0$.

The curve is $t \mapsto \psi(c(a) + t\, c'z, t P z)$, where $\psi$ is the local inverse of
$y \mapsto (c(y), P(y - a))$ given by `ImplicitFunctionData` and $P$ is a projection onto
$\ker c'$. Its derivative at $0$ is $(c', P)^{-1}(c'z, Pz) = z$, and $\psi$ is $C^n$ by the
inverse function theorem. -/
theorem exists_contDiffAt_of_hasStrictFDerivAt_of_range_eq_top [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {c : E → F}
    {c' : E →L[ℝ] F} {a : E} (hc : HasStrictFDerivAt c c' a) (hc' : c'.range = ⊤) (z : E) :
    ∃ γ : ℝ → E, γ 0 = a ∧ HasDerivAt γ z 0 ∧
      (∀ n : WithTop ℕ∞, ContDiffAt ℝ n c a → ContDiffAt ℝ n γ 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), c (γ t) = c a + t • c' z := by
  have := FiniteDimensional.completeSpace ℝ F
  set D : ImplicitFunctionData ℝ E F c'.ker :=
    HasStrictFDerivAt.implicitFunctionDataOfComplemented c c' hc hc'
      c'.ker_closedComplemented_of_finiteDimensional_range with hD
  have hpt : D.prodFun D.pt = (c a, 0) := by
    simp [hD, ImplicitFunctionData.prodFun, HasStrictFDerivAt.implicitFunctionDataOfComplemented]
  set P : E →L[ℝ] c'.ker := D.rightDeriv with hP
  set ψ : F × c'.ker → E := fun q => D.toOpenPartialHomeomorph.symm q with hψ
  set p : ℝ → F × c'.ker := fun t => (c a + t • c' z, t • P z) with hp
  have hp0 : p 0 = D.prodFun D.pt := by rw [hpt]; simp [hp]
  have hpderiv : HasDerivAt p (c' z, P z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => c a + t • c' z) (c' z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c' z)).const_add (c a)
    have h2 : HasDerivAt (fun t : ℝ => t • P z) (P z) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (P z)
    exact h1.prodMk h2
  set e := D.leftDeriv.equivProdOfSurjectiveOfIsCompl D.rightDeriv D.range_leftDeriv
    D.range_rightDeriv D.isCompl_ker with he
  have hψderiv : HasStrictFDerivAt ψ (e.symm : F × c'.ker →L[ℝ] E) (D.prodFun D.pt) :=
    D.hasStrictFDerivAt.to_localInverse
  have hleft : D.toOpenPartialHomeomorph.symm (D.prodFun D.pt) = a :=
    D.toOpenPartialHomeomorph.left_inv D.pt_mem_toOpenPartialHomeomorph_source
  refine ⟨fun t => ψ (p t), ?_, ?_, fun n hcn => ?_, ?_⟩
  · change ψ (p 0) = a
    rw [hp0]
    exact hleft
  · rw [← hp0] at hψderiv
    have h := hψderiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpderiv
    have hz : e z = (c' z, P z) := by
      rw [he, ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply]
      rfl
    rw [← hz, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  · have hpsmooth : ContDiff ℝ n p :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
        (contDiff_id.smul contDiff_const)
    have hψsmooth : ContDiffAt ℝ n ψ (D.prodFun D.pt) := by
      have hmem : D.prodFun D.pt ∈ D.toOpenPartialHomeomorph.target := by
        rw [← D.toOpenPartialHomeomorph_coe]
        exact D.map_pt_mem_toOpenPartialHomeomorph_target
      have hprod : ContDiffAt ℝ n D.prodFun a := by
        change ContDiffAt ℝ n (fun y => (c y, P (y - a))) a
        exact hcn.prodMk (P.contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const))
      refine D.toOpenPartialHomeomorph.contDiffAt_symm hmem (f₀' := e) ?_ ?_
      · rw [hleft, D.toOpenPartialHomeomorph_coe]
        exact D.hasStrictFDerivAt.hasFDerivAt
      · rw [hleft, D.toOpenPartialHomeomorph_coe]
        exact hprod
    rw [← hp0] at hψsmooth
    exact hψsmooth.comp 0 hpsmooth.contDiffAt
  · have hlim : Tendsto p (𝓝 0) (𝓝 (D.prodFun D.pt)) := by
      rw [← hp0]
      exact hpderiv.continuousAt.tendsto
    filter_upwards [hlim.eventually D.leftFun_implicitFunction] with t ht
    rw [ImplicitFunctionData.implicitFunction_apply] at ht
    exact ht

omit [Fintype ι] [Fintype κ] in
/-- **The linearizing lemma of the implicit function theorem.** Let $E$ be complete, let $F$ be a
finite-dimensional normed space, and let $c : E \to F$ be strictly differentiable at $a$ with
surjective derivative $c'$. Then for every direction $z \in E$ there is a curve
$\gamma : \mathbb{R} \to E$ with $\gamma(0) = a$ and $\gamma'(0) = z$, such that
$c(\gamma(t)) = c(a) + t\, c'z$ for all $t$ near $0$.

This is `Constrained.exists_contDiffAt_of_hasStrictFDerivAt_of_range_eq_top` without the
smoothness of $\gamma$. -/
theorem exists_hasDerivAt_of_hasStrictFDerivAt_of_range_eq_top [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {c : E → F}
    {c' : E →L[ℝ] F} {a : E} (hc : HasStrictFDerivAt c c' a) (hc' : c'.range = ⊤) (z : E) :
    ∃ γ : ℝ → E, γ 0 = a ∧ HasDerivAt γ z 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), c (γ t) = c a + t • c' z := by
  obtain ⟨γ, h0, hd, -, hc⟩ := exists_contDiffAt_of_hasStrictFDerivAt_of_range_eq_top hc hc' z
  exact ⟨γ, h0, hd, hc⟩

omit [Fintype ι] [Fintype κ] in
/-- **Feasible arcs under LICQ.** Let $E$ be finite-dimensional, and let $\iota$ and $\kappa$ be
finite. Let $x$ be a regular point of the mixed constraints, and let each $h_i$ and $g_j$ be
strictly differentiable at $x$. Let $d \in E$ satisfy $h_i'(x) d = 0$ for all $i$ and
$g_j'(x) d \le 0$ for all active $j$. Then there is an arc $\gamma : \mathbb{R} \to E$ with
$\gamma(0) = x$ and $\gamma'(0) = d$ with the following properties. For every
$n \in \mathbb{N} \cup \{\infty, \omega\}$, if all $h_i$ and $g_j$ are $C^n$ at $x$, then
$\gamma$ is $C^n$ at $0$. For all sufficiently small $t > 0$, $\gamma(t)$ is feasible and
$g_j(\gamma(t)) = t\, g_j'(x) d$ for every active $j$; in particular, the active constraints
with $g_j'(x) d = 0$ stay active. This is Lemma 12.2 of [nocedal2006numerical].

The arc is the curve of `Constrained.exists_contDiffAt_of_hasStrictFDerivAt_of_range_eq_top` for
the equality constraints and the active constraints together, so it keeps $h_i = 0$. The
inactive constraints stay strictly negative by continuity. -/
theorem exists_contDiff_feasible_arc [FiniteDimensional ℝ E] [Finite ι] [Finite κ]
    {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ} {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E}
    (hx : IsRegularPointIneq h h' g g' x) (hh : ∀ i, HasStrictFDerivAt (h i) (h' i x) x)
    (hg : ∀ j, HasStrictFDerivAt (g j) (g' j x) x) {d : E} (hd1 : ∀ i, h' i x d = 0)
    (hd2 : ∀ j ∈ activeSet g x, g' j x d ≤ 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧
      (∀ n : WithTop ℕ∞, (∀ i, ContDiffAt ℝ n (h i) x) → (∀ j, ContDiffAt ℝ n (g j) x) →
        ContDiffAt ℝ n γ 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ feasible h g ∧ ∀ j ∈ activeSet g x, g j (γ t) = t * g' j x d := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have := FiniteDimensional.completeSpace ℝ E
  set cf : ι ⊕ activeSet g x → E → ℝ := Sum.elim h fun j => g j with hcf
  set cf' : ι ⊕ activeSet g x → E →L[ℝ] ℝ := Sum.elim (fun i => h' i x) fun j => g' j x
    with hcf'
  have hc : HasStrictFDerivAt (fun y s => cf s y) (ContinuousLinearMap.pi cf') x := by
    refine hasStrictFDerivAt_pi.2 fun s => ?_
    rcases s with i | j
    · exact hh i
    · exact hg j
  have hc' : (ContinuousLinearMap.pi cf').range = ⊤ := hx.2.2.range_pi_eq_top
  obtain ⟨γ, hγ0, hγ, hγn, hγc⟩ :=
    exists_contDiffAt_of_hasStrictFDerivAt_of_range_eq_top hc hc' d
  have hγcont : Tendsto γ (𝓝 0) (𝓝 x) := by
    have := hγ.continuousAt.tendsto
    rwa [hγ0] at this
  refine ⟨γ, hγ0, hγ, fun n hhn hgn => hγn n ?_, ?_⟩
  · refine contDiffAt_pi.2 fun s => ?_
    rcases s with i | j
    · exact hhn i
    · exact hgn j
  have hγc' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun s => cf s (γ t))
      = (fun s => cf s x) + t • ContinuousLinearMap.pi cf' d :=
    hγc.filter_mono nhdsWithin_le_nhds
  have hinact : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, j ∉ activeSet g x → g j (γ t) < 0 := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j ∈ activeSet g x
    · exact Eventually.of_forall fun t hj' => absurd hj hj'
    · have hneg : g j x < 0 := lt_of_le_of_ne (hx.2.1 j) hj
      exact ((((hg j).continuousAt.tendsto.comp hγcont).eventually_lt_const hneg).filter_mono
        nhdsWithin_le_nhds).mono fun t ht _ => ht
  filter_upwards [hγc', hinact, self_mem_nhdsWithin] with t ht hin htpos
  have hval : ∀ s, cf s (γ t) = cf s x + t * cf' s d := fun s => by
    have := congrFun ht s
    simpa [ContinuousLinearMap.pi_apply] using this
  have hact : ∀ j ∈ activeSet g x, g j (γ t) = t * g' j x d := fun j hj => by
    have := hval (Sum.inr ⟨j, hj⟩)
    simp only [hcf, hcf', Sum.elim_inr] at this
    rw [this, mem_activeSet.1 hj, zero_add]
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, hact⟩
  · have := hval (Sum.inl i)
    simp only [hcf, hcf', Sum.elim_inl] at this
    rw [this, hx.1 i, hd1 i, mul_zero, add_zero]
  · by_cases hj : j ∈ activeSet g x
    · rw [hact j hj]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt htpos) (hd2 j hj)
    · exact (hin j hj).le

omit [Fintype ι] [Fintype κ] in
/-- **The linearized cone is in the tangent cone under LICQ.** Let $E$ be finite-dimensional, and
let $\iota$ and $\kappa$ be finite. Let $x$ be a regular point of the mixed constraints, and let
each $h_i$ and $g_j$ be strictly differentiable at $x$. Let $z \in E$ satisfy $h_i'(x) z = 0$
for all $i$ and $g_j'(x) z \le 0$ for all active $j$. Then $z$ is in the positive tangent cone
of the feasible set at $x$. This is part of Lemma 12.2 of [nocedal2006numerical].

The positive tangent cone is the Mathlib `posTangentConeAt`. The direction $z$ is the velocity
of the feasible arc of `Constrained.exists_contDiff_feasible_arc`. -/
theorem mem_posTangentConeAt_of_isRegularPointIneq [FiniteDimensional ℝ E] [Finite ι] [Finite κ]
    {h : ι → E → ℝ}
    {h' : ι → E → E →L[ℝ] ℝ} {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E}
    (hx : IsRegularPointIneq h h' g g' x) (hh : ∀ i, HasStrictFDerivAt (h i) (h' i x) x)
    (hg : ∀ j, HasStrictFDerivAt (g j) (g' j x) x) {z : E} (hz1 : ∀ i, h' i x z = 0)
    (hz2 : ∀ j ∈ activeSet g x, g' j x z ≤ 0) : z ∈ posTangentConeAt (feasible h g) x := by
  obtain ⟨γ, hγ0, hγ, -, hfeas⟩ := exists_contDiff_feasible_arc hx hh hg hz1 hz2
  have hd0 : Tendsto (fun t => γ t - x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).sub_const x
    rwa [hγ0, sub_self] at this
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => Real.toNNReal t⁻¹) (fun t => γ t - x)
    hd0 (hfeas.mono fun t ht => by simpa using ht.1) ?_
  have hslope := hγ.tendsto_slope_zero_right
  simp only [zero_add, hγ0] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 (le_of_lt ht))]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] in
/-- Let $\kappa$ be finite, let $c_j$, $j \in \mathcal{J}(x)$, be real numbers indexed by the active
set, and let $v_j$, $j \in \kappa$, be elements of a real module. Extend $c$ by zero to all of
$\kappa$. Then $\sum_{j \in \kappa} \bar c_j v_j = \sum_{j \in \mathcal{J}(x)} c_j v_j$, where
$\bar c$ is the extension.

The extension is `Function.extend Subtype.val c 0`. -/
theorem sum_extend_activeSet_smul {V : Type*} [AddCommMonoid V] [Module ℝ V] {g : κ → E → ℝ}
    {x : E} [Fintype (activeSet g x)] (c : activeSet g x → ℝ) (v : κ → V) :
    ∑ j, Function.extend Subtype.val c 0 j • v j = ∑ j : activeSet g x, c j • v j := by
  rw [sum_eq_sum_activeSet (F := fun j => Function.extend Subtype.val c 0 j • v j)
    (fun j hj => by
      rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨j', hj'⟩, rfl⟩; exact hj hj'), Pi.zero_apply,
        zero_smul])]
  exact Finset.sum_congr rfl fun j _ => by rw [Subtype.val_injective.extend_apply]

/-- **From the first-order inequality to multipliers.** Let $E$ be finite-dimensional and let $x$ be
feasible for the mixed constraints. Suppose that $f'(x) z \ge 0$ for every $z$ with
$h_i'(x) z = 0$ for all $i$ and $g_j'(x) z \le 0$ for all active $j$. Then there are multipliers
$\lambda \in \mathbb{R}^\iota$ and $\mu \in \mathbb{R}^\kappa$ such that $x$ is a
Karush–Kuhn–Tucker point with these multipliers.

The proof applies Farkas' lemma `ConvexAnalysis.farkas`. It does not depend on the constraint
qualification that is used to prove the first-order inequality. -/
theorem exists_kkt_of_linearized_feasible_directions [FiniteDimensional ℝ E]
    {f' : E → E →L[ℝ] ℝ} {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ}
    {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E}
    (hx : x ∈ feasible h g)
    (hfo : ∀ z, (∀ i, h' i x z = 0) → (∀ j ∈ activeSet g x, g' j x z ≤ 0) →
      0 ≤ f' x z) :
    ∃ (l : ι → ℝ) (μ : κ → ℝ), IsKKTPoint f' h h' g g' x l μ := by
  classical
  -- Farkas' lemma for the generators `h_i'`, `-h_i'`, active `g_j'`
  set A : (ι ⊕ ι) ⊕ activeSet g x → StrongDual ℝ E :=
    Sum.elim (Sum.elim (fun i => h' i x) fun i => -h' i x) fun j => g' j x with hA
  have hfarkas := (ConvexAnalysis.farkas (B := (topDualPairing ℝ E).flip) A (-f' x)).1 ?_
  swap
  · intro z hz
    simp only [LinearMap.flip_apply, topDualPairing_apply, hA, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, neg_apply, neg_nonpos] at hz ⊢
    exact hfo z (fun i => le_antisymm (hz.1.1 i) (hz.1.2 i)) fun j hj => hz.2 ⟨j, hj⟩
  obtain ⟨lam, hlam, hsum⟩ := hfarkas
  refine ⟨fun i => lam (Sum.inl (Sum.inl i)) - lam (Sum.inl (Sum.inr i)),
    Function.extend Subtype.val (fun j => lam (Sum.inr j)) 0, hx.1, hx.2, ?_, ?_, ?_⟩
  · rw [sum_extend_activeSet_smul]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
    simp only [hA, Sum.elim_inl, Sum.elim_inr, smul_neg] at hsum
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg] at hsum
    rw [add_assoc, hsum, add_neg_cancel]
  · intro j
    by_cases hj : j ∈ activeSet g x
    · have : j = Subtype.val (⟨j, hj⟩ : activeSet g x) := rfl
      rw [this, Subtype.val_injective.extend_apply]
      exact hlam _
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨j', hj'⟩, rfl⟩; exact hj hj')]
      rfl
  · intro j
    by_cases hj : j ∈ activeSet g x
    · rw [mem_activeSet.1 hj, mul_zero]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨j', hj'⟩, rfl⟩; exact hj hj'), Pi.zero_apply,
        zero_mul]

/-- **The Karush–Kuhn–Tucker necessary conditions under LICQ.** Let $E$ be finite-dimensional. Let
$x$ be a regular point of the mixed constraints and a local minimizer of $f$ on the feasible
set. Let $f$ be differentiable at $x$ with derivative $f'(x)$, and let each $h_i$ and $g_j$ be
strictly differentiable at $x$ with derivatives $h_i'(x)$ and $g_j'(x)$. Then there are
multipliers $\lambda \in \mathbb{R}^\iota$ and $\mu \in \mathbb{R}^\kappa$ such that $x$ is a
Karush–Kuhn–Tucker point with these multipliers. This is Property 7.12 of
[quarteroni2000numerical] and Theorem 12.1 of [nocedal2006numerical].

A $C^1$ function is strictly differentiable (`ContDiffAt.hasStrictFDerivAt`). The multipliers
are unique by `Constrained.kkt_multipliers_unique`. Every $z$ in the linearized cone lies in the
positive tangent cone of the feasible set
(`Constrained.mem_posTangentConeAt_of_isRegularPointIneq`), so $f'(x) z \ge 0$ there
(`IsLocalMinOn.hasFDerivWithinAt_nonneg`). Farkas' lemma `ConvexAnalysis.farkas`, for the
pairing of $E$ with its dual and the coefficient vectors $h_i'(x)$, $-h_i'(x)$ and the active
$g_j'(x)$, then writes $-f'(x)$ as a nonnegative combination of them. -/
theorem exists_kkt_of_isLocalMinOn [FiniteDimensional ℝ E] {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    {h : ι → E → ℝ} {h' : ι → E → E →L[ℝ] ℝ} {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E}
    (hx : IsRegularPointIneq h h' g g' x) (hmin : IsLocalMinOn f (feasible h g) x)
    (hf : HasFDerivAt f (f' x) x) (hh : ∀ i, HasStrictFDerivAt (h i) (h' i x) x)
    (hg : ∀ j, HasStrictFDerivAt (g j) (g' j x) x) :
    ∃ (l : ι → ℝ) (μ : κ → ℝ), IsKKTPoint f' h h' g g' x l μ :=
  exists_kkt_of_linearized_feasible_directions hx.mem_feasible fun _ hz₁ hz₂ ↦
    hmin.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt
      (mem_posTangentConeAt_of_isRegularPointIneq hx hh hg hz₁ hz₂)

/-! ### Sufficiency for convex programs -/

omit [Fintype ι] in
/-- **Sufficiency of the Karush–Kuhn–Tucker conditions for a convex program.** Let
$S \subseteq C \subseteq E$ and $x \in S$, let $\kappa$ be finite, and let
$\mu \in \mathbb{R}^\kappa$. Suppose that:
* $f$ is convex on $C$ (in particular $C$ is convex), and each $y \mapsto \mu_j g_j(y)$ is
  convex on $C$;
* $f$ and each $g_j$ are differentiable at $x$, with derivatives $f'(x)$ and $g_j'(x)$;
* $\mu_j g_j(y) \le 0$ for all $y \in S$ and all $j$, and $\mu_j g_j(x) = 0$ for all $j$;
* the variational inequality $0 \le f'(x)(y - x) + \sum_j \mu_j g_j'(x)(y - x)$ holds for all
  $y \in C$.

Then $x$ minimizes $f$ over $S$. This is the core of Property 7.15 of [quarteroni2000numerical].

The convexity hypothesis on $\mu_j g_j$ means that $g_j$ is convex where $\mu_j > 0$, concave
where $\mu_j < 0$, and arbitrary where $\mu_j = 0$. Equality constraints are the pair $h \le 0$,
$-h \le 0$ with free multipliers, constraints $g_j \ge 0$ have nonpositive multipliers, and
stationarity of the Lagrangian is the case $C = E$. The Lagrangian $f + \sum_j \mu_j g_j$ is
convex on $C$, lies above its tangent functional at $x$ (`ConvexOn.add_lineDeriv_le`), equals
$f(x)$ at $x$, and is at most $f$ on $S$. -/
theorem isMinOn_of_lagrangian_convexOn {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {g : κ → E → ℝ}
    {g' : κ → E → E →L[ℝ] ℝ} {μ : κ → ℝ} {C S : Set E} {x : E}
    (hSC : S ⊆ C) (hx : x ∈ S) (hf : ConvexOn ℝ C f) (hg : ∀ j, ConvexOn ℝ C fun y => μ j * g j y)
    (hf' : HasFDerivAt f (f' x) x) (hg' : ∀ j, HasFDerivAt (g j) (g' j x) x)
    (hsign : ∀ y ∈ S, ∀ j, μ j * g j y ≤ 0) (hcomp : ∀ j, μ j * g j x = 0)
    (hvi : ∀ y ∈ C, 0 ≤ f' x (y - x) + ∑ j, μ j * g' j x (y - x)) :
    IsMinOn f S x := by
  set Λ : E → ℝ := fun y => f y + ∑ j, μ j * g j y with hΛ
  have hΛconv : ConvexOn ℝ C Λ := hf.add (ConvexOn.sum hf.1 fun j _ => hg j)
  have hΛ' : HasFDerivAt Λ (f' x + ∑ j, μ j • g' j x) x :=
    hf'.add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hg' j).const_mul (μ j))
  have hΛx : Λ x = f x := by
    simp only [hΛ, hcomp, Finset.sum_const_zero, add_zero]
  intro y hy
  have htan := hΛconv.add_lineDeriv_le (hSC hx) (hSC hy) fun v => hΛ'.hasLineDerivAt v
  have hvi' := hvi y (hSC hy)
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul] at htan
  have hle : Λ y ≤ f y := by
    simp only [hΛ]
    have : ∑ j, μ j * g j y ≤ 0 := Finset.sum_nonpos fun j _ => hsign y hy j
    linarith
  simp only [Set.mem_ofPred_eq]
  linarith

/-! ### The convex case under Slater's condition -/

section Slater

variable [FiniteDimensional ℝ E]

omit [Fintype ι] [Fintype κ] in
/-- Let $E$ be finite-dimensional and let $a : E \to \mathbb{R}$ be an affine functional. Then at
every $x$, the derivative of $a$ is its linear part. -/
theorem _root_.AffineMap.hasFDerivAt_of_finiteDimensional (a : E →ᵃ[ℝ] ℝ) (x : E) :
    HasFDerivAt a (LinearMap.toContinuousLinearMap a.linear) x := by
  have h := (LinearMap.toContinuousLinearMap a.linear).hasFDerivAt (x := x) |>.add_const (a 0)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  have hy := congrFun (AffineMap.decomp a) y
  simp only [Pi.add_apply] at hy
  simpa using hy

/-- **The Karush–Kuhn–Tucker conditions under Slater's condition.** Let $E$ be finite-dimensional.
Let $f$ and the inequality constraints $g_j$ be convex on $E$ and differentiable at $x$, with
derivatives $f'(x)$ and $g_j'(x)$, and let the equality constraints $a_i : E \to \mathbb{R}$ be
affine. Suppose that Slater's condition holds, that is, there is $y$ with $a_i(y) = 0$ for all
$i$ and $g_j(y) < 0$ for all $j$. Let $x$ be feasible and minimize $f$ on the feasible set. Then
$x$ is a Karush–Kuhn–Tucker point for some multipliers $\lambda$ and $\mu$, with the linear
parts of the $a_i$ as the gradients of the equality constraints. This is the constraint
qualification that [quarteroni2000numerical] mentions after Property 7.14, in the convex case
and with Slater's condition in place of LICQ.

No regularity of the constraint gradients is assumed, and the multipliers need not be unique.
For a convex program a local minimizer is a global one, so the hypothesis of global minimality
is not a restriction. The multipliers come from `ConvexAnalysis.exists_multipliers_of_slater_eq`
(Theorem 28.2 of [rockafellar1970convex]), with the objective and the constraints read in
`EReal`. The infimum of the Lagrangian $f + \sum_j \mu_j g_j + \sum_i \lambda_i a_i$ over $E$ is
$f(x)$. So $x$ is an unconstrained minimizer of the Lagrangian, its derivative vanishes at $x$,
and complementary slackness follows from $\sum_j \mu_j g_j(x) = 0$ with nonpositive terms. -/
theorem exists_kkt_of_convexOn_of_slater {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {a : ι → E →ᵃ[ℝ] ℝ}
    {g : κ → E → ℝ} {g' : κ → E → E →L[ℝ] ℝ} {x : E} (hf : ConvexOn ℝ univ f)
    (hg : ∀ j, ConvexOn ℝ univ (g j)) (hf' : HasFDerivAt f (f' x) x)
    (hg' : ∀ j, HasFDerivAt (g j) (g' j x) x) (hslater : ∃ y, (∀ i, a i y = 0) ∧ ∀ j, g j y < 0)
    (hx : x ∈ feasible (fun i => a i) g) (hmin : IsMinOn f (feasible (fun i => a i) g) x) :
    ∃ (l : ι → ℝ) (μ : κ → ℝ),
      IsKKTPoint f' (fun i => a i) (fun i _ => LinearMap.toContinuousLinearMap (a i).linear) g g'
        x l μ := by
  classical
  set f₀ : E → EReal := fun y => (f y : EReal) with hf₀
  set G : κ → E → EReal := fun j y => (g j y : EReal) with hG
  set b : ι ⊕ ι → E →ᵃ[ℝ] ℝ := Sum.elim a fun k => -(a k) with hb
  have hfeas : ConvexAnalysis.feasibleSet G b = feasible (fun i => a i) g := by
    ext y
    simp only [ConvexAnalysis.mem_feasibleSet, mem_feasible, hG, hb, EReal.coe_nonpos,
      Sum.forall, Sum.elim_inl, Sum.elim_inr, AffineMap.coe_neg, Pi.neg_apply, neg_nonpos]
    constructor
    · rintro ⟨hg0, ha1, ha2⟩
      exact ⟨fun i => le_antisymm (ha1 i) (ha2 i), hg0⟩
    · rintro ⟨ha, hg0⟩
      exact ⟨hg0, fun i => (ha i).le, fun i => (ha i).ge⟩
  have hopt : ConvexAnalysis.optimalValue f₀ G b = (f x : EReal) := by
    rw [ConvexAnalysis.optimalValue, hfeas]
    exact le_antisymm (iInf₂_le x hx)
      (le_iInf₂ fun y hy => EReal.coe_le_coe_iff.2 (hmin hy))
  have hdom : ConvexAnalysis.convexDom f₀ = univ := by
    ext y; simp [hf₀]
  obtain ⟨z, hza, hzg⟩ := hslater
  obtain ⟨μ, l, hμ, hinf⟩ := ConvexAnalysis.exists_multipliers_of_slater_eq (f₀ := f₀) (f := G)
    (a := a) hf.convexFn_coe ⟨⟨x, by simp [hf₀]⟩, fun _ => EReal.coe_ne_bot _⟩
    (fun j => (hg j).convexFn_coe)
    (fun j => ⟨⟨x, by simp [hG]⟩, fun _ => EReal.coe_ne_bot _⟩)
    (fun j y _ => by simp [hG]) (by rw [hopt]; exact EReal.coe_ne_bot _)
    ⟨z, by rw [hdom, ConvexAnalysis.intrinsicInterior_univ]; trivial,
      fun j => EReal.coe_neg'.2 (hzg j), hza⟩
  -- the Lagrangian, as a real function
  set Λ : E → ℝ := fun y => f y + ∑ j, μ j * g j y + ∑ i, l i * a i y with hΛ
  have hΛcoe : ∀ y, f₀ y + (∑ j, (μ j : EReal) * G j y) + ((∑ i, l i * a i y : ℝ) : EReal)
      = (Λ y : EReal) := by
    intro y
    simp only [hΛ, hf₀, hG, EReal.coe_add, EReal.coe_sum, EReal.coe_mul]
  have hrhs : (⨅ y ∈ {y | (∀ j, G j y ≤ 0) ∧ ∀ i, a i y = 0}, f₀ y) = (f x : EReal) := by
    have hset : {y | (∀ j, G j y ≤ 0) ∧ ∀ i, a i y = 0} = feasible (fun i => a i) g := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_feasible, hG, EReal.coe_nonpos]
      exact and_comm
    rw [hset]
    exact le_antisymm (iInf₂_le x hx) (le_iInf₂ fun y hy => EReal.coe_le_coe_iff.2 (hmin hy))
  rw [hrhs, iInf_congr hΛcoe] at hinf
  have hΛge : ∀ y, f x ≤ Λ y := fun y => EReal.coe_le_coe_iff.1 (hinf ▸ iInf_le _ y)
  have hax : ∀ i, a i x = 0 := hx.1
  have hgx : ∀ j, g j x ≤ 0 := hx.2
  have hsum_nonpos : ∑ j, μ j * g j x ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hμ j) (hgx j)
  have hΛx : Λ x = f x + ∑ j, μ j * g j x := by
    simp only [hΛ, hax, mul_zero, Finset.sum_const_zero, add_zero]
  have hsum_zero : ∑ j, μ j * g j x = 0 := by
    have := hΛge x
    rw [hΛx] at this
    linarith
  have hcomp : ∀ j, μ j * g j x = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hμ j) (hgx j)).1 hsum_zero j (Finset.mem_univ j)
  have hΛmin : IsLocalMin Λ x := by
    refine Filter.Eventually.of_forall fun y => ?_
    rw [hΛx, hsum_zero, add_zero]
    exact hΛge y
  have hΛ' : HasFDerivAt Λ (f' x + ∑ j, μ j • g' j x
      + ∑ i, l i • LinearMap.toContinuousLinearMap (a i).linear) x :=
    (hf'.add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hg' j).const_mul (μ j))).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        ((a i).hasFDerivAt_of_finiteDimensional x).const_mul (l i))
  have hstat := hΛmin.hasFDerivAt_eq_zero hΛ'
  refine ⟨l, μ, hax, hgx, ?_, hμ, hcomp⟩
  rw [← hstat]
  abel

end Slater

/-! ### The penalty method and the method of multipliers -/

section Penalty

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **penalized Lagrangian** of $f$ and the constraint $h : E \to F$ with values in a real inner
product space, with penalty parameter $\alpha$:
$$\mathcal{L}_\alpha(x) = f(x) + \tfrac12 \alpha \|h(x)\|^2.$$
This is (7.53) of [quarteroni2000numerical]. -/
noncomputable def penalized (f : E → ℝ) (h : E → F) (α : ℝ) (x : E) : ℝ :=
  f x + 1 / 2 * α * ‖h x‖ ^ 2

/-- The **augmented Lagrangian** of $f$ and the constraint $h : E \to F$ with values in a real inner
product space, with penalty parameter $\alpha$ and multiplier $\lambda \in F$:
$$\mathcal{G}_\alpha(x, \lambda) = f(x) + \langle \lambda, h(x) \rangle + \tfrac12 \alpha
  \|h(x)\|^2.$$
This is (7.55) of [quarteroni2000numerical]. -/
noncomputable def augmented (f : E → ℝ) (h : E → F) (α : ℝ) (l : F) (x : E) : ℝ :=
  f x + inner ℝ l (h x) + 1 / 2 * α * ‖h x‖ ^ 2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- With the multiplier $\lambda = 0$, the augmented Lagrangian $\mathcal{G}_\alpha(\cdot, 0)$ is
the penalized Lagrangian $\mathcal{L}_\alpha$. -/
@[simp] theorem augmented_zero (f : E → ℝ) (h : E → F) (α : ℝ) :
    augmented f h α 0 = penalized f h α := by
  funext x; simp [augmented, penalized]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ] in
/-- For every $y \in F$ and $x \in E$, the Lagrangian $f(x) - \langle y, c(x) \rangle$ is the
augmented Lagrangian $\mathcal{G}_0(x, -y)$, with $\alpha = 0$ and the multiplier
$\lambda = -y$. -/
theorem innerLagrangian_apply_eq_augmented (f : E → ℝ) (c : E → F) (y : F) (x : E) :
    innerLagrangian f c y x = augmented f c 0 (-y) x := by
  simp [innerLagrangian, augmented, inner_neg_left, sub_eq_add_neg]

omit [NormedSpace ℝ E] [InnerProductSpace ℝ F] [Fintype ι] [Fintype κ] in
/-- **The common core of the convergence theorems** for the penalty method and the method of
multipliers. Let $E$ and $F$ be normed groups, let $\Omega \subseteq E$ be closed, and let
$f : E \to \mathbb{R}$ and $h : E \to F$ be continuous on $\Omega$. Let $\alpha_k \to \infty$,
$\Lambda \ge 0$ and $f^* \in \mathbb{R}$, and let $x_k \in \Omega$ satisfy
$$f(x_k) + \tfrac12 \alpha_k \|h(x_k)\|^2 - \Lambda \|h(x_k)\| \le f^*$$
for all $k$. Then every cluster point $\bar x$ of the sequence $(x_k)$ lies in $\Omega$ and
satisfies $h(\bar x) = 0$ and $f(\bar x) \le f^*$.

Along a subsequence that converges to $\bar x$ the objective converges, so the penalty term is
bounded and forces $h(\bar x) = 0$. -/
theorem mem_and_eq_zero_and_le_of_clusterPt {f : E → ℝ} {h : E → F} {Ω : Set E}
    (hΩ : IsClosed Ω) (hf : ContinuousOn f Ω) (hh : ContinuousOn h Ω) {α : ℕ → ℝ}
    (hdiv : Tendsto α atTop atTop) {Λ : ℝ} (hΛ : 0 ≤ Λ) {fstar : ℝ} {xk : ℕ → E}
    (hxk : ∀ k, xk k ∈ Ω)
    (hle : ∀ k, f (xk k) + α k / 2 * ‖h (xk k)‖ ^ 2 - Λ * ‖h (xk k)‖ ≤ fstar) {xbar : E}
    (hcl : MapClusterPt xbar atTop xk) : xbar ∈ Ω ∧ h xbar = 0 ∧ f xbar ≤ fstar := by
  obtain ⟨φ, hφ, hlim⟩ := hcl.tendsto_subseq
  have hmem : xbar ∈ Ω := hΩ.mem_of_tendsto hlim (Eventually.of_forall fun n => hxk _)
  have hlimΩ : Tendsto (xk ∘ φ) atTop (𝓝[Ω] xbar) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hxk _⟩
  have hflim : Tendsto (fun n => f (xk (φ n))) atTop (𝓝 (f xbar)) :=
    (hf xbar hmem).tendsto.comp hlimΩ
  have hhlim : Tendsto (fun n => ‖h (xk (φ n))‖) atTop (𝓝 ‖h xbar‖) :=
    ((hh xbar hmem).tendsto.comp hlimΩ).norm
  have hαlim : Tendsto (fun n => α (φ n)) atTop atTop := hdiv.comp hφ.tendsto_atTop
  have hzero : h xbar = 0 := by
    by_contra hne
    have hc : 0 < ‖h xbar‖ := norm_pos_iff.2 hne
    have h1 : ∀ᶠ n in atTop, ‖h xbar‖ / 2 < ‖h (xk (φ n))‖ :=
      hhlim.eventually_const_lt (by linarith)
    have h2 : ∀ᶠ n in atTop, ‖h (xk (φ n))‖ < ‖h xbar‖ + 1 :=
      hhlim.eventually_lt_const (by linarith)
    have h3 : ∀ᶠ n in atTop, f xbar - 1 < f (xk (φ n)) :=
      hflim.eventually_const_lt (by linarith)
    have h4 : ∀ᶠ n in atTop,
        max 0 (fstar - (f xbar - 1) + Λ * (‖h xbar‖ + 1)) / ((‖h xbar‖ / 2) ^ 2 / 2) < α (φ n) :=
      hαlim.eventually_gt_atTop _
    obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (h1.and (h2.and (h3.and h4))).exists
    have hq : (0 : ℝ) < (‖h xbar‖ / 2) ^ 2 / 2 := by positivity
    rw [div_lt_iff₀ hq] at hn4
    have hmax := le_max_right 0 (fstar - (f xbar - 1) + Λ * (‖h xbar‖ + 1))
    have hmax0 := le_max_left 0 (fstar - (f xbar - 1) + Λ * (‖h xbar‖ + 1))
    have h5 : (‖h xbar‖ / 2) ^ 2 ≤ ‖h (xk (φ n))‖ ^ 2 := by
      nlinarith
    have h6 : Λ * ‖h (xk (φ n))‖ ≤ Λ * (‖h xbar‖ + 1) :=
      mul_le_mul_of_nonneg_left hn2.le hΛ
    have h7 : α (φ n) / 2 * (‖h xbar‖ / 2) ^ 2 ≤ α (φ n) / 2 * ‖h (xk (φ n))‖ ^ 2 := by
      have hαpos : 0 ≤ α (φ n) := by nlinarith [hn4, hq]
      exact mul_le_mul_of_nonneg_left h5 (by linarith)
    have := hle (φ n)
    nlinarith
  refine ⟨hmem, hzero, ?_⟩
  have hbound : ∀ᶠ n in atTop, f (xk (φ n)) ≤ fstar + Λ * ‖h (xk (φ n))‖ := by
    refine (hαlim.eventually_ge_atTop 0).mono fun n hα => ?_
    have := hle (φ n)
    nlinarith [mul_nonneg hα (sq_nonneg ‖h (xk (φ n))‖)]
  have hlimr : Tendsto (fun n => fstar + Λ * ‖h (xk (φ n))‖) atTop (𝓝 (fstar + Λ * ‖h xbar‖)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hhlim)
  rw [hzero, norm_zero, mul_zero, add_zero] at hlimr
  exact le_of_tendsto_of_tendsto hflim hlimr hbound

omit [NormedSpace ℝ E] [InnerProductSpace ℝ F] [Fintype ι] [Fintype κ] in
/-- **Convergence of the penalty method.** Let $E$ and $F$ be normed groups, let
$\Omega \subseteq E$ be closed, and let $f : E \to \mathbb{R}$ and $h : E \to F$ be continuous
on $\Omega$. Let $\alpha_k \to \infty$. Let $x^* \in \Omega$ with $h(x^*) = 0$ minimize $f$ on
$\{y \in \Omega : h(y) = 0\}$, and for each $k$ let $x_k \in \Omega$ minimize the penalized
Lagrangian $\mathcal{L}_{\alpha_k}$ on $\Omega$. Then every cluster point $\bar x$ of $(x_k)$
lies in $\Omega$, satisfies $h(\bar x) = 0$, and minimizes $f$ on $\{y \in \Omega : h(y) = 0\}$.
This is Property 7.16 of [quarteroni2000numerical] in a corrected form, as in Theorem 13.1 of
Luenberger and Ye, *Linear and Nonlinear Programming*, and Proposition 4.2.1 of Bertsekas.

The source states that the sequence converges to $x^*$. This needs a unique constrained
minimizer and a bounded sequence; see `Constrained.tendsto_penalty_of_unique`. The source also
assumes that the $\alpha_k$ are positive and increasing; only $\alpha_k \to \infty$ is needed.
The proof uses $\mathcal{L}_{\alpha_k}(x_k) \le \mathcal{L}_{\alpha_k}(x^*) = f(x^*)$: along a
subsequence that converges to $\bar x$ the objective converges, so
$\frac12 \alpha_k \|h(x_k)\|^2$ is bounded, and therefore $h(\bar x) = 0$ and
$f(\bar x) \le f(x^*)$. -/
theorem penalty_clusterPt {f : E → ℝ} {h : E → F} {Ω : Set E} (hΩ : IsClosed Ω)
    (hf : ContinuousOn f Ω) (hh : ContinuousOn h Ω) {α : ℕ → ℝ} (hdiv : Tendsto α atTop atTop)
    {xstar : E} (hstar : xstar ∈ Ω ∧ h xstar = 0) (hmin : IsMinOn f {y ∈ Ω | h y = 0} xstar)
    {xk : ℕ → E} (hxk : ∀ k, xk k ∈ Ω) (hxmin : ∀ k, IsMinOn (penalized f h (α k)) Ω (xk k))
    {xbar : E} (hcl : MapClusterPt xbar atTop xk) :
    xbar ∈ Ω ∧ h xbar = 0 ∧ IsMinOn f {y ∈ Ω | h y = 0} xbar := by
  have hle : ∀ k, f (xk k) + α k / 2 * ‖h (xk k)‖ ^ 2 - 0 * ‖h (xk k)‖ ≤ f xstar := by
    intro k
    have := hxmin k hstar.1
    simp only [penalized, hstar.2, norm_zero, Set.mem_ofPred_eq] at this
    linarith
  obtain ⟨hmem, hzero, hfle⟩ :=
    mem_and_eq_zero_and_le_of_clusterPt hΩ hf hh hdiv le_rfl hxk hle hcl
  exact ⟨hmem, hzero, fun y hy => le_trans hfle (hmin hy)⟩

omit [NormedSpace ℝ E] [InnerProductSpace ℝ F] [Fintype ι] [Fintype κ] in
/-- **Convergence of the penalty method to a unique minimizer.** Let $E$ be proper, that is, closed
bounded sets in $E$ are compact, and take the hypotheses of `Constrained.penalty_clusterPt`.
Suppose further that the sequence $(x_k)$ of penalty minimizers is bounded, and that $x^*$ is
the unique point of $\{y \in \Omega : h(y) = 0\}$ that minimizes $f$ on this set. Then
$x_k \to x^*$. This is the convergent form of Property 7.16 of [quarteroni2000numerical].

If a subsequence stayed outside a neighbourhood of $x^*$, it would have a cluster point, which
is a constrained minimizer by `Constrained.penalty_clusterPt` and hence equal to $x^*$. -/
theorem tendsto_penalty_of_unique [ProperSpace E] {f : E → ℝ} {h : E → F} {Ω : Set E}
    (hΩ : IsClosed Ω) (hf : ContinuousOn f Ω) (hh : ContinuousOn h Ω) {α : ℕ → ℝ}
    (hdiv : Tendsto α atTop atTop) {xstar : E} (hstar : xstar ∈ Ω ∧ h xstar = 0)
    (hmin : IsMinOn f {y ∈ Ω | h y = 0} xstar)
    (huniq : ∀ y ∈ Ω, h y = 0 → IsMinOn f {y ∈ Ω | h y = 0} y → y = xstar) {xk : ℕ → E}
    (hxk : ∀ k, xk k ∈ Ω) (hxmin : ∀ k, IsMinOn (penalized f h (α k)) Ω (xk k))
    (hbdd : Bornology.IsBounded (Set.range xk)) : Tendsto xk atTop (𝓝 xstar) := by
  rw [tendsto_nhds]
  by_contra hnot
  push Not at hnot
  obtain ⟨U, hU, hxU, hfreq⟩ := hnot
  have hfreq : ∃ᶠ k in atTop, xk k ∉ U := by
    rw [Filter.Frequently]
    exact fun h => hfreq (h.mono fun k hk => not_not.1 hk)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hbdd
  have hK : IsCompact (Metric.closedBall (0 : E) R ∩ Uᶜ) :=
    (isCompact_closedBall 0 R).inter_right hU.isClosed_compl
  have hfreq' : ∃ᶠ k in atTop, xk k ∈ Metric.closedBall (0 : E) R ∩ Uᶜ :=
    hfreq.mono fun k hk => ⟨hR ⟨k, rfl⟩, hk⟩
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq' hfreq'
  have hcl : MapClusterPt a atTop xk := MapClusterPt.of_comp hφ.tendsto_atTop hlim.mapClusterPt
  obtain ⟨hmem, hzero, hamin⟩ := penalty_clusterPt hΩ hf hh hdiv hstar hmin hxk hxmin hcl
  exact ha.2 (huniq a hmem hzero hamin ▸ hxU)

omit [NormedSpace ℝ E] [Fintype ι] [Fintype κ] in
/-- **Convergence of the method of multipliers.** Let $E$ be a normed group, let $F$ be a real inner
product space, let $\Omega \subseteq E$ be closed, and let $f : E \to \mathbb{R}$ and
$h : E \to F$ be continuous on $\Omega$. Let $\alpha_k \to \infty$. Let $x^* \in \Omega$ with
$h(x^*) = 0$ minimize $f$ on $\{y \in \Omega : h(y) = 0\}$. Let $\lambda_k \in F$ satisfy
$\|\lambda_k\| \le \Lambda$ for all $k$, and let $x_k \in \Omega$ minimize the augmented
Lagrangian $\mathcal{G}_{\alpha_k}(\cdot, \lambda_k)$ on $\Omega$. Then every cluster point
$\bar x$ of $(x_k)$ lies in $\Omega$, satisfies $h(\bar x) = 0$, and minimizes $f$ on
$\{y \in \Omega : h(y) = 0\}$. This is Property 7.16 of [quarteroni2000numerical] for the method
of multipliers (7.56), as the source asserts after (7.56).

The inequality $\mathcal{G}_{\alpha_k}(x_k, \lambda_k) \le \mathcal{G}_{\alpha_k}(x^*,
\lambda_k) = f(x^*)$ and the Cauchy–Schwarz inequality give $f(x_k) + \frac12 \alpha_k
\|h(x_k)\|^2 - \Lambda \|h(x_k)\| \le f(x^*)$, and
`Constrained.mem_and_eq_zero_and_le_of_clusterPt` applies. -/
theorem augmented_clusterPt {f : E → ℝ} {h : E → F} {Ω : Set E} (hΩ : IsClosed Ω)
    (hf : ContinuousOn f Ω) (hh : ContinuousOn h Ω) {α : ℕ → ℝ} (hdiv : Tendsto α atTop atTop)
    {xstar : E} (hstar : xstar ∈ Ω ∧ h xstar = 0) (hmin : IsMinOn f {y ∈ Ω | h y = 0} xstar)
    {l : ℕ → F} {Λ : ℝ} (hl : ∀ k, ‖l k‖ ≤ Λ) {xk : ℕ → E} (hxk : ∀ k, xk k ∈ Ω)
    (hxmin : ∀ k, IsMinOn (augmented f h (α k) (l k)) Ω (xk k)) {xbar : E}
    (hcl : MapClusterPt xbar atTop xk) :
    xbar ∈ Ω ∧ h xbar = 0 ∧ IsMinOn f {y ∈ Ω | h y = 0} xbar := by
  have hΛ : 0 ≤ Λ := le_trans (norm_nonneg _) (hl 0)
  have hle : ∀ k, f (xk k) + α k / 2 * ‖h (xk k)‖ ^ 2 - Λ * ‖h (xk k)‖ ≤ f xstar := by
    intro k
    have h1 := hxmin k hstar.1
    simp only [augmented, hstar.2, norm_zero, inner_zero_right, Set.mem_ofPred_eq] at h1
    have h2 : -(‖l k‖ * ‖h (xk k)‖) ≤ inner ℝ (l k) (h (xk k)) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have h3 : ‖l k‖ * ‖h (xk k)‖ ≤ Λ * ‖h (xk k)‖ :=
      mul_le_mul_of_nonneg_right (hl k) (norm_nonneg _)
    linarith
  obtain ⟨hmem, hzero, hfle⟩ :=
    mem_and_eq_zero_and_le_of_clusterPt hΩ hf hh hdiv hΛ hxk hle hcl
  exact ⟨hmem, hzero, fun y hy => le_trans hfle (hmin hy)⟩

end Penalty

/-! ### Debreu's lemma -/

section Debreu

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Debreu's lemma.** Let $E$ be finite-dimensional, let $F$ be a real normed space, let $H$ be a
continuous bilinear form on $E$, and let $A : E \to F$ be a continuous linear map. Suppose that
$H(z, z) > 0$ for every $z \neq 0$ with $Az = 0$. Then there is $\alpha_0$ such that
$$H(z, z) + \alpha \|Az\|^2 > 0$$
for all $\alpha \ge \alpha_0$ and all $z \neq 0$. This is Lemma 1.25 of Bertsekas, *Constrained
Optimization and Lagrange Multiplier Methods*; it goes back to Finsler (1937) and Debreu (1952).

The proof uses the compactness of the unit sphere. Otherwise there are $\alpha_k \ge k$ and unit
vectors $u_k$ with $H(u_k, u_k) + \alpha_k \|Au_k\|^2 \le 0$. Then
$\|Au_k\|^2 \le \|H\| / k \to 0$ and $H(u_k, u_k) \le 0$, so a cluster point $w$ of $(u_k)$ is a
unit vector with $Aw = 0$ and $H(w, w) \le 0$. -/
theorem exists_forall_pos_add_mul_sq_norm_of_pos_on_ker [FiniteDimensional ℝ E]
    (H : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] F) (hpos : ∀ z, z ≠ 0 → A z = 0 → 0 < H z z) :
    ∃ α₀ : ℝ, ∀ α, α₀ ≤ α → ∀ z, z ≠ 0 → 0 < H z z + α * ‖A z‖ ^ 2 := by
  by_contra hcon
  push Not at hcon
  choose α hα z hz0 hz using fun k : ℕ => hcon k
  -- normalize to the unit sphere
  set u : ℕ → E := fun k => ‖z k‖⁻¹ • z k with hu
  have hunorm : ∀ k, ‖u k‖ = 1 := fun k => by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz0 k))]
  have hineq : ∀ k, H (u k) (u k) + α k * ‖A (u k)‖ ^ 2 ≤ 0 := fun k => by
    have hzn : 0 < ‖z k‖ := norm_pos_iff.2 (hz0 k)
    have h1 : H (u k) (u k) = ‖z k‖⁻¹ ^ 2 * H (z k) (z k) := by
      simp only [hu, map_smul, smul_apply, smul_eq_mul]
      ring
    have h2 : ‖A (u k)‖ ^ 2 = ‖z k‖⁻¹ ^ 2 * ‖A (z k)‖ ^ 2 := by
      rw [hu, map_smul, norm_smul, norm_inv, norm_norm, mul_pow]
    rw [h1, h2]
    have := hz k
    have hc : 0 ≤ ‖z k‖⁻¹ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  have hαk : ∀ k : ℕ, (k : ℝ) ≤ α k := hα
  have hα0 : ∀ k : ℕ, 0 ≤ α k := fun k => (Nat.cast_nonneg k).trans (hαk k)
  have hHle : ∀ k : ℕ, H (u k) (u k) ≤ 0 := fun k => by
    have := hineq k
    have : 0 ≤ α k * ‖A (u k)‖ ^ 2 := mul_nonneg (hα0 k) (by positivity)
    linarith
  have hAle : ∀ k : ℕ, (k : ℝ) * ‖A (u k)‖ ^ 2 ≤ ‖H‖ := fun k => by
    have h1 : ‖H (u k) (u k)‖ ≤ ‖H‖ * ‖u k‖ * ‖u k‖ := H.le_opNorm₂ (u k) (u k)
    rw [hunorm, mul_one, mul_one, Real.norm_eq_abs] at h1
    have h2 : -H (u k) (u k) ≤ ‖H‖ := by linarith [neg_abs_le (H (u k) (u k))]
    have h3 : (k : ℝ) * ‖A (u k)‖ ^ 2 ≤ α k * ‖A (u k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hαk k) (by positivity)
    linarith [hineq k]
  -- a cluster point of the unit vectors
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    fun k => mem_sphere_zero_iff_norm.2 (hunorm k)
  have hw0 : w ≠ 0 := by
    intro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hw
    exact zero_ne_one hw
  -- `A w = 0`
  have hAw : A w = 0 := by
    have h1 : Tendsto (fun k => ‖A (u (φ k))‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_
        ((tendsto_const_div_atTop_nhds_zero_nat ‖H‖).comp hφ.tendsto_atTop)
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hφk : (1 : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
      rw [Function.comp_apply, le_div_iff₀ (by linarith)]
      linarith [hAle (φ k)]
    have h2 : Tendsto (fun k => ‖A (u (φ k))‖) atTop (𝓝 0) := by
      have := h1.sqrt
      rw [Real.sqrt_zero] at this
      exact this.congr fun k => Real.sqrt_sq (norm_nonneg _)
    have h3 : Tendsto (fun k => A (u (φ k))) atTop (𝓝 (A w)) :=
      (A.continuous.tendsto w).comp hlim
    exact tendsto_nhds_unique h3 (tendsto_zero_iff_norm_tendsto_zero.2 h2)
  -- `H w w ≤ 0`
  have hHw : H w w ≤ 0 := by
    have hcont : Continuous fun v : E => H v v :=
      H.continuous₂.comp (continuous_id.prodMk continuous_id)
    have h1 : Tendsto (fun k => H (u (φ k)) (u (φ k))) atTop (𝓝 (H w w)) :=
      (hcont.tendsto w).comp hlim
    exact le_of_tendsto' h1 fun k => hHle (φ k)
  exact absurd (hpos w hw0 hAw) (not_lt.2 hHw)

end Debreu

/-! ### The Hessian of the augmented Lagrangian at a feasible point -/

section AugmentedHessian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Let $F$ be a real inner product space, and let $h : E \to F$ be $C^2$ at $x$ with $h(x) = 0$.
Then the second derivative of $y \mapsto \|h(y)\|^2$ at $x$ satisfies
$$(\|h\|^2)''(x)(v, v) = 2 \|h'(x) v\|^2$$
for every $v \in E$.

The first derivative is $y \mapsto 2 \langle h(y), h'(y) \cdot \rangle$. Its derivative at $x$
is $2 \langle h'(x) \cdot, h'(x) \cdot \rangle + 2 \langle h(x), h''(x)(\cdot, \cdot) \rangle$,
and the second term vanishes. -/
theorem fderiv_fderiv_norm_sq_apply {h : E → F} {x : E} (hx : h x = 0)
    (hh : ContDiffAt ℝ 2 h x) (v : E) :
    fderiv ℝ (fderiv ℝ fun y => ‖h y‖ ^ 2) x v v = 2 * ‖fderiv ℝ h x v‖ ^ 2 := by
  set g : E → ℝ := fun y => ‖h y‖ ^ 2 with hgdef
  have hg : ContDiffAt ℝ 2 g x := ContDiffAt.norm_sq ℝ hh
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  -- reduce to the scalar function `y ↦ g'(y) v`
  have e1 : fderiv ℝ (fderiv ℝ g) x v v = fderiv ℝ (fun y => fderiv ℝ g y v) x v := by
    rw [fderiv_clm_apply hgd (differentiableAt_const v)]
    simp
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h y := by
    filter_upwards [hh.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have e2 : (fun y => fderiv ℝ g y v) =ᶠ[𝓝 x] fun y => 2 * inner ℝ (h y) (fderiv ℝ h y v) := by
    filter_upwards [hd] with y hy
    rw [hgdef, (HasFDerivAt.norm_sq hy.hasFDerivAt).fderiv]
    simp
  rw [e1, e2.fderiv_eq]
  -- differentiate `y ↦ 2 ⟪h y, h'(y) v⟫` at `x`
  have hh' : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) x :=
    ((hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hhv := hh'.clm_apply (hasFDerivAt_const v x)
  have hin := (hd.self_of_nhds.hasFDerivAt.inner ℝ hhv).const_mul (2 : ℝ)
  rw [hin.fderiv]
  simp [fderivInnerCLM_apply, hx]

/-- **The Hessian of the augmented Lagrangian at a feasible point.** Let $F$ be a real inner product
space, and let $f : E \to \mathbb{R}$ and $h : E \to F$ be $C^2$ at $x$ with $h(x) = 0$. Then
for every $\alpha \in \mathbb{R}$, $\lambda \in F$ and $v \in E$,
$$\mathcal{G}_\alpha''(x)(v, v) = \mathcal{G}_0''(x)(v, v) + \alpha \|h'(x) v\|^2,$$
where $\mathcal{G}_\alpha''$ is the second derivative of $\mathcal{G}_\alpha(\cdot, \lambda) =
f + \langle \lambda, h \rangle + \frac12 \alpha \|h\|^2$ and $\mathcal{G}_0(\cdot, \lambda)$ is
the Lagrangian. In matrix form this is the identity $H_{\mathcal{G}_\alpha}(x, \lambda) =
H_{\mathcal{L}}(x, \lambda) + \alpha J_h(x)^T J_h(x)$ of §2.2 of Bertsekas, *Constrained
Optimization and Lagrange Multiplier Methods*.

The second derivative is `fderiv ℝ (fderiv ℝ ·) x` applied to $(v, v)$. -/
theorem fderiv_fderiv_augmented_apply {f : E → ℝ} {h : E → F} {x : E} (hx : h x = 0)
    (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) (α : ℝ) (l : F) (v : E) :
    fderiv ℝ (fderiv ℝ (augmented f h α l)) x v v
      = fderiv ℝ (fderiv ℝ (augmented f h 0 l)) x v v + α * ‖fderiv ℝ h x v‖ ^ 2 := by
  have hsplit : augmented f h α l = augmented f h 0 l + (1 / 2 * α) • fun y => ‖h y‖ ^ 2 := by
    funext y
    simp only [augmented, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- `C²` of the pieces
  have hG : ContDiffAt ℝ 2 (augmented f h 0 l) x := by
    have : augmented f h 0 l = fun y => f y + inner ℝ l (h y) := by
      funext y; simp [augmented]
    rw [this]
    exact hf.add (ContDiffAt.inner ℝ contDiffAt_const hh)
  have hg : ContDiffAt ℝ 2 (fun y => ‖h y‖ ^ 2) x := ContDiffAt.norm_sq ℝ hh
  have hGd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (augmented f h 0 l) y := by
    filter_upwards [hG.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y => ‖h y‖ ^ 2) y := by
    filter_upwards [hg.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  -- the first derivative near `x`
  have h1 : fderiv ℝ (augmented f h α l)
      =ᶠ[𝓝 x] fderiv ℝ (augmented f h 0 l) + (1 / 2 * α) • fderiv ℝ (fun y => ‖h y‖ ^ 2) := by
    filter_upwards [hGd, hgd] with y hGy hgy
    rw [Pi.add_apply, Pi.smul_apply, hsplit, fderiv_add hGy (hgy.const_smul _),
      fderiv_const_smul hgy]
  -- differentiate again
  have hG' : HasFDerivAt (fderiv ℝ (augmented f h 0 l))
      (fderiv ℝ (fderiv ℝ (augmented f h 0 l)) x) x :=
    ((hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hg' : HasFDerivAt (fderiv ℝ (fun y => ‖h y‖ ^ 2))
      (fderiv ℝ (fderiv ℝ (fun y => ‖h y‖ ^ 2)) x) x :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := hG'.add (hg'.const_smul (1 / 2 * α))
  rw [h1.fderiv_eq, h2.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_fderiv_norm_sq_apply hx hh v]
  ring

/-- **Positive definiteness of the Hessian of the augmented Lagrangian.** Let $E$ be
finite-dimensional and $F$ a real inner product space. Let $f : E \to \mathbb{R}$ and
$h : E \to F$ be $C^2$ at $x$ with $h(x) = 0$, and let $\lambda \in F$. Suppose that the Hessian
of the Lagrangian $\mathcal{G}_0(\cdot, \lambda)$ at $x$ is positive on the nonzero directions
tangent to the constraints: $\mathcal{G}_0''(x)(z, z) > 0$ for every $z \neq 0$ with
$h'(x) z = 0$. Then there is $\alpha_0$ such that $\mathcal{G}_\alpha''(x)(z, z) > 0$ for all
$\alpha \ge \alpha_0$ and all $z \neq 0$, where $\mathcal{G}_\alpha''$ is the second derivative
of $\mathcal{G}_\alpha(\cdot, \lambda)$. This shows that condition 3 of Proposition 2.4 of
Bertsekas, *Constrained Optimization and Lagrange Multiplier Methods*, follows from its
condition 2; compare Property 7.17 of [quarteroni2000numerical].

The proof applies Debreu's lemma `Constrained.exists_forall_pos_add_mul_sq_norm_of_pos_on_ker`
to the identity `Constrained.fderiv_fderiv_augmented_apply`. -/
theorem exists_forall_pos_fderiv_fderiv_augmented [FiniteDimensional ℝ E] {f : E → ℝ} {h : E → F}
    {x : E} (hx : h x = 0) (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) (l : F)
    (hpos : ∀ z, z ≠ 0 → fderiv ℝ h x z = 0 →
      0 < fderiv ℝ (fderiv ℝ (augmented f h 0 l)) x z z) :
    ∃ α₀ : ℝ, ∀ α, α₀ ≤ α → ∀ z, z ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (augmented f h α l)) x z z := by
  obtain ⟨α₀, hα₀⟩ := exists_forall_pos_add_mul_sq_norm_of_pos_on_ker
    (fderiv ℝ (fderiv ℝ (augmented f h 0 l)) x) (fderiv ℝ h x) hpos
  refine ⟨α₀, fun α hα z hz => ?_⟩
  rw [fderiv_fderiv_augmented_apply hx hf hh α l z]
  exact hα₀ α hα z hz

end AugmentedHessian

end Constrained
