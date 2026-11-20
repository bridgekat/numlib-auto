/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.CurvilinearLaplacian
import NumlibSurface.ElmanSilvesterWathen.Introduction
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Poisson reference problems

Chapter 1 of [elman2014finite] uses a square and a nonconvex L-shaped domain for its
Dirichlet reference problems. A general Poisson boundary condition combines the function
value and the outward normal derivative. The two analytic test problems in this section
use a rational harmonic function on the square and a fractional-power corner profile on
the L-shaped domain.

## Deviations from the source

* **Example 1.1.3** (reading). The continuous Dirichlet condition uses the analytic trace.
  The source uses its interpolant for the discrete problem. See
  `ElmanSilvesterWathen.Chapter01.example_1_1_3`.

## Not formalized

* The Neumann compatibility and uniqueness results require the boundary integration identities.
* Example 1.1.1 requires convergence and boundary evaluation of the sine series.
* Example 1.1.4 requires harmonicity and Sobolev regularity of the explicit corner profile.
-/

open scoped Laplacian
open Set InnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

/-- The strong boundary value problem of (1.1)–(1.2) in [elman2014finite] consists of the
interior Poisson equation and the boundary equation $\alpha u+\beta\partial_n u=g$.
Here `normal` is the outward normal where a normal derivative is prescribed.
The derivative is taken within the closure
of the domain. The weights can vary along the boundary. -/
def poissonBoundaryProblem {n : ℕ} (Ω : Set (FlowSpace n))
    (normal : FlowSpace n → FlowSpace n) (α β g f u : FlowSpace n → ℝ) : Prop :=
  PoissonEquation Ω u f ∧
    ∀ x ∈ frontier Ω, α x * u x + β x * fderivWithin ℝ u (closure Ω) x (normal x) = g x

/-- With weights $(1,0)$ the boundary equation is the Dirichlet condition. -/
theorem poissonBoundaryProblem_dirichlet_iff {n : ℕ} (Ω : Set (FlowSpace n))
    (normal : FlowSpace n → FlowSpace n) (g f u : FlowSpace n → ℝ) :
    poissonBoundaryProblem Ω normal 1 0 g f u ↔
      PoissonEquation Ω u f ∧ Set.EqOn u g (frontier Ω) := by
  simp [poissonBoundaryProblem, Set.EqOn]

/-- With weights $(0,1)$ the boundary equation is the Neumann condition. -/
theorem poissonBoundaryProblem_neumann_iff {n : ℕ} (Ω : Set (FlowSpace n))
    (normal : FlowSpace n → FlowSpace n) (g f u : FlowSpace n → ℝ) :
    poissonBoundaryProblem Ω normal 0 1 g f u ↔
      PoissonEquation Ω u f ∧
        ∀ x ∈ frontier Ω, fderivWithin ℝ u (closure Ω) x (normal x) = g x := by
  simp [poissonBoundaryProblem]

/-- The square reference domain in [§1.1][elman2014finite] is $(-1,1)^2$. -/
def squareDomain : Set (FlowSpace 2) :=
  {x | x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}

/-- The square reference domain is open. -/
theorem isOpen_squareDomain : IsOpen squareDomain :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

/-- The L-shaped reference domain in [§1.1][elman2014finite] is obtained by
removing the closed lower-left quadrant from the open square. -/
def lShapedDomain : Set (FlowSpace 2) :=
  squareDomain \ {x | x 0 ≤ 0 ∧ x 1 ≤ 0}

/-- The L-shaped reference domain is open. -/
theorem isOpen_lShapedDomain : IsOpen lShapedDomain :=
  isOpen_squareDomain.sdiff
    ((isClosed_le (EuclideanSpace.proj 0).continuous continuous_const).inter
      (isClosed_le (EuclideanSpace.proj 1).continuous continuous_const))

/-- The corner profile (1.6) of [elman2014finite] is $r^{2/3}\sin((2\theta+\pi)/3)$,
where $r$ is distance from the reentrant corner and $\theta$ is the angle measured clockwise
from the positive vertical ray in the sector $-\pi/2\le\theta\le\pi$. -/
noncomputable def cornerProfile (r θ : ℝ) : ℝ :=
  r ^ (2 / 3 : ℝ) * Real.sin ((2 * θ + Real.pi) / 3)

/-- **Example 1.1.2** of [elman2014finite]. The test problem is the Poisson equation on the
L-shaped domain with constant unit source and homogeneous Dirichlet data. -/
def example_1_1_2 (u : FlowSpace 2 → ℝ) : Prop :=
  PoissonEquation lShapedDomain u 1 ∧ Set.EqOn u 0 (frontier lShapedDomain)

/-- The analytic square solution in (1.7) of [elman2014finite] is the rational function
$2(1+y)/((3+x)^2+(1+y)^2)$. -/
noncomputable def squareAnalyticSolution (x : FlowSpace 2) : ℝ :=
  2 * (1 + x 1) / ((3 + x 0) ^ 2 + (1 + x 1) ^ 2)

private lemma squareAnalyticSolution_eq (x : FlowSpace 2) :
    squareAnalyticSolution x =
      (-2 : ℝ) * ((Complex.orthonormalBasisOneI.repr.symm x + (3 + Complex.I))⁻¹).im := by
  norm_num [squareAnalyticSolution, Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]
  ring

/-- **Example 1.1.3** of [elman2014finite]. The rational solution is harmonic and smooth
on the half-plane $x>-3$, which contains the closed reference square. For the continuous
Dirichlet problem its boundary data are its own trace.

## Deviations from the source

* **Reading.** This is the continuous problem associated with (1.7). The text specifies
  interpolation of the analytic trace for the finite element approximation. -/
theorem example_1_1_3 :
    HarmonicOnNhd squareAnalyticSolution {x | -3 < x 0} ∧
      poissonBoundaryProblem squareDomain 0 1 0 squareAnalyticSolution 0
        squareAnalyticSolution := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let h : ℂ → ℂ := fun z => (-2 : ℂ) * (z + (3 + Complex.I))⁻¹
  have heq : squareAnalyticSolution = (fun z => (h z).im) ∘ e := by
    funext x
    rw [squareAnalyticSolution_eq]
    simp [h, e, Complex.mul_im]
  have hH : HarmonicOnNhd squareAnalyticSolution {x | -3 < x 0} := by
    intro x hx
    have hx' : (e x + (3 + Complex.I)) ≠ 0 := by
      intro hzero
      have hre := congrArg Complex.re hzero
      simp [e, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re] at hre
      change -3 < x 0 at hx
      linarith
    have ha : AnalyticAt ℂ h (e x) := by
      unfold h
      exact analyticAt_const.mul ((analyticAt_id.add analyticAt_const).inv hx')
    have hh := ha.harmonicAt_im
    rw [heq]
    refine ⟨hh.1.comp x (e.contDiff.contDiffAt), ?_⟩
    have hcont : ContinuousAt e x := e.continuous.continuousAt
    filter_upwards [hcont.eventually hh.2] with y hy
    rw [e.laplacian_comp_right]
    exact hy
  refine ⟨hH, (poissonBoundaryProblem_dirichlet_iff ..).2 ⟨?_, fun _ _ => rfl⟩⟩
  intro x hx
  have hx' : x ∈ {x : FlowSpace 2 | -3 < x 0} := by
    have h0 := hx.1.1
    change -3 < x 0
    linarith
  have hl := (hH x hx').2.self_of_nhds
  change Δ squareAnalyticSolution x = 0 at hl
  simp [hl]

end ElmanSilvesterWathen.Chapter01
