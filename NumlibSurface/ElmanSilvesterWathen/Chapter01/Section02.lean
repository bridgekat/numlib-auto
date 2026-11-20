/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section01
import Numlib.Analysis.Sobolev.Boundary.Data

/-!
# Weak formulation of the Poisson equation

Section 1.2 of [elman2014finite] tests the Poisson equation against functions vanishing on the
Dirichlet boundary. Green's formula transfers the Laplacian to the gradient pairing and
produces the Neumann contribution to the load. The trial functions belong to an affine
Dirichlet trace fibre, and the tests belong to the kernel of the same trace map.

## Not formalized

* The mixed-boundary implication from a classical solution to a weak solution and the
  discontinuous-load obstruction to classical solvability are pending.
-/

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Laplacian

namespace ElmanSilvesterWathen.Chapter01

variable {n : ℕ}

/-- A classical Poisson solution in [§1.2][elman2014finite] is twice continuously
differentiable in the interior, continuous up to the boundary, and satisfies (1.1)–(1.2).
It has a derivative along the closure wherever a nonzero Neumann weight is prescribed.
The outward derivative is taken from the closure of the physical domain. -/
def isClassicalPoissonSolution (Ω : Set (FlowSpace n)) (normal : FlowSpace n → FlowSpace n)
    (α β g f u : FlowSpace n → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ContinuousOn u (closure Ω) ∧
    poissonBoundaryProblem Ω normal α β g f u ∧
    ∀ x ∈ frontier Ω, β x ≠ 0 → DifferentiableWithinAt ℝ u (closure Ω) x

/-- **Equation (1.8)** of [elman2014finite]. For sufficiently smooth $u,v$,
the integral of $-v\Delta u$ equals the integral of $\nabla u\cdot\nabla v$
minus the boundary integral of $v\partial_nu$. The normal derivative is supplied by
the continuous extension $D_u$ of the derivative of $u$ to the closure of $\Omega$. -/
theorem greenPoisson {Ω : Opens (FlowSpace n)} (B : BoundaryData Ω)
    {u v : FlowSpace n → ℝ} (hu : ContDiffOnClosure ℝ 2 u (Ω : Set (FlowSpace n)))
    {D_u : FlowSpace n → FlowSpace n →L[ℝ] ℝ}
    (hDu : ContinuousOn D_u (closure (Ω : Set (FlowSpace n))))
    (he : EqOn D_u (fderiv ℝ u) (Ω : Set (FlowSpace n)))
    (hvc : ContinuousOn v (closure (Ω : Set (FlowSpace n))))
    (hv : ContDiffOnClosure ℝ 1 v (Ω : Set (FlowSpace n))) :
    (∫ x in (Ω : Set (FlowSpace n)), v x * (-Δ u x)) =
      (∫ x in (Ω : Set (FlowSpace n)), ⟪gradient u x, gradient v x⟫_ℝ) -
        ∫ x, v x * D_u x (B.ν x) ∂B.σ := by
  have h := B.integral_laplacian_mul_add_eq hu hDu he hvc hv
  have hvol : (fun x => v x * (-Δ u x)) = fun x => -(Δ u x * v x) := by
    funext x
    rw [mul_neg, mul_comm]
  rw [hvol, integral_neg]
  have h' : -(∫ x in (Ω : Set (FlowSpace n)), Δ u x * v x) =
      (∫ x in (Ω : Set (FlowSpace n)), ⟪gradient u x, gradient v x⟫_ℝ) -
        ∫ x, D_u x (B.ν x) * v x ∂B.σ := by linarith
  simpa only [mul_comm (v _)] using h'

variable (Ω : Opens (FlowSpace n))

/-- The weak partial derivative in (1.10) of [elman2014finite] is the weak
derivative in coordinate direction $i$ of a square-integrable function, with the
candidate derivative also square-integrable. Its defining identity tests against
smooth compactly supported functions. -/
def weakDerivativeL2 (i : Fin n) (u g : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) :
    Prop :=
  HasWeakIteratedLineDerivOn ![EuclideanSpace.single i 1] u g Ω volume

/-- The essential trace fibre $H_E^1$ in (1.13) of [elman2014finite] consists of
the $H^1$ functions with prescribed trace $g_D$ on the Dirichlet boundary. -/
def poissonEssentialTraceSpaces {σD : Measure (FlowSpace n)}
    (traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD) (gD : Lp ℝ 2 σD) :
    Set (SobolevEuclidean n 1 2 Ω) :=
  {u | traceD u = gD}

/-- A trial function belongs to the trace fibre exactly when its trace equals the data. -/
@[simp] theorem mem_poissonEssentialTraceSpaces {σD : Measure (FlowSpace n)}
    {traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD} {gD : Lp ℝ 2 σD}
    {u : SobolevEuclidean n 1 2 Ω} :
    u ∈ poissonEssentialTraceSpaces Ω traceD gD ↔ traceD u = gD := Iff.rfl

/-- The test space $H_{E_0}^1$ in (1.14) of [elman2014finite] is the kernel
of the Dirichlet trace. -/
noncomputable abbrev poissonHomogeneousTraceSpace {σD : Measure (FlowSpace n)}
    (traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD) :
    Submodule ℝ (SobolevEuclidean n 1 2 Ω) :=
  traceD.ker

/-- Subtracting a lift with the prescribed trace takes the affine trace fibre
to the homogeneous trace space. -/
theorem mem_poissonEssentialTraceSpaces_iff_sub_mem {σD : Measure (FlowSpace n)}
    {traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD} {gD : Lp ℝ 2 σD}
    {u lift : SobolevEuclidean n 1 2 Ω} (hlift : traceD lift = gD) :
    u ∈ poissonEssentialTraceSpaces Ω traceD gD ↔
      u - lift ∈ poissonHomogeneousTraceSpace Ω traceD := by
  rw [mem_poissonEssentialTraceSpaces]
  change traceD u = gD ↔ traceD (u - lift) = 0
  rw [map_sub, hlift, sub_eq_zero]

/-- **Equation (1.17)** of [elman2014finite]. A weak Poisson solution $u$ has the
prescribed Dirichlet trace. For every $v$ with zero Dirichlet trace, the gradient
pairing equals the sum of the $L^2(\Omega)$ pairing with the source and the
$L^2(\Gamma_N)$ pairing of the Neumann data with the trace of $v$. -/
def isWeakPoissonSolution {σD σN : Measure (FlowSpace n)}
    (traceD : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σD)
    (traceN : SobolevEuclidean n 1 2 Ω →L[ℝ] Lp ℝ 2 σN)
    (gD : Lp ℝ 2 σD) (gN : Lp ℝ 2 σN)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (FlowSpace n)))) (u : SobolevEuclidean n 1 2 Ω) :
    Prop :=
  u ∈ poissonEssentialTraceSpaces Ω traceD gD ∧
    ∀ v : poissonHomogeneousTraceSpace Ω traceD,
      Elliptic.dirichletForm Ω u v = Elliptic.load Ω f v + ⟪gN, traceN v⟫_ℝ

end ElmanSilvesterWathen.Chapter01
