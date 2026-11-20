/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Introduction
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter01.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter05.Section01
import NumlibSurface.ElmanSilvesterWathen.Chapter06.Section02
import NumlibSurface.ElmanSilvesterWathen.Chapter09.Section01

/-!
# Elman, Silvester and Wathen, *Finite Elements and Fast Iterative Solvers*

The second edition [elman2014finite] develops conforming finite element methods and iterative
solvers for incompressible flow. It starts from the Poisson and Stokes equations, covers
PDE-constrained optimization and convection–diffusion, and proceeds to steady and unsteady
Navier–Stokes equations and buoyancy-driven flow.

## Coverage

The introduction contains the unnumbered classical differential operators and pointwise
equations for incompressible flow, together with the relation between the material derivative
and particle acceleration. Chapter 1 contains the classical boundary equations, the square and
L-shaped reference domains, and the rational harmonic solution on the square. It also
gives Green's identity and the mixed-boundary weak formulation. Chapter 2 gives the CG
recurrence, its Galerkin characterization, and the Chebyshev error bound. Chapter 5 gives
the continuous Poisson control problem and the data of its four reference examples.
Chapter 6 gives coercivity and continuity definitions and the bounded weak forms for
convection–diffusion. Chapter 9 gives block factorizations and Theorem 9.2 comparing exact
right-preconditioned GMRES iterations.

## Contents

| Source | Module | Subject |
|---|---|---|
| Models of incompressible fluid flow | `Introduction` | Classical flow equations |
| §1.1 Reference problems | `Chapter01.Section01` | Poisson conditions, square solution |
| §1.2 Weak formulation | `Chapter01.Section02` | Green’s identity and trace spaces |
| §2.1 The conjugate gradient method | `Chapter02.Section01` | Algorithm 2.1, Lemma 2.1, Theorems 2.2 and 2.4 |
| §5.1 Reference problems | `Chapter05.Section01` | Tracking objective and reference data |
| §6.2 Weak formulation and the convection term | `Chapter06.Section02` | Definitions 6.1–6.2 and weak forms |
| §9.1 General strategies for preconditioning | `Chapter09.Section01` | Block algebra and Theorem 9.2 |

## Conventions

* The space of positions and velocities is `ElmanSilvesterWathen.FlowSpace n`, the Euclidean
  space with $n$ coordinates. A time-dependent field has domain $\mathbb{R}\times\mathbb{R}^n$.
* The module uses classical Fréchet derivatives for the pointwise equations, Mathlib's gradient
  and Laplacian, and the divergence defined by `EuclideanSpace.div`.
* The pressure in the steady Navier–Stokes equations has been divided by the constant density.

## Deviations from the source

* **Introduction, Newtonian shear stress** (correction). The stress uses twice the strain so
  that in incompressible flow the dynamic viscosity is the coefficient of the vector Laplacian.
  See `ElmanSilvesterWathen.newtonianShearStress`.
* **Introduction, fluid potential** (correction). The integral has a minus sign to give the
  printed negative gradient convention. See `ElmanSilvesterWathen.flowPotential`.
* **Example 1.1.3** (reading). The continuous Dirichlet problem uses the analytic trace as
  boundary data. The source specifies its finite element interpolant as discrete boundary
  data. See `ElmanSilvesterWathen.Chapter01.example_1_1_3`.
* **Algorithm 2.1** (reading). The sequence is constant after exact convergence.
* **Equation (2.11)** (reading). The relative error is zero for an exact initial iterate by
  total division. The spectral bound uses an infimum.
* **Equations (2.20)–(2.21)** (generalization). An upper bound on the spectral condition
  number suffices for the residual-to-error estimate.
* **Definitions 6.1 and 6.2** (generalization). The bounds are stated on real normed spaces.
* **Section 6.2, Lax–Milgram** (generalization). The abstract result allows lifted nonzero
  Dirichlet data and coercivity in the full Sobolev norm on the zero-trace space.
* **Equation (6.17)** (reading). The conditional energy inequality assumes the diagonal flux
  identity. The derivation for divergence-free outflow remains pending.

## Not formalized

* **Introduction.** The integral-to-local balance laws, path independence of the potential,
  the Bernoulli formula and the divergence of the Newtonian stress are pending.
* **Chapter 1.** The Neumann compatibility and uniqueness results, the square sine-series
  solution and the regularity of the corner profile are pending. The implication from a
  classical mixed-boundary solution to a weak solution and the discontinuous-load
  obstruction in §1.2 are pending, as are §§1.3–1.6.
* **Chapter 2.** The link to finite element energy error, attainment of the spectral
  minimum, the sharp mesh-dependent stopping budget, and §§2.2–2.5 are pending.
* **Chapters 3 and 4.** The Stokes discretizations and iterative solvers are pending.
* **Chapter 5.** The trace identifications and the analytic optimality proof in the
  reference examples, and §§5.2–5.3, are pending.
* **Chapter 6.** The convection boundary identity, well-posedness of the concrete
  mixed-boundary problem and the finite element results are pending.
* **Chapters 7 and 8.** The convection–diffusion solvers and steady Navier–Stokes
  approximation results are pending.
* **Chapter 9.** Theorem 9.1, the generalized eigenvector and exact-preconditioner
  iteration count results in §9.1, and §§9.2–9.4 are pending.
* **Chapters 10 and 11.** The unsteady and buoyancy-driven flow results are pending.
-/
