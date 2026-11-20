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
gives Green's identity and the mixed-boundary weak formulation.

## Contents

| Source | Module | Subject |
|---|---|---|
| Models of incompressible fluid flow | `Introduction` | Classical flow equations |
| §1.1 Reference problems | `Chapter01.Section01` | Poisson conditions, square solution |
| §1.2 Weak formulation | `Chapter01.Section02` | Green’s identity and trace spaces |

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

## Not formalized

* **Introduction.** The integral-to-local balance laws, path independence of the potential,
  the Bernoulli formula and the divergence of the Newtonian stress are pending.
* **Chapter 1.** The Neumann compatibility and uniqueness results, the square sine-series
  solution and the regularity of the corner profile are pending. The implication from a
  classical mixed-boundary solution to a weak solution and the discontinuous-load
  obstruction in §1.2 are pending, as are §§1.3–1.6.
* **Chapters 2–11.** The finite element methods, error analysis and solver results are pending.
-/
