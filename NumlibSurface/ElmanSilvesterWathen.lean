/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Introduction

/-!
# Elman, Silvester and Wathen, *Finite Elements and Fast Iterative Solvers*

The second edition [elman2014finite] develops conforming finite element methods and iterative
solvers for incompressible flow. It starts from the Poisson and Stokes equations, covers
PDE-constrained optimization and convection–diffusion, and proceeds to steady and unsteady
Navier–Stokes equations and buoyancy-driven flow.

## Coverage

The introduction contains the unnumbered classical differential operators and pointwise
equations for incompressible flow, together with the relation between the material derivative
and particle acceleration. The mathematical content of Chapters 1–11 is pending.

## Contents

| Source | Module | Subject |
|---|---|---|
| Models of incompressible fluid flow | `Introduction` | Classical flow equations |

## Conventions

* The space of positions and velocities is `ElmanSilvesterWathen.FlowSpace n`, the Euclidean
  space with $n$ coordinates. A time-dependent field has domain $\mathbb{R}\times\mathbb{R}^n$.
* The module uses classical Fréchet derivatives for the pointwise equations, Mathlib's gradient
  and Laplacian, and the divergence defined by `EuclideanSpace.divergence`.
* The pressure in the steady Navier–Stokes equations has been divided by the constant density.

## Deviations from the source

* **Introduction, Newtonian shear stress** (correction). The stress uses twice the strain so
  that in incompressible flow the dynamic viscosity is the coefficient of the vector Laplacian.
  See `ElmanSilvesterWathen.newtonianShearStress`.
* **Introduction, fluid potential** (correction). The integral has a minus sign to give the
  printed negative gradient convention. See `ElmanSilvesterWathen.flowPotential`.

## Not formalized

* **Introduction.** The integral-to-local balance laws, path independence of the potential,
  the Bernoulli formula and the divergence of the Newtonian stress are pending.
* **Chapters 1–11.** The finite element methods, error analysis and solver results are pending.
-/
