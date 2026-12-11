/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.CartisGouldTointPartII
import NumlibSurface.Papers.CartisHauserLiuWelzelZhu
import NumlibSurface.Papers.FongSaunders
import NumlibSurface.Papers.GouldSimoncini
import NumlibSurface.Papers.LiuMilzarekRoosta
import NumlibSurface.Papers.LiuRoostaInexactNewtonMR
import NumlibSurface.Papers.LiuRoostaMINRES
import NumlibSurface.Papers.LiuRoostaNewtonMR
import NumlibSurface.Papers.MarumoTakeda
import NumlibSurface.Papers.RoyerONeillWright
import NumlibSurface.Papers.WelzelLiuHauserCartis

set_option linter.style.longLine false in
/-!
# Research papers

This module imports the surface libraries of research papers. A paper library restates the
numbered results of one article, at the numbering of its sections and appendices: the module
`NumlibSurface.Papers.<Source>.Section<NN>` is Section $NN$ of the paper. The conventions of
`NumlibSurface` apply. This module adds no declaration.

## Contents

| Source | Module | Subject and coverage |
|---|---|---|
| Cartis, Gould and Toint, *Adaptive cubic regularisation methods for unconstrained optimization. Part II: worst-case function- and derivative-evaluation complexity* [cartis2011adaptiveII] | `CartisGouldTointPartII` | evaluation complexity of ARC and $\mathrm{ARC}_{(\mathrm{S})}$; all numbered results |
| Cartis, Hauser, Liu, Welzel and Zhu, *Efficient implementation of third-order tensor methods with adaptive regularization for unconstrained optimization* [cartis2026efficient] | `CartisHauserLiuWelzelZhu` | AR3 implementation: Taylor initial weight, interpolation update, persistent and transient model minimizers with pre-rejection; all numbered mathematical items (plan) |
| Fong and Saunders, *CG versus MINRES: an empirical comparison* [fong2012cg] | `FongSaunders` | CG and MINRES on symmetric positive definite systems; all six theorems |
| Gould and Simoncini, *Error estimates for iterative algorithms for minimizing regularized quadratic subproblems* [gould2020error] | `GouldSimoncini` | Krylov error estimates for trust-region and cubic subproblems; all numbered results |
| Liu and Roosta, *A Newton-MR algorithm with complexity guarantees for nonconvex smooth unconstrained optimization* [liu2023newton] | `LiuRoostaNewtonMR` | Newton-MR with MINRES subproblems for nonconvex optimization; all numbered results (planned) |
| Liu and Roosta, *Convergence of Newton-MR under inexact Hessian information* [liu2021convergence] | `LiuRoostaInexactNewtonMR` | Newton-MR with an approximate Hessian, pseudoinverse perturbation theory; all numbered results except two examples and two informal remarks (Lemma 3.14 open; Theorems 3.16 and 3.18 conditional on it) |
| Liu and Roosta, *MINRES: from negative curvature detection to monotonicity properties* [liu2022minres] | `LiuRoostaMINRES` | nonpositive curvature detection and monotonicity of MINRES on symmetric indefinite systems; planned, all numbered results |
| Liu, Milzarek and Roosta, *Obtaining pseudoinverse solutions with MINRES* [liu2025obtaining] | `LiuMilzarekRoosta` | the minimum-norm refinement of MINRES for Hermitian, skew-Hermitian and complex-symmetric systems, with singular preconditioners; planned, all numbered results but Remark A.1 |
| Marumo and Takeda, *Parameter-free accelerated gradient descent for nonconvex minimization* [marumo2024parameter] | `MarumoTakeda` | accelerated gradient descent with restarts for nonconvex minimization; all eleven numbered results |
| Royer, O'Neill and Wright, *A Newton-CG algorithm with complexity guarantees for smooth unconstrained optimization* [royer2020newton] | `RoyerONeillWright` | Newton-CG for nonconvex optimization; all numbered results, with the capped CG and Lanczos appendices |
| Welzel, Liu, Hauser and Cartis, *Local convergence of adaptively regularized tensor methods* [welzel2025local] | `WelzelLiuHauserCartis` | local convergence rates of ARp under local uniform convexity of order $q$, and their sharpness; all numbered results |

The module names are relative to `NumlibSurface.Papers`.
-/
