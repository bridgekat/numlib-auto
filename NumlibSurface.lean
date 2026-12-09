/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.AtkinsonHan
import NumlibSurface.BenIsraelGreville
import NumlibSurface.BenziGolubLiesen
import NumlibSurface.Brezis
import NumlibSurface.CartisGouldToint
import NumlibSurface.CartisGouldTointPartII
import NumlibSurface.ConnGouldToint
import NumlibSurface.ElmanSilvesterWathen
import NumlibSurface.FacchineiPang
import NumlibSurface.FongSaunders
import NumlibSurface.GolubVanLoan
import NumlibSurface.GouldSimoncini
import NumlibSurface.LiesenStrakos
import NumlibSurface.MarumoTakeda
import NumlibSurface.QuarteroniSaccoSaleri
import NumlibSurface.Rockafellar
import NumlibSurface.RoyerONeillWright
import NumlibSurface.SaadSparse

set_option linter.style.longLine false in
/-!
# NumlibSurface

`NumlibSurface` is the surface layer of a Lean library of numerical analysis. It has one library for
each source text, and each library restates the numbered results of its source in the
wording, notation and numbering of that source. Each formalized theorem, lemma, algorithm or
displayed equation of the source has a declaration whose name gives its kind and number. The general
definitions and the proofs are in the backbone `Numlib`, which is organized by subject. A surface
declaration mostly specializes a backbone result to the hypotheses of the source, so each surface
library tests the backbone against a published account of its subject.

The backbone and the surface are two separate Lake libraries. A surface library imports the
backbone, and the backbone imports no surface module. Within a surface library, later chapters use
the restatements of earlier chapters. This module imports all modules of the surface libraries and
adds no declaration.

## Contents

| Source | Module | Subject and coverage |
|---|---|---|
| Atkinson and Han, *Theoretical Numerical Analysis* [han2009theoretical] | `AtkinsonHan` | functional analysis; Chapters 1–14 |
| Ben-Israel and Greville, *Generalized Inverses* [benIsrael2003generalized] | `BenIsraelGreville` | Penrose equations, reflexive inverses, and reduced least squares |
| Benzi, Golub and Liesen, *Numerical solution of saddle point problems* [benzi2005numerical] | `BenziGolubLiesen` | saddle-point systems; applications, solvers, and preconditioners |
| Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* [brezis2011functional] | `Brezis` | functional analysis, Sobolev spaces, PDE; Chapters 1–11 |
| Cartis, Gould and Toint, *Evaluation Complexity of Algorithms for Nonconvex Optimization* [cartis2022evaluation] | `CartisGouldToint` | evaluation complexity of nonconvex optimization; Chapters 1–14, Appendices A–B |
| Conn, Gould and Toint, *Trust-Region Methods* [conn2000trust] | `ConnGouldToint` | trust-region methods; Chapters 2–17 |
| Elman, Silvester and Wathen, *Finite Elements and Fast Iterative Solvers* [elman2014finite] | `ElmanSilvesterWathen` | flow models, finite elements, Poisson control, and Krylov solvers |
| Facchinei and Pang, *Finite-Dimensional Variational Inequalities and Complementarity Problems* [facchinei2003finite] | `FacchineiPang` | variational and complementarity problems |
| Fong and Saunders, *CG versus MINRES: an empirical comparison* [fong2012cg] | `FongSaunders` | CG and MINRES on symmetric positive definite systems; all six theorems |
| Golub and Van Loan, *Matrix Computations* [golub2013matrix] | `GolubVanLoan` | numerical linear algebra; all twelve chapters |
| Liesen and Strakoš, *Krylov Subspace Methods: Principles and Analysis* [liesen2013krylov] | `LiesenStrakos` | Krylov projection, recurrence, and convergence theory |
| Marumo and Takeda, *Parameter-free accelerated gradient descent for nonconvex minimization* [marumo2024parameter] | `MarumoTakeda` | accelerated gradient descent with restarts for nonconvex minimization; all eleven numbered results |
| Quarteroni, Sacco and Saleri, *Numerical Mathematics* [quarteroni2000numerical] | `QuarteroniSaccoSaleri` | numerical analysis; all thirteen chapters |
| Rockafellar, *Convex Analysis* [rockafellar1970convex] | `Rockafellar` | convex sets and functions in $\mathbb{R}^n$; 466 of the 471 numbered results |
| Royer, O'Neill and Wright, *A Newton-CG algorithm with complexity guarantees for smooth unconstrained optimization* [royer2020newton] | `RoyerONeillWright` | Newton-CG for nonconvex optimization; all numbered results, with the capped CG and Lanczos appendices |
| Saad, *Iterative Methods for Sparse Linear Systems* [saad2003iterative] | `SaadSparse` | iterative methods and preconditioning; every chapter with a numbered result |

The module names are relative to `NumlibSurface`. The index module of each library, such as
`NumlibSurface.SaadSparse`, gives the full citation and edition of its source, the coverage, a table
of its modules, its conventions, every deviation of a formal statement from the printed one, and the
items that are not formalized.

## Conventions

* A module of a surface library corresponds to a unit of its source, usually a section, at the
  numbering of the source: `NumlibSurface.SaadSparse.Chapter06.Section05` is §6.5 of
  [saad2003iterative]. A module named `Common` is not a unit of the source; it holds the vocabulary
  that its sibling modules share.
* A declaration that states a numbered result is named after the kind and the number of the result:
  `SaadSparse.Chapter06.theorem_6_29` is Theorem 6.29 of [saad2003iterative], and
  `SaadSparse.Chapter06.equation_6_43` is its equation (6.43). Where one item needs several
  declarations (its clauses, its CG and its MINRES form, a strict beside a nonstrict version), a
  suffix tells them apart, as in `FongSaunders.theorem_2_2_a` and `FongSaunders.theorem_3_1_minres`.
* The declarations of a library are in a namespace named after its source, such as `Rockafellar`,
  and in most libraries in a sub-namespace for each chapter, such as `SaadSparse.Chapter06`. The
  index module of each library gives its exact rule.
* A surface declaration starts its doc comment with the label of the item, such as **Theorem 6.29**
  of [saad2003iterative]. A backbone declaration has no such label.
-/
