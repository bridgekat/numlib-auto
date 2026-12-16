/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.AtkinsonHan
import NumlibSurface.Texts.BenIsraelGreville
import NumlibSurface.Texts.BenziGolubLiesen
import NumlibSurface.Texts.Brezis
import NumlibSurface.Texts.CartisGouldToint
import NumlibSurface.Texts.ConnGouldToint
import NumlibSurface.Texts.ElmanSilvesterWathen
import NumlibSurface.Texts.FacchineiPang
import NumlibSurface.Texts.GolubVanLoan
import NumlibSurface.Texts.LiesenStrakos
import NumlibSurface.Texts.QuarteroniSaccoSaleri
import NumlibSurface.Texts.Rockafellar
import NumlibSurface.Texts.SaadSparse
import NumlibSurface.Texts.Ye

set_option linter.style.longLine false in
/-!
# Textbooks and surveys

This module imports the surface libraries of textbooks, monographs and long surveys. A text
library restates the numbered results of one book, at its numbering of chapters and sections. For
example, `NumlibSurface.Texts.SaadSparse.Chapter02.Section01` is §2.1 of Saad's book. The
conventions of `NumlibSurface` apply. This module adds no declaration.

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
| Golub and Van Loan, *Matrix Computations* [golub2013matrix] | `GolubVanLoan` | numerical linear algebra; all twelve chapters |
| Liesen and Strakoš, *Krylov Subspace Methods: Principles and Analysis* [liesen2013krylov] | `LiesenStrakos` | Krylov projection, recurrence, and convergence theory |
| Quarteroni, Sacco and Saleri, *Numerical Mathematics* [quarteroni2000numerical] | `QuarteroniSaccoSaleri` | numerical analysis; all thirteen chapters |
| Rockafellar, *Convex Analysis* [rockafellar1970convex] | `Rockafellar` | convex sets and functions in $\mathbb{R}^n$; 466 of the 471 numbered results |
| Saad, *Iterative Methods for Sparse Linear Systems* [saad2003iterative] | `SaadSparse` | iterative methods and preconditioning; every chapter with a numbered result |
| Ye, *Interior Point Algorithms: Theory and Analysis* [ye1997interior] | `Ye` | interior-point algorithms for linear, conic and complementarity problems; Chapters 1–10 |

Short module names are relative to `NumlibSurface.Texts`.
-/
