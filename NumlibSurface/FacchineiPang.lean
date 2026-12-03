/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.FacchineiPang.Chapter01

/-!
# Facchinei and Pang, Finite-Dimensional Variational Inequalities and Complementarity Problems

This surface follows both volumes of [facchinei2003finite]. The volumes develop the theory of
variational inequalities and complementarity problems, including existence, uniqueness,
sensitivity and error bounds, and methods for finding solutions.

Declarations are grouped by chapter and section. Numbered definitions, propositions and other
results use the corresponding labels from the book, with suffixes for separately stated clauses.
Euclidean $n$-space is `EuclideanSpace ℝ (Fin n)`.

## Coverage

Chapter 1 covers the numbered items of §§1.1–1.2, the saddle and Nash results of §1.4,
and §1.5's complementarity functions, projection, and merit functions. The source inventory of
all twelve chapters is in `plans/NumlibSurface/FacchineiPang/SourceInventory.md`.

## Corrections

* Propositions 1.5.8 and 1.5.9 use nonempty feasible sets, so the Euclidean projection exists.
* Proposition 1.5.11 uses continuity of the defining operator on the feasible set in its proof.
  The unrestricted normal-map bijectivity equivalence is formalized. The homeomorphism
  equivalence with continuity remains open.
* Section 1.5.1 attributes Fischer–Burmeister's differentiability to the
  Chen–Chen–Kanzow function. For a positive mixing parameter, the latter is not
  differentiable at $(0,1)$. Its square is continuously differentiable.
-/
