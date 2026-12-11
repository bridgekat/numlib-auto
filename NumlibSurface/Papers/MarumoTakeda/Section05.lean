/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers.MarumoTakeda.Section05.LipschitzEstimate
import NumlibSurface.Papers.MarumoTakeda.Section05.HessianEstimate
import NumlibSurface.Papers.MarumoTakeda.Section05.GradientNorm
import NumlibSurface.Papers.MarumoTakeda.Section05.MainResults

/-!
# Marumo and Takeda, Section 5: Complexity analysis

This module collects the formalization of Section 5 of [marumo2024parameter], the complexity
analysis of Algorithm 4.1. Sections 5.1 and 5.2 bound the estimates $L$ and $M_k$ of the Lipschitz
constants, Section 5.3 bounds the gradient norm at the averaged solutions of an epoch, and
Section 5.4 combines these bounds into the iteration complexity $O(\varepsilon^{-7/4})$ and the
global convergence of the algorithm. Section 5.5 is a discussion without formal claims.

## Contents

| Source | Module | Subject |
|---|---|---|
| §5.1 Upper bound on $L$ | `Section05.LipschitzEstimate` | Proposition 5.1, Lemmas 5.2, 5.3 |
| §5.2 Upper bound on $M_k$ | `Section05.HessianEstimate` | Proposition 5.4, Lemma 5.5, (5.13) |
| §5.3 Upper bound on gradient norm | `Section05.GradientNorm` | Lemma 5.6, (5.17), (5.18) |
| §5.4 Main results | `Section05.MainResults` | Theorem 5.7, Corollary 5.8, (5.19)–(5.21) |
-/
