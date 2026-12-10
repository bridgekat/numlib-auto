/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Papers
import NumlibSurface.Texts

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
adds no declaration. The surface libraries are grouped into
`NumlibSurface.Papers`, the research papers, and `NumlibSurface.Texts`, the textbooks, monographs
and long surveys; each group has its own index module with a table of its libraries.

## Contents

| Group | Module | Sources |
|---|---|---|
| Research papers | `Papers` | `CartisGouldTointPartII`, `FongSaunders`, `GouldSimoncini`, `MarumoTakeda`, `RoyerONeillWright` |
| Textbooks, monographs and surveys | `Texts` | `AtkinsonHan`, `BenIsraelGreville`, `BenziGolubLiesen`, `Brezis`, `CartisGouldToint`, `ConnGouldToint`, `ElmanSilvesterWathen`, `FacchineiPang`, `GolubVanLoan`, `LiesenStrakos`, `QuarteroniSaccoSaleri`, `Rockafellar`, `SaadSparse` |

The module names are relative to `NumlibSurface`. The index module of each library, such as
`NumlibSurface.Texts.SaadSparse`, gives the full citation and edition of its source, the coverage, a
table of its modules, its conventions, every deviation of a formal statement from the printed one,
and the items that are not formalized.

## Conventions

* A module of a surface library corresponds to a unit of its source, usually a section, at the
  numbering of the source: `NumlibSurface.Texts.SaadSparse.Chapter06.Section05` is §6.5 of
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
