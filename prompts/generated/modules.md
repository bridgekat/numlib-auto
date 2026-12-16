# Module hierarchy and declaration placement

This file fixes where modules and declarations go, and how modules are named. It refines the structure rubrics in [`plan-rubrics.md`](../plan-rubrics.md), which still apply. It covers the backbone `Numlib` and, briefly, the surface `NumlibSurface`.

Use it in three situations: to choose the module of a new planned declaration, to name a new module, and to review a plan or a refactoring. If a case is not covered, decide by the principles below and add the decision to this file in the same commit.

# Principles

1. **Place by subject, not by source or consumer.** A declaration goes to the module of the mathematical object it is about. The book that needs it, and the theorem that uses it, do not matter.
2. **Place at the lowest level that can state it.** A fact about monoids does not go next to its matrix corollary, unless the fact belongs to one of the [topics kept together](#topics-kept-together).
3. **Mirror Mathlib when Mathlib has a home.** If the declaration would fit an existing Mathlib file, use the same path under `Numlib/`. Such names are exempt from the naming rules below.
4. **One topic, one place.** Before creating a module, search for the topic in `Numlib/` and in this file. Extend the existing module or its directory.

# Top-level areas

The areas are of two kinds. Both are directly under `Numlib`, because the whole library is about numerical analysis.

**Foundations** are general mathematics.

| Area | Content |
|---|---|
| `Algebra`, `Combinatorics`, `Data`, `Geometry`, `MeasureTheory`, `Order`, `RingTheory`, `Topology` | What Mathlib lacks, at the paths Mathlib would use. |
| `LinearAlgebra` (structural parts) | Matrices, linear maps and tensors: structure, factorizations, generalized inverses, spectra. See [linear algebra](#linear-algebra). |
| `Analysis` | Continuous theory: calculus, convexity, normed and inner product spaces, Sobolev spaces, well-posedness and regularity of ODEs, PDEs and variational problems. |
| `Probability` | Probabilistic methods. |
| `ThirdParty` | Vendored code under its own license. |

**Numerical areas** are discretizations and algorithms, with their consistency, stability, convergence and rounding errors.

| Area | Content |
|---|---|
| `Approximation` | Interpolation, best approximation, splines, orthogonal polynomials, quadrature. |
| `Conditioning` | Condition numbers of problems, and perturbation theory. |
| `ConsistencyStability` (one module) | Consistency, stability and convergence of an abstract numerical method. |
| `FloatingPoint` | The rounding model and rounding error analysis. |
| `LinearAlgebra` (method directories) | `Krylov`, `Stationary`, `ProjectionMethod`, `Preconditioner`, `Multigrid`, `Eigensolver`, in exact arithmetic. Direct methods are next to their factorizations in `Matrix`. See [linear algebra](#linear-algebra). |
| `Nonlinear` | Iterations for nonlinear equations. |
| `Optimization` | Optimality conditions for smooth problems, optimization algorithms and their evaluation complexity. |
| `ODE`, `IntegralEquations` | Numerical methods for these equations. |
| `FiniteDifference`, `FiniteElement`, `Galerkin`, `DomainDecomposition` | Discretizations and solvers of differential equations, by method. `Galerkin` is abstract, on a trial space. `FiniteElement` has meshes and elements. |

`LinearAlgebra` is in both tables: it is one area, with structural parts and method directories.

Do not add a top-level area without agreement from the user.

# Linear algebra

In numerical linear algebra the theory and the algorithms cannot be separated: the existence of least-squares solutions, the QR factorization, its computation by Gram–Schmidt, Householder or Givens transformations, Krylov subspaces and the Krylov methods built on them are one subject. So `Numlib.LinearAlgebra` holds all of it in exact arithmetic. The line that is well defined is the arithmetic model:

- **Rounding-error analysis goes to `FloatingPoint`.** For example, substitution in exact arithmetic is `LinearAlgebra.Matrix.LU.Substitution`, and its rounding-error analysis is `FloatingPoint.Substitution`. A module whose main results are rounding-error bounds is in `FloatingPoint` even if it also states the exact-arithmetic method (`FloatingPoint.IterativeRefinement`).
- **Condition numbers and perturbation theory go to `Conditioning`** (`Conditioning.Estimation` for the lower bounds of condition estimators), as in [topics kept together](#topics-kept-together).

The area has two kinds of directories.

| Kind | Directories | Content |
|---|---|---|
| Structural parts | `Dimension`, `Span`, `Subspace`, `MinpolyOn`, `Multilinear`, `Matrix`, `Eigenspace`, `GeneralizedInverse`, `Sparse`, `Tensor` | Structure, canonical forms and factorizations. A direct method in exact arithmetic, with its operation count, is next to the structure that it computes: `Matrix.LU.Substitution`, `Matrix.Decomposition.QR.DenseHouseholder`, `Matrix.Decomposition.Updating`, `Matrix.Special.Toeplitz.Levinson`, `Matrix.Block.Tridiagonal.CyclicReduction`. |
| Method directories | `Krylov`, `Stationary`, `ProjectionMethod`, `Preconditioner`, `Multigrid`, `Eigensolver` | Iterative methods: their specifications, recurrences and convergence. `Krylov` also holds Krylov subspaces and cyclic decompositions, the theory that the Krylov methods are built on. |

`Eigenspace` and `Eigensolver` are split by the same line. `Eigenspace` has eigenvalues, eigenvectors, and invariant and spectral subspaces: their existence, characterizations, inertia and pencils. `Eigensolver` has the algorithms that compute them (power method, QR algorithm, Jacobi, bisection, Rayleigh–Ritz, Lanczos) and their convergence. A canonical form proved by construction (Schur, Hamiltonian–Schur, periodic Schur) is a factorization, in `Matrix.Decomposition`.

# The line between `Analysis` and the numerical areas

- The **exact problem** is in `Analysis`: its formulation, existence, uniqueness, regularity and a priori bounds.
- An **approximation** of the problem is in a numerical area: anything indexed by a mesh size, a step, a trial space, a node set or an iteration counter.

Decide by the main results of the module, not by its imports. Split a module when both halves are substantial. For example, `Numlib.Geometry.Euclidean.Triangulation` has the geometry of a triangulation, and `Numlib.FiniteElement.Interpolation.Triangulation` has the interpolants on it.

| Subject | `Analysis` | Numerical area |
|---|---|---|
| Variational problems | `Variational.Forms`, `Variational.Inequality` | `Galerkin` |
| Integral equations | `IntegralEquations` (the operators) | `IntegralEquations` (projection, Nyström, product integration) |
| PDEs | `PDE`, `Sobolev` | `FiniteElement`, `FiniteDifference`, `Galerkin.Evolution` |
| ODEs | `ODE` | `ODE` |
| Nonlinear equations | `Variational.CompactEquations`, `Convex.SchauderFixedPoint` | `Nonlinear` |

# Topics kept together

| Topic | Place |
|---|---|
| Generalized inverses | `Numlib.LinearAlgebra.GeneralizedInverse`: `Drazin` (monoids), `OuterInverse` (linear maps), `Matrix` and the modules under it. |
| Condition numbers | Definition in a normed ring: `Numlib.Analysis.Normed.Ring.CondNumber`. Matrix formulas: `Numlib.Analysis.Matrix.CondNumber`. Perturbation theory: `Numlib.Conditioning`. |
| Singular values | Linear maps: `Numlib.Analysis.InnerProductSpace.Spectrum.SingularValues`. Matrix inequalities: `Numlib.Analysis.Matrix.SingularValues`. Tensors: `Numlib.LinearAlgebra.Tensor.SingularValue`. |
| Linear recurrences | Algebra: `Numlib.Algebra.LinearRecurrence`. Root condition and boundedness: `Numlib.Analysis.RootCondition`. |
| Triangulations | Geometry: `Numlib.Geometry.Euclidean.Triangulation`. Interpolants: `Numlib.FiniteElement.Interpolation.Triangulation`. Conforming spaces: `Numlib.FiniteElement.Conforming`. |
| Curves with values in a function space | `Numlib.Analysis.Sobolev.Bochner`. |
| Convex extremum problems | Theory: `Numlib.Analysis.Convex.Extremum`. Algorithms and smooth nonconvex problems: `Numlib.Optimization`. |
| Conjugate gradients | Linear: `Numlib.LinearAlgebra.Krylov.CG`. Nonlinear: `Numlib.Optimization.NonlinearConjugateGradient`. |
| Krylov subspaces | Operators: `Numlib.LinearAlgebra.Krylov.Subspace`. Matrix Krylov and Arnoldi decompositions and the implicit Q theorem: `Numlib.LinearAlgebra.Matrix.KrylovDecomposition`. The two forms related: `Numlib.LinearAlgebra.Krylov.Decomposition`. |
| Triangular solves and factorizations | Exact arithmetic: `Numlib.LinearAlgebra.Matrix.LU` and `Numlib.LinearAlgebra.Matrix.Decomposition`. Rounding errors: `Numlib.FloatingPoint` (`Substitution`, `LU`, `Householder`, `Givens`). |

The condition number and the singular values are split by level because `LinearAlgebra` and `Analysis` use the lower levels.

# Names of modules

- **Do not repeat the directory.** A name is read together with its path: `Galerkin/Mixed/Stability` is the stability of mixed Galerkin methods. Exceptions: a name that Mathlib uses (`Integral/IntervalIntegral`), and an established term that is wrong when shortened (`Spline/BSpline`, `Decomposition/CSDecomposition`, `Special/MMatrix`, `Multigrid/FullMultigrid`).
- **Name the subject in words.** Do not use an abbreviation from one source. Examples are `AdaptiveRegularization` and `ConcusGolubWidlund`. Abbreviations that the whole field uses are fine: `CG`, `GMRES`, `LU`, `QR`, `SVD`, `ILU`.
- **Do not use a vague name** (`Ops`, `Relations`, `Misc`, `Helpers`, `Utils`). `Basic` is the first module of a directory that has other modules. `Lemmas` is only for a Mathlib path.
- **Give unrelated topics different basenames.** The same basename in two areas is correct only for the same topic at two levels, or for a generic name such as `Basic`.
- **Use a parent module for the main content.** `X.lean` holds the main content or the index of the directory `X/`.
- **Avoid a directory with one module**, unless the path mirrors Mathlib or `X.lean` exists beside it. Put the module one level up instead.
- **Split a directory** when it grows past about 20 modules and a natural grouping exists.

# Namespaces

A namespace follows the mathematical subject, as in Mathlib, and need not equal the module path. Two modules of the same subject use the same namespace. A general module does not declare into the namespace of a special topic. For example, the calculus of functions on $E \times \mathbb{R}$ is in the namespace `SpaceTime`, and the heat equation uses it.

The name of a declaration does not depend on the module that contains it.

# Imports between areas

- The surface imports the backbone. The backbone never imports the surface.
- A numerical area may import every other area, as long as the modules have no cycle.
- A foundation should not import a numerical area. If a new module needs such an import, first try to move the lemma it needs down to a general module.
- For this rule, the method directories of `LinearAlgebra` count as a numerical area, and its structural parts count as a foundation. So a structural part does not import a method directory, and a method directory may import any area, as long as the modules have no cycle.

Some modules break the last rule because a proof uses a result whose subject is numerical. They are listed here so that they are not copied as precedent. Remove a line when its import is gone. Names are relative to `Numlib`.

| Foundation module | Numerical modules it imports |
|---|---|
| `Analysis.Calculus.Deriv.MeanValue` | `Approximation.Interpolation.DividedDifference` |
| `Analysis.Fourier.Finite.DFT` | `Approximation.Quadrature.TrapezoidExactness` |
| `Analysis.Matrix.Function.Approximation` | `Approximation.Quadrature.Composite` |
| `Analysis.Normed.Operator.Spectrum.Perturbation` | `LinearAlgebra.Eigensolver.PowerMethod`, `LinearAlgebra.Eigensolver.RayleighRitz` |
| `Analysis.Normed.Operator.Spectrum.ReducedResolvent` | `LinearAlgebra.Eigensolver.PowerMethod` |
| `Analysis.PDE.Elliptic.Interval` | `Galerkin.Basic` |
| `Analysis.Sobolev.Inequality.DenyLions` | `Approximation.Polynomial.MvPolynomial` |
| `Analysis.SpecialFunctions.EulerMaclaurin` | `Approximation.Quadrature.NewtonCotes` |
| `Analysis.Variational.Forms.LaxMilgram` | `Nonlinear.FixedPoint` |
| `LinearAlgebra.Eigenspace.InvariantSubspace` | `LinearAlgebra.Eigensolver.PowerMethod` |
| `LinearAlgebra.Matrix.LeastSquares.ResidualKKT` | `Optimization.AffineQuadraticKKT` |
| `LinearAlgebra.Matrix.SaddlePoint.Penalty` | `Optimization.Optimality.Unconstrained` |

# Worst-case examples

An example that shows a bound is sharp is in the backbone when it has a substantial proof or several consumers. It goes next to the theory it illustrates, in a directory named for what it shows (`Optimization.Complexity.SlowExample`, `Optimization.Constrained.TwoPhase.HighOrder.Examples`). The surface only specializes it to the numbering and notation of the source.

# Third-party code

Vendored code is in `Numlib/ThirdParty/<Topic>/`, with its `LICENSE` and an `Attribution.md` that names the upstream revision. It passes the linters like other modules, and `Attribution.md` states how it differs from upstream. Code written for this project does not go there. A result of this project that builds on vendored code is at its subject: `Numlib.Analysis.Convex.SchauderFixedPoint` imports `Numlib.ThirdParty.FixedPoint.Brouwer`.

# The surface

A surface module is `NumlibSurface.Texts.<Source>.Chapter<NN>.Section<NN>` for a textbook, monograph or long survey, and `NumlibSurface.Papers.<Source>.Section<NN>` (or `Appendix<X>`) for a research paper, as fixed in [`plan-rubrics.md`](../plan-rubrics.md). A general lemma that a surface proof needs goes to the backbone, at the place this file gives. The index modules `NumlibSurface.Papers` and `NumlibSurface.Texts` import the index module of each library in their group, and each has a row for it in its `Contents` table; a new library is added to both its group's imports and that table.

# Moving a module

1. Move the Lean file and its plan (`plans/<path>.toml`) with `git mv`, and move the plans of directories that have no Lean file.
2. Update the imports, including `Numlib.lean`, and every reference to the module name in doc comments, plans, prompts and `Numlib/**/*.md`. Parent modules and the index modules also use relative names.
3. Run `lake build` and `lake exe tracker lint`. Update the tables of this file.
