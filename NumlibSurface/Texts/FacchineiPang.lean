/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter01
import NumlibSurface.Texts.FacchineiPang.Chapter02
import NumlibSurface.Texts.FacchineiPang.Chapter03
import NumlibSurface.Texts.FacchineiPang.Chapter04
import NumlibSurface.Texts.FacchineiPang.Chapter05
import NumlibSurface.Texts.FacchineiPang.Chapter06
import NumlibSurface.Texts.FacchineiPang.Chapter07
import NumlibSurface.Texts.FacchineiPang.Chapter08
import NumlibSurface.Texts.FacchineiPang.Chapter09
import NumlibSurface.Texts.FacchineiPang.Chapter10
import NumlibSurface.Texts.FacchineiPang.Chapter11
import NumlibSurface.Texts.FacchineiPang.Chapter12

/-!
# Facchinei and Pang, Finite-Dimensional Variational Inequalities and Complementarity Problems

This surface follows both volumes of [facchinei2003finite]. The volumes develop the theory of
variational inequalities and complementarity problems, including existence, uniqueness,
sensitivity and error bounds, and methods for finding solutions.

Declarations are grouped by chapter and section. Numbered definitions, propositions and other
results use the corresponding labels from the book, with suffixes for separately stated clauses.
Euclidean $n$-space is `EuclideanSpace ℝ (Fin n)`.

## Coverage

Chapter 1 covers the numbered results of §§1.1–1.4, §1.5's complementarity functions,
projection and merit functions, and the generalized problem definitions of §1.6.
Chapter 2 includes axiomatic degree theory, local inversion, multifunction limits, and
fixed-point theorems from §2.1. Sections 2.2–2.6 cover coercivity, localization,
traffic equilibrium existence, monotonicity, Minty's characterization, error bounds,
cone duality, copositivity, affine recession, and piecewise-polyhedral solution graphs.
Section 2.7 covers the planar contact model and solvability for both definite and semidefinite
stiffness. Section 2.8
uses moving-set projection continuity for quasi-variational inequality existence. Chapter 3
includes Rademacher's theorem,
Bouligand calculus, Mangasarian–Fromovitz qualifications, Hoffman's bound, critical cones,
local uniqueness, nondegeneracy, and connectedness and strict feasibility for product VIs.
Chapter 4 includes local and piecewise affine projection formulas, normal-manifold cells,
weighted projection, affine VI solvability criteria, piecewise smooth derivatives and limiting
Jacobians, and continuity of parametric projection. Chapter 5 includes isolated-solution
sensitivity and pointwise and solution-set stability. Sections 6.1 and 6.2 cover foundational
error-bound comparisons, global bounds for convex residuals, and bounds for polyhedral affine
VIs. Section 6.3 includes affine global and uniform error bounds, the recession criterion,
generic finite fibers, and openness of piecewise affine maps with Lipschitz inverse fibers.
Section 6.6 covers subanalytic projection and the Łojasiewicz error bounds.
Section 6.7 includes the logarithmic threshold for identifying active KKT constraints.
Section 7.2 includes exact and inexact Newton convergence, uniform model charts, and
piecewise-smooth and minimum-based Newton methods. Section 7.4 covers semismoothness,
Clarke estimates, calculus, and second-order expansions. Sections 8.2 and 8.3 include Dini
stationarity and convergence to stationary points for the initial line search method.
Section 9.1 includes Fischer–Burmeister merit functions, their derivatives and
regularity, line-search convergence, and matrix conditions for stationarity to imply
complementarity.
Section 10.2 includes Danskin's theorem, regularized and linearized gap functions,
and stationarity and coercivity conditions. Section 10.3 includes D-gap functions,
stationarity criteria, and natural-residual bounds.
Sections 11.2, 11.3, and 11.8 cover constrained-equation existence, centered
potential reduction, stationarity of limits of smooth merit problems, and
density-based smoothings of the positive part.
Section 12.1 includes weighted and variable-step projection, extragradient, and
hyperplane projection convergence. Section 12.2 includes Tikhonov trajectory
boundedness, selection, subanalytic trajectory convergence, and inexact convergence.
Section 12.3 covers Minty's theorem,
resolvents of maximal monotone relations, and inexact relaxed proximal convergence.
Section 12.4 includes Douglas–Rachford and forward–backward splitting.
The source inventory is in `plans/NumlibSurface/Texts/FacchineiPang/SourceInventory.md`.

## Corrections

* Proposition 1.4.3 holds the regulated prices fixed at the incumbent profile when
  a firm varies its strategy, as in the book's proof.
* Proposition 1.4.4 uses $0<\delta<1$ and evaluates the waiting player's reward at
  the opponent's reaction probabilities. A two-price example refutes the waiting
  maximum printed in Equation (1.4.11).
* Proposition 1.4.5 uses the extended-real limit superior of partial sums for the
  infinite-horizon objective. The real-series conclusion uses summability.
* Propositions 1.5.8 and 1.5.9 use nonempty feasible sets, so the Euclidean projection exists.
* Proposition 1.5.11 has a finite-dimensional homeomorphism equivalence for operators
  continuous on the feasible set. The bijectivity equivalence holds for arbitrary operators.
  A scalar counterexample shows why the homeomorphism equivalence needs continuity.
* The global homeomorphism criterion and invariance of domain in Theorems 2.1.10 and
  2.1.11 are proved in every finite dimension using the concrete Brouwer degree.
* Definition 2.1.1 has a concrete degree assignment in every finite dimension. Degree
  assignments agree on every admissible Euclidean triple.
* Section 1.5.1 attributes Fischer–Burmeister's differentiability to the
  Chen–Chen–Kanzow function. For a positive mixing parameter, the latter is not
  differentiable at $(0,1)$. Its square is continuously differentiable.
* Corollaries 2.2.5 and 2.2.10 and Proposition 2.2.9 use nonempty feasible sets.
* Proposition 2.2.11 uses $p^\mathsf{T} b$ on the right side of Walras' law, as in the model.
* Proposition 2.2.14 assumes that every origin–destination pair in the traffic model has an
  available path.
* Theorem 2.3.3(b,c) uses a nonempty feasible set. The natural residual bound in (c)
  uses the constant $((L+1)/c)^{1/(\xi-1)}$, which accounts for the projection term.
* The horizontal-axis coordinate swap refutes Corollary 2.3.7 as printed. The map has a
  symmetric Jacobian and is monotone on the feasible set, with distinct values at solutions.
* The scalar field $F(x)=x/2$ with cocoercivity constant $2$ refutes the stated residual
  bound in Proposition 2.3.14.
* Theorem 2.3.16 uses a nonempty feasible set.
* Proposition 2.4.1 requires $v \in \operatorname{span}(C^*)$ in (b) and (c). For
  $C=\mathbb R$ and $v=1$ those two printed conditions hold, while (a) and (d) fail.
* Proposition 2.5.7 uses a closed cone for the recession-based VI kernel. The
  homogeneous complementarity kernel characterization also holds without closedness.
* Example 2.5.14 uses $a^2+2b^2$ for the trace pairing. Both off-diagonal entries
  contribute in the symmetric matrix representation.
* Proposition 2.5.18 uses the dual of the complementarity kernel in its range-domain
  comparison, as in Equation (2.5.12).
* Section 2.7 uses displacement dimension $N$. Substitution into equilibrium gives
  $C_n+\mu C_t$ in its normal-force block and fixes the two reduced blocks involving
  the tangential slip and force.
* Proposition 2.7.4 applies the stiffness perturbation $M+\varepsilon I$ to the original
  contact equations, as specified by the displayed field $F_\varepsilon$.
* Proposition 2.8.5 needs an open test domain that encloses the bounded homotopy roots,
  lies within the maps' domain, and has nonzero base degree. The checked example takes
  $F(x)=G(x)=x+1$ on $[0,1]$, where both growth inequalities hold and both functions are positive.
* In Theorem 3.1.1 the open domain is in $\mathbb{R}^n$ and the range is $\mathbb{R}^m$.
* Proposition 3.2.7 uses a nonempty feasible set for the reverse implication.
* Feasible-relative CRCQ alone gives neither the multipliers in Lemma 3.2.8 nor
  the ambient rank limit in Proposition 3.2.9. The rank limit is checked within
  the feasible set and under ambient rank persistence.
* Proposition 3.5.6 uses a continuous transaction field on the shifted orthant.
  The checked scalar step-field example refutes the printed continuity-free statement.
* Proposition 3.5.10(b) and Theorem 3.5.15 use a nonempty product feasible set.
  In Theorem 3.5.11 the strict radial set at a solution is its singleton, since the strict
  block tests impose no condition at the solution itself.
* Theorem 4.1.1, Corollary 4.1.2, and Proposition 4.1.4 use a nonempty polyhedron so
  that the projector exists.
* Theorem 4.1.8(a) uses the intersection of the two normal cones. The printed sum
  fails for the faces $\{0\}$ and $[0,\infty)$ of the real half-line.
* The proof of Proposition 4.1.5(e) uses a false converse about affine slices. Its
  conclusion follows because the normal cone is an exposed face of the normal cone
  at the base point, as shown in the formal proof.
* Proposition 4.2.1 discards identically zero scalar comparisons when constructing
  the hyperplane arrangement. Distinct affine maps may agree in some coordinates.
* The fiber parameter in Proposition 4.2.2(b) lies in the codomain $\mathbb R^m$.
* Lemma 4.2.14 uses eventual sequential lifts for inverse lower hemicontinuity.
  An open inclusion of the positive half-line refutes the printed all-index condition.
* The printed range condition in Theorem 4.3.2 is refuted on the unit interval. A
  triangular feasible set refutes the unrestricted natural-map converse.
* The projector results in Theorem 4.5.2, Theorem 4.5.3, Lemma 4.5.4,
  Corollary 4.5.5, and Lemma 4.6.6 use nearby projection multipliers.
  Flat smooth constraints give counterexamples under feasible-relative CRCQ alone.
* Proposition 4.7.1 uses eventual feasibility. Corollary 4.7.3 includes joint continuity of the
  constraints. Example 4.7.4 shows that constant rank on the reference slice alone cannot give
  the local Lipschitz conclusion of Theorem 4.7.5.
* Proposition 5.1.2 and Lemma 5.1.7 use bounded localization. The Lean counterexample
  takes $K=\mathbb R$ and $F(x)=x/(1+x^2)$, with shifted solutions escaping to infinity.
  Lemma 5.1.7 also makes continuity on the localization explicit, as used in its proof.
* Proposition 5.1.4 centers the perturbation ball at $F$, as in the printed proof.
  Proposition 5.1.3 and Corollary 5.1.5 make bounded localization explicit.
* Counterexamples refute the extreme-multiplier tests as printed in Lemma 5.3.9,
  Theorems 5.3.11 and 5.3.14, and Theorem 5.4.4.
* Lemma 5.3.12 uses the normal reference coordinate.
  Corollary 5.3.20(c) compares strict determinant signs, and Corollary 5.3.22(c)
  uses a nonnegative product in the homogeneous derivative test.
* The strong-stability equivalences in Theorem 5.3.24 use MFCQ together with
  feasible-relative CRCQ. The printed hypotheses allow an empty multiplier set.
* Theorem 5.4.6 can fail for moving feasible sets even with fixed constraint gradients.
  Theorem 5.4.13 uses the active-equality affine space in its differentiability test.
  Corollary 5.4.14 uses the primal Lagrangian Jacobian in its range condition.
* Proposition 5.5.5(b) uses a distance inequality so the constant-shift bound includes
  $q=0$. The printed open ball of radius zero is empty even when the unshifted solution
  set is nonempty.
* Proposition 6.1.2(d) gives a distance bound near every solution. The interval $[0,1]$
  with its distance residual shows why the earlier isolated-point definition would be too strong.
* Remark 6.3.10 uses local Lipschitz continuity at the semistable solution.
  A monotone cusp refutes the printed estimate with continuity alone.
* Properties (p3) and (p9) of §6.6 use subanalyticity at all ambient points.
  The printed Definition 6.6.1 tests points of the set. The preimage assertion (p4)
  holds for continuous subanalytic maps. The reciprocal map and the integer set
  give a counterexample without continuity.
* In Theorem 7.2.5 the Newton trajectory is unique for prescribed models. Two distinct
  model choices can produce different trajectories from the same starting point.
* Proposition 7.2.9 uses a smaller compact convex neighborhood for its uniform Taylor
  modulus. A cubic on the real line refutes the uniform statement on an arbitrary neighborhood.
* The ordinary-map clause of Theorem 7.2.13 gives uniform inverse estimates. Its general
  open-chart conclusion and the corresponding base chart in Theorem 7.2.20 can use
  the open-image conclusion of invariance of domain.
* The all-exponent claim in Lemma 7.4.8 fails at a nonzero point with a zero coordinate
  for the $\ell_{3/2}$ norm. The Euclidean case and strong semismoothness of all finite-dimensional
  norms at the origin are proved.
* A pointwise Newton model can reject every first trial in Theorem 8.1.11.
  The counterexample uses a locally invertible model.
* Proposition 8.2.1 uses ambient local Lipschitz continuity for the necessary direction.
  A continuous objective on the parabola epigraph gives a checked counterexample to the
  printed hypothesis.
* Proposition 9.1.17 uses nonempty principal blocks for the S₀ condition,
  whose witness must be nonzero.
* Theorem 9.1.19 uses a regular further subsequence with convergent weighted residuals.
  A checked algorithm run has positive limiting merit under the printed hypotheses.
* The continuity conclusions of Lemma 10.2.12 hold under its continuous-field
  hypothesis. The scalar field $F(x)=\sqrt{|x|}$ with a strictly feasible constant
  constraint gives a checked counterexample to the printed pointwise Lipschitz estimate.
* Theorems 10.3.4–5 use differentiability at the reference point for the assertions
  involving the field Jacobian.
* Corollary 10.4.13 has a checked global convergence result. A strongly monotone
  identity field can give exactly Q-linear convergence under the printed adaptive rule.
* Definition 11.8.1 requires continuously differentiable slices at nonzero
  parameters. The zero slice agrees with the locally Lipschitz original map.
  The absolute value shows why requiring differentiability at zero as well
  would exclude nonsmooth maps.
* The linear parameter error preceding Equation (11.8.6) needs a rate assumption
  on the smoothing. The constant-in-point smoothing $G_{\varepsilon}(x)=\sqrt{\varepsilon}$
  of the zero map gives a checked counterexample to deriving that rate from continuity.
* Proposition 11.8.10 gives a continuously differentiable smoothed positive part.
  Its second derivative formula uses a continuous density, and the derivative tends
  to zero at negative limiting arguments. The uniform density in Example 11.8.11(c)
  gives a checked counterexample to the printed unconditional second differentiability.
* Theorem 12.2.10 allows ambient approximate iterates. Its corrected form uses an
  ambient P₀ field. A polynomial field on the horizontal-axis feasibility set
  gives a checked counterexample when P₀ holds only on that set.
* Proposition 12.3.1(c) pairs differences in the same direction. The zero operator
  on the real line refutes the printed sign.
* Algorithms 12.4.2 and 12.4.4 can terminate at a sum zero before reaching an auxiliary
  zero. The zero operator and the normal cone of a singleton give a checked
  counterexample to auxiliary convergence after constant continuation.
* Corollary 12.4.8 gives an R-linear rate for exact forward–backward steps.
  A real sequence converging like the inverse square of the iteration index
  gives a checked counterexample under only summable evaluation errors.
* Theorem 12.4.13(c) can fail when its projection sets vary. The fixed-projection
  form and the closed-domain form are proved.
* Lemma 12.4.12 and Proposition 12.4.14 use nonempty graph fibers
  for their minimum-norm statements.
-/
