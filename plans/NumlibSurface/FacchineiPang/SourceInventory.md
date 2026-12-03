# Facchinei and Pang source inventory

The inventory covers the two volumes of *Finite-Dimensional Variational Inequalities and
Complementarity Problems*. The [numbered results](NumberedResults.tsv) record a chapter-section
number, the printed label, the volume, the one-based PDF page index, the OCR Markdown line,
and a proposed Lean section module and declaration stem. The PDF page index counts cover pages.
A multi-part statement may need several declarations under the same stem.

The 648 numbered results comprise 61 definitions, 233 propositions, 181 theorems, 95 lemmas
and 78 corollaries. Every label has been checked in both the PDF text layer and the OCR
Markdown. The [supporting items](SupportingItems.tsv) record 49 algorithms, 62 examples and 45
remarks. They can supply definitions of algorithm runs, explanatory equivalences or
counterexamples needed to state the numbered results. The [section counts](Sections.md) give
the distribution of the 648 results.

| Volume | Chapter | Subject | Numbered results |
| --- | ---: | --- | ---: |
| I | 1 | Introduction | 29 |
| I | 2 | Solution analysis I | 93 |
| I | 3 | Solution analysis II | 52 |
| I | 4 | The Euclidean projector and piecewise functions | 39 |
| I | 5 | Sensitivity and stability | 72 |
| I | 6 | Theory of error bounds | 58 |
| II | 7 | Local methods for nonsmooth equations | 51 |
| II | 8 | Global methods for nonsmooth equations | 33 |
| II | 9 | Equation-based algorithms for CPs | 46 |
| II | 10 | Algorithms for VIs | 59 |
| II | 11 | Interior and smoothing methods | 54 |
| II | 12 | Methods for monotone problems | 62 |

## Source checks

- The printed types and numbers agree with the OCR at all 804 numbered statements and
  supporting items. Within each section that contains such items, the numbering is consecutive.
  The plural heading “Remarks” occurs at 7.2.3, 9.1.30 and 11.8.9. A search for singular type
  names alone therefore makes these look like gaps.
- The PDFs occasionally yield apparent labels when the last line of one sentence contains a
  citation number and the next starts a new sentence with a label word. For example,
  “Exercise 3.7.4. Proposition 3.1.3” is prose about two separate items. The caption on
  Volume I PDF page 180 cites Proposition 2.2.3. The proposition itself starts on page 178.
- Subsection numbers also have three components. Include the printed kind when identifying
  a declaration. For example, §7.5.1 on linear Newton approximation schemes and Algorithm
  7.5.1 on semismooth Newton iteration are independent locators.
- Proposition 1.5.11 prints arbitrary `F`, although its proof uses continuity on `K`.
  For `K = ℝ`, a discontinuous bijection gives unique solutions to all translations of
  the VI and a discontinuous normal map. The exact unrestricted result characterizes
  bijectivity. The homeomorphism version requires continuity on the nonempty closed convex
  feasible set and a finite-dimensional invariance-of-domain argument.
- The OCR of Example 1.2.2 drops the letter `F` from the first display of the box KKT
  conditions. The PDF has `F(x) + v`. The componentwise box characterization also includes
  the feasible-box premise and permits infinite endpoints.
- The numbered inventory is a coverage checklist. Claims and definitions in running prose,
  displayed equations, and exercises also need inspection, including exercises that
  define terminology later used in a theorem. The planning notes below point to major
  occurrences. They give dependency order for substantial groups of results.

## Shared representations

- Use `EuclideanSpace ℝ (Fin n)` at the surface. State reusable results in real inner product
  spaces and add completeness, finite dimension, or a coordinate basis where the argument
  needs each one. Finite products with dependent block dimensions are useful for Cartesian VIs.
- Reuse `IsVariationalInequalitySolution F 0 0 K x` for the first-kind inequality.
  Connect it to `ConvexAnalysis.normalCone` for `innerₗ` with the textbook sign
  `-F x ∈ N_K(x)`. When using a total ambient `F` to encode a map on `K`, keep every
  required evaluation and continuity assumption on the book’s stated domain.
- Use `bestApprox` and `IsBestApprox` for projection onto nonempty closed convex sets.
  Distinguish the natural map’s pointwise use of `F x` from the normal map’s use of
  `F (bestApprox K z)`. The latter accepts inputs throughout the ambient space even when
  `F` is defined only on the feasible set.
- Reuse `ConvexAnalysis.IsMonotoneRel` and `IsMaximalMonotoneRel` for graphs of multifunctions.
  The neighboring `Analysis.InnerProductSpace.MaximalMonotone` file develops a different
  interface for partially defined linear operators. Its resolvent lemmas describe that
  linear case. Chapter 12 needs the general graph interface.
- Use positive directional parameters for tangent cones, one-sided directional derivatives
  and B-differentiability. For sequences and perturbations, keep separate the book’s
  Q-linear, Q-superlinear, Q-quadratic, eventual same-rate, and rate-of-entire-sequence claims.

## Volume I

### 1. Introduction

Start with VI, conic CP, NCP, MiCP, affine and box variants and their solution and
feasibility sets (§1.1). The cone equivalence uses only zero and closure under doubling in
the forward direction. Dual cones already have `Mathlib.Analysis.Convex.Cone.InnerDual`
and `Numlib.Analysis.Convex.Duality.Polar` interfaces. Self-duality of the orthant and the
componentwise meaning of orthogonality are central for later LCP results. CP strict
feasibility concerns the interior of the dual cone, with the primal variable in the cone.

For §1.2 and §1.3, use `ConvexAnalysis.farkas` in `Analysis.Convex.LinearInequalities`,
the polyhedral normal forms, and the active-set and multiplier vocabulary in
`Optimization.Constrained`. The linear programming reformulation freezes the cost at the
candidate point. For the nonlinear case, the positive tangent cone of Mathlib and
`exists_kkt_of_linearized_feasible_directions` support the KKT result. The section also
defines a tangent cone, quasi-VI, integrable map, vector Lagrangian and the multiplier
set. The Poincaré lemma in `Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare` covers
the construction of the potential in Theorem 1.3.1. Reuse `FDeriv.Symmetric` and the
fundamental theorem for curve integrals for the other implications.

Model §1.4’s saddle, game, traffic, financial and contact objects in their own terms so
the resulting equivalences express model-to-VI translations. Existing
`Analysis.Convex.Saddle.Minimax`, `Analysis.Convex.Saddle.Real` and
`Analysis.Variational.Forms.Minimax` cover saddle vocabulary and weak duality.
The financial, contact and traffic models appear in prose as well as in numbered
propositions. For the symmetric positive semidefinite cone, build on Mathlib’s matrix
`PosSemidef` and trace pairing.

For §1.5, build C-functions and equation reformulations independently of the projection
results. `Optimization.FischerBurmeister.fischerBurmeister_eq_zero_iff` uses the book’s
Fischer–Burmeister sign convention. The projection
theorem combines `Analysis.InnerProductSpace.Projection.Convex` and optionally
`Analysis.Convex.Extremum.MoreauGradient` for part (e). Establish the natural, normal and
skewed-natural maps, merit functions, primal gap and residual bounds before later
existence, stability and numerical methods. Use an extended-real gap where a support
supremum can be infinite. §1.6 introduces the hemi-VI, set-valued extended VI and
multi-vertical CP even though it has no numbered labels.

### 2. Existence and monotonicity

Develop §2.1’s degree, global and local homeomorphisms, multifunction continuity and
contractions independently. The text axiomatizes degree by normalization, additivity
and homotopy invariance and also states its existence and uniqueness in prose. The
properties can take a bundled degree with these axioms as an argument, but applications
without such a premise need a concrete degree existence theorem. Existing
`ThirdParty.FixedPoint.Brouwer` proves Theorem 2.1.18's fixed-point conclusion and
`Nonlinear.FixedPoint` supplies the contraction inequalities of Theorem 2.1.21.
Kakutani’s fixed-point theorem, invariance of domain and the general Brouwer degree
require additional developments. `Mathlib.Topology.Homotopy` and the local inverse
function and proper-map libraries give underlying APIs.

For §2.2, the compact VI existence proof uses the projection fixed-point
characterization and Brouwer. It can be proved independently of the degree-based
perturbation branch. Monotonicity in §2.3 reuses Minty and strongly monotone projection
theory in `Analysis.Variational.Inequality.Basic` and `Nonlinear.FixedPoint`.
Add strict, uniform and pseudo-monotonicity, plus properties and F-uniqueness.
The primal and dual gap equivalences use Chapter 1's gap vocabulary.

For §§2.4–2.6, use `Analysis.Convex.Polyhedral`, `Analysis.Convex.Duality.Polar` and
their recession machinery. Establish copositive matrices and affine VI/CP ranges,
domains and kernels before R₀, d-regularity and feasibility-to-solvability results.
A copositive matrix and a matrix nonnegative as a quadratic form need not be symmetric.
The specialized contact and extended problem sections can reuse the chapter’s existence
theorems after their problem-specific feasible-set and sign proofs.

### 3. Local analysis and Cartesian problems

Use `Mathlib.Analysis.Calculus.Rademacher` for Theorem 3.1.1. Define B-differentiability
with the uniform first-order remainder and retain the stronger two-point remainder
condition used for strong B-differentiability. These results feed Chapters 4, 5 and 7.
Use Mathlib’s `posTangentConeAt` and the active-set, regular-point and Slater results in
`Optimization.Constrained` for §3.2, then add the CRCQ and SBCQ conditions.
Develop the critical cone and its active multiplier description before isolated
solutions, local KKT uniqueness, row representatives, second-order sufficiency and
nondegeneracy in §§3.3–3.4. Existing `Optimization.Constrained.SecondOrder` and
`Analysis.Convex.Duality.Relint` cover parts of this infrastructure.

Semicopositivity and P/P₀/P-uniformity on product sets in §3.5 share the coordinate
orthant machinery with §2.5. Matrix principal-minor characterizations must remain
equivalent to the functional properties. Weak univalence and connectedness in §3.6
depend on the natural-map reformulation and the degree/homeomorphism branch of §2.1.
The notes introduce a semiderivative, whose varying direction differs from a
fixed-direction derivative.

### 4. Projectors and piecewise functions

Build the polyhedral projection formulas and normal manifold using existing
`Analysis.Convex.Polyhedral.{Faces,NormalForm,Cone}`, finite affine maps and §1.5’s
projection characterization. The normal manifold should describe the regions where
projection is affine. Essential versus inessential affine selections affect the
orientation criterion. Prove the piecewise-affine local representation before coherent
orientation and AVI unique solvability. Use the normal map from §1.5 and the critical
cone from §3.3 for linearized equations.

For §§4.4–4.7, reuse §3.2’s constraint qualifications, B-differentiability and
Mathlib’s implicit function theorem. Distinguish continuous piecewise-`C¹` selections
from individual `C¹` maps. Define the limiting Jacobian in §4.6 for reuse in §7.1.
Treat parameterized feasible sets in §4.7 with the book’s restriction to the correct
neighborhood and feasible parameter values.

### 5. Sensitivity and stability

The degree and perturbation results of §§2.1–2.2 lead to isolated stability in §5.1.
A localized uniform-convergence condition on feasible pairs is defined in prose.
Develop semistability, hemistability, strong stability and the derivative conditions
for B-differentiable equations in §5.2 before transporting them via the natural and
normal maps in §5.3. For §5.4, use the parameter-dependent projection from §4.7 and the
piecewise-affine orientation results. Distinguish stability of an individual solution
from set stability, and keep the solution, residual and multiplier perturbations
separate in the definitions.

### 6. Error bounds

State the distance-to-solution-set estimate in terms of a specified residual.
The text defines global, local, pointwise and Lipschitzian error bounds in §6.1 and uses
the natural, normal and merit residuals throughout. For §6.2, build on Chapter 5’s
semistability and multiplier bounds. Chapters 2 and 3 supply monotonicity and P-properties
for the global branch. For §§6.3–6.4, the Hoffman polyhedral error bound is a key new
quantitative result. The repository’s Hoffman–Wielandt inequality concerns matrix
spectra. Use existing finite systems of inequalities and their polyhedral pieces as
the starting geometry.

The variational principle in §6.5, analytic inequality in §6.6, active-constraint
identification in §6.7 and exact penalties in §6.8 form separate proof branches.
§6.6 defines semialgebraic, semianalytic and subanalytic sets or functions. The higher
analytic error bounds need the corresponding Łojasiewicz results. §6.8 also cites
Clarke’s maximum rule from §7.1, so bring the relevant nonsmooth calculus forward.

## Volume II

### 7. Local nonsmooth methods

Use Rademacher density and §4.6’s derivative limit sets for the Bouligand
subdifferential. The Clarke generalized Jacobian is its convex hull. Compare the
scalar Clarke derivative with the support function and distinguish Clarke regularity
from semismoothness. Mathlib’s convex hull and mean-value infrastructure and
`Analysis.Convex.Subdifferential.Rademacher` can support proofs. The latter treats
convex subdifferentials. The new generalized-Jacobian layer must also handle
nonconvex and vector-valued functions.

Define algorithm run predicates in §7.2 from the nested Newton approximation scheme
and its remainder conditions. Reuse local Newton estimates in `Nonlinear.Newton`
where they specialize. Establish the exact and inexact convergence theorems before
specializing to piecewise-smooth, Josephy and semismooth Newton. §7.3 uses Chapter 5’s
solution stability. §§7.4–7.5 add strong semismoothness, piecewise semismooth maps,
SC¹ functions and directional generalized Hessians, then linear Newton schemes and
Dennis–Moré-type rate conditions.

### 8. Global nonsmooth methods

Separate path search and Dini stationarity from line searches and trust-region methods.
Section 8.1 uses uniform Newton approximation schemes and parameterized paths.
Section 8.2’s Dini derivative exists as a liminf even when a directional derivative
does not exist. Line and trust-region methods use descent, model reduction, acceptance,
and feasible step predicates. Reuse `Optimization.Descent`,
`Optimization.Subproblem.TrustRegion`, `Optimization.ModelBased.TrustRegionUpdate`
and existing convergence estimates when their algorithm hypotheses agree.
Keep the book’s finite stopping, cluster-stationarity and whole-sequence conclusions.

### 9. Complementarity algorithms

Use the scalar residual-to-complementarity results of §1.5 and compose pointwise
with the NCP map. Chapter 7 supplies generalized Jacobians and Newton
approximations. Chapter 8 supplies globalization. Prove the NCP merit gradient and
pointwise FB regularity before sequential FB regularity, nonsingularity and level-set
boundedness. Reuse Chapter 3’s P/P₀ and row-representative machinery. The sign
partition depends on whether the pair `(xᵢ, Fᵢ x)` is complementary, and constrained
iterates require separate invariants. §9.4 extends the residual and regularity notions
to finite lower or upper bounds, mixtures and boxes. Preserve the infinite-bound cases.

### 10. VI algorithms

The KKT methods in §10.1 combine §1.3’s system, Chapters 3 and 5’s qualifications and
stability, and Chapters 7–9’s FB/min Newton analysis. Its variational KKT mapping is
vector-valued. Develop regularized and linearized gap functions in §10.2 using the
projection and Moreau vocabulary where the regularizer is Euclidean. Parameters for
the D-gap are ordered and strictly positive. Define its implicit Lagrangian specialization
before convergence of the merit-function algorithms in §10.4. Differentiating a value
function requires its argmax and the appropriate nonsmooth calculus or envelope
statement. Preserve the outer maximization’s domain and the book’s differentiability
conditions on the nonlinear constraints.

### 11. Interior and smoothing methods

Section 11.1 defines the constrained-equation reformulation, centering and central
paths in prose. Follow with existence, properness relative to a set, and the potential
reduction framework. The implicit MiCP needs product constraints, matrix-pair
monotonicity and mixed-P₀ conditions, then solution and Jacobian analysis.
`Optimization.{LogBarrier,PrimalDualBarrierNewton}` and the Schur complement modules
supply useful smooth barrier and elimination facts. The convergence theorems also
need path continuation and properness from Chapter 2, P-properties from Chapter 3
and line searches from Chapter 8. Develop the Ralph–Wright and noninterior path
schemes against their own stopping and centering conditions. Section 11.8's
smoothing, uniform approximation, weak or ordinary Jacobian consistency and
quadratic approximation use Chapter 7’s generalized differential. The latter
notions are distinct hypotheses.

### 12. Monotone problem methods

This independent numerical branch can start after Chapter 1’s projection and §2.3’s
monotonicity. Implement exact projection, extragradient and hyperplane projection
runs using the VI and projection APIs, then Tikhonov trajectories and regularization.
Two-point projection inequalities yield the Fejér estimates. The
`Analysis.Convex.Extremum.Prox` subdifferential machinery and
`Analysis.Convex.Subdifferential.Monotone` graph vocabulary support §12.3's proximal
point method. Establish the Minty resolvent theory for general relations before
Douglas–Rachford, forward–backward and applications, then use Chapter 6's error
bounds for rates. Reflect or compose resolvents only where the hypotheses
guarantee exact single-valuedness.

The equation-reduction developments in §12.7 use
`Analysis.Convex.Recession.{Cone,Conjugate,Function}` and
`Analysis.Convex.Duality.Conjugate`.
Bregman functions, distances, full-range conditions, three-point formulas and weak
monotone-plus solution sets need their own interfaces. The Bregman divergence is in
general asymmetric. Keep its argument order in each algorithm and proof.
