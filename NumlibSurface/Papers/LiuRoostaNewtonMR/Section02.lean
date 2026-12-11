/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.NewtonMR.Subsolver
import NumlibSurface.Papers.LiuRoostaNewtonMR.Section01

/-!
# Liu and Roosta, Section 2: MINRES, Newton-MR's workhorse

Section 2 of [liu2023newton] studies MINRES on the subproblem $\min_{\mathbf{s}}
\|\mathbf{H}\mathbf{s} + \mathbf{g}\|$ with symmetric $\mathbf{H}$: Algorithm 1, which stops at
the first iteration $t$ at which the residual $\mathbf{r}_{t-1}$ has nonpositive curvature (7) or
the inexactness condition (6) holds; the descent properties (8) of its output; the
$\mathbf{g}$-relevant eigenvalues $\Psi(\mathbf{H}, \mathbf{g})$ (Definition 4), which govern the
grade (Lemma 1) and the detection of nonpositive curvature (Lemma 2, Theorems 1–2); and the
convergence of the residuals and the number of iterations needed to detect nonpositive curvature
(Lemmas 4–6, Corollaries 1–2). The proofs specialize
`Numlib.NumericalLinearAlgebra.Krylov.RelevantSpectrum` and
`Numlib.Optimization.NewtonMR.Subsolver`.

## Main definitions

* Definition 4, `LiuRoostaNewtonMR.definition_4`: $\Psi(\mathbf{H}, \mathbf{g})$, with the counts
  `LiuRoostaNewtonMR.psiPos`, `LiuRoostaNewtonMR.psiNeg`, `LiuRoostaNewtonMR.psiZero`.
* `LiuRoostaNewtonMR.projNormSq`: the squared norms $\|\mathbf{U}_S\mathbf{U}_S^\top
  \mathbf{g}\|^2$ of (11).
* Algorithm 1, `LiuRoostaNewtonMR.algorithm_1`, with its number of iterations
  `LiuRoostaNewtonMR.algorithm_1_iterations`.

## Main results

* Algorithm 1, `LiuRoostaNewtonMR.algorithm_1_spec`, `LiuRoostaNewtonMR.algorithm_1_le_grade`,
  `LiuRoostaNewtonMR.algorithm_1_zero`: the output, the bound $t \le \mathfrak g + 1$ on the
  iterations, and the output for $\mathbf{g} = \mathbf{0}$.
* (5), `LiuRoostaNewtonMR.equation_5`: the iterates minimize the residual over
  $\mathcal{K}_t(\mathbf{H}, \mathbf{g})$.
* (8), `LiuRoostaNewtonMR.equation_8`: descent properties of the output, corrected
  (`LiuRoostaNewtonMR.equation_8_counterexample`).
* (10), `LiuRoostaNewtonMR.equation_10`: the decomposition of $\mathbf{g}$.
* Lemma 1, `LiuRoostaNewtonMR.lemma_1`: $\mathfrak g = \psi_+ + \psi_- + \psi_0$.
* Lemma 2, `LiuRoostaNewtonMR.lemma_2`: $\mathbf{T}_{\mathfrak g}$ and
  $\mathbf{r}_{\mathfrak g}$ for $\psi_0 = 0$ and $\psi_0 = 1$.
* Lemma 3, `LiuRoostaNewtonMR.lemma_3`: $\mathbf{H}\mathbf{z} = \mathbf{H}\mathbf{U}\mathbf{U}^\top
  \mathbf{z}$ on the Krylov spaces.
* Theorem 1, `LiuRoostaNewtonMR.theorem_1`, `LiuRoostaNewtonMR.theorem_1_2`: (7) is detected
  if and only if $\psi_- + \psi_0 \ge 1$; the second sentence is corrected
  (`LiuRoostaNewtonMR.theorem_1_2_counterexample`).
* Theorem 2, `LiuRoostaNewtonMR.theorem_2`, `LiuRoostaNewtonMR.theorem_2_2`: certificates for
  $\mathbf{H} \succ 0$ and for singular $\mathbf{H} \succeq 0$; item 2 is corrected
  (`LiuRoostaNewtonMR.theorem_2_2_counterexample`).
* Lemma 4, `LiuRoostaNewtonMR.lemma_4`: the residual bound, corrected
  (`LiuRoostaNewtonMR.lemma_4_counterexample`).
* Corollary 1, `LiuRoostaNewtonMR.corollary_1`, `LiuRoostaNewtonMR.corollary_1_neg`: the residual
  bound for one-signed spectra, corrected (`LiuRoostaNewtonMR.corollary_1_counterexample`).
* Lemma 5, `LiuRoostaNewtonMR.lemma_5`: a sufficient condition for (6).
* Lemma 6, `LiuRoostaNewtonMR.lemma_6_printed`: Lemma 6 as printed, which is false
  (`LiuRoostaNewtonMR.lemma_6_counterexample`).
* Corollary 2, `LiuRoostaNewtonMR.corollary_2`: the number of iterations to detect (7).

## Conventions

`H : E →L[ℝ] E` with `(H : E →ₗ[ℝ] E).IsSymmetric` is the symmetric matrix $\mathbf{H}$. The
iterates $\mathbf{s}_m$ and residuals $\mathbf{r}_m = -\mathbf{g} - \mathbf{H}\mathbf{s}_m$ are
`NewtonMR.iterate H g m` and `NewtonMR.residual H g m`; statements about a single step take any
minimal-residual iterate `Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 t s`. The iterations
of Algorithm 1 are counted as in the source: iteration $t \ge 1$ tests $\mathbf{r}_{t-1}$, so the
NPC test of iteration $t$ is `NewtonMR.IsNPCAt H g (t - 1)` and Algorithm 1 stops after
`NewtonMR.stopIndex H g η + 1` iterations. The eigenvalue labels $\lambda_1 \ge \dots \ge
\lambda_\psi$ of (9) are not used: $\lambda_1$ and $\lambda_\psi$ are the greatest and least
elements of $\Psi(\mathbf{H}, \mathbf{g})$, and $\lambda_i$, $\lambda_j$ are elements of given
sign. $\mathbf{T}_t \succ 0$ is `LinearMap.IsStrictlyCopositiveOn` on
$\mathcal{K}_t(\mathbf{H}, \mathbf{g})$, and "$\mathbf{H} \succ 0$" is written with the quadratic
form.

## Implementation notes

The counterexamples use the diagonal operators `LiuRoostaNewtonMR.diagOp` on
`EuclideanSpace ℝ (Fin n)`, whose relevant spectra are computed by
`LiuRoostaNewtonMR.relevantEigenvalues_sum`.

## Deviations from the source

* **Algorithm 1** (reading). Formalized by its specification `NewtonMR.subsolve`; the NPC test
  includes $\mathbf{r}_{t-1} \ne \mathbf{0}$; for $\mathbf{g} \in
  \operatorname{Range}(\mathbf{H})$ it stops with SOL at the grade, and for $\mathbf{g} =
  \mathbf{0}$ it returns $(\mathrm{SOL}, \mathbf{0})$ after one iteration.
* **(5)** (generalization). The descent inequality of §2.1 holds with equality.
* **(8)** (correction). $\langle \mathbf{d}, \mathbf{H}\mathbf{g}\rangle \le 0$ fails for an NPC
  direction found at the first iteration.
* **Definition 4, (9), (11)** (typo). "$\mathbf{g} \nsubseteq \mathcal{E}_\lambda$" means "not
  orthogonal"; index typos in (9a), (9d) and (11).
* **Lemma 1** (generalization). The implicit assumption $\mathbf{g} \ne \mathbf{0}$ is dropped; both
  sides are $0$ for $\mathbf{g} = \mathbf{0}$.
* **Lemma 3** (generalization). For every $t$.
* **Theorem 1, second sentence** (correction). $\psi_- \ge 1$ does not imply strict detection.
* **Theorem 2, item 2** (correction). It characterizes singular $\mathbf{H} \succeq 0$.
* **Lemma 4** (correction). The rate is in $\kappa = \max\{\lambda_1, -\lambda_\psi\} /
  \min\{\lambda_i, -\lambda_j\}$, not in $\sqrt{\kappa}$; $\lambda_j$ need not be relevant.
* **Corollary 1** (correction). It needs $\psi_- = 0$ (and $\psi_+ = 0$ for the mirror statement).
* **Lemma 5** (generalization). $\|\mathbf{U}^\top\mathbf{H}\mathbf{U}\|$ may be any upper bound.
* **Lemma 6 and (15)** (correction). False; no corrected form is stated.
* **Corollary 2** (generalization). $4\kappa_j$ in place of $4(\kappa_j + 1)$, proved without
  Lemma 6.

## Not formalized

* **(12)**, the expansion of the Krylov vectors in the eigenvectors: it is used through
  `Krylov.aeval_apply_eq_sum`.
* **(13)–(15)**, not stated separately: (13) and (14) enter the statement of Corollary 2, and
  (15) rests on the false Lemma 6.
-/

open scoped RealInnerProductSpace

namespace LiuRoostaNewtonMR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : E →L[ℝ] E} {g : E}

/-! ### Definition 4: the $\mathbf{g}$-relevant eigenvalues -/

/-- **Definition 4** of [liu2023newton] ($\mathbf{g}$-relevant eigenvalues). Let `H : E →L[ℝ] E`
and $\mathbf{g} \in E$. The set of **$\mathbf{g}$-relevant eigenvalues** of $\mathbf{H}$ is the
finite set
$$\Psi(\mathbf{H}, \mathbf{g}) = \{\lambda \in \Theta(\mathbf{H}) \mid P_\lambda \mathbf{g} \ne
0\},$$
where $\Theta(\mathbf{H})$ is the set of eigenvalues and $P_\lambda$ is the orthogonal projection
onto the eigenspace $\mathcal{E}_\lambda(\mathbf{H})$ (`LiuRoostaNewtonMR.mem_definition_4_iff`).
The numbers $\psi_+$, $\psi_-$, $\psi_0$ of its positive, negative and zero elements are
`LiuRoostaNewtonMR.psiPos`, `LiuRoostaNewtonMR.psiNeg` and `LiuRoostaNewtonMR.psiZero`, and the
projection $\mathbf{U}\mathbf{U}^\top$ of (9) onto the eigenspaces of the nonzero
$\mathbf{g}$-relevant eigenvalues is `Krylov.relevantProjection (H : E →ₗ[ℝ] E) g`.

**Typo.** The source writes the condition as "$\mathbf{g} \nsubseteq
\mathcal{E}_\lambda(\mathbf{H})$"; the next sentence of the source, "eigenvalues whose associated
eigenvectors are not orthogonal to $\mathbf{g}$", is the condition formalized here. The
eigenvectors $\mathbf{u}_i$ of (9a), with $\langle \mathbf{u}_i, \mathbf{g}\rangle \mathbf{u}_i =
P_{\lambda_i}\mathbf{g}$, are not chosen: every statement is written with the projections
$P_\lambda$. In (9a) "$m_i > 2$" should be "$m_i \ge 2$", in (9d) the blocks of
$\mathbf{U}_-$ are $\mathbf{U}_{\psi_+ + \psi_0 + 1}, \dots, \mathbf{U}_\psi$, and (11) prints
"$\lambda_1 \ge \lambda_1$" for "$\lambda_1 \ge \lambda_2$".

The set is `Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g`. -/
noncomputable abbrev definition_4 (H : E →L[ℝ] E) (g : E) : Finset ℝ :=
  Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g

/-- $\lambda \in \Psi(\mathbf{H}, \mathbf{g})$ if and only if $\lambda$ is an eigenvalue of
$\mathbf{H}$ and $P_\lambda \mathbf{g} \ne 0$. -/
theorem mem_definition_4_iff {μ : ℝ} :
    μ ∈ definition_4 H g ↔ Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) μ ∧
      (Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g ≠ 0 :=
  Krylov.mem_relevantEigenvalues_iff

/-- The number $\psi_+$ of positive $\mathbf{g}$-relevant eigenvalues of $\mathbf{H}$
(Definition 4 of [liu2023newton]). -/
noncomputable def psiPos (H : E →L[ℝ] E) (g : E) : ℕ :=
  ((Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g).filter (0 < ·)).card

/-- The number $\psi_-$ of negative $\mathbf{g}$-relevant eigenvalues of $\mathbf{H}$
(Definition 4 of [liu2023newton]). -/
noncomputable def psiNeg (H : E →L[ℝ] E) (g : E) : ℕ :=
  ((Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g).filter (· < 0)).card

/-- The number $\psi_0 \in \{0, 1\}$ of zero $\mathbf{g}$-relevant eigenvalues of $\mathbf{H}$
(Definition 4 of [liu2023newton]). -/
noncomputable def psiZero (H : E →L[ℝ] E) (g : E) : ℕ :=
  ((Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g).filter (· = 0)).card

/-- $\psi_0 \le 1$. -/
theorem psiZero_le_one : psiZero H g ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  rw [Finset.mem_filter] at ha hb
  rw [ha.2, hb.2]

/-- For symmetric $\mathbf{H}$: $\psi_0 = 1$ if and only if
$\mathbf{g} \notin \operatorname{Range}(\mathbf{H})$. -/
theorem psiZero_eq_one_iff (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    psiZero H g = 1 ↔ g ∉ LinearMap.range (H : E →ₗ[ℝ] E) := by
  rw [psiZero, Finset.filter_eq', ← Krylov.zero_mem_relevantEigenvalues_iff hH]
  split_ifs with h <;> simp [h]

/-- For symmetric $\mathbf{H}$: $\psi_0 = 0$ if and only if
$\mathbf{g} \in \operatorname{Range}(\mathbf{H})$. -/
theorem psiZero_eq_zero_iff (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    psiZero H g = 0 ↔ g ∈ LinearMap.range (H : E →ₗ[ℝ] E) := by
  rw [← not_iff_not, ← psiZero_eq_one_iff hH]
  have := psiZero_le_one (H := H) (g := g)
  omega

/-- $|\Psi(\mathbf{H}, \mathbf{g})| = \psi_+ + \psi_- + \psi_0$. -/
theorem card_definition_4 (H : E →L[ℝ] E) (g : E) :
    (definition_4 H g).card = psiPos H g + psiNeg H g + psiZero H g := by
  simp only [definition_4, psiPos, psiNeg, psiZero, Finset.card_filter]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rcases lt_trichotomy μ 0 with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

/-- **Equation (10)** of [liu2023newton]. Let `H : E →L[ℝ] E` be symmetric and $\mathbf{g} \in E$.
Then
$$\mathbf{g} = \sum_{\lambda \in \Psi(\mathbf{H}, \mathbf{g})} P_\lambda \mathbf{g},$$
where the terms are nonzero and pairwise orthogonal.

The source writes the terms as $\langle \mathbf{u}_i, \mathbf{g}\rangle \mathbf{u}_i$ with the
unit eigenvectors $\mathbf{u}_i$ of (9a); these are the projections $P_{\lambda_i}\mathbf{g}$.
The proof specializes `Krylov.sum_starProjection_eigenspace_eq`. -/
theorem equation_10 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (g : E) :
    g = ∑ μ ∈ definition_4 H g, (Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g ∧
      (∀ μ ∈ definition_4 H g, (Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g ≠ 0) ∧
      ∀ μ ∈ definition_4 H g, ∀ ν ∈ definition_4 H g, μ ≠ ν →
        ⟪(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g,
          (Module.End.eigenspace (H : E →ₗ[ℝ] E) ν).starProjection g⟫ = 0 :=
  ⟨(Krylov.sum_starProjection_eigenspace_eq hH g).symm,
    fun _ hμ => Krylov.mem_relevantEigenvalues.1 hμ,
    fun _ _ _ _ h => Krylov.inner_starProjection_eigenspace_eq_zero hH h g g⟩

/-- **Lemma 1** of [liu2023newton]. Let `H : E →L[ℝ] E` be symmetric and $\mathbf{g} \in E$, and
let $\mathfrak g$ be the grade of $\mathbf{g}$ with respect to $\mathbf{H}$. Then
$$\mathfrak g = \psi_+ + \psi_- + \psi_0.$$

**Generalization.** The source assumes $\mathbf{g} \ne \mathbf{0}$ implicitly, as in Definition 1;
the identity also holds for $\mathbf{g} = \mathbf{0}$, where both sides are $0$.

The proof specializes `Krylov.grade_eq_card_relevantEigenvalues`. -/
theorem lemma_1 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (g : E) :
    Krylov.grade (H : E →ₗ[ℝ] E) g = psiPos H g + psiNeg H g + psiZero H g := by
  rw [Krylov.grade_eq_card_relevantEigenvalues hH, ← card_definition_4]

/-- **Lemma 3** of [liu2023newton]. Let `H : E →L[ℝ] E` be symmetric, $\mathbf{g} \in E$ and
$t \in \mathbb{N}$. For every $\mathbf{z} \in \mathcal{K}_t(\mathbf{H}, \mathbf{g})$,
$$\mathbf{H}\mathbf{z} = \mathbf{H}\mathbf{U}\mathbf{U}^\top \mathbf{z},$$
with $\mathbf{U}\mathbf{U}^\top$ = `Krylov.relevantProjection (H : E →ₗ[ℝ] E) g` as in (9).

**Generalization.** The source assumes $1 \le t \le \mathfrak g$; the identity holds for every
$t$. The proof specializes `Krylov.apply_relevantProjection_of_mem_subspace`. -/
theorem lemma_3 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ} {z : E}
    (hz : z ∈ Krylov.subspace (H : E →ₗ[ℝ] E) g t) :
    H z = H (Krylov.relevantProjection (H : E →ₗ[ℝ] E) g z) :=
  (Krylov.apply_relevantProjection_of_mem_subspace hH hz).symm

/-! ### Squared norms of spectral projections -/

open scoped Classical in
/-- For a set $S$ of reals, the squared norm of the projection of $\mathbf{g}$ onto the
eigenspaces of the $\mathbf{g}$-relevant eigenvalues in $S$:
$$\sum_{\lambda \in \Psi(\mathbf{H}, \mathbf{g}),\ \lambda \in S} \|P_\lambda \mathbf{g}\|^2.$$
For symmetric $\mathbf{H}$ the projections $P_\lambda \mathbf{g}$ are pairwise orthogonal, so this
is $\|\mathbf{U}_S \mathbf{U}_S^\top \mathbf{g}\|^2$ in the notation of (9) and (11) of
[liu2023newton], with $\mathbf{U}_S$ the columns of $\mathbf{U}$ of the eigenvalues in $S$: for
example $\|\mathbf{U}_{i+}\mathbf{U}_{i+}^\top \mathbf{g}\|^2$ is the value at
$S = [\lambda_i, \infty)$. -/
noncomputable def projNormSq (H : E →L[ℝ] E) (g : E) (S : ℝ → Prop) : ℝ :=
  ∑ μ ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g with S μ,
    ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2

/-- `LiuRoostaNewtonMR.projNormSq` for any decidability instance of the predicate. -/
theorem projNormSq_eq (H : E →L[ℝ] E) (g : E) (S : ℝ → Prop) [DecidablePred S] :
    projNormSq H g S = ∑ μ ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g with S μ,
      ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖ ^ 2 := by
  rw [projNormSq]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- `LiuRoostaNewtonMR.projNormSq` at $-\mathbf{g}$, written with the sum over
$\Psi(\mathbf{H}, -\mathbf{g}) = \Psi(\mathbf{H}, \mathbf{g})$. -/
theorem sum_neg_eq_projNormSq (H : E →L[ℝ] E) (g : E) (S : ℝ → Prop) [DecidablePred S] :
    ∑ μ ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) (-g) with S μ,
      ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection (-g)‖ ^ 2 =
      projNormSq H g S := by
  simp only [Krylov.relevantEigenvalues_neg, map_neg, norm_neg, projNormSq_eq]

/-- `LiuRoostaNewtonMR.projNormSq` depends only on the predicate on
$\Psi(\mathbf{H}, \mathbf{g})$. -/
theorem projNormSq_congr {S S' : ℝ → Prop}
    (h : ∀ μ ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) g, (S μ ↔ S' μ)) :
    projNormSq H g S = projNormSq H g S' := by
  classical
  rw [projNormSq_eq, projNormSq_eq, Finset.filter_congr h]

/-- Splitting `LiuRoostaNewtonMR.projNormSq` along a second predicate $Q$. -/
theorem projNormSq_eq_add (H : E →L[ℝ] E) (g : E) (S Q : ℝ → Prop) :
    projNormSq H g S =
      projNormSq H g (fun μ => S μ ∧ Q μ) + projNormSq H g (fun μ => S μ ∧ ¬ Q μ) := by
  classical
  rw [projNormSq_eq, projNormSq_eq, projNormSq_eq,
    ← Finset.sum_filter_add_sum_filter_not _ Q, Finset.filter_filter, Finset.filter_filter]

/-- Moving the eigenvalues of $S \setminus P$ from the weight $\theta \le 1$ to the weight $1$
does not decrease the sum: if $P \subseteq S$, $S'$ is the complement of $S$ and $P'$ the
complement of $P$, then $\|\mathbf{U}_{S'}\mathbf{U}_{S'}^\top \mathbf{g}\|^2 +
\theta\|\mathbf{U}_S\mathbf{U}_S^\top \mathbf{g}\|^2 \le \|\mathbf{U}_{P'}\mathbf{U}_{P'}^\top
\mathbf{g}\|^2 + \theta\|\mathbf{U}_P\mathbf{U}_P^\top \mathbf{g}\|^2$. -/
theorem projNormSq_add_mul_le {S S' P P' : ℝ → Prop} (hS : ∀ μ, S' μ ↔ ¬ S μ)
    (hP : ∀ μ, P' μ ↔ ¬ P μ) (hPS : ∀ μ, P μ → S μ) {θ : ℝ} (hθ1 : θ ≤ 1) :
    projNormSq H g S' + θ * projNormSq H g S ≤ projNormSq H g P' + θ * projNormSq H g P := by
  classical
  simp only [projNormSq_eq, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hw := sq_nonneg ‖(Module.End.eigenspace (H : E →ₗ[ℝ] E) μ).starProjection g‖
  by_cases h1 : S μ <;> by_cases h2 : P μ
  · simp [hS, hP, h1, h2]
  · simp only [hS, hP, h1, h2, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    nlinarith
  · exact absurd (hPS μ h2) h1
  · simp [hS, hP, h1, h2]

/-! ### The residual and its projection -/

/-- Let `H : E →L[ℝ] E` be symmetric and let $\mathbf{s}_t$ be a minimal-residual iterate for
$\mathbf{H}\mathbf{s} = -\mathbf{g}$ from $0$ at step $t$, with residual
$\mathbf{r}_t = -\mathbf{g} - \mathbf{H}\mathbf{s}_t$. Then
$$\|\mathbf{r}_t\|^2 = \|\mathbf{U}\mathbf{U}^\top \mathbf{r}_t\|^2 + \|P_0 \mathbf{g}\|^2,$$
where the last term is `LiuRoostaNewtonMR.projNormSq H g (· = 0)`: the part of the residual in the
kernel of $\mathbf{H}$ is the part $-P_0\mathbf{g}$ of $-\mathbf{g}$. -/
theorem norm_residual_sq_eq (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ} {s : E}
    (hs : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 t s) :
    ‖-g - H s‖ ^ 2 =
      ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g (-g - H s)‖ ^ 2 + projNormSq H g (· = 0) := by
  classical
  obtain ⟨p, -, hp0, hr⟩ := Krylov.exists_residual_poly hs.mem
  simp only [map_zero, sub_zero, ContinuousLinearMap.coe_coe] at hr
  have hP : Krylov.relevantProjection (H : E →ₗ[ℝ] E) g =
      Krylov.relevantProjection (H : E →ₗ[ℝ] E) (-g) := by
    simp only [Krylov.relevantProjection, Krylov.relevantEigenvalues_neg]
  rw [hr, hP, Krylov.norm_aeval_apply_sq hH, Krylov.relevantProjection_aeval_apply hH,
    Krylov.norm_sum_smul_starProjection_sq hH,
    ← Finset.sum_filter_add_sum_filter_not _ (fun μ : ℝ => μ ≠ 0), ← sum_neg_eq_projNormSq]
  congr 1
  refine Finset.sum_congr (by simp) fun μ hμ => ?_
  simp only [Finset.mem_filter] at hμ
  rw [hμ.2, hp0, one_pow, one_mul]

/-- If the residual bound $\|\mathbf{r}_t\|^2 \le \|\mathbf{U}_{S'}\mathbf{U}_{S'}^\top
\mathbf{g}\|^2 + X$ holds for a set $S'$ that contains $0$, then
$\|\mathbf{U}\mathbf{U}^\top \mathbf{r}_t\|^2 \le \|\mathbf{U}_{S''}\mathbf{U}_{S''}^\top
\mathbf{g}\|^2 + X$ with $S'' = S' \setminus \{0\}$. -/
theorem norm_relevantProjection_residual_sq_le (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {t : ℕ} {s : E}
    (hs : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 t s) {S : ℝ → Prop} (hS0 : S 0)
    {X : ℝ} (h : ‖-g - H s‖ ^ 2 ≤ projNormSq H g S + X) :
    ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g (-g - H s)‖ ^ 2 ≤
      projNormSq H g (fun μ => μ ≠ 0 ∧ S μ) + X := by
  rw [norm_residual_sq_eq hH hs, projNormSq_eq_add H g S (· ≠ 0)] at h
  have h1 : projNormSq H g (fun μ => S μ ∧ ¬ μ ≠ 0) = projNormSq H g (· = 0) :=
    projNormSq_congr fun μ _ => by
      constructor
      · exact fun h => not_not.1 h.2
      · rintro rfl; exact ⟨hS0, not_not.2 rfl⟩
  have h2 : projNormSq H g (fun μ => S μ ∧ μ ≠ 0) = projNormSq H g (fun μ => μ ≠ 0 ∧ S μ) :=
    projNormSq_congr fun μ _ => and_comm
  linarith

/-! ### Lemma 4 and Corollary 1: convergence of the residual -/

variable (E) in
/-- **Lemma 4** of [liu2023newton] as printed. Let `H : E →L[ℝ] E` be symmetric and
$\mathbf{g} \in E$, let $\lambda_1 = \max \Psi(\mathbf{H}, \mathbf{g})$ and
$\lambda_\psi = \min \Psi(\mathbf{H}, \mathbf{g})$, let $\lambda_i, \lambda_j \in
\Psi(\mathbf{H}, \mathbf{g})$ with $\lambda_i > 0 > \lambda_j$ (that is $1 \le i \le \psi_+$ and
$\psi_+ + \psi_0 + 1 \le j \le \psi$), $\kappa_i^+ = \lambda_1/\lambda_i$, $\kappa_j^- =
\lambda_\psi/\lambda_j$ and $0 < \theta < 1$. If
$$t \ge \frac{\sqrt{\max\{\kappa_i^+, \kappa_j^-\}}}{4}\log\frac4\theta$$
and $\mathbf{s}_t$ is a minimal-residual iterate (5), then
$$\|\mathbf{r}_t\|^2 \le \|(\mathbf{I} - \mathbf{P}_{ij})\mathbf{g}\|^2 +
\theta\|\mathbf{P}_{ij}\mathbf{g}\|^2,$$
with $\mathbf{P}_{ij} = [\mathbf{U}_{i+}\ \mathbf{U}_{j-}][\mathbf{U}_{i+}\ \mathbf{U}_{j-}]^\top$
the projection onto the eigenspaces of the relevant eigenvalues $\mu \ge \lambda_i$ or
$\mu \le \lambda_j$.

This proposition is false (`LiuRoostaNewtonMR.lemma_4_counterexample`); the corrected statement
is `LiuRoostaNewtonMR.lemma_4`. Only the first display of the lemma is stated; the second one
("in particular") fails on the same example. -/
def lemma_4_printed : Prop :=
  ∀ (H : E →L[ℝ] E) (g : E), (H : E →ₗ[ℝ] E).IsSymmetric →
    ∀ lam₁ lamPsi lamI lamJ θ : ℝ, IsGreatest (definition_4 H g : Set ℝ) lam₁ →
      IsLeast (definition_4 H g : Set ℝ) lamPsi → lamI ∈ definition_4 H g → 0 < lamI →
      lamJ ∈ definition_4 H g → lamJ < 0 → 0 < θ → θ < 1 →
      ∀ t : ℕ, √(max (lam₁ / lamI) (lamPsi / lamJ)) / 4 * Real.log (4 / θ) ≤ t →
      ∀ s : E, Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 t s →
        ‖-g - H s‖ ^ 2 ≤ projNormSq H g (fun μ => lamJ < μ ∧ μ < lamI) +
          θ * projNormSq H g (fun μ => μ ≤ lamJ ∨ lamI ≤ μ)

/-- **Lemma 4** of [liu2023newton], corrected. Let `H : E →L[ℝ] E` be symmetric and
$\mathbf{g} \in E$, let $\lambda_1 = \max \Psi(\mathbf{H}, \mathbf{g})$ and
$\lambda_\psi = \min \Psi(\mathbf{H}, \mathbf{g})$, let $\lambda_i \in
\Psi(\mathbf{H}, \mathbf{g})$ with $\lambda_i > 0$, let $\lambda_j < 0$, let $0 < \theta < 1$ and
$$\kappa = \frac{\max\{\lambda_1, -\lambda_\psi\}}{\min\{\lambda_i, -\lambda_j\}}.$$
If $t \ge \frac{\kappa}{2}\log\frac4\theta + 1$ and $\mathbf{s}_t$ is a minimal-residual iterate
for $\mathbf{H}\mathbf{s} = -\mathbf{g}$ at step $t$ (5), then $\mathbf{r}_t = -\mathbf{g} -
\mathbf{H}\mathbf{s}_t$ satisfies
$$\|\mathbf{r}_t\|^2 \le \|(\mathbf{I} - \mathbf{P}_{ij})\mathbf{g}\|^2 +
\theta\|\mathbf{P}_{ij}\mathbf{g}\|^2, \qquad
\|\mathbf{U}\mathbf{U}^\top \mathbf{r}_t\|^2 \le \|(\mathbf{U}\mathbf{U}^\top -
\mathbf{P}_{ij})\mathbf{g}\|^2 + \theta\|\mathbf{P}_{ij}\mathbf{g}\|^2,$$
where $\mathbf{P}_{ij}$ projects onto the eigenspaces of the relevant eigenvalues $\mu$ with
$\mu \ge \lambda_i$ or $\mu \le \lambda_j$.

**Correction.** The source requires only $t \ge \frac{\sqrt{\max\{\kappa_i^+,
\kappa_j^-\}}}{4}\log\frac4\theta$ (`LiuRoostaNewtonMR.lemma_4_printed`), which is false
(`LiuRoostaNewtonMR.lemma_4_counterexample`): its proof bounds the positive and the negative part
of the spectrum with two different polynomials, while the residual polynomial is one polynomial.
With one polynomial for both signs the rate is governed by $\kappa$, not by its square root.

**Generalization.** The source takes $\lambda_j \in \Psi(\mathbf{H}, \mathbf{g})$; any
$\lambda_j < 0$ works.

The squared norms are `LiuRoostaNewtonMR.projNormSq`; $\|(\mathbf{I} -
\mathbf{P}_{ij})\mathbf{g}\|^2$ is its value at $(\lambda_j, \lambda_i)$, and $\|(\mathbf{U}
\mathbf{U}^\top - \mathbf{P}_{ij})\mathbf{g}\|^2$ its value at $(\lambda_j, \lambda_i) \setminus
\{0\}$. The proof specializes `Krylov.IsMinResidualIterate.norm_residual_sq_le_of_abs_le`. -/
theorem lemma_4 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {lam₁ lamPsi lamI lamJ θ : ℝ}
    (h₁ : IsGreatest (definition_4 H g : Set ℝ) lam₁)
    (hψ : IsLeast (definition_4 H g : Set ℝ) lamPsi) (hI : lamI ∈ definition_4 H g)
    (hI0 : 0 < lamI) (hJ0 : lamJ < 0) (hθ : 0 < θ) (hθ1 : θ < 1) {t : ℕ}
    (ht : max lam₁ (-lamPsi) / min lamI (-lamJ) / 2 * Real.log (4 / θ) + 1 ≤ t) {s : E}
    (hs : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 t s) :
    ‖-g - H s‖ ^ 2 ≤ projNormSq H g (fun μ => lamJ < μ ∧ μ < lamI) +
        θ * projNormSq H g (fun μ => μ ≤ lamJ ∨ lamI ≤ μ) ∧
      ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g (-g - H s)‖ ^ 2 ≤
        projNormSq H g (fun μ => μ ≠ 0 ∧ lamJ < μ ∧ μ < lamI) +
          θ * projNormSq H g (fun μ => μ ≤ lamJ ∨ lamI ≤ μ) := by
  classical
  have ha : 0 < min lamI (-lamJ) := lt_min hI0 (by linarith)
  have hac : min lamI (-lamJ) ≤ max lam₁ (-lamPsi) :=
    (min_le_left _ _).trans ((h₁.2 hI).trans (le_max_left _ _))
  have hc : ∀ μ ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) (-g),
      |μ| ≤ max lam₁ (-lamPsi) := fun μ hμ => by
    rw [Krylov.relevantEigenvalues_neg] at hμ
    have h1 := h₁.2 hμ
    have h2 := hψ.2 hμ
    exact abs_le.2 ⟨by linarith [le_max_right lam₁ (-lamPsi)], h1.trans (le_max_left _ _)⟩
  have hb := Krylov.IsMinResidualIterate.norm_residual_sq_le_of_abs_le hH ha hac hc hθ hθ1.le ht hs
  rw [sum_neg_eq_projNormSq, sum_neg_eq_projNormSq] at hb
  simp only [ContinuousLinearMap.coe_coe] at hb
  have h1 : ‖-g - H s‖ ^ 2 ≤ projNormSq H g (fun μ => lamJ < μ ∧ μ < lamI) +
      θ * projNormSq H g (fun μ => μ ≤ lamJ ∨ lamI ≤ μ) := by
    refine hb.trans (projNormSq_add_mul_le (fun μ => not_le.symm)
      (fun μ => by rw [not_or, not_le, not_le]) (fun μ hμ => ?_) hθ1.le)
    rcases hμ with hμ | hμ
    · exact le_abs.2 (Or.inr ((min_le_right _ _).trans (by linarith)))
    · exact le_abs.2 (Or.inl ((min_le_left _ _).trans hμ))
  exact ⟨h1, norm_relevantProjection_residual_sq_le hH hs ⟨hJ0, hI0⟩ h1⟩

variable (E) in
/-- **Corollary 1** of [liu2023newton] as printed. Let `H : E →L[ℝ] E` be symmetric and
$\mathbf{g} \in E$, let $\lambda_1 = \max \Psi(\mathbf{H}, \mathbf{g})$, let $\lambda_i \in
\Psi(\mathbf{H}, \mathbf{g})$ with $\lambda_i > 0$ (so $\psi_+ \ge 1$ and $1 \le i \le \psi_+$),
$\kappa_i^+ = \lambda_1/\lambda_i$ and $0 < \theta < 1$. If $t \ge
\frac{\sqrt{\kappa_i^+}}{4}\log\frac4\theta$ and $\mathbf{s}_t$ is a minimal-residual iterate (5),
then
$$\|\mathbf{r}_t\|^2 \le \|(\mathbf{I} - \mathbf{U}_{i+}\mathbf{U}_{i+}^\top)\mathbf{g}\|^2 +
\theta\|\mathbf{U}_{i+}\mathbf{U}_{i+}^\top\mathbf{g}\|^2.$$

This proposition is false (`LiuRoostaNewtonMR.corollary_1_counterexample`); the corrected
statement is `LiuRoostaNewtonMR.corollary_1`. Only the first display is stated; the second display
and the mirror statement for $\mathbf{U}_{j-}$ fail on the same example (for the mirror, with
$-\mathbf{H}$). -/
def corollary_1_printed : Prop :=
  ∀ (H : E →L[ℝ] E) (g : E), (H : E →ₗ[ℝ] E).IsSymmetric →
    ∀ lam₁ lamI θ : ℝ, IsGreatest (definition_4 H g : Set ℝ) lam₁ → lamI ∈ definition_4 H g →
      0 < lamI → 0 < θ → θ < 1 →
      ∀ t : ℕ, √(lam₁ / lamI) / 4 * Real.log (4 / θ) ≤ t →
      ∀ s : E, Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 t s →
        ‖-g - H s‖ ^ 2 ≤ projNormSq H g (· < lamI) + θ * projNormSq H g (lamI ≤ ·)

/-- **Corollary 1** of [liu2023newton], corrected. Let `H : E →L[ℝ] E` be symmetric and
$\mathbf{g} \in E$ with no negative $\mathbf{g}$-relevant eigenvalue ($\psi_- = 0$), let
$\lambda_1 = \max \Psi(\mathbf{H}, \mathbf{g})$, let $\lambda_i \in \Psi(\mathbf{H}, \mathbf{g})$
with $\lambda_i > 0$, $\kappa_i^+ = \lambda_1/\lambda_i$ and $0 < \theta < 1$. If
$t \ge \frac{\sqrt{\kappa_i^+}}{4}\log\frac4\theta$ and $\mathbf{s}_t$ is a minimal-residual
iterate for $\mathbf{H}\mathbf{s} = -\mathbf{g}$ at step $t$ (5), then
$$\|\mathbf{r}_t\|^2 \le \|(\mathbf{I} - \mathbf{U}_{i+}\mathbf{U}_{i+}^\top)\mathbf{g}\|^2 +
\theta\|\mathbf{U}_{i+}\mathbf{U}_{i+}^\top\mathbf{g}\|^2, \qquad
\|\mathbf{U}\mathbf{U}^\top\mathbf{r}_t\|^2 \le \|(\mathbf{U}\mathbf{U}^\top -
\mathbf{U}_{i+}\mathbf{U}_{i+}^\top)\mathbf{g}\|^2 +
\theta\|\mathbf{U}_{i+}\mathbf{U}_{i+}^\top\mathbf{g}\|^2.$$
The mirror statement, for $\psi_+ = 0$, is `LiuRoostaNewtonMR.corollary_1_neg`.

**Correction.** The source does not assume $\psi_- = 0$; without it the corollary is false
(`LiuRoostaNewtonMR.corollary_1_counterexample`): a negative relevant eigenvalue
$\lambda < 0$ forces large values $|p(\lambda)|$ of a residual polynomial $p$ that is small on
$[\lambda_i, \lambda_1]$.

$\|\mathbf{U}_{i+}\mathbf{U}_{i+}^\top \mathbf{g}\|^2$ is `LiuRoostaNewtonMR.projNormSq H g
(lamI ≤ ·)`. The proof specializes `Krylov.IsMinResidualIterate.norm_residual_sq_le_of_nonneg`. -/
theorem corollary_1 (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hnn : ∀ μ ∈ definition_4 H g, 0 ≤ μ) {lam₁ lamI θ : ℝ}
    (h₁ : IsGreatest (definition_4 H g : Set ℝ) lam₁) (hI : lamI ∈ definition_4 H g)
    (hI0 : 0 < lamI) (hθ : 0 < θ) (hθ1 : θ < 1) {t : ℕ}
    (ht : √(lam₁ / lamI) / 4 * Real.log (4 / θ) ≤ t) {s : E}
    (hs : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 t s) :
    ‖-g - H s‖ ^ 2 ≤ projNormSq H g (· < lamI) + θ * projNormSq H g (lamI ≤ ·) ∧
      ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g (-g - H s)‖ ^ 2 ≤
        projNormSq H g (fun μ => μ ≠ 0 ∧ μ < lamI) + θ * projNormSq H g (lamI ≤ ·) := by
  classical
  have hb := Krylov.IsMinResidualIterate.norm_residual_sq_le_of_nonneg hH hI0 (h₁.2 hI)
    (by rw [Krylov.relevantEigenvalues_neg]; exact hnn)
    (by rw [Krylov.relevantEigenvalues_neg]; exact h₁.2) hθ hθ1.le ht hs
  rw [sum_neg_eq_projNormSq, sum_neg_eq_projNormSq] at hb
  simp only [ContinuousLinearMap.coe_coe] at hb
  exact ⟨hb, norm_relevantProjection_residual_sq_le hH hs (S := (· < lamI)) hI0 hb⟩

omit [FiniteDimensional ℝ E] in
/-- For an operator $A$, $\mathcal{E}_\mu(-A) = \mathcal{E}_{-\mu}(A)$. -/
theorem eigenspace_neg_op (A : E →ₗ[ℝ] E) (μ : ℝ) :
    Module.End.eigenspace (-A) μ = Module.End.eigenspace A (-μ) := by
  ext x
  simp only [Module.End.mem_eigenspace_iff, LinearMap.neg_apply, neg_smul]
  exact neg_eq_iff_eq_neg

/-- For an operator $A$, $\Psi(-A, b) = -\Psi(A, b)$. -/
theorem relevantEigenvalues_neg_op (A : E →ₗ[ℝ] E) (b : E) :
    Krylov.relevantEigenvalues (-A) b =
      (Krylov.relevantEigenvalues A b).map (Equiv.neg ℝ).toEmbedding := by
  ext μ
  simp only [Finset.mem_map_equiv, Krylov.mem_relevantEigenvalues, eigenspace_neg_op]
  rfl

/-- **Corollary 1** of [liu2023newton], corrected, the mirror statement. Let `H : E →L[ℝ] E` be
symmetric and $\mathbf{g} \in E$ with no positive $\mathbf{g}$-relevant eigenvalue
($\psi_+ = 0$), let $\lambda_\psi = \min \Psi(\mathbf{H}, \mathbf{g})$, let $\lambda_j \in
\Psi(\mathbf{H}, \mathbf{g})$ with $\lambda_j < 0$, $\kappa_j^- = \lambda_\psi/\lambda_j$ and
$0 < \theta < 1$. If $t \ge \frac{\sqrt{\kappa_j^-}}{4}\log\frac4\theta$ and $\mathbf{s}_t$ is a
minimal-residual iterate (5), then
$$\|\mathbf{r}_t\|^2 \le \|(\mathbf{I} - \mathbf{U}_{j-}\mathbf{U}_{j-}^\top)\mathbf{g}\|^2 +
\theta\|\mathbf{U}_{j-}\mathbf{U}_{j-}^\top\mathbf{g}\|^2, \qquad
\|\mathbf{U}\mathbf{U}^\top\mathbf{r}_t\|^2 \le \|(\mathbf{U}\mathbf{U}^\top -
\mathbf{U}_{j-}\mathbf{U}_{j-}^\top)\mathbf{g}\|^2 +
\theta\|\mathbf{U}_{j-}\mathbf{U}_{j-}^\top\mathbf{g}\|^2.$$

**Correction.** The source states it under $\psi_- \ge 1$ only; it needs $\psi_+ = 0$, as
`LiuRoostaNewtonMR.corollary_1` needs $\psi_- = 0$. The proof applies
`Krylov.IsMinResidualIterate.norm_residual_sq_le_of_nonneg` to $-\mathbf{H}$ and $-\mathbf{s}_t$,
since $\Psi(-\mathbf{H}, \mathbf{g}) = -\Psi(\mathbf{H}, \mathbf{g})$. -/
theorem corollary_1_neg (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hnp : ∀ μ ∈ definition_4 H g, μ ≤ 0) {lamPsi lamJ θ : ℝ}
    (hψ : IsLeast (definition_4 H g : Set ℝ) lamPsi) (hJ : lamJ ∈ definition_4 H g)
    (hJ0 : lamJ < 0) (hθ : 0 < θ) (hθ1 : θ < 1) {t : ℕ}
    (ht : √(lamPsi / lamJ) / 4 * Real.log (4 / θ) ≤ t) {s : E}
    (hs : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 t s) :
    ‖-g - H s‖ ^ 2 ≤ projNormSq H g (lamJ < ·) + θ * projNormSq H g (· ≤ lamJ) ∧
      ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g (-g - H s)‖ ^ 2 ≤
        projNormSq H g (fun μ => μ ≠ 0 ∧ lamJ < μ) + θ * projNormSq H g (· ≤ lamJ) := by
  classical
  set A : E →ₗ[ℝ] E := -(H : E →ₗ[ℝ] E) with hAdef
  have hA : A.IsSymmetric := fun x y => by
    simp only [hAdef, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hH x y]
  have hx : Krylov.IsMinResidualIterate A (-g) 0 t (-s) := by
    refine ⟨?_, fun y hy => ?_⟩
    · have := Submodule.neg_mem _ hs.mem
      simpa [hAdef, Krylov.subspace_neg] using this
    · have := hs.min (-y) (by
        have := Submodule.neg_mem _ hy
        simpa [hAdef, Krylov.subspace_neg] using this)
      simpa [hAdef] using this
  have hΨ : ∀ μ, μ ∈ Krylov.relevantEigenvalues A (-g) ↔ -μ ∈ definition_4 H g := fun μ => by
    rw [hAdef, relevantEigenvalues_neg_op, Krylov.relevantEigenvalues_neg, Finset.mem_map_equiv]
    rfl
  have hb := Krylov.IsMinResidualIterate.norm_residual_sq_le_of_nonneg hA
    (a := -lamJ) (c := -lamPsi) (by linarith) (by linarith [hψ.2 hJ])
    (fun μ hμ => by linarith [hnp _ ((hΨ μ).1 hμ)])
    (fun μ hμ => by linarith [hψ.2 ((hΨ μ).1 hμ)]) hθ hθ1.le
    (by rwa [neg_div_neg_eq]) hx
  have hsum : ∀ S : ℝ → Prop, [DecidablePred S] →
      ∑ μ ∈ Krylov.relevantEigenvalues A (-g) with S μ,
        ‖(Module.End.eigenspace A μ).starProjection (-g)‖ ^ 2 =
          projNormSq H g (fun μ => S (-μ)) := by
    intro S _
    rw [projNormSq_eq, hAdef, relevantEigenvalues_neg_op, Finset.filter_map, Finset.sum_map,
      Krylov.relevantEigenvalues_neg]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp [eigenspace_neg_op]
  rw [hsum, hsum] at hb
  simp only [hAdef, LinearMap.neg_apply, map_neg, neg_neg, ContinuousLinearMap.coe_coe] at hb
  have e1 : projNormSq H g (fun μ => -μ < -lamJ) = projNormSq H g (lamJ < ·) :=
    projNormSq_congr fun μ _ => neg_lt_neg_iff
  have e2 : projNormSq H g (fun μ => -lamJ ≤ -μ) = projNormSq H g (· ≤ lamJ) :=
    projNormSq_congr fun μ _ => neg_le_neg_iff
  have h1 : ‖-g - H s‖ ^ 2 ≤ projNormSq H g (lamJ < ·) + θ * projNormSq H g (· ≤ lamJ) := by
    rwa [e1, e2] at hb
  exact ⟨h1, norm_relevantProjection_residual_sq_le hH hs (S := (lamJ < ·)) hJ0 h1⟩

/-! ### Lemma 5: the inexactness condition -/

/-- **Lemma 5** of [liu2023newton]. Let `H : E →L[ℝ] E` be symmetric, $\mathbf{g} \in E$, $L$ an
upper bound of $\|\mathbf{U}^\top\mathbf{H}\mathbf{U}\| = \|\mathbf{H}\mathbf{U}\mathbf{U}^\top\|$
and $\eta > 0$. Let $t \ge 1$ and let $\mathbf{s}_{t-1}$ be a minimal-residual iterate for
$\mathbf{H}\mathbf{s} = -\mathbf{g}$ at step $t - 1$, with residual $\mathbf{r}_{t-1}$. If
$$\|\mathbf{U}\mathbf{U}^\top\mathbf{r}_{t-1}\|^2 \le \frac{\eta^2}{L^2 + \eta^2}
\|\mathbf{U}\mathbf{U}^\top\mathbf{g}\|^2,$$
then the inexactness condition (6) holds: $\|\mathbf{H}\mathbf{r}_{t-1}\| \le
\eta\|\mathbf{H}\mathbf{s}_{t-1}\|$.

**Generalization.** The source takes $L = \|\mathbf{U}^\top\mathbf{H}\mathbf{U}\|$; any upper bound
works. The step $t - 1$ is written $m$ here, and $m$ is arbitrary.

$\mathbf{U}\mathbf{U}^\top$ is `Krylov.relevantProjection (H : E →ₗ[ℝ] E) g`. The proof
specializes `Krylov.norm_apply_residual_le_of_norm_relevantProjection_le` and
`Krylov.norm_comp_relevantProjection_le_iff`. -/
theorem lemma_5 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {m : ℕ} {s : E}
    (hs : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0 m s) {L η : ℝ}
    (hL : ‖H.comp (Krylov.relevantProjection (H : E →ₗ[ℝ] E) g)‖ ≤ L) (hη : 0 < η)
    (h : ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g (-g - H s)‖ ^ 2 ≤
      η ^ 2 / (L ^ 2 + η ^ 2) * ‖Krylov.relevantProjection (H : E →ₗ[ℝ] E) g g‖ ^ 2) :
    ‖H (-g - H s)‖ ≤ η * ‖H s‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hP : Krylov.relevantProjection (H : E →ₗ[ℝ] E) g =
      Krylov.relevantProjection (H : E →ₗ[ℝ] E) (-g) := by
    simp only [Krylov.relevantProjection, Krylov.relevantEigenvalues_neg]
  have hμ := (Krylov.norm_comp_relevantProjection_le_iff H hH g hL0).1 hL
  rw [← Krylov.relevantEigenvalues_neg] at hμ
  rw [hP] at h
  have := Krylov.norm_apply_residual_le_of_norm_relevantProjection_le hH hs hL0 hμ hη
    (by simpa only [map_neg, norm_neg, ContinuousLinearMap.coe_coe] using h)
  simpa only [ContinuousLinearMap.coe_coe] using this

/-! ### Operators with a prescribed spectral decomposition of $\mathbf{g}$ -/

section Spectral

variable {A : E →ₗ[ℝ] E}

/-- For symmetric $A$ and an eigenvector $v$ of eigenvalue $\nu$, $P_\mu v = v$ if $\mu = \nu$ and
$P_\mu v = 0$ otherwise. -/
theorem starProjection_eigenspace_of_mem (hA : A.IsSymmetric) {μ ν : ℝ} {v : E}
    (hv : v ∈ Module.End.eigenspace A ν) :
    (Module.End.eigenspace A μ).starProjection v = if μ = ν then v else 0 := by
  split_ifs with h
  · subst h; exact Submodule.starProjection_eq_self_iff.2 hv
  · refine (Submodule.starProjection_apply_eq_zero_iff _).2 fun w hw => ?_
    rw [Module.End.mem_eigenspace_iff] at hv hw
    have h1 := hA w v
    rw [hv, hw, inner_smul_left, inner_smul_right] at h1
    simp only [RCLike.conj_to_real] at h1
    have : (μ - ν) * ⟪w, v⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h)

/-- For symmetric $A$ and $b = \sum_{\nu \in s} v_\nu$ with $v_\nu \in \mathcal{E}_\nu(A)$:
$P_\mu b = v_\mu$ for $\mu \in s$ and $P_\mu b = 0$ otherwise. -/
theorem starProjection_eigenspace_sum (hA : A.IsSymmetric) {s : Finset ℝ} {v : ℝ → E}
    (hv : ∀ ν ∈ s, v ν ∈ Module.End.eigenspace A ν) (μ : ℝ) :
    (Module.End.eigenspace A μ).starProjection (∑ ν ∈ s, v ν) = if μ ∈ s then v μ else 0 := by
  rw [map_sum, Finset.sum_congr rfl fun ν hν => starProjection_eigenspace_of_mem hA (hv ν hν)]
  simp only [Finset.sum_ite_eq]

/-- For symmetric $A$ and $b = \sum_{\nu \in s} v_\nu$ with nonzero $v_\nu \in
\mathcal{E}_\nu(A)$: $\Psi(A, b) = s$. -/
theorem relevantEigenvalues_sum (hA : A.IsSymmetric) {s : Finset ℝ} {v : ℝ → E}
    (hv : ∀ ν ∈ s, v ν ∈ Module.End.eigenspace A ν) (hv0 : ∀ ν ∈ s, v ν ≠ 0) :
    Krylov.relevantEigenvalues A (∑ ν ∈ s, v ν) = s := by
  ext μ
  rw [Krylov.mem_relevantEigenvalues, starProjection_eigenspace_sum hA hv]
  split_ifs with h
  · simp [h, hv0 μ h]
  · simp [h]

/-- For symmetric $\mathbf{H}$ and $\mathbf{g} = \sum_{\nu \in s} v_\nu$ with nonzero
$v_\nu \in \mathcal{E}_\nu(\mathbf{H})$: `LiuRoostaNewtonMR.projNormSq H g S` is
$\sum_{\nu \in s,\ S \nu} \|v_\nu\|^2$. -/
theorem projNormSq_sum {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {s : Finset ℝ}
    {v : ℝ → E} (hv : ∀ ν ∈ s, v ν ∈ Module.End.eigenspace (H : E →ₗ[ℝ] E) ν)
    (hv0 : ∀ ν ∈ s, v ν ≠ 0) (S : ℝ → Prop) [DecidablePred S] :
    projNormSq H (∑ ν ∈ s, v ν) S = ∑ ν ∈ s, if S ν then ‖v ν‖ ^ 2 else 0 := by
  rw [projNormSq_eq, relevantEigenvalues_sum hH hv hv0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [starProjection_eigenspace_sum hH hv]
  simp [hν]

end Spectral

/-- The diagonal operator $\operatorname{diag}(d)$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def diagOp {n : ℕ} (d : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)

/-- $\operatorname{diag}(d)\,x = (d_i x_i)_i$. -/
theorem diagOp_apply {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagOp d x i = d i * x i := by
  simp [diagOp, Matrix.mulVec_diagonal]

/-- $\operatorname{diag}(d)$ is symmetric. -/
theorem diagOp_isSymmetric {n : ℕ} (d : Fin n → ℝ) :
    (diagOp d : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, diagOp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `diagOp ![1, -1]`. -/
noncomputable abbrev H₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  diagOp ![1, -1]

/-- The eigencomponents of $\mathbf{g} = (1, 1)$ for `LiuRoostaNewtonMR.H₂`. -/
noncomputable def v₂ (ν : ℝ) : EuclideanSpace ℝ (Fin 2) := if ν = 1 then !₂[1, 0] else !₂[0, 1]

/-- $(1, 0)$ and $(0, 1)$ are eigenvectors of $\operatorname{diag}(1, -1)$. -/
theorem v₂_mem : ∀ ν ∈ ({1, -1} : Finset ℝ),
    v₂ ν ∈ Module.End.eigenspace (H₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ν := by
  intro ν hν
  simp only [Finset.mem_insert, Finset.mem_singleton] at hν
  rw [Module.End.mem_eigenspace_iff]
  rcases hν with rfl | rfl <;> ext i <;> fin_cases i <;>
    simp [v₂, diagOp_apply, show (-1 : ℝ) ≠ 1 by norm_num]

/-- The eigencomponents of $(1, 1)$ for $\operatorname{diag}(1, -1)$ are nonzero. -/
theorem v₂_ne : ∀ ν ∈ ({1, -1} : Finset ℝ), v₂ ν ≠ 0 := by
  intro ν hν h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hν
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0 + x 1) h
  rcases hν with rfl | rfl <;> norm_num [v₂] at this

/-- $(1, 1) = (1, 0) + (0, 1)$. -/
theorem sum_v₂ : ∑ ν ∈ ({1, -1} : Finset ℝ), v₂ ν = !₂[1, 1] := by
  rw [Finset.sum_pair (by norm_num)]
  ext i; fin_cases i <;> simp [v₂, show (-1 : ℝ) ≠ 1 by norm_num]

/-- $\Psi(\operatorname{diag}(1, -1), (1, 1)) = \{1, -1\}$. -/
theorem relevantEigenvalues_H₂ :
    Krylov.relevantEigenvalues (H₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) !₂[1, 1] = {1, -1} := by
  rw [← sum_v₂, relevantEigenvalues_sum (diagOp_isSymmetric _) v₂_mem v₂_ne]

/-- The squared spectral projections of $(1, 1)$ for $\operatorname{diag}(1, -1)$. -/
theorem projNormSq_H₂ (S : ℝ → Prop) [DecidablePred S] :
    projNormSq H₂ !₂[1, 1] S = (if S 1 then 1 else 0) + if S (-1) then 1 else 0 := by
  rw [← sum_v₂, projNormSq_sum (diagOp_isSymmetric _) v₂_mem v₂_ne, Finset.sum_pair (by norm_num)]
  have h1 : ‖v₂ 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v₂]
  have h2 : ‖v₂ (-1)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [v₂]
  rw [h1, h2]

/-- $s = 0$ is a minimal-residual iterate at step $1$ for $\mathbf{H} = \operatorname{diag}(1, -1)$
and $\mathbf{g} = (1, 1)$, since $\mathbf{H}\mathbf{g} \perp \mathbf{g}$. -/
theorem isMinResidualIterate_H₂ :
    Krylov.IsMinResidualIterate (H₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) (-!₂[1, 1]) 0 1 0 := by
  refine ⟨by simp, fun y hy => ?_⟩
  simp only [map_zero, sub_zero, Krylov.subspace_one, Submodule.mem_span_singleton] at hy
  obtain ⟨a, rfl⟩ := hy
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, diagOp_apply]
  nlinarith [sq_nonneg a]

/-- $\|-(1, 1) - \operatorname{diag}(1, -1)\,0\|^2 = 2$. -/
theorem norm_sq_g₂ : ‖-!₂[(1 : ℝ), 1] - H₂ 0‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two]

/-- $\max \Psi(\operatorname{diag}(1, -1), (1, 1)) = 1$. -/
theorem isGreatest_H₂ : IsGreatest (definition_4 H₂ !₂[1, 1] : Set ℝ) 1 := by
  rw [definition_4, relevantEigenvalues_H₂]
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> norm_num

/-- $\min \Psi(\operatorname{diag}(1, -1), (1, 1)) = -1$. -/
theorem isLeast_H₂ : IsLeast (definition_4 H₂ !₂[1, 1] : Set ℝ) (-1) := by
  rw [definition_4, relevantEigenvalues_H₂]
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> norm_num

/-- $\log 8 \le 4$. -/
theorem log_eight_le_four : Real.log 8 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num), show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
  have := Real.add_one_le_exp 2
  nlinarith

/-- `LiuRoostaNewtonMR.lemma_4_printed` is false: for $\mathbf{H} = \operatorname{diag}(1, -1)$ and
$\mathbf{g} = (1, 1)$, $\lambda_1 = \lambda_i = 1$, $\lambda_\psi = \lambda_j = -1$, $\theta = 1/2$,
the printed bound allows $t = 1$, and $\mathbf{s}_1 = \mathbf{0}$ is a minimal-residual iterate
($\mathbf{H}\mathbf{g} \perp \mathbf{g}$), with $\|\mathbf{r}_1\|^2 = 2 > 0 + \frac12 \cdot 2$. -/
theorem lemma_4_counterexample : ¬ lemma_4_printed (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have := h H₂ !₂[1, 1] (diagOp_isSymmetric _) 1 (-1) 1 (-1) (1 / 2) isGreatest_H₂ isLeast_H₂
    (by rw [definition_4, relevantEigenvalues_H₂]; simp) one_pos
    (by rw [definition_4, relevantEigenvalues_H₂]; simp) (by norm_num) (by norm_num)
    (by norm_num) 1 (by norm_num; linarith [log_eight_le_four]) 0 isMinResidualIterate_H₂
  rw [norm_sq_g₂, projNormSq_H₂, projNormSq_H₂] at this
  norm_num at this

/-- `LiuRoostaNewtonMR.corollary_1_printed` is false: for $\mathbf{H} = \operatorname{diag}(1, -1)$
and $\mathbf{g} = (1, 1)$, $\lambda_1 = \lambda_i = 1$, $\theta = 1/2$, the printed bound allows
$t = 1$, and $\mathbf{s}_1 = \mathbf{0}$ is a minimal-residual iterate, with
$\|\mathbf{r}_1\|^2 = 2 > 1 + \frac12 \cdot 1$. -/
theorem corollary_1_counterexample : ¬ corollary_1_printed (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have := h H₂ !₂[1, 1] (diagOp_isSymmetric _) 1 1 (1 / 2) isGreatest_H₂
    (by rw [definition_4, relevantEigenvalues_H₂]; simp) one_pos (by norm_num) (by norm_num)
    1 (by norm_num; linarith [log_eight_le_four]) 0 isMinResidualIterate_H₂
  rw [norm_sq_g₂, projNormSq_H₂, projNormSq_H₂] at this
  norm_num at this

/-! ### Lemma 6 -/

variable (E) in
/-- **Lemma 6** of [liu2023newton] as printed. Let `H : E →L[ℝ] E` be symmetric and
$\mathbf{g} \in E$ with $\psi_+, \psi_- \ge 1$, let $\lambda_1 = \max \Psi(\mathbf{H}, \mathbf{g})$
and let $\zeta_t$ = `Lanczos.minRitz H g t` be the smallest eigenvalue of $\mathbf{T}_t$ for
$1 \le t \le \mathfrak g$. For every $\lambda_j \in \Psi(\mathbf{H}, \mathbf{g})$ with
$\lambda_j < 0$ (that is $\psi_+ + \psi_0 + 1 \le j \le \psi$),
$$\zeta_t - \lambda_j \le 4\left(\frac{1 - \nu_j}{\nu_j}\right)(\lambda_1 - \lambda_j)
\left(\frac{\sqrt{\kappa_j + 1} - 1}{\sqrt{\kappa_j + 1} + 1}\right)^{2(t-1)},$$
where $\kappa_j = \lambda_1/(-\lambda_j)$ (13) and $\nu_j = \|\mathbf{U}_{j-}\mathbf{U}_{j-}^\top
\mathbf{g}\|^2 / \|\mathbf{U}\mathbf{U}^\top\mathbf{g}\|^2$ (14).

This proposition is false (`LiuRoostaNewtonMR.lemma_6_counterexample`), and so is the iteration
count (15) derived from it. Corollary 2 holds nevertheless
(`LiuRoostaNewtonMR.corollary_2`). -/
def lemma_6_printed : Prop :=
  ∀ (H : E →L[ℝ] E) (g : E), (H : E →ₗ[ℝ] E).IsSymmetric →
    ∀ lam₁ lamJ : ℝ, IsGreatest (definition_4 H g : Set ℝ) lam₁ → 0 < lam₁ →
      lamJ ∈ definition_4 H g → lamJ < 0 →
      ∀ t : ℕ, 1 ≤ t → t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g →
        Lanczos.minRitz H g t - lamJ ≤
          4 * ((1 - projNormSq H g (· ≤ lamJ) / projNormSq H g (· ≠ 0)) /
              (projNormSq H g (· ≤ lamJ) / projNormSq H g (· ≠ 0))) * (lam₁ - lamJ) *
            ((√(lam₁ / -lamJ + 1) - 1) / (√(lam₁ / -lamJ + 1) + 1)) ^ (2 * (t - 1))

/-- `diagOp ![1, -1, -2]`. -/
noncomputable abbrev H₃ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  diagOp ![1, -1, -2]

/-- The eigencomponents of $\mathbf{g} = (1, 1, 1)$ for `LiuRoostaNewtonMR.H₃`. -/
noncomputable def v₃ (ν : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if ν = 1 then !₂[1, 0, 0] else if ν = -1 then !₂[0, 1, 0] else !₂[0, 0, 1]

/-- The standard basis vectors are eigenvectors of $\operatorname{diag}(1, -1, -2)$. -/
theorem v₃_mem : ∀ ν ∈ ({1, -1, -2} : Finset ℝ),
    v₃ ν ∈ Module.End.eigenspace (H₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) ν := by
  intro ν hν
  simp only [Finset.mem_insert, Finset.mem_singleton] at hν
  rw [Module.End.mem_eigenspace_iff]
  rcases hν with rfl | rfl | rfl <;> ext i <;> fin_cases i <;> norm_num [v₃, diagOp_apply]

/-- The eigencomponents of $(1, 1, 1)$ for $\operatorname{diag}(1, -1, -2)$ are nonzero. -/
theorem v₃_ne : ∀ ν ∈ ({1, -1, -2} : Finset ℝ), v₃ ν ≠ 0 := by
  intro ν hν h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hν
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0 + x 1 + x 2) h
  rcases hν with rfl | rfl | rfl <;> norm_num [v₃] at this

/-- $(1, 1, 1)$ is the sum of the standard basis vectors. -/
theorem sum_v₃ : ∑ ν ∈ ({1, -1, -2} : Finset ℝ), v₃ ν = !₂[1, 1, 1] := by
  rw [Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num)]
  ext i; fin_cases i <;> norm_num [v₃]

/-- $\Psi(\operatorname{diag}(1, -1, -2), (1, 1, 1)) = \{1, -1, -2\}$. -/
theorem relevantEigenvalues_H₃ :
    Krylov.relevantEigenvalues (H₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) !₂[1, 1, 1] =
      {1, -1, -2} := by
  rw [← sum_v₃, relevantEigenvalues_sum (diagOp_isSymmetric _) v₃_mem v₃_ne]

/-- The squared spectral projections of $(1, 1, 1)$ for $\operatorname{diag}(1, -1, -2)$. -/
theorem projNormSq_H₃ (S : ℝ → Prop) [DecidablePred S] :
    projNormSq H₃ !₂[1, 1, 1] S =
      (if S 1 then 1 else 0) + ((if S (-1) then 1 else 0) + if S (-2) then 1 else 0) := by
  rw [← sum_v₃, projNormSq_sum (diagOp_isSymmetric _) v₃_mem v₃_ne,
    Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num)]
  have h1 : ‖v₃ 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [v₃, Fin.sum_univ_three]
  have h2 : ‖v₃ (-1)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [v₃, Fin.sum_univ_three]
  have h3 : ‖v₃ (-2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [v₃, Fin.sum_univ_three]
  rw [h1, h2, h3]

/-- $\zeta_2 \ge -17/10$ for $\mathbf{H} = \operatorname{diag}(1, -1, -2)$ and
$\mathbf{g} = (1, 1, 1)$ (in fact $\zeta_2 = (-3 - \sqrt{79})/7 \approx -1.698$). -/
theorem minRitz_H₃ : -17 / 10 ≤ Lanczos.minRitz H₃ !₂[1, 1, 1] 2 := by
  have hg : (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    norm_num at this
  refine (Lanczos.le_minRitz_iff hg two_pos).2 fun z hz => ?_
  have hK : Krylov.subspace (H₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) !₂[1, 1, 1] 2 =
      Krylov.subspace (H₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) !₂[1, 1, 1] 1 ⊔
        (Krylov.subspace (H₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) !₂[1, 1, 1] 1).map
          (H₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) :=
    Krylov.subspace_succ_eq_sup_map _ _ one_pos
  rw [hK, Krylov.subspace_one, Submodule.mem_sup] at hz
  obtain ⟨y, hy, w, hw, rfl⟩ := hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hw
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hu
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, ContinuousLinearMap.coe_coe, PiLp.add_apply,
    PiLp.smul_apply, diagOp_apply, map_add, map_smul]
  norm_num
  nlinarith [sq_nonneg (31 * a + 26 * b), sq_nonneg b]

/-- `LiuRoostaNewtonMR.lemma_6_printed` is false: for
$\mathbf{H} = \operatorname{diag}(1, -1, -2)$, $\mathbf{g} = (1, 1, 1)$, $\lambda_j = -2$ and
$t = 2$, $\kappa_j = 1/2$, $\nu_j = 1/3$, and the bound is $24\rho_j^2 < 0.3$ with
$\rho_j = (\sqrt{3/2} - 1)/(\sqrt{3/2} + 1)$, while
$\zeta_2 - \lambda_j \ge -1.7 + 2 = 0.3$. -/
theorem lemma_6_counterexample : ¬ lemma_6_printed (EuclideanSpace ℝ (Fin 3)) := by
  intro h
  have hΨ : definition_4 H₃ !₂[1, 1, 1] = {1, -1, -2} := relevantEigenvalues_H₃
  have hgr : Krylov.grade (H₃ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) !₂[1, 1, 1] = 3 := by
    rw [Krylov.grade_eq_card_relevantEigenvalues (diagOp_isSymmetric _), relevantEigenvalues_H₃,
      Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  have := h H₃ !₂[1, 1, 1] (diagOp_isSymmetric _) 1 (-2)
    ⟨by rw [hΨ]; simp, fun x hx => by
      rw [hΨ] at hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num⟩
    one_pos (by rw [hΨ]; simp) (by norm_num) 2 (by norm_num) (by rw [hgr]; norm_num)
  rw [projNormSq_H₃, projNormSq_H₃] at this
  norm_num at this
  rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)] at this
  have hq : √(3 / 2 : ℝ) < 5 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hq1 : 1 ≤ √(3 / 2 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
  have hρ : (√(3 / 2 : ℝ) - 1) / (√(3 / 2) + 1) < 1 / 9 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hρ0 : 0 ≤ (√(3 / 2 : ℝ) - 1) / (√(3 / 2) + 1) := div_nonneg (by linarith) (by linarith)
  have hm := minRitz_H₃
  nlinarith [mul_lt_mul'' hρ hρ hρ0 hρ0]

/-! ### Algorithm 1 and the displays (5), (8) -/

/-- **Algorithm 1** of [liu2023newton] (MINRES$(\mathbf{H}, \mathbf{g}, \eta)$). Let
`H : E →L[ℝ] E`, $\mathbf{g} \in E$ and $\eta \ge 0$. MINRES runs on $\min_{\mathbf{s}}
\|\mathbf{H}\mathbf{s} + \mathbf{g}\|$; at the first iteration $t \ge 1$ at which the NPC condition
(7) holds, $\mathbf{r}_{t-1} \ne 0$ and $\langle \mathbf{r}_{t-1}, \mathbf{H}\mathbf{r}_{t-1}\rangle
\le 0$, it returns $(\mathrm{NPC}, \mathbf{r}_{t-1})$, and otherwise, at the first iteration at
which the inexactness condition (6) $\|\mathbf{H}\mathbf{r}_{t-1}\| \le
\eta\|\mathbf{H}\mathbf{s}_{t-1}\|$ holds, it returns $(\mathrm{SOL}, \mathbf{s}_{t-1})$. The
number of iterations $t$ is `LiuRoostaNewtonMR.algorithm_1_iterations`
(`LiuRoostaNewtonMR.algorithm_1_spec`).

**Reading.** The algorithm is formalized by its specification: $\mathbf{s}_{t-1}$ is the
minimum-norm minimal-residual iterate `NewtonMR.iterate H g (t - 1)`, $\mathbf{r}_{t-1}$ is
`NewtonMR.residual H g (t - 1)`, and the NPC test includes $\mathbf{r}_{t-1} \ne \mathbf{0}$. When
$\mathbf{g} \in \operatorname{Range}(\mathbf{H})$ the printed loop reads an undefined Lanczos
vector at the grade; the solver stops there with SOL. For $\mathbf{g} = \mathbf{0}$ the printed
loop is undefined from the start ($\mathbf{v}_1 = \mathbf{0}/0$); the solver returns
$(\mathrm{SOL}, \mathbf{0})$ after one iteration (`LiuRoostaNewtonMR.algorithm_1_zero`). The
Lanczos and Givens form of the tests is in `NumlibSurface.Papers.LiuRoostaNewtonMR.AppendixA`.

This is `NewtonMR.subsolve H g η`. -/
noncomputable abbrev algorithm_1 (H : E →L[ℝ] E) (g : E) (η : ℝ) : NewtonMR.DType × E :=
  NewtonMR.subsolve H g η

/-- The number $t$ of iterations of Algorithm 1 of [liu2023newton]: the first iteration $t \ge 1$
at which (7) or (6) holds, `NewtonMR.stopIndex H g η + 1`. -/
noncomputable def algorithm_1_iterations (H : E →L[ℝ] E) (g : E) (η : ℝ) : ℕ :=
  NewtonMR.stopIndex H g η + 1

/-- The paper's iterations $1 \le t \le n$ are the indices $m = t - 1 < n$. -/
theorem exists_iteration_iff (P : ℕ → Prop) (n : ℕ) :
    (∃ t, 1 ≤ t ∧ t ≤ n ∧ P (t - 1)) ↔ ∃ m < n, P m :=
  ⟨fun ⟨t, h1, h2, h⟩ => ⟨t - 1, by omega, h⟩,
    fun ⟨m, hm, h⟩ => ⟨m + 1, by omega, by omega, by simpa using h⟩⟩

/-- The output of Algorithm 1 of [liu2023newton]. Let `H : E →L[ℝ] E` be symmetric,
$\mathbf{g} \in E$ and $\eta \ge 0$, and let $t$ = `LiuRoostaNewtonMR.algorithm_1_iterations H g η`.
Then $t \ge 1$, neither test holds at the iterations $1 \le t' < t$, one of them holds at $t$,
and Algorithm 1 returns $(\mathrm{NPC}, \mathbf{r}_{t-1})$ if (7) holds at $t$ and
$(\mathrm{SOL}, \mathbf{s}_{t-1})$ otherwise. -/
theorem algorithm_1_spec (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {η : ℝ} (hη : 0 ≤ η) :
    1 ≤ algorithm_1_iterations H g η ∧
      (∀ t', 1 ≤ t' → t' < algorithm_1_iterations H g η →
        ¬ NewtonMR.IsNPCAt H g (t' - 1) ∧ ¬ NewtonMR.IsSOLAt H g η (t' - 1)) ∧
      (NewtonMR.IsNPCAt H g (algorithm_1_iterations H g η - 1) ∨
        NewtonMR.IsSOLAt H g η (algorithm_1_iterations H g η - 1)) ∧
      (NewtonMR.IsNPCAt H g (algorithm_1_iterations H g η - 1) →
        algorithm_1 H g η = (.npc, NewtonMR.residual H g (algorithm_1_iterations H g η - 1))) ∧
      (¬ NewtonMR.IsNPCAt H g (algorithm_1_iterations H g η - 1) →
        algorithm_1 H g η = (.sol, NewtonMR.iterate H g (algorithm_1_iterations H g η - 1))) := by
  simp only [algorithm_1_iterations, Nat.add_sub_cancel]
  refine ⟨by omega, fun t' h1 h2 => (NewtonMR.stopIndex_le_grade hH hη).2 _ (by omega),
    NewtonMR.isNPCAt_or_isSOLAt_stopIndex hH hη, NewtonMR.subsolve_of_isNPCAt,
    NewtonMR.subsolve_of_not_isNPCAt⟩

omit [FiniteDimensional ℝ E] in
/-- Algorithm 1 of [liu2023newton] at $\mathbf{g} = \mathbf{0}$. Let `H : E →L[ℝ] E` and
$\eta \in \mathbb{R}$. With $\mathbf{g} = \mathbf{0}$ the inexactness condition (6) holds at the
first iteration, since $\mathbf{r}_0 = \mathbf{s}_0 = \mathbf{0}$, so Algorithm 1 returns
$(\mathrm{SOL}, \mathbf{0})$ after one iteration. The source does not treat this case: its first
Lanczos vector $\mathbf{v}_1 = \mathbf{r}_0/\|\mathbf{r}_0\|$ is undefined. -/
theorem algorithm_1_zero (H : E →L[ℝ] E) (η : ℝ) :
    algorithm_1 H 0 η = (.sol, 0) ∧ algorithm_1_iterations H 0 η = 1 := by
  have hS : NewtonMR.IsSOLAt H 0 η 0 := by simp [NewtonMR.IsSOLAt]
  have h0 : NewtonMR.stopIndex H 0 η = 0 :=
    Nat.le_zero.1 (NewtonMR.stopIndex_le_of_isNPCAt_or_isSOLAt (Or.inr hS))
  have hN : ¬ NewtonMR.IsNPCAt H 0 0 := fun h => h.1 (by simp)
  refine ⟨?_, by rw [algorithm_1_iterations, h0]⟩
  rw [algorithm_1, NewtonMR.subsolve_of_not_isNPCAt (by rwa [h0]), h0, NewtonMR.iterate_zero]

/-- $\mathbf{r}_{\mathfrak g} = \mathbf{0}$ if and only if $0 \notin \Psi(\mathbf{H},
\mathbf{g})$. -/
theorem residual_grade_eq_zero_iff (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g) = 0 ↔ 0 ∉ definition_4 H g := by
  have hx : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0
      (Krylov.grade (H : E →ₗ[ℝ] E) (-g))
      (NewtonMR.iterate H g (Krylov.grade (H : E →ₗ[ℝ] E) g)) := by
    rw [NewtonMR.grade_neg_eq]; exact NewtonMR.isMinResidualIterate_iterate
  have := hx.residual_grade_eq_zero_iff hH
  rwa [Krylov.relevantEigenvalues_neg] at this

/-- If $0 \in \Psi(\mathbf{H}, \mathbf{g})$, then $\mathfrak g \ge 1$, the NPC condition (7)
holds at the last iteration $t = \mathfrak g$, and $\mathbf{r}_{\mathfrak g - 1} =
\mathbf{r}_{\mathfrak g}$ is a direction of zero curvature. -/
theorem isNPCAt_pred_grade (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (h0 : 0 ∈ definition_4 H g) :
    1 ≤ Krylov.grade (H : E →ₗ[ℝ] E) g ∧
      NewtonMR.IsNPCAt H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) ∧
      NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) =
        NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g) ∧
      ⟪H (NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1)),
        NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1)⟫ = 0 := by
  have hx : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0
      (Krylov.grade (H : E →ₗ[ℝ] E) (-g))
      (NewtonMR.iterate H g (Krylov.grade (H : E →ₗ[ℝ] E) g)) := by
    rw [NewtonMR.grade_neg_eq]; exact NewtonMR.isMinResidualIterate_iterate
  have hx' : Krylov.IsMinResidualIterate (H : E →ₗ[ℝ] E) (-g) 0
      (Krylov.grade (H : E →ₗ[ℝ] E) (-g) - 1)
      (NewtonMR.iterate H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1)) := by
    rw [NewtonMR.grade_neg_eq]; exact NewtonMR.isMinResidualIterate_iterate
  have h0' : 0 ∈ Krylov.relevantEigenvalues (H : E →ₗ[ℝ] E) (-g) := by
    rwa [Krylov.relevantEigenvalues_neg]
  obtain ⟨heq, hne, hz⟩ := hx.residual_pred_grade_eq hH h0' hx'
  simp only [ContinuousLinearMap.coe_coe, ← NewtonMR.residual_def] at heq hne hz
  have hg1 : 1 ≤ Krylov.grade (H : E →ₗ[ℝ] E) g := by
    rw [Krylov.grade_eq_card_relevantEigenvalues hH]
    exact Finset.card_pos.2 ⟨0, h0⟩
  exact ⟨hg1, ⟨heq ▸ hne, hz.le⟩, heq, hz⟩

/-- The bound on the iterations of Algorithm 1 of [liu2023newton]. Let `H : E →L[ℝ] E` be
symmetric, $\mathbf{g} \in E$ and $\eta \ge 0$. Algorithm 1 stops after $t \le \mathfrak g + 1$
iterations, and after $t \le \mathfrak g$ iterations when it returns an NPC direction. -/
theorem algorithm_1_le_grade (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {η : ℝ} (hη : 0 ≤ η) :
    algorithm_1_iterations H g η ≤ Krylov.grade (H : E →ₗ[ℝ] E) g + 1 ∧
      ((algorithm_1 H g η).1 = .npc →
        algorithm_1_iterations H g η ≤ Krylov.grade (H : E →ₗ[ℝ] E) g) := by
  have hle := (NewtonMR.stopIndex_le_grade (g := g) hH hη).1
  refine ⟨by unfold algorithm_1_iterations; omega, fun hnpc => ?_⟩
  have hN : NewtonMR.IsNPCAt H g (NewtonMR.stopIndex H g η) := by
    by_contra h
    rw [algorithm_1, NewtonMR.subsolve_of_not_isNPCAt h] at hnpc
    simp at hnpc
  unfold algorithm_1_iterations
  by_contra hlt
  have heq : NewtonMR.stopIndex H g η = Krylov.grade (H : E →ₗ[ℝ] E) g := by omega
  rw [heq] at hN
  have h0 : 0 ∈ definition_4 H g := by
    by_contra h0
    exact hN.1 ((residual_grade_eq_zero_iff hH).2 h0)
  obtain ⟨hg1, hN', -⟩ := isNPCAt_pred_grade hH h0
  have := NewtonMR.stopIndex_le_of_isNPCAt_or_isSOLAt (η := η) (Or.inl hN')
  omega

omit [FiniteDimensional ℝ E] in
/-- `‖H s + g‖ = ‖-g - H s‖`. -/
theorem norm_apply_add_eq (H : E →L[ℝ] E) (g s : E) : ‖H s + g‖ = ‖-g - H s‖ := by
  rw [← norm_neg]; congr 1; abel

/-- **Equation (5)** of [liu2023newton], with (4). Let `H : E →L[ℝ] E` be symmetric,
$\mathbf{g} \in E$ and $t \in \mathbb{N}$. The MINRES iterate $\mathbf{s}_t$ =
`NewtonMR.iterate H g t` lies in $\mathcal{K}_t(\mathbf{H}, \mathbf{g})$ and minimizes
$\|\mathbf{H}\mathbf{s} + \mathbf{g}\|$ over $\mathcal{K}_t(\mathbf{H}, \mathbf{g})$; for $t <
\mathfrak g$ it is the only minimizer; and
$$\langle \mathbf{s}_t, \mathbf{H}\mathbf{g}\rangle = -\|\mathbf{H}\mathbf{s}_t\|^2.$$

**Generalization.** The source states the inequality $\langle \mathbf{s}_t,
\mathbf{H}\mathbf{g}\rangle \le -\|\mathbf{H}\mathbf{s}_t\|^2/2$ of §2.1; the equality stated
here implies it.

For $t \ge \mathfrak g$ the minimizers may form an affine space, and `NewtonMR.iterate H g t` is
the one of minimum norm. -/
theorem equation_5 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (t : ℕ) :
    NewtonMR.iterate H g t ∈ Krylov.subspace (H : E →ₗ[ℝ] E) g t ∧
      (∀ s ∈ Krylov.subspace (H : E →ₗ[ℝ] E) g t, ‖H (NewtonMR.iterate H g t) + g‖ ≤ ‖H s + g‖) ∧
      (t < Krylov.grade (H : E →ₗ[ℝ] E) g → ∀ s ∈ Krylov.subspace (H : E →ₗ[ℝ] E) g t,
        (∀ s' ∈ Krylov.subspace (H : E →ₗ[ℝ] E) g t, ‖H s + g‖ ≤ ‖H s' + g‖) →
          s = NewtonMR.iterate H g t) ∧
      ⟪NewtonMR.iterate H g t, H g⟫ = -‖H (NewtonMR.iterate H g t)‖ ^ 2 := by
  have hK : Krylov.subspace (H : E →ₗ[ℝ] E) (-g - (H : E →ₗ[ℝ] E) 0) t =
      Krylov.subspace (H : E →ₗ[ℝ] E) g t := by
    rw [map_zero, sub_zero, NewtonMR.subspace_neg_eq]
  refine ⟨NewtonMR.iterate_mem_subspace, fun s hs => ?_, fun ht s hs hmin => ?_, ?_⟩
  · rw [norm_apply_add_eq, norm_apply_add_eq]
    exact NewtonMR.isMinResidualIterate_iterate.min s (by rw [sub_zero, hK]; exact hs)
  · refine NewtonMR.eq_iterate_of_lt_grade ht ⟨by rw [sub_zero, hK]; exact hs, fun y hy => ?_⟩
    rw [sub_zero, hK] at hy
    have := hmin y hy
    rw [norm_apply_add_eq, norm_apply_add_eq] at this
    exact this
  · have h := hH (NewtonMR.iterate H g t) g
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [← h]
    exact NewtonMR.inner_apply_iterate_eq_neg_norm_sq

variable (E) in
/-- **Equation (8)** of [liu2023newton] as printed. Let `H : E →L[ℝ] E` be symmetric,
$\mathbf{g} \ne \mathbf{0}$ and $\eta \ge 0$. The direction $\mathbf{d}$ returned by Algorithm 1
satisfies
$$\langle \mathbf{d}, \mathbf{g}\rangle < 0 \quad\text{and}\quad \langle \mathbf{d},
\mathbf{H}\mathbf{g}\rangle \le 0.$$

This proposition is false (`LiuRoostaNewtonMR.equation_8_counterexample`); the corrected
statement is `LiuRoostaNewtonMR.equation_8`. -/
def equation_8_printed : Prop :=
  ∀ (H : E →L[ℝ] E) (g : E) (η : ℝ), (H : E →ₗ[ℝ] E).IsSymmetric → g ≠ 0 → 0 ≤ η →
    ⟪(algorithm_1 H g η).2, g⟫ < 0 ∧ ⟪(algorithm_1 H g η).2, H g⟫ ≤ 0

/-- `LiuRoostaNewtonMR.equation_8_printed` is false: for $\mathbf{H} = -\mathbf{I}$ on
$\mathbb{R}$ and $\mathbf{g} \ne \mathbf{0}$, Algorithm 1 returns the NPC direction
$\mathbf{d} = \mathbf{r}_0 = -\mathbf{g}$ at the first iteration, and $\langle \mathbf{d},
\mathbf{H}\mathbf{g}\rangle = \|\mathbf{g}\|^2 > 0$. The proof specializes
`NewtonMR.exists_subsolve_npc_inner_apply_pos`. -/
theorem equation_8_counterexample : ¬ equation_8_printed ℝ := by
  intro h
  obtain ⟨H, g, d, hH, hg, hd, hpos⟩ := NewtonMR.exists_subsolve_npc_inner_apply_pos (E := ℝ) 0
  have := (h H g 0 hH hg le_rfl).2
  rw [algorithm_1, hd] at this
  exact absurd this (not_le.2 hpos)

/-- **Equation (8)** of [liu2023newton], corrected, with Remark 2. Let `H : E →L[ℝ] E` be
symmetric, $\mathbf{g} \ne \mathbf{0}$ and $\eta \ge 0$, and let $(\mathrm{D_{type}}, \mathbf{d})$
be the output of Algorithm 1 after $t$ iterations. Then $\langle \mathbf{d}, \mathbf{g}\rangle <
0$, and:
* for $\mathrm{D_{type}} = \mathrm{SOL}$: $\langle \mathbf{d}, \mathbf{H}\mathbf{g}\rangle =
  -\|\mathbf{H}\mathbf{d}\|^2 \le 0$, $\langle \mathbf{d}, \mathbf{g}\rangle \le -\langle
  \mathbf{d}, \mathbf{H}\mathbf{d}\rangle$ and $\langle \mathbf{d}, \mathbf{H}\mathbf{d}\rangle
  > 0$;
* for $\mathrm{D_{type}} = \mathrm{NPC}$: $\langle \mathbf{d}, \mathbf{g}\rangle =
  -\|\mathbf{d}\|^2$, $\langle \mathbf{d}, \mathbf{H}\mathbf{d}\rangle \le 0$, $\langle
  \mathbf{d}, \mathbf{H}\mathbf{g}\rangle = 0$ if $t \ge 2$, and $\mathbf{d} = -\mathbf{g}$ if
  $t = 1$.

**Correction.** The source claims $\langle \mathbf{d}, \mathbf{H}\mathbf{g}\rangle \le 0$ for
every output (`LiuRoostaNewtonMR.equation_8_printed`); this fails for an NPC direction found at
the first iteration, $\mathbf{d} = -\mathbf{g}$ with $\langle \mathbf{d},
\mathbf{H}\mathbf{g}\rangle = -\langle \mathbf{g}, \mathbf{H}\mathbf{g}\rangle \ge 0$
(`LiuRoostaNewtonMR.equation_8_counterexample`).

The proof specializes `NewtonMR.subsolve_sol_spec` and `NewtonMR.subsolve_npc_spec`. -/
theorem equation_8 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) {η : ℝ} (hη : 0 ≤ η) :
    ⟪(algorithm_1 H g η).2, g⟫ < 0 ∧
      ((algorithm_1 H g η).1 = .sol →
        ⟪(algorithm_1 H g η).2, H g⟫ = -‖H (algorithm_1 H g η).2‖ ^ 2 ∧
        ⟪(algorithm_1 H g η).2, g⟫ ≤ -⟪(algorithm_1 H g η).2, H (algorithm_1 H g η).2⟫ ∧
        0 < ⟪(algorithm_1 H g η).2, H (algorithm_1 H g η).2⟫) ∧
      ((algorithm_1 H g η).1 = .npc →
        ⟪(algorithm_1 H g η).2, g⟫ = -‖(algorithm_1 H g η).2‖ ^ 2 ∧
        ⟪(algorithm_1 H g η).2, H (algorithm_1 H g η).2⟫ ≤ 0 ∧
        (2 ≤ algorithm_1_iterations H g η → ⟪(algorithm_1 H g η).2, H g⟫ = 0) ∧
        (algorithm_1_iterations H g η = 1 → (algorithm_1 H g η).2 = -g)) := by
  rcases NewtonMR.subsolve_eq_sol_or_npc (H := H) (g := g) (η := η) with h | h
  · obtain ⟨-, -, hmem, hd0, -, hpd1, hl13, hdg, hHg, -⟩ := NewtonMR.subsolve_sol_spec hH hg hη h
    have hcurv := hpd1 _ (Krylov.subspace_mono _ _ (Nat.le_succ _) hmem) hd0
    simp only [ContinuousLinearMap.coe_coe] at hcurv
    have hs := hH (NewtonMR.iterate H g (NewtonMR.stopIndex H g η))
      (NewtonMR.iterate H g (NewtonMR.stopIndex H g η))
    simp only [ContinuousLinearMap.coe_coe] at hs
    rw [algorithm_1, h]
    refine ⟨hdg, fun _ => ⟨hHg, by linarith, by linarith⟩, fun h' => by simp at h'⟩
  · obtain ⟨-, hd0, hcurv, hdg, hdglt, h1, h0, -⟩ := NewtonMR.subsolve_npc_spec hH h
    have hs := hH (NewtonMR.residual H g (NewtonMR.stopIndex H g η))
      (NewtonMR.residual H g (NewtonMR.stopIndex H g η))
    simp only [ContinuousLinearMap.coe_coe] at hs hcurv
    rw [algorithm_1, h]
    refine ⟨hdglt, fun h' => by simp at h', fun _ => ⟨hdg, by linarith, fun ht => ?_,
      fun ht => ?_⟩⟩
    · exact h1 (by unfold algorithm_1_iterations at ht; omega)
    · exact h0 (by unfold algorithm_1_iterations at ht; omega)

/-! ### Lemma 2, Theorems 1 and 2 -/

section Curvature

variable {A : E →ₗ[ℝ] E}

/-- For symmetric $A$: $\langle A x, x\rangle = \sum_{\mu \in \Psi(A, x)} \mu\|P_\mu x\|^2$. -/
theorem inner_apply_self_eq_sum (hA : A.IsSymmetric) (x : E) :
    ⟪A x, x⟫ = ∑ μ ∈ Krylov.relevantEigenvalues A x,
      μ * ‖(Module.End.eigenspace A μ).starProjection x‖ ^ 2 := by
  have h := Krylov.inner_apply_aeval_apply hA 1 x
  simpa using h

omit [FiniteDimensional ℝ E] in
/-- For an eigenvector $v$ of eigenvalue $\mu$: $\langle A v, v\rangle = \mu\|v\|^2$. -/
theorem inner_apply_self_of_mem_eigenspace {μ : ℝ} {v : E}
    (hv : v ∈ Module.End.eigenspace A μ) : ⟪A v, v⟫ = μ * ‖v‖ ^ 2 := by
  rw [Module.End.mem_eigenspace_iff.1 hv, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- For symmetric $A$ all of whose eigenvalues are $b$-relevant: $A \succ 0$ if and only if every
$b$-relevant eigenvalue is positive. -/
theorem forall_inner_pos_iff (hA : A.IsSymmetric) {b : E}
    (hall : ∀ μ, Module.End.HasEigenvalue A μ → μ ∈ Krylov.relevantEigenvalues A b) :
    (∀ x, x ≠ 0 → 0 < ⟪A x, x⟫) ↔ ∀ μ ∈ Krylov.relevantEigenvalues A b, 0 < μ := by
  constructor
  · intro h μ hμ
    have hv := Submodule.starProjection_apply_mem (Module.End.eigenspace A μ) b
    have := h _ (Krylov.mem_relevantEigenvalues.1 hμ)
    rw [inner_apply_self_of_mem_eigenspace hv] at this
    have hp := Krylov.norm_sq_pos_of_mem hμ
    by_contra hμ0
    nlinarith
  · intro h x hx
    rw [inner_apply_self_eq_sum hA]
    have hne : (Krylov.relevantEigenvalues A x).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have := Krylov.sum_starProjection_eigenspace_eq hA x
      rw [he, Finset.sum_empty] at this
      exact hx this.symm
    exact Finset.sum_pos (fun μ hμ => mul_pos
      (h μ (hall μ (Krylov.mem_relevantEigenvalues_iff.1 hμ).1)) (Krylov.norm_sq_pos_of_mem hμ)) hne

/-- For symmetric $A$ all of whose eigenvalues are $b$-relevant: $A \succeq 0$ if and only if every
$b$-relevant eigenvalue is nonnegative. -/
theorem forall_inner_nonneg_iff (hA : A.IsSymmetric) {b : E}
    (hall : ∀ μ, Module.End.HasEigenvalue A μ → μ ∈ Krylov.relevantEigenvalues A b) :
    (∀ x, 0 ≤ ⟪A x, x⟫) ↔ ∀ μ ∈ Krylov.relevantEigenvalues A b, 0 ≤ μ := by
  constructor
  · intro h μ hμ
    have hv := Submodule.starProjection_apply_mem (Module.End.eigenspace A μ) b
    have := h ((Module.End.eigenspace A μ).starProjection b)
    rw [inner_apply_self_of_mem_eigenspace hv] at this
    have hp := Krylov.norm_sq_pos_of_mem hμ
    by_contra hμ0
    nlinarith
  · intro h x
    rw [inner_apply_self_eq_sum hA]
    exact Finset.sum_nonneg fun μ hμ => mul_nonneg
      (h μ (hall μ (Krylov.mem_relevantEigenvalues_iff.1 hμ).1)) (sq_nonneg _)

/-- For symmetric $A \succeq 0$: $\langle A x, x\rangle = 0$ implies $A x = 0$. -/
theorem apply_eq_zero_of_inner_eq_zero (hA : A.IsSymmetric) (hpsd : ∀ y, 0 ≤ ⟪A y, y⟫) {x : E}
    (h : ⟪A x, x⟫ = 0) : A x = 0 := by
  rw [← Krylov.relevantEigenvalues_subset_zero_iff hA]
  have hnn : ∀ μ ∈ Krylov.relevantEigenvalues A x, 0 ≤ μ := fun μ hμ => by
    have hv := Submodule.starProjection_apply_mem (Module.End.eigenspace A μ) x
    have := hpsd ((Module.End.eigenspace A μ).starProjection x)
    rw [inner_apply_self_of_mem_eigenspace hv] at this
    have hp := Krylov.norm_sq_pos_of_mem hμ
    by_contra hμ0
    nlinarith
  rw [inner_apply_self_eq_sum hA,
    Finset.sum_eq_zero_iff_of_nonneg fun μ hμ => mul_nonneg (hnn μ hμ) (sq_nonneg _)] at h
  intro μ hμ
  rcases mul_eq_zero.1 (h μ hμ) with h0 | h0
  · exact Finset.mem_singleton.2 h0
  · exact absurd h0 (Krylov.norm_sq_pos_of_mem hμ).ne'

end Curvature

/-- If $\mathbf{H} \succeq 0$ on $\mathcal{K}_m(\mathbf{H}, \mathbf{g})$, $m + 1 \le \mathfrak g$,
$\mathbf{r}_m \notin \mathcal{K}_m(\mathbf{H}, \mathbf{g})$ and $\langle \mathbf{H}\mathbf{r}_m,
\mathbf{r}_m\rangle \ge 0$, then $\mathbf{H} \succeq 0$ on $\mathcal{K}_{m+1}(\mathbf{H},
\mathbf{g}) = \mathcal{K}_m(\mathbf{H}, \mathbf{g}) \oplus \operatorname{span}\{\mathbf{r}_m\}$,
since $\mathbf{r}_m \perp \mathbf{H}\mathcal{K}_m(\mathbf{H}, \mathbf{g})$. -/
theorem isCopositiveOn_succ_of_residual (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {m : ℕ}
    (hm : m + 1 ≤ Krylov.grade (H : E →ₗ[ℝ] E) g)
    (hpd : (H : E →ₗ[ℝ] E).IsCopositiveOn (Krylov.subspace (H : E →ₗ[ℝ] E) g m))
    (hr : NewtonMR.residual H g m ∉ Krylov.subspace (H : E →ₗ[ℝ] E) g m)
    (hr0 : 0 ≤ ⟪H (NewtonMR.residual H g m), NewtonMR.residual H g m⟫) :
    (H : E →ₗ[ℝ] E).IsCopositiveOn (Krylov.subspace (H : E →ₗ[ℝ] E) g (m + 1)) := by
  set r := NewtonMR.residual H g m with hrdef
  set K := Krylov.subspace (H : E →ₗ[ℝ] E) g m
  have hlt : K < K ⊔ ℝ ∙ r := lt_of_le_of_ne le_sup_left fun h =>
    hr (by rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self r))
  have hsup : K ⊔ ℝ ∙ r = Krylov.subspace (H : E →ₗ[ℝ] E) g (m + 1) := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le (Krylov.subspace_mono _ _ (Nat.le_succ m))
      ((Submodule.span_singleton_le_iff_mem _ _).2 NewtonMR.residual_mem_subspace_succ)) ?_
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rw [Krylov.finrank_subspace, min_eq_left (by omega)] at this ⊢
    omega
  intro z hz
  rw [SetLike.mem_coe, ← hsup, Submodule.mem_sup] at hz
  obtain ⟨y, hy, w, hw, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have horth : ⟪H y, r⟫ = 0 := by
    have h :=
      (NewtonMR.isMinResidualIterate_iterate (H := H) (g := g) (m := m)).residual_mem_orthogonal
    refine Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem ?_) h
    simpa [NewtonMR.subspace_neg_eq] using hy
  have horth' : ⟪r, H y⟫ = 0 := by rw [real_inner_comm]; exact horth
  have hsym := hH r y
  have hy0 := hpd y hy
  simp only [ContinuousLinearMap.coe_coe] at hsym hy0 ⊢
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hsym, horth', horth]
  nlinarith [mul_nonneg (sq_nonneg c) hr0]

/-- **Lemma 2** of [liu2023newton]. Let `H : E →L[ℝ] E` be symmetric and $\mathbf{g} \in E$ with
grade $\mathfrak g$, and let $\mathbf{T}_{\mathfrak g}$ be the compression of $\mathbf{H}$ to
$\mathcal{K}_{\mathfrak g}(\mathbf{H}, \mathbf{g})$.
1. If $\mathbf{g} \in \operatorname{Range}(\mathbf{H})$ ($\psi_0 = 0$), then
   $\mathbf{T}_{\mathfrak g}$ is nonsingular and $\mathbf{r}_{\mathfrak g} = \mathbf{0}$; if
   moreover the NPC condition (7) holds for no $1 \le t \le \mathfrak g$, then
   $\mathbf{T}_{\mathfrak g} \succ 0$.
2. If $\mathbf{g} \notin \operatorname{Range}(\mathbf{H})$ ($\psi_0 = 1$), then
   $\mathbf{T}_{\mathfrak g}$ is singular; if moreover (7) holds for no $1 \le t < \mathfrak g$,
   then it holds at $t = \mathfrak g$, $\mathbf{T}_{\mathfrak g} \succeq 0$, and
   $\mathbf{r}_{\mathfrak g - 1} = \mathbf{r}_{\mathfrak g}$ is a direction of zero curvature.

$\mathbf{T}_{\mathfrak g} \succ 0$ is `LinearMap.IsStrictlyCopositiveOn` and
$\mathbf{T}_{\mathfrak g} \succeq 0$ is `LinearMap.IsCopositiveOn` on $\mathcal{K}_{\mathfrak
g}(\mathbf{H}, \mathbf{g})$. In item 2 the source's hypothesis "(7) is first detected only at the
very last iteration" is split: (7) at $t = \mathfrak g$ is part of the conclusion. The proof
specializes `Krylov.hasEigenvalue_compression_grade_iff`,
`Krylov.IsMinResidualIterate.residual_grade_eq_zero_iff`,
`Krylov.IsMinResidualIterate.residual_pred_grade_eq` and
`NewtonMR.isStrictlyCopositiveOn_of_forall_not_isNPCAt`. -/
theorem lemma_2 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    (g ∈ LinearMap.range (H : E →ₗ[ℝ] E) →
      ¬ Module.End.HasEigenvalue (compression (H : E →ₗ[ℝ] E)
          (Krylov.subspace (H : E →ₗ[ℝ] E) g (Krylov.grade (H : E →ₗ[ℝ] E) g))) 0 ∧
        NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g) = 0 ∧
        ((∀ t, 1 ≤ t → t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g → ¬ NewtonMR.IsNPCAt H g (t - 1)) →
          (H : E →ₗ[ℝ] E).IsStrictlyCopositiveOn
            (Krylov.subspace (H : E →ₗ[ℝ] E) g (Krylov.grade (H : E →ₗ[ℝ] E) g)))) ∧
    (g ∉ LinearMap.range (H : E →ₗ[ℝ] E) →
      Module.End.HasEigenvalue (compression (H : E →ₗ[ℝ] E)
          (Krylov.subspace (H : E →ₗ[ℝ] E) g (Krylov.grade (H : E →ₗ[ℝ] E) g))) 0 ∧
        ((∀ t, 1 ≤ t → t < Krylov.grade (H : E →ₗ[ℝ] E) g → ¬ NewtonMR.IsNPCAt H g (t - 1)) →
          NewtonMR.IsNPCAt H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) ∧
          (H : E →ₗ[ℝ] E).IsCopositiveOn
            (Krylov.subspace (H : E →ₗ[ℝ] E) g (Krylov.grade (H : E →ₗ[ℝ] E) g)) ∧
          NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) =
            NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g) ∧
          ⟪H (NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1)),
            NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1)⟫ = 0)) := by
  refine ⟨fun hR => ?_, fun hR => ?_⟩
  · have h0 : 0 ∉ definition_4 H g := by
      rw [definition_4, Krylov.zero_mem_relevantEigenvalues_iff hH, not_not]; exact hR
    refine ⟨by rw [Krylov.hasEigenvalue_compression_grade_iff hH]; exact h0,
      (residual_grade_eq_zero_iff hH).2 h0, fun h => ?_⟩
    exact NewtonMR.isStrictlyCopositiveOn_of_forall_not_isNPCAt hH fun i hi => by
      simpa using h (i + 1) (by omega) (by omega)
  · have h0 : 0 ∈ definition_4 H g := by
      rw [definition_4, Krylov.zero_mem_relevantEigenvalues_iff hH]; exact hR
    refine ⟨by rw [Krylov.hasEigenvalue_compression_grade_iff hH]; exact h0, fun h => ?_⟩
    obtain ⟨hg1, hN, heq, hz⟩ := isNPCAt_pred_grade hH h0
    have hpd := NewtonMR.isStrictlyCopositiveOn_of_forall_not_isNPCAt
      (m := Krylov.grade (H : E →ₗ[ℝ] E) g - 1) hH fun i hi => by
        simpa using h (i + 1) (by omega) (by omega)
    have hr : NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) ∉
        Krylov.subspace (H : E →ₗ[ℝ] E) g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) := fun hr => by
      have := hpd _ hr hN.1
      simp only [ContinuousLinearMap.coe_coe] at this
      linarith
    have hcop := isCopositiveOn_succ_of_residual hH (by omega) hpd.isCopositiveOn hr hz.ge
    rw [Nat.sub_add_cancel hg1] at hcop
    exact ⟨hN, hcop, heq, hz⟩

/-- **Theorem 1** of [liu2023newton], first sentence. Let `H : E →L[ℝ] E` be symmetric and
$\mathbf{g} \in E$. The NPC condition (7) holds at some iteration $1 \le t \le \mathfrak g$ if and
only if $\psi_- + \psi_0 \ge 1$.

The proof specializes `NewtonMR.exists_isNPCAt_iff`. -/
theorem theorem_1 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    (∃ t, 1 ≤ t ∧ t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g ∧ NewtonMR.IsNPCAt H g (t - 1)) ↔
      1 ≤ psiNeg H g + psiZero H g := by
  rw [exists_iteration_iff, NewtonMR.exists_isNPCAt_iff hH,
    show (1 ≤ psiNeg H g + psiZero H g) ↔ (0 < psiNeg H g ∨ 0 < psiZero H g) by omega,
    psiNeg, psiZero, Finset.card_pos, Finset.card_pos, Finset.filter_nonempty_iff,
    Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨μ, hμ, h⟩
    rcases h.lt_or_eq with h | h
    · exact Or.inl ⟨μ, hμ, h⟩
    · exact Or.inr ⟨μ, hμ, h⟩
  · rintro (⟨μ, hμ, h⟩ | ⟨μ, hμ, h⟩)
    · exact ⟨μ, hμ, h.le⟩
    · exact ⟨μ, hμ, h.le⟩

/-- $\psi_- \ge 1$ if and only if some $\mathbf{g}$-relevant eigenvalue is negative. -/
theorem one_le_psiNeg_iff : 1 ≤ psiNeg H g ↔ ∃ μ ∈ definition_4 H g, μ < 0 := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, psiNeg, Finset.card_pos,
    Finset.filter_nonempty_iff]

variable (E) in
/-- **Theorem 1** of [liu2023newton], second sentence as printed. Let `H : E →L[ℝ] E` be symmetric
and $\mathbf{g} \ne \mathbf{0}$. The NPC condition (7) holds with strict inequality,
$\langle \mathbf{r}_{t-1}, \mathbf{H}\mathbf{r}_{t-1}\rangle < 0$, at some iteration $1 \le t \le
\mathfrak g$ if and only if $\psi_- \ge 1$.

This proposition is false (`LiuRoostaNewtonMR.theorem_1_2_counterexample`); the corrected
statement is `LiuRoostaNewtonMR.theorem_1_2`. -/
def theorem_1_2_printed : Prop :=
  ∀ (H : E →L[ℝ] E) (g : E), (H : E →ₗ[ℝ] E).IsSymmetric → g ≠ 0 →
    ((∃ t, 1 ≤ t ∧ t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g ∧
        ⟪H (NewtonMR.residual H g (t - 1)), NewtonMR.residual H g (t - 1)⟫ < 0) ↔
      1 ≤ psiNeg H g)

/-- `LiuRoostaNewtonMR.theorem_1_2_printed` is false: for
$\mathbf{H} = \operatorname{diag}(1, -1)$ and $\mathbf{g} = (1, 1)$, $\psi_- = 1$ and
$\mathfrak g = 2$, but $\mathbf{H}\mathbf{g} \perp
\mathbf{g}$ gives $\mathbf{s}_1 = \mathbf{0}$, so $\mathbf{r}_0 = \mathbf{r}_1 = -\mathbf{g}$ and
$\langle \mathbf{r}_t, \mathbf{H}\mathbf{r}_t\rangle = 0$ for $t = 0, 1$. -/
theorem theorem_1_2_counterexample : ¬ theorem_1_2_printed (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have hg : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    norm_num at this
  have hgr : Krylov.grade (H₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) !₂[1, 1] = 2 := by
    rw [Krylov.grade_eq_card_relevantEigenvalues (diagOp_isSymmetric _), relevantEigenvalues_H₂,
      Finset.card_pair (by norm_num)]
  have hneg : 1 ≤ psiNeg H₂ !₂[1, 1] := one_le_psiNeg_iff.2
    ⟨-1, by rw [definition_4, relevantEigenvalues_H₂]; simp, by norm_num⟩
  obtain ⟨t, ht1, ht2, hlt⟩ := (h H₂ !₂[1, 1] (diagOp_isSymmetric _) hg).2 hneg
  rw [hgr] at ht2
  have hr : NewtonMR.residual H₂ !₂[1, 1] (t - 1) = -!₂[1, 1] := by
    rcases (show t - 1 = 0 ∨ t - 1 = 1 by omega) with h0 | h0 <;> rw [h0]
    · exact NewtonMR.residual_zero
    · rw [NewtonMR.residual_def, ← NewtonMR.eq_iterate_of_lt_grade (by rw [hgr]; norm_num)
        isMinResidualIterate_H₂, map_zero, sub_zero]
  rw [hr] at hlt
  simp [PiLp.inner_apply, Fin.sum_univ_two, diagOp_apply] at hlt

/-- **Theorem 1** of [liu2023newton], second sentence, corrected. Let `H : E →L[ℝ] E` be
symmetric and $\mathbf{g} \in E$. If the NPC condition (7) holds with strict inequality at some
iteration $1 \le t \le \mathfrak g$, then $\psi_- \ge 1$; and $\psi_- \ge 1$ holds if and only if
$\mathbf{T}_{\mathfrak g} \not\succeq 0$, that is $\langle \mathbf{H}\mathbf{z}, \mathbf{z}\rangle
< 0$ for some $\mathbf{z} \in \mathcal{K}_{\mathfrak g}(\mathbf{H}, \mathbf{g})$.

**Correction.** The source claims that $\psi_- \ge 1$ implies the strict inequality in (7) at some
iteration (`LiuRoostaNewtonMR.theorem_1_2_printed`), which is false
(`LiuRoostaNewtonMR.theorem_1_2_counterexample`): the negative curvature in
$\mathcal{K}_{\mathfrak g}$ need not be seen by any residual.

The proof specializes `Krylov.isCopositiveOn_fullSubspace_iff`. -/
theorem theorem_1_2 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    ((∃ t, 1 ≤ t ∧ t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g ∧
        ⟪H (NewtonMR.residual H g (t - 1)), NewtonMR.residual H g (t - 1)⟫ < 0) →
      1 ≤ psiNeg H g) ∧
    (1 ≤ psiNeg H g ↔ ∃ z ∈ Krylov.subspace (H : E →ₗ[ℝ] E) g (Krylov.grade (H : E →ₗ[ℝ] E) g),
      ⟪H z, z⟫ < 0) := by
  have key : (1 ≤ psiNeg H g ↔
      ∃ z ∈ Krylov.subspace (H : E →ₗ[ℝ] E) g (Krylov.grade (H : E →ₗ[ℝ] E) g), ⟪H z, z⟫ < 0) := by
    rw [one_le_psiNeg_iff]
    have := (Krylov.isCopositiveOn_fullSubspace_iff hH g).not
    simp only [LinearMap.IsCopositiveOn, not_forall, not_le, ContinuousLinearMap.coe_coe,
      SetLike.mem_coe, exists_prop] at this
    rw [this]
  refine ⟨fun ⟨t, _, _, ht⟩ => key.2 ⟨_, NewtonMR.residual_mem_subspace_grade, ht⟩, key⟩

/-- **Theorem 2** of [liu2023newton], item 1. Let `H : E →L[ℝ] E` be symmetric and
$\mathbf{g} \in E$ such that every eigenvalue of $\mathbf{H}$ is $\mathbf{g}$-relevant
($\Psi(\mathbf{H}, \mathbf{g}) = \Theta(\mathbf{H})$). Then $\mathbf{H} \succ 0$ if and only if the
NPC condition (7) holds at no iteration $1 \le t \le \mathfrak g$.

The proof specializes `NewtonMR.exists_isNPCAt_iff`. -/
theorem theorem_2 (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hall : ∀ μ, Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) μ → μ ∈ definition_4 H g) :
    (∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) ↔
      ∀ t, 1 ≤ t → t ≤ Krylov.grade (H : E →ₗ[ℝ] E) g → ¬ NewtonMR.IsNPCAt H g (t - 1) := by
  have h1 := forall_inner_pos_iff hH hall
  simp only [ContinuousLinearMap.coe_coe] at h1
  rw [h1]
  have h2 := (exists_iteration_iff (NewtonMR.IsNPCAt H g) _).trans (NewtonMR.exists_isNPCAt_iff hH)
  constructor
  · intro h t ht1 ht2 hN
    obtain ⟨μ, hμ, hle⟩ := h2.1 ⟨t, ht1, ht2, hN⟩
    exact absurd (h μ hμ) (not_lt.2 hle)
  · intro h μ hμ
    by_contra hle
    obtain ⟨t, ht1, ht2, hN⟩ := h2.2 ⟨μ, hμ, not_lt.1 hle⟩
    exact h t ht1 ht2 hN

variable (E) in
/-- **Theorem 2** of [liu2023newton], item 2 as printed. Let `H : E →L[ℝ] E` be symmetric and
$\mathbf{g} \ne \mathbf{0}$ such that every eigenvalue of $\mathbf{H}$ is $\mathbf{g}$-relevant.
Then $\mathbf{H} \succeq 0$ if and only if the NPC condition (7) is first detected at the last
iteration $t = \mathfrak g$ and $\langle \mathbf{r}_{\mathfrak g - 1},
\mathbf{H}\mathbf{r}_{\mathfrak g - 1}\rangle = 0$.

This proposition is false (`LiuRoostaNewtonMR.theorem_2_2_counterexample`); the corrected
statement is `LiuRoostaNewtonMR.theorem_2_2`. -/
def theorem_2_2_printed : Prop :=
  ∀ (H : E →L[ℝ] E) (g : E), (H : E →ₗ[ℝ] E).IsSymmetric → g ≠ 0 →
    (∀ μ, Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) μ → μ ∈ definition_4 H g) →
    ((∀ x, 0 ≤ ⟪H x, x⟫) ↔
      (∀ t, 1 ≤ t → t < Krylov.grade (H : E →ₗ[ℝ] E) g → ¬ NewtonMR.IsNPCAt H g (t - 1)) ∧
        NewtonMR.IsNPCAt H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) ∧
        ⟪H (NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1)),
          NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1)⟫ = 0)

/-- `LiuRoostaNewtonMR.theorem_2_2_printed` is false: for $\mathbf{H} = 1$ on $\mathbb{R}$ and
$\mathbf{g} = 1$, the only eigenvalue is relevant and $\mathbf{H} \succeq 0$, but every nonzero
residual has positive curvature, so (7) never holds. -/
theorem theorem_2_2_counterexample : ¬ theorem_2_2_printed ℝ := by
  intro h
  have hall : ∀ μ, Module.End.HasEigenvalue
      ((ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) μ →
      μ ∈ definition_4 (ContinuousLinearMap.id ℝ ℝ) 1 := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have h1 := Module.End.mem_eigenspace_iff.1 hv.1
    simp only [ContinuousLinearMap.coe_id, LinearMap.id_apply, smul_eq_mul] at h1
    have hμ1 : μ = 1 := by
      have h2 : (μ - 1) * v = 0 := by linear_combination -h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hv.2)
    subst hμ1
    rw [definition_4, Krylov.mem_relevantEigenvalues,
      Submodule.starProjection_eq_self_iff.2 (by simp)]
    norm_num
  have := ((h (ContinuousLinearMap.id ℝ ℝ) 1 (fun x y => rfl) one_ne_zero hall).1
    fun x => real_inner_self_nonneg).2.1
  obtain ⟨h0, hle⟩ := this
  simp only [ContinuousLinearMap.coe_id', id_eq] at hle
  rw [real_inner_self_eq_norm_sq] at hle
  exact h0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hle (sq_nonneg _))))

/-- **Theorem 2** of [liu2023newton], item 2, corrected. Let `H : E →L[ℝ] E` be symmetric and
$\mathbf{g} \ne \mathbf{0}$ such that every eigenvalue of $\mathbf{H}$ is $\mathbf{g}$-relevant.
Then $\mathbf{H} \succeq 0$ and $\mathbf{H}$ is singular if and only if the NPC condition (7) is
first detected at the last iteration $t = \mathfrak g$ and $\langle \mathbf{r}_{\mathfrak g - 1},
\mathbf{H}\mathbf{r}_{\mathfrak g - 1}\rangle = 0$.

**Correction.** The source omits "singular" (`LiuRoostaNewtonMR.theorem_2_2_printed`); a positive
definite $\mathbf{H}$ is never detected (item 1), so the printed item is false
(`LiuRoostaNewtonMR.theorem_2_2_counterexample`).

The proof follows the proof of `LiuRoostaNewtonMR.lemma_2` and uses
`Krylov.injOn_subspace_of_lt_grade`. -/
theorem theorem_2_2 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0)
    (hall : ∀ μ, Module.End.HasEigenvalue (H : E →ₗ[ℝ] E) μ → μ ∈ definition_4 H g) :
    ((∀ x, 0 ≤ ⟪H x, x⟫) ∧ ¬ Function.Injective H) ↔
      (∀ t, 1 ≤ t → t < Krylov.grade (H : E →ₗ[ℝ] E) g → ¬ NewtonMR.IsNPCAt H g (t - 1)) ∧
        NewtonMR.IsNPCAt H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) ∧
        ⟪H (NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1)),
          NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1)⟫ = 0 := by
  have hnn := forall_inner_nonneg_iff hH hall
  simp only [ContinuousLinearMap.coe_coe] at hnn
  constructor
  · rintro ⟨hpsd, hinj⟩
    have h0 : 0 ∈ definition_4 H g := by
      refine hall 0 ?_
      obtain ⟨x, y, hxy, hne⟩ : ∃ x y, H x = H y ∧ x ≠ y := by
        simpa [Function.Injective] using hinj
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := x - y) ⟨?_, sub_ne_zero.2 hne⟩
      rw [Module.End.mem_eigenspace_iff]
      simp [hxy]
    obtain ⟨hg1, hN, -, hz⟩ := isNPCAt_pred_grade hH h0
    refine ⟨fun t ht1 ht hNt => hNt.1 ?_, hN, hz⟩
    have hz' : ⟪H (NewtonMR.residual H g (t - 1)), NewtonMR.residual H g (t - 1)⟫ = 0 :=
      le_antisymm hNt.2 (hpsd _)
    have hpsd' : ∀ y, 0 ≤ ⟪(H : E →ₗ[ℝ] E) y, y⟫ := fun y => by simpa using hpsd y
    have hH0 := apply_eq_zero_of_inner_eq_zero hH hpsd' (x := NewtonMR.residual H g (t - 1))
      (by simpa using hz')
    have hmem : NewtonMR.residual H g (t - 1) ∈
        Krylov.subspace (H : E →ₗ[ℝ] E) g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) :=
      Krylov.subspace_mono _ _ (by omega) NewtonMR.residual_mem_subspace_succ
    exact Krylov.injOn_subspace_of_lt_grade (by omega) hmem
      (Submodule.zero_mem _) (by rw [hH0, map_zero])
  · rintro ⟨hfirst, hN, hz⟩
    have hgr := Krylov.grade_pos_of_ne_zero (H : E →ₗ[ℝ] E) g hg
    have hpd := NewtonMR.isStrictlyCopositiveOn_of_forall_not_isNPCAt
      (m := Krylov.grade (H : E →ₗ[ℝ] E) g - 1) hH fun i hi => by
        simpa using hfirst (i + 1) (by omega) (by omega)
    have hr : NewtonMR.residual H g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) ∉
        Krylov.subspace (H : E →ₗ[ℝ] E) g (Krylov.grade (H : E →ₗ[ℝ] E) g - 1) := fun hr => by
      have := hpd _ hr hN.1
      simp only [ContinuousLinearMap.coe_coe] at this
      linarith
    have hcop := isCopositiveOn_succ_of_residual hH (by omega) hpd.isCopositiveOn hr hz.ge
    rw [Nat.sub_add_cancel hgr] at hcop
    have hall0 := (Krylov.isCopositiveOn_fullSubspace_iff hH g).1 hcop
    have h0 : 0 ∈ definition_4 H g := by
      by_contra h0
      have hpos := (Krylov.isStrictlyCopositiveOn_fullSubspace_iff hH g).2 fun μ hμ =>
        lt_of_le_of_ne (hall0 μ hμ) fun h => h0 (by rw [h]; exact hμ)
      have := hpos _ NewtonMR.residual_mem_subspace_grade hN.1
      simp only [ContinuousLinearMap.coe_coe] at this
      linarith
    refine ⟨hnn.2 hall0, fun hinj => ?_⟩
    have hv := Submodule.starProjection_apply_mem (Module.End.eigenspace (H : E →ₗ[ℝ] E) 0) g
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hv
    exact Krylov.mem_relevantEigenvalues.1 h0 (hinj (by simpa using hv))

/-! ### Corollary 2 -/

/-- **Corollary 2** of [liu2023newton]. Let `H : E →L[ℝ] E` be symmetric and $\mathbf{g} \ne
\mathbf{0}$ with $\psi_+, \psi_- \ge 1$: let $\lambda_1 = \max \Psi(\mathbf{H}, \mathbf{g}) > 0$
and let $\lambda_j \in \Psi(\mathbf{H}, \mathbf{g})$ with $\lambda_j < 0$, with $\kappa_j =
\lambda_1/(-\lambda_j)$ as in (13) and $\nu_j = \|\mathbf{U}_{j-}\mathbf{U}_{j-}^\top
\mathbf{g}\|^2 / \|\mathbf{U}\mathbf{U}^\top \mathbf{g}\|^2$ as in (14), and
$$T_j = \left\lceil \frac{\sqrt{\kappa_j + 1}}{4}\log\left(4\kappa_j\frac{1 - \nu_j}{\nu_j}\right)
+ 1\right\rceil.$$
Then the NPC condition (7) holds at some iteration $1 \le t \le \max\{1, \min\{T_j, \mathfrak
g\}\}$ (Algorithm 1 without the inexactness test), and Algorithm 1 stops after at most
$\max\{1, \min\{T_j, \mathfrak g\}\}$ iterations for every $\eta$. Since $j$ is arbitrary, the
bounds hold with $T = \min_j T_j$.

**Generalization.** The source has $4(\kappa_j + 1)$ in place of $4\kappa_j$ in $T_j$, a larger
value. The source derives the corollary from Lemma 6, which is false
(`LiuRoostaNewtonMR.lemma_6_counterexample`); the proof here uses
`Lanczos.minRitz_nonpos_of_le` and `NewtonMR.stopIndex_le_of_neg`. The maximum with $1$ only
matters when the logarithm is negative. -/
theorem corollary_2 (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hg : g ≠ 0) {lam₁ lamJ κ ν : ℝ}
    (h₁ : IsGreatest (definition_4 H g : Set ℝ) lam₁) (hlam₁ : 0 < lam₁)
    (hJ : lamJ ∈ definition_4 H g) (hJ0 : lamJ < 0) (hκ : κ = lam₁ / -lamJ)
    (hν : ν = projNormSq H g (· ≤ lamJ) / projNormSq H g (· ≠ 0)) :
    (∃ t, 1 ≤ t ∧ t ≤ max 1 (min ⌈√(κ + 1) / 4 * Real.log (4 * κ * (1 - ν) / ν) + 1⌉₊
        (Krylov.grade (H : E →ₗ[ℝ] E) g)) ∧ NewtonMR.IsNPCAt H g (t - 1)) ∧
      ∀ η, algorithm_1_iterations H g η ≤
        max 1 (min ⌈√(κ + 1) / 4 * Real.log (4 * κ * (1 - ν) / ν) + 1⌉₊
          (Krylov.grade (H : E →ₗ[ℝ] E) g)) := by
  classical
  rw [projNormSq_eq, projNormSq_eq] at hν
  set T := ⌈√(κ + 1) / 4 * Real.log (4 * κ * (1 - ν) / ν) + 1⌉₊ with hT
  obtain ⟨m, hm, hN⟩ := (NewtonMR.exists_isNPCAt_iff hH).2 ⟨lamJ, hJ, hJ0.le⟩
  refine ⟨?_, fun η => ?_⟩
  · have hex : ∃ m, NewtonMR.IsNPCAt H g m := ⟨m, hN⟩
    set m₀ := Nat.find hex
    have hm₀ : m₀ ≤ m := Nat.find_min' hex hN
    have hpd := NewtonMR.isStrictlyCopositiveOn_of_forall_not_isNPCAt (m := m₀) hH
      fun i hi => Nat.find_min hex hi
    have hT1 : 1 ≤ max 1 T := le_max_left _ _
    have hTr : √(κ + 1) / 4 * Real.log (4 * κ * (1 - ν) / ν) + 1 ≤ (max 1 T : ℕ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hritz := Lanczos.minRitz_nonpos_of_le hH hlam₁ h₁.2 hJ hJ0 hκ hν hT1 hTr
    have hle : m₀ + 1 ≤ max 1 T := by
      by_contra hlt
      have hpd' := hpd.mono (Krylov.subspace_mono (A := (H : E →ₗ[ℝ] E)) (v := g)
        (show max 1 T ≤ m₀ by omega))
      exact absurd ((Krylov.isStrictlyCopositiveOn_subspace_iff_minRitz_pos H hg hT1).1 hpd')
        (not_lt.2 hritz)
    exact ⟨m₀ + 1, by omega, by omega, by simpa using Nat.find_spec hex⟩
  · have h1 := NewtonMR.stopIndex_le_of_neg (η := η) hH hg hlam₁ h₁.2 hJ hJ0 hκ hν
    have h2 := NewtonMR.stopIndex_le_of_isNPCAt_or_isSOLAt (η := η) (Or.inl hN)
    unfold algorithm_1_iterations
    omega

end LiuRoostaNewtonMR
