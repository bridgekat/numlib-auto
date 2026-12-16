/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Numlib.Analysis.InnerProductSpace.Copositive
import Numlib.NumericalLinearAlgebra.Eigen.Krylov
import Numlib.NumericalLinearAlgebra.Eigen.RandomizedLanczos
import Numlib.NumericalLinearAlgebra.Krylov.IterateSpec
import Numlib.RingTheory.Polynomial.ChebyshevMinimax

/-!
# The spectrum of a symmetric operator seen from a starting vector

Let $A$ be a symmetric operator on a finite-dimensional real inner product space $E$ and $b \in E$.
Write $P_\mu$ for the orthogonal projection onto the eigenspace $\mathcal{E}_\mu(A)$. The
**$b$-relevant eigenvalues** are the eigenvalues $\mu$ with $P_\mu b \ne 0$ (Definition 4 of
[liu2023newton]); they form a finite set $\Psi(A, b)$, and $b = \sum_{\mu \in \Psi} P_\mu b$ with
pairwise orthogonal terms. The Krylov subspaces only see these eigenvalues:
$$p(A) b = \sum_{\mu \in \Psi(A, b)} p(\mu) P_\mu b$$
for every real polynomial $p$. Hence the grade of $b$ is $|\Psi(A, b)|$, the Krylov space at the
grade is $\operatorname{span}\{P_\mu b\}$, and every residual and Rayleigh quotient on a Krylov
subspace is a weighted sum over $\Psi$ with weights $w_\mu = \|P_\mu b\|^2$.

The module proves the spectral facts behind §2.2 of [liu2023newton]: Lemmas 1–3 and 5, the
curvature of the Krylov space at the grade behind Theorems 1 and 2, and corrected versions of the
convergence estimates for MINRES (Lemma 4 and Corollary 1) and of the detection of nonpositive
curvature (Corollary 2). The printed Lemma 4, Corollary 1 (when a relevant eigenvalue is negative)
and Lemma 6 are false; the counterexamples are in the surface module
`NumlibSurface.Papers.LiuRoostaNewtonMR.Section02`.

## Main definitions

* `Krylov.relevantEigenvalues A b`: the finite set $\Psi(A, b)$.
* `Krylov.relevantProjection A b`: the orthogonal projection $U U^\top$ onto the sum of the
  eigenspaces of the **nonzero** relevant eigenvalues ((9) of [liu2023newton]).

## Main results

* `Krylov.sum_starProjection_eigenspace_eq`, `Krylov.aeval_apply_eq_sum`: the spectral expansions
  $b = \sum_{\mu \in \Psi} P_\mu b$ and $p(A) b = \sum_{\mu \in \Psi} p(\mu) P_\mu b$.
* `Krylov.subspace_grade_eq_span`: $\mathcal{K}_g(A, b) = \operatorname{span}\{P_\mu b \mid
  \mu \in \Psi(A, b)\}$.
* `Krylov.grade_eq_card_relevantEigenvalues`: Lemma 1, the grade is $|\Psi(A, b)|$.
* `Krylov.norm_comp_relevantProjection_le_iff`: Assumption 1, $\|A U U^\top\| \le L$ iff
  $|\mu| \le L$ for the nonzero $\mu \in \Psi(A, b)$.
* `Krylov.apply_relevantProjection_of_mem_subspace`: Lemma 3, $A z = A U U^\top z$ on
  $\mathcal{K}_m(A, b)$.
* `Krylov.isStrictlyCopositiveOn_subspace_iff_minRitz_pos`: the form
  $\langle A\cdot,\cdot\rangle$ is positive definite on $\mathcal{K}_m(A, b)$ iff the smallest
  Ritz value is positive.
* `Krylov.isStrictlyCopositiveOn_fullSubspace_iff`, `Krylov.isCopositiveOn_fullSubspace_iff`: the
  form is positive (semi)definite on the Krylov space at the grade iff every relevant eigenvalue
  is positive (nonnegative).
* `Krylov.zero_mem_relevantEigenvalues_iff`: $0 \in \Psi(A, b)$ iff $b \notin \operatorname{range}
  A$; `Krylov.hasEigenvalue_compression_grade_iff`: the Ritz values at the grade are $\Psi(A, b)$.
* `Krylov.IsMinResidualIterate.residual_grade_eq_zero_iff`,
  `Krylov.IsMinResidualIterate.residual_pred_grade_eq`: Lemma 2, the residual at the grade.
* `Krylov.IsMinResidualIterate.norm_residual_sq_le_sum`: for $\deg p \le m$ and $p(0) = 1$, the
  minimal residual satisfies $\|r_m\|^2 \le \sum_{\mu \in \Psi} p(\mu)^2 \|P_\mu b\|^2$.
* `Krylov.IsMinResidualIterate.norm_residual_sq_le_of_abs_le`: corrected Lemma 4, with rate
  governed by $\kappa = c/a$ (not its square root).
* `Krylov.IsMinResidualIterate.norm_residual_sq_le_of_nonneg`: corrected Corollary 1, when no
  relevant eigenvalue is negative.
* `Krylov.norm_apply_residual_le_of_norm_relevantProjection_le`: Lemma 5.
* `Lanczos.minRitz_le_of_aeval`, `Lanczos.minRitz_nonpos_of_le`: the smallest Ritz value is at most
  the Rayleigh quotient of $p(A) b$; a Chebyshev polynomial on $[0, \lambda_1]$ makes it
  nonpositive after $O(\sqrt\kappa \log(\kappa(1 - \nu)/\nu))$ steps (corrected route to
  Corollary 2).

## Proof outline

Everything reduces to the expansion $p(A) b = \sum_{\mu \in \Psi} p(\mu) P_\mu b$ with pairwise
orthogonal terms. The grade count uses Lagrange-type polynomials
$\prod_{\nu \ne \mu} (X - \nu)$, which give $P_\mu b \in \mathcal{K}_\infty(A, b)$. The residual
bounds use Chebyshev polynomials: for Corollary 1 the Chebyshev polynomial of $[a, c]$ normalized
at $0$, for Lemma 4 the same polynomial for $[a^2, c^2]$ composed with $\mu \mapsto \mu^2$, and for
Corollary 2 the polynomial $T_{m-1}(1 - 2\mu/\lambda_1)$, which is bounded on $[0, \lambda_1]$ and
large at a negative eigenvalue.

## Implementation notes

* The operator is `A : E →ₗ[ℝ] E` with `A.IsSymmetric`, except where `Lanczos.minRitz` (which
  takes `E →L[ℝ] E`) is involved. The projections are
  `(Module.End.eigenspace A μ).starProjection`.
* The Krylov subspace is `Krylov.subspace A b m`, of dimension $m$ for $m \le$ grade, the
  convention of [liu2023newton] ($\mathcal{K}_t = \operatorname{span}\{b, \dots, A^{t-1} b\}$).
* The residual of the minimal-residual iterate for $A x = b$ from $x_0 = 0$ is $b - A x$; for
  Newton-MR, $b = -g$ and the residual is the $r = -g - H s$ of [liu2023newton]. Since
  $\Psi(A, -g) = \Psi(A, g)$ (`Krylov.relevantEigenvalues_neg`), the sign is immaterial for every
  spectral quantity.
* The paper labels $\Psi$ as $\lambda_1 > \dots > \lambda_{\psi_+} > 0 > \dots > \lambda_\psi$ and
  uses the matrices $U_{i+}$, $U_{j-}$ of (11). Here the corresponding objects are subsets of
  $\Psi$ given by filters (e.g. $\{\mu \in \Psi \mid |\mu| \ge a\}$) and the sums
  $\sum_{\mu \in S} \|P_\mu b\|^2 = \|U_S U_S^\top b\|^2$.
* Positive (semi)definiteness of the form $\langle A z, z\rangle$ on a subspace $V$ (the condition
  $T_t \succ 0$ of [liu2023newton]) is `LinearMap.IsStrictlyCopositiveOn A V`
  (`LinearMap.IsCopositiveOn A V`).
-/

open Polynomial Module
open scoped RealInnerProductSpace

namespace Krylov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →ₗ[ℝ] E} {b : E}

section Relevant

open scoped Classical in
/-- The **$b$-relevant eigenvalues** of an operator $A$ on a finite-dimensional real inner product
space: the finite set $\Psi(A, b)$ of the eigenvalues $\mu$ of $A$ with $P_\mu b \ne 0$, where
$P_\mu$ is the orthogonal projection onto the eigenspace $\mathcal{E}_\mu(A)$. Equivalently, $b$ is
not orthogonal to $\mathcal{E}_\mu(A)$ (`Krylov.mem_relevantEigenvalues_iff`).

This is Definition 4 of [liu2023newton], whose condition "$g \nsubseteq \mathcal{E}_\lambda$" is
read as "$g$ is not orthogonal to $\mathcal{E}_\lambda$", as the sentence after the definition
says. -/
noncomputable def relevantEigenvalues (A : E →ₗ[ℝ] E) (b : E) : Finset ℝ :=
  (Module.End.finite_hasEigenvalue A).toFinset.filter
    fun μ => (Module.End.eigenspace A μ).starProjection b ≠ 0

/-- $\mu \in \Psi(A, b)$ if and only if $P_\mu b \ne 0$. A nonzero projection forces the eigenspace
to be nonzero, so $\mu$ is then an eigenvalue. -/
theorem mem_relevantEigenvalues {μ : ℝ} :
    μ ∈ relevantEigenvalues A b ↔ (Module.End.eigenspace A μ).starProjection b ≠ 0 := by
  classical
  rw [relevantEigenvalues, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun h => by convert h.2, fun h => ⟨?_, by convert h⟩⟩
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  exact h ((Submodule.eq_bot_iff _).1 hbot _ (Submodule.starProjection_apply_mem _ b))

/-- $\mu \in \Psi(A, b)$ if and only if $\mu$ is an eigenvalue of $A$ and $P_\mu b \ne 0$. -/
theorem mem_relevantEigenvalues_iff {μ : ℝ} :
    μ ∈ relevantEigenvalues A b ↔
      Module.End.HasEigenvalue A μ ∧ (Module.End.eigenspace A μ).starProjection b ≠ 0 := by
  classical
  rw [relevantEigenvalues, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- A relevant eigenvalue is an eigenvalue. -/
theorem hasEigenvalue_of_mem_relevantEigenvalues {μ : ℝ} (h : μ ∈ relevantEigenvalues A b) :
    Module.End.HasEigenvalue A μ :=
  (mem_relevantEigenvalues_iff.1 h).1

/-- If $\mu \notin \Psi(A, b)$, then $P_\mu b = 0$. -/
theorem starProjection_eq_zero_of_notMem {μ : ℝ} (h : μ ∉ relevantEigenvalues A b) :
    (Module.End.eigenspace A μ).starProjection b = 0 := by
  by_contra h'
  exact h (mem_relevantEigenvalues.2 h')

/-- If $\mu \in \Psi(A, b)$, then $\|P_\mu b\|^2 > 0$. -/
theorem norm_sq_pos_of_mem {μ : ℝ} (h : μ ∈ relevantEigenvalues A b) :
    0 < ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  have := norm_pos_iff.2 (mem_relevantEigenvalues.1 h)
  positivity

/-- $\Psi(A, 0) = \emptyset$. -/
@[simp]
theorem relevantEigenvalues_zero : relevantEigenvalues A 0 = ∅ := by
  ext μ
  simp [mem_relevantEigenvalues]

/-- $\Psi(A, -b) = \Psi(A, b)$. -/
@[simp]
theorem relevantEigenvalues_neg : relevantEigenvalues A (-b) = relevantEigenvalues A b := by
  ext μ
  simp [mem_relevantEigenvalues]

end Relevant

section Decomposition

omit [FiniteDimensional ℝ E] in
/-- An eigenvector component is acted on by a polynomial through its eigenvalue. -/
private theorem aeval_apply_of_mem_eigenspace (p : ℝ[X]) {μ : ℝ} {v : E}
    (hv : v ∈ Module.End.eigenspace A μ) : aeval A p v = p.eval μ • v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  exact Module.End.aeval_apply_of_hasEigenvector ⟨hv, hv0⟩

/-- The projections onto distinct eigenspaces of a symmetric operator are orthogonal:
$\langle P_\mu x, P_\nu y\rangle = 0$ for $\mu \ne \nu$. -/
theorem inner_starProjection_eigenspace_eq_zero (hA : A.IsSymmetric) {μ ν : ℝ}
    (hμν : μ ≠ ν) (x y : E) :
    ⟪(Module.End.eigenspace A μ).starProjection x,
      (Module.End.eigenspace A ν).starProjection y⟫ = 0 :=
  hA.orthogonalFamily_eigenspaces hμν ⟨_, Submodule.starProjection_apply_mem _ x⟩
    ⟨_, Submodule.starProjection_apply_mem _ y⟩

/-- For symmetric $A$ on a finite-dimensional space, the eigenspaces span $E$: $b$ is the sum of its
projections onto the eigenspaces of the finitely many eigenvalues. -/
private theorem sum_starProjection_eigenspace_eigenvalues (hA : A.IsSymmetric) (b : E) :
    ∑ μ ∈ (Module.End.finite_hasEigenvalue A).toFinset,
      (Module.End.eigenspace A μ).starProjection b = b := by
  set Θ := (Module.End.finite_hasEigenvalue A).toFinset
  let V : Θ → Submodule ℝ E := fun μ => Module.End.eigenspace A μ
  have hV : OrthogonalFamily ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ :=
    hA.orthogonalFamily_eigenspaces.comp Subtype.coe_injective
  have htop : iSup V = ⊤ := by
    refine eq_top_iff.2 ?_
    have hbot := hA.orthogonalComplement_iSup_eigenspaces_eq_bot
    rw [Submodule.orthogonal_eq_bot_iff] at hbot
    rw [← hbot]
    refine iSup_le fun μ => ?_
    by_cases hμ : Module.End.HasEigenvalue A μ
    · exact le_iSup V ⟨μ, (Set.Finite.mem_toFinset _).2 hμ⟩
    · rw [Module.End.hasEigenvalue_iff, not_not] at hμ
      rw [hμ]
      exact bot_le
  have h := hV.sum_projection_of_mem_iSup b (htop ▸ Submodule.mem_top)
  rw [← Finset.sum_coe_sort Θ fun μ => (Module.End.eigenspace A μ).starProjection b]
  exact h

/-- **The spectral expansion of a vector.** For symmetric $A$ on a finite-dimensional real inner
product space,
$$b = \sum_{\mu \in \Psi(A, b)} P_\mu b,$$
where $P_\mu$ is the orthogonal projection onto the eigenspace $\mathcal{E}_\mu(A)$; the
eigenspaces of distinct eigenvalues are orthogonal
(`Krylov.inner_starProjection_eigenspace_eq_zero`) and
$\|b\|^2 = \sum_{\mu \in \Psi(A, b)} \|P_\mu b\|^2$ (`Krylov.norm_sq_eq_sum`). This is (10) of
[liu2023newton]. -/
theorem sum_starProjection_eigenspace_eq (hA : A.IsSymmetric) (b : E) :
    ∑ μ ∈ relevantEigenvalues A b, (Module.End.eigenspace A μ).starProjection b = b := by
  conv_rhs => rw [← sum_starProjection_eigenspace_eigenvalues hA b]
  refine Finset.sum_subset (fun μ hμ => ?_) fun μ _ hμ => starProjection_eq_zero_of_notMem hμ
  exact (Set.Finite.mem_toFinset _).2 (hasEigenvalue_of_mem_relevantEigenvalues hμ)

/-- For symmetric $A$, a finite set $s$ of reals and coefficients $c, d$,
$$\Big\langle \sum_{\mu \in s} c_\mu P_\mu x, \sum_{\mu \in s} d_\mu P_\mu x \Big\rangle =
\sum_{\mu \in s} c_\mu d_\mu \|P_\mu x\|^2.$$ -/
theorem inner_sum_smul_starProjection (hA : A.IsSymmetric) (s : Finset ℝ) (c d : ℝ → ℝ)
    (x : E) :
    ⟪∑ μ ∈ s, c μ • (Module.End.eigenspace A μ).starProjection x,
      ∑ μ ∈ s, d μ • (Module.End.eigenspace A μ).starProjection x⟫ =
      ∑ μ ∈ s, c μ * d μ * ‖(Module.End.eigenspace A μ).starProjection x‖ ^ 2 := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [inner_sum, Finset.sum_eq_single μ]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro ν _ hνμ
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_starProjection_eigenspace_eq_zero hA (Ne.symm hνμ), mul_zero, mul_zero]
  · exact fun h => absurd hμ h

/-- For symmetric $A$, a finite set $s$ of reals and coefficients $c$,
$\|\sum_{\mu \in s} c_\mu P_\mu x\|^2 = \sum_{\mu \in s} c_\mu^2 \|P_\mu x\|^2$. -/
theorem norm_sum_smul_starProjection_sq (hA : A.IsSymmetric) (s : Finset ℝ) (c : ℝ → ℝ)
    (x : E) :
    ‖∑ μ ∈ s, c μ • (Module.End.eigenspace A μ).starProjection x‖ ^ 2 =
      ∑ μ ∈ s, c μ ^ 2 * ‖(Module.End.eigenspace A μ).starProjection x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum_smul_starProjection hA]
  simp_rw [sq]

/-- For symmetric $A$, $\|b\|^2 = \sum_{\mu \in \Psi(A, b)} \|P_\mu b\|^2$. -/
theorem norm_sq_eq_sum (hA : A.IsSymmetric) (b : E) :
    ‖b‖ ^ 2 =
      ∑ μ ∈ relevantEigenvalues A b,
        ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  have h := norm_sum_smul_starProjection_sq hA (relevantEigenvalues A b) (fun _ => 1) b
  simp only [one_smul, one_pow, one_mul] at h
  rwa [sum_starProjection_eigenspace_eq hA] at h

/-- **Polynomials act through the relevant eigenvalues.** For symmetric $A$ and a real
polynomial $p$,
$$p(A) b = \sum_{\mu \in \Psi(A, b)} p(\mu) P_\mu b.$$
Hence $\|p(A) b\|^2 = \sum_{\mu \in \Psi} p(\mu)^2 \|P_\mu b\|^2$
(`Krylov.norm_aeval_apply_sq`) and $\langle A\,p(A) b, p(A) b\rangle = \sum_{\mu \in \Psi} \mu\,
p(\mu)^2 \|P_\mu b\|^2$ (`Krylov.inner_apply_aeval_apply`). This is the formula for
$H^j g$ in the proof of Lemma 1 of [liu2023newton]. -/
theorem aeval_apply_eq_sum (hA : A.IsSymmetric) (p : ℝ[X]) (b : E) :
    aeval A p b = ∑ μ ∈ relevantEigenvalues A b,
      p.eval μ • (Module.End.eigenspace A μ).starProjection b := by
  conv_lhs => rw [← sum_starProjection_eigenspace_eq hA b]
  rw [map_sum]
  exact Finset.sum_congr rfl fun μ _ =>
    aeval_apply_of_mem_eigenspace p (Submodule.starProjection_apply_mem _ b)

/-- For symmetric $A$, $A b = \sum_{\mu \in \Psi(A, b)} \mu P_\mu b$. -/
theorem apply_eq_sum (hA : A.IsSymmetric) (b : E) :
    A b =
      ∑ μ ∈ relevantEigenvalues A b, μ • (Module.End.eigenspace A μ).starProjection b := by
  simpa using aeval_apply_eq_sum hA X b

/-- For symmetric $A$ and a real polynomial $p$,
$\|p(A) b\|^2 = \sum_{\mu \in \Psi(A, b)} p(\mu)^2 \|P_\mu b\|^2$. -/
theorem norm_aeval_apply_sq (hA : A.IsSymmetric) (p : ℝ[X]) (b : E) :
    ‖aeval A p b‖ ^ 2 = ∑ μ ∈ relevantEigenvalues A b,
      p.eval μ ^ 2 * ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  rw [aeval_apply_eq_sum hA, norm_sum_smul_starProjection_sq hA]

/-- For symmetric $A$ and a real polynomial $p$,
$\langle A\,p(A) b, p(A) b\rangle = \sum_{\mu \in \Psi(A, b)} \mu\, p(\mu)^2 \|P_\mu b\|^2$. -/
theorem inner_apply_aeval_apply (hA : A.IsSymmetric) (p : ℝ[X]) (b : E) :
    ⟪A (aeval A p b), aeval A p b⟫ = ∑ μ ∈ relevantEigenvalues A b,
      μ * p.eval μ ^ 2 * ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  have h : A (aeval A p b) = aeval A (X * p) b := by
    rw [map_mul, aeval_X, Module.End.mul_apply]
  rw [h, aeval_apply_eq_sum hA, aeval_apply_eq_sum hA, inner_sum_smul_starProjection hA]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [eval_mul, eval_X]
  ring

/-- For symmetric $A$, each projection $P_\mu b$ lies in the full Krylov space
$\mathcal{K}_\infty(A, b)$: with $q = \prod_{\nu \in \Psi \setminus \{\mu\}} (X - \nu)$, one has
$q(A) b = q(\mu) P_\mu b$ and $q(\mu) \ne 0$ (the Vandermonde argument (12) of
[liu2023newton]). -/
theorem starProjection_mem_fullSubspace (hA : A.IsSymmetric) (b : E) (μ : ℝ) :
    (Module.End.eigenspace A μ).starProjection b ∈ fullSubspace A b := by
  by_cases hμ : μ ∈ relevantEigenvalues A b
  swap
  · rw [starProjection_eq_zero_of_notMem hμ]
    exact Submodule.zero_mem _
  set q : ℝ[X] := ∏ ν ∈ (relevantEigenvalues A b).erase μ, (X - C ν)
  have hq : aeval A q b = q.eval μ • (Module.End.eigenspace A μ).starProjection b := by
    rw [aeval_apply_eq_sum hA, Finset.sum_eq_single μ]
    · intro ν hν hνμ
      have : q.eval ν = 0 := by
        rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hνμ, hν⟩)]
        simp
      rw [this, zero_smul]
    · exact fun h => absurd hμ h
  have hq0 : q.eval μ ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro ν hν
    simpa [sub_eq_zero] using (Finset.ne_of_mem_erase hν).symm
  have hmem : aeval A q b ∈ fullSubspace A b :=
    subspace_le_fullSubspace A b _ (aeval_apply_mem_subspace A b
      (m := q.natDegree + 1) (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)))
  rw [hq] at hmem
  simpa [hq0] using Submodule.smul_mem _ (q.eval μ)⁻¹ hmem

/-- For symmetric $A$, the projections $P_\mu b$, $\mu \in \Psi(A, b)$, are linearly independent:
they are nonzero and pairwise orthogonal. -/
theorem linearIndependent_starProjection (hA : A.IsSymmetric) (b : E) :
    LinearIndependent ℝ fun μ : relevantEigenvalues A b =>
      (Module.End.eigenspace A μ).starProjection b := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun μ => mem_relevantEigenvalues.1 μ.2) ?_
  intro μ ν hμν
  exact inner_starProjection_eigenspace_eq_zero hA (fun h => hμν (Subtype.ext h)) b b

/-- **The Krylov space at the grade is spanned by the eigencomponents.** For symmetric $A$,
$$\mathcal{K}_g(A, b) = \operatorname{span}\{P_\mu b \mid \mu \in \Psi(A, b)\}$$
with $g$ the grade of $b$, and these vectors are linearly independent
(`Krylov.linearIndependent_starProjection`). The inclusion $\subseteq$ is
`Krylov.aeval_apply_eq_sum`; the inclusion $\supseteq$ is the Vandermonde argument (12) of
[liu2023newton] (`Krylov.starProjection_mem_fullSubspace`). -/
theorem subspace_grade_eq_span (hA : A.IsSymmetric) (b : E) :
    subspace A b (grade A b) = Submodule.span ℝ
      ((fun μ => (Module.End.eigenspace A μ).starProjection b) '' (relevantEigenvalues A b)) := by
  refine le_antisymm (fun z hz => ?_) ?_
  · obtain ⟨p, -, rfl⟩ := (mem_subspace_iff_exists_aeval A b).1 hz
    rw [aeval_apply_eq_sum hA]
    exact Submodule.sum_mem _ fun μ hμ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, hμ, rfl⟩)
  · rw [Submodule.span_le, subspace_grade_eq_fullSubspace]
    rintro _ ⟨μ, -, rfl⟩
    exact starProjection_mem_fullSubspace hA b μ

/-- **Lemma 1 of [liu2023newton].** For symmetric $A$ on a finite-dimensional real inner product
space, the grade of $b$ is the number of $b$-relevant eigenvalues:
$g = |\Psi(A, b)| = \psi_+ + \psi_- + \psi_0$. This sharpens
`Lanczos.grade_le_card_eigenvalues`. -/
theorem grade_eq_card_relevantEigenvalues (hA : A.IsSymmetric) (b : E) :
    grade A b = (relevantEigenvalues A b).card := by
  rw [grade, ← subspace_grade_eq_fullSubspace, subspace_grade_eq_span hA, Set.image_eq_range]
  exact (finrank_span_eq_card (linearIndependent_starProjection hA b)).trans (by simp)

/-- For symmetric $A$, the projection $P_\mu$ maps $\sum_{\nu \in s} c_\nu P_\nu x$ to
$c_\mu P_\mu x$ if $\mu \in s$. -/
theorem starProjection_sum_smul_of_mem (hA : A.IsSymmetric) {s : Finset ℝ} (c : ℝ → ℝ)
    (x : E) {μ : ℝ} (hμ : μ ∈ s) :
    (Module.End.eigenspace A μ).starProjection
      (∑ ν ∈ s, c ν • (Module.End.eigenspace A ν).starProjection x) =
      c μ • (Module.End.eigenspace A μ).starProjection x := by
  rw [map_sum, Finset.sum_eq_single μ]
  · rw [map_smul, Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ x)]
  · intro ν _ hνμ
    rw [map_smul, (Submodule.starProjection_apply_eq_zero_iff _).2, smul_zero]
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← Submodule.starProjection_eq_self_iff.2 hu]
    exact inner_starProjection_eigenspace_eq_zero hA (Ne.symm hνμ) u x
  · exact fun h => absurd hμ h

/-- For symmetric $A$, $P_\mu (A z) = \mu P_\mu z$: the projection onto an eigenspace commutes
with $A$. -/
theorem starProjection_eigenspace_apply (hA : A.IsSymmetric) (μ : ℝ) (z : E) :
    (Module.End.eigenspace A μ).starProjection (A z) =
      μ • (Module.End.eigenspace A μ).starProjection z := by
  refine ext_inner_right ℝ fun y => ?_
  have hy : A ((Module.End.eigenspace A μ).starProjection y) =
      μ • (Module.End.eigenspace A μ).starProjection y :=
    Module.End.mem_eigenspace_iff.1 (Submodule.starProjection_apply_mem _ y)
  rw [Submodule.inner_starProjection_left_eq_right, hA, hy, real_inner_smul_right,
    real_inner_smul_left, Submodule.inner_starProjection_left_eq_right]

end Decomposition

section Projection

/-- The orthogonal projection $U U^\top$ of [liu2023newton], (9): the projection onto the sum of
the eigenspaces $\mathcal{E}_\mu(A)$ of the **nonzero** $b$-relevant eigenvalues $\mu \in
\Psi(A, b)$. For symmetric $A$ it is $\sum_{\mu \in \Psi, \mu \ne 0} P_\mu$
(`Krylov.relevantProjection_apply_eq_sum`). -/
noncomputable def relevantProjection (A : E →ₗ[ℝ] E) (b : E) : E →L[ℝ] E :=
  (⨆ (μ ∈ relevantEigenvalues A b) (_ : μ ≠ 0), Module.End.eigenspace A μ).starProjection

open scoped Classical in
/-- For symmetric $A$, $U U^\top z = \sum_{\mu \in \Psi(A, b),\, \mu \ne 0} P_\mu z$. -/
theorem relevantProjection_apply_eq_sum (hA : A.IsSymmetric) (b z : E) :
    relevantProjection A b z =
      ∑ μ ∈ relevantEigenvalues A b with μ ≠ 0,
        (Module.End.eigenspace A μ).starProjection z := by
  set V := ⨆ (μ ∈ relevantEigenvalues A b) (_ : μ ≠ 0), Module.End.eigenspace A μ
  have hle : ∀ μ ∈ relevantEigenvalues A b, μ ≠ 0 → Module.End.eigenspace A μ ≤ V :=
    fun μ hμ hμ0 => le_iSup₂_of_le μ hμ (le_iSup_of_le hμ0 le_rfl)
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · refine Submodule.sum_mem _ fun μ hμ => ?_
    rw [Finset.mem_filter] at hμ
    exact hle μ hμ.1 hμ.2 (Submodule.starProjection_apply_mem _ z)
  · set u := z - ∑ μ ∈ relevantEigenvalues A b with μ ≠ 0,
      (Module.End.eigenspace A μ).starProjection z
    have hV : V ≤ (ℝ ∙ u)ᗮ := by
      refine iSup₂_le fun μ hμ => iSup_le fun hμ0 => fun w hw => ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sum_inner,
        Finset.sum_eq_single μ]
      · rw [Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 hw, sub_self]
      · intro ν _ hνμ
        rw [← Submodule.starProjection_eq_self_iff.2 hw]
        exact inner_starProjection_eigenspace_eq_zero hA hνμ z w
      · intro h
        exact absurd (Finset.mem_filter.2 ⟨hμ, hμ0⟩) h
    exact (Submodule.mem_orthogonal' _ _).2 fun w hw =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hV hw)

open scoped Classical in
/-- For symmetric $A$ and coefficients $c$,
$U U^\top \sum_{\mu \in \Psi} c_\mu P_\mu b = \sum_{\mu \in \Psi, \mu \ne 0} c_\mu P_\mu b$. -/
theorem relevantProjection_sum_smul (hA : A.IsSymmetric) (b : E) (c : ℝ → ℝ) :
    relevantProjection A b
      (∑ μ ∈ relevantEigenvalues A b, c μ • (Module.End.eigenspace A μ).starProjection b) =
      ∑ μ ∈ relevantEigenvalues A b with μ ≠ 0,
        c μ • (Module.End.eigenspace A μ).starProjection b := by
  rw [relevantProjection_apply_eq_sum hA]
  exact Finset.sum_congr rfl fun μ hμ =>
    starProjection_sum_smul_of_mem hA c b (Finset.mem_filter.1 hμ).1

open scoped Classical in
/-- For symmetric $A$, $\|U U^\top b\|^2 = \sum_{\mu \in \Psi(A, b),\, \mu \ne 0} \|P_\mu b\|^2$. -/
theorem norm_relevantProjection_sq (hA : A.IsSymmetric) (b : E) :
    ‖relevantProjection A b b‖ ^ 2 = ∑ μ ∈ relevantEigenvalues A b with μ ≠ 0,
      ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  have h := norm_sum_smul_starProjection_sq hA
    ((relevantEigenvalues A b).filter (· ≠ 0)) (fun _ => 1) b
  simp only [one_smul, one_pow, one_mul] at h
  rw [relevantProjection_apply_eq_sum hA, h]

/-- The term $\mu = 0$ of $\sum_{\mu \in s} \mu f(\mu)$ vanishes, so the sum may be restricted to
$\mu \ne 0$. -/
private theorem sum_filter_ne_zero_eq {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (s : Finset ℝ) (f : ℝ → M) [DecidablePred fun μ : ℝ => μ ≠ 0] :
    ∑ μ ∈ s with μ ≠ 0, μ • f μ = ∑ μ ∈ s, μ • f μ := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun μ _ => by split_ifs with h <;> simp_all

open scoped Classical in
/-- For symmetric $A$ and a real polynomial $p$,
$U U^\top p(A) b = \sum_{\mu \in \Psi(A, b),\, \mu \ne 0} p(\mu) P_\mu b$. -/
theorem relevantProjection_aeval_apply (hA : A.IsSymmetric) (p : ℝ[X]) (b : E) :
    relevantProjection A b (aeval A p b) = ∑ μ ∈ relevantEigenvalues A b with μ ≠ 0,
      p.eval μ • (Module.End.eigenspace A μ).starProjection b := by
  rw [aeval_apply_eq_sum hA, relevantProjection_sum_smul hA]

/-- For symmetric $A$ and $z \in \mathcal{K}_m(A, b)$: $U U^\top (A z) = A z$. -/
theorem relevantProjection_apply_of_mem_subspace (hA : A.IsSymmetric) {m : ℕ} {z : E}
    (hz : z ∈ subspace A b m) : relevantProjection A b (A z) = A z := by
  classical
  obtain ⟨p, -, rfl⟩ := (mem_subspace_iff_exists_aeval A b).1 hz
  have h : A (aeval A p b) = aeval A (X * p) b := by
    rw [map_mul, aeval_X, Module.End.mul_apply]
  rw [h, relevantProjection_aeval_apply hA, aeval_apply_eq_sum hA]
  simp only [eval_mul, eval_X, mul_smul]
  exact sum_filter_ne_zero_eq _ _

/-- **Lemma 3 of [liu2023newton].** For symmetric $A$, every $m$ and $z \in \mathcal{K}_m(A, b)$:
$A z = A\, U U^\top z$, with $U U^\top$ = `Krylov.relevantProjection A b`. (The statement holds
for every $m$, not only for $1 \le m \le g$.) -/
theorem apply_relevantProjection_of_mem_subspace (hA : A.IsSymmetric) {m : ℕ} {z : E}
    (hz : z ∈ subspace A b m) : A (relevantProjection A b z) = A z := by
  classical
  obtain ⟨p, -, rfl⟩ := (mem_subspace_iff_exists_aeval A b).1 hz
  rw [relevantProjection_aeval_apply hA, map_sum, aeval_apply_eq_sum hA, map_sum]
  have hA' : ∀ μ, A ((Module.End.eigenspace A μ).starProjection b) =
      μ • (Module.End.eigenspace A μ).starProjection b := fun μ =>
    Module.End.mem_eigenspace_iff.1 (Submodule.starProjection_apply_mem _ b)
  simp only [map_smul, hA', smul_comm (eval _ p)]
  exact sum_filter_ne_zero_eq _ _

open scoped Classical in
/-- For symmetric $A$, $z \in \mathcal{K}_m(A, b)$ and $L$ with $|\mu| \le L$ for every nonzero
$\mu \in \Psi(A, b)$: $\|A z\| \le L \|U U^\top z\|$. -/
theorem norm_apply_le_mul_norm_relevantProjection (hA : A.IsSymmetric) {m : ℕ} {z : E}
    (hz : z ∈ subspace A b m) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ μ ∈ relevantEigenvalues A b, μ ≠ 0 → |μ| ≤ L) :
    ‖A z‖ ≤ L * ‖relevantProjection A b z‖ := by
  rw [← apply_relevantProjection_of_mem_subspace hA hz]
  obtain ⟨p, -, rfl⟩ := (mem_subspace_iff_exists_aeval A b).1 hz
  rw [relevantProjection_aeval_apply hA]
  set s := (relevantEigenvalues A b).filter (· ≠ 0)
  have hA' : A (∑ μ ∈ s, p.eval μ • (Module.End.eigenspace A μ).starProjection b) =
      ∑ μ ∈ s, (μ * p.eval μ) • (Module.End.eigenspace A μ).starProjection b := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, Module.End.mem_eigenspace_iff.1 (Submodule.starProjection_apply_mem _ b),
      smul_smul, mul_comm]
  rw [hA']
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  · rw [mul_pow, norm_sum_smul_starProjection_sq hA, norm_sum_smul_starProjection_sq hA,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ => ?_
    rw [Finset.mem_filter] at hμ
    have hμL := abs_le.1 (hL μ hμ.1 hμ.2)
    have h1 : μ ^ 2 ≤ L ^ 2 := sq_le_sq' hμL.1 hμL.2
    have h2 : 0 ≤ p.eval μ ^ 2 * ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
      positivity
    nlinarith

/-- For $z \in \mathcal{E}_\mu(A)$ with $\mu \in \Psi(A, b)$ nonzero, $U U^\top z = z$. -/
theorem relevantProjection_apply_of_mem_eigenspace {μ : ℝ} (hμ : μ ∈ relevantEigenvalues A b)
    (hμ0 : μ ≠ 0) {z : E} (hz : z ∈ Module.End.eigenspace A μ) :
    relevantProjection A b z = z := by
  have hle : Module.End.eigenspace A μ ≤
      ⨆ (ν ∈ relevantEigenvalues A b) (_ : ν ≠ 0), Module.End.eigenspace A ν :=
    le_iSup₂_of_le μ hμ (le_iSup_of_le hμ0 le_rfl)
  exact Submodule.starProjection_eq_self_iff.2 (hle hz)

/-- **Assumption 1 of [liu2023newton] in operator-norm form.** For symmetric `A : E →L[ℝ] E` and
$L \ge 0$: $\|A\, U U^\top\| \le L$ if and only if $|\mu| \le L$ for every nonzero
$\mu \in \Psi(A, b)$. (The paper writes $\|U^\top A U\|$, which has the same value.) -/
theorem norm_comp_relevantProjection_le_iff (A : E →L[ℝ] E)
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (b : E) {L : ℝ} (hL : 0 ≤ L) :
    ‖A.comp (relevantProjection (A : E →ₗ[ℝ] E) b)‖ ≤ L ↔
      ∀ μ ∈ relevantEigenvalues (A : E →ₗ[ℝ] E) b, μ ≠ 0 → |μ| ≤ L := by
  classical
  constructor
  · intro h μ hμ hμ0
    set v := (Module.End.eigenspace (A : E →ₗ[ℝ] E) μ).starProjection b
    have hv : v ∈ Module.End.eigenspace (A : E →ₗ[ℝ] E) μ :=
      Submodule.starProjection_apply_mem _ b
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (mem_relevantEigenvalues.1 hμ)
    have h1 := (A.comp (relevantProjection (A : E →ₗ[ℝ] E) b)).le_opNorm v
    rw [ContinuousLinearMap.comp_apply, relevantProjection_apply_of_mem_eigenspace hμ hμ0 hv]
      at h1
    have hAv : A v = μ • v := Module.End.mem_eigenspace_iff.1 hv
    rw [hAv, norm_smul, Real.norm_eq_abs] at h1
    exact le_of_mul_le_mul_right (h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))) hv0
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hL fun z => ?_
    have hP : ‖relevantProjection (A : E →ₗ[ℝ] E) b z‖ ≤ ‖z‖ :=
      Submodule.norm_starProjection_apply_le _ z
    rw [ContinuousLinearMap.comp_apply, relevantProjection_apply_eq_sum hA]
    rw [relevantProjection_apply_eq_sum hA] at hP
    set s := (relevantEigenvalues (A : E →ₗ[ℝ] E) b).filter (· ≠ 0)
    have hA' : A (∑ μ ∈ s, (Module.End.eigenspace (A : E →ₗ[ℝ] E) μ).starProjection z) =
        ∑ μ ∈ s, μ • (Module.End.eigenspace (A : E →ₗ[ℝ] E) μ).starProjection z := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun μ _ =>
        Module.End.mem_eigenspace_iff.1 (Submodule.starProjection_apply_mem _ z)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hP hL) 2)
    have h1 := norm_sum_smul_starProjection_sq hA s (fun _ => 1) z
    simp only [one_smul, one_pow, one_mul] at h1
    rw [hA', norm_sum_smul_starProjection_sq hA, mul_pow, h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ => ?_
    rw [Finset.mem_filter] at hμ
    have hμL := abs_le.1 (h μ hμ.1 hμ.2)
    have h2 : μ ^ 2 ≤ L ^ 2 := sq_le_sq' hμL.1 hμL.2
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

end Projection

section Curvature

/-- For every operator $A$: $A P_\mu b = \mu P_\mu b$, so
$\langle A P_\mu b, P_\mu b\rangle = \mu \|P_\mu b\|^2$. -/
theorem inner_apply_starProjection (A : E →ₗ[ℝ] E) (b : E) (μ : ℝ) :
    ⟪A ((Module.End.eigenspace A μ).starProjection b),
      (Module.End.eigenspace A μ).starProjection b⟫ =
      μ * ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  rw [Module.End.mem_eigenspace_iff.1 (Submodule.starProjection_apply_mem _ b),
    real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- For symmetric $A$, $P_\mu b$ lies in the Krylov space at the grade. -/
theorem starProjection_mem_subspace_grade (hA : A.IsSymmetric) (b : E) (μ : ℝ) :
    (Module.End.eigenspace A μ).starProjection b ∈ subspace A b (grade A b) := by
  rw [subspace_grade_eq_fullSubspace]
  exact starProjection_mem_fullSubspace hA b μ

/-- **"$T_t \succ 0$" in specification form.** Let `A : E →L[ℝ] E`, $b \ne 0$ and $m \ge 1$.
Newton-MR ([liu2023newton], §2.2 and (25)) expresses positive definiteness of the Lanczos matrix
$T_m = V_m^\top A V_m$ as positivity of the form $\langle A z, z\rangle$ on the nonzero vectors of
$\mathcal{K}_m(A, b)$, which is `LinearMap.IsStrictlyCopositiveOn A (Krylov.subspace A b m)`. On a
finite-dimensional space this holds if and only if the smallest Ritz value
`Lanczos.minRitz A b m` is positive; `Krylov.isCopositiveOn_subspace_iff_minRitz_nonneg` is the
semidefinite version. -/
theorem isStrictlyCopositiveOn_subspace_iff_minRitz_pos (A : E →L[ℝ] E) {b : E} (hb : b ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    LinearMap.IsStrictlyCopositiveOn (A : E →ₗ[ℝ] E)
        (subspace (A : E →ₗ[ℝ] E) b m : Set E) ↔
      0 < Lanczos.minRitz A b m := by
  constructor
  · intro h
    obtain ⟨v, hv, hv1, hq⟩ := Lanczos.exists_minRitz_eq (A := A) hb hm
    rw [← hq]
    exact h v hv (by rintro rfl; simp at hv1)
  · intro h z hz hz0
    have h1 := Lanczos.minRitz_mul_norm_sq_le (A := A) hz
    have : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz0; positivity
    exact (mul_pos h this).trans_le h1

/-- Let `A : E →L[ℝ] E` on a finite-dimensional space, $b \ne 0$ and $m \ge 1$. The form
$\langle A z, z\rangle$ is nonnegative on $\mathcal{K}_m(A, b)$ if and only if
`Lanczos.minRitz A b m` is nonnegative. -/
theorem isCopositiveOn_subspace_iff_minRitz_nonneg (A : E →L[ℝ] E) {b : E} (hb : b ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    LinearMap.IsCopositiveOn (A : E →ₗ[ℝ] E) (subspace (A : E →ₗ[ℝ] E) b m : Set E) ↔
      0 ≤ Lanczos.minRitz A b m := by
  constructor
  · intro h
    obtain ⟨v, hv, -, hq⟩ := Lanczos.exists_minRitz_eq (A := A) hb hm
    rw [← hq]
    exact h v hv
  · intro h z hz
    exact (mul_nonneg h (sq_nonneg _)).trans (Lanczos.minRitz_mul_norm_sq_le (A := A) hz)

/-- **The curvature of the Krylov space at the grade.** For symmetric $A$ with grade $g$ of $b$,
the form $\langle A z, z\rangle$ is positive definite on $\mathcal{K}_g(A, b)$ if and only if every
$b$-relevant eigenvalue is positive. If some $\mu \in \Psi(A, b)$ is nonpositive, the vector
$P_\mu b \in \mathcal{K}_g(A, b)$ (`Krylov.starProjection_mem_subspace_grade`) is nonzero with
$\langle A P_\mu b, P_\mu b\rangle = \mu \|P_\mu b\|^2 \le 0$
(`Krylov.inner_apply_starProjection`). The spectral half of Theorems 1 and 2 of
[liu2023newton]; `Krylov.isCopositiveOn_fullSubspace_iff` is the semidefinite version. -/
theorem isStrictlyCopositiveOn_fullSubspace_iff (hA : A.IsSymmetric) (b : E) :
    A.IsStrictlyCopositiveOn (subspace A b (grade A b) : Set E) ↔
      ∀ μ ∈ relevantEigenvalues A b, 0 < μ := by
  constructor
  · intro h μ hμ
    have h1 := h _ (starProjection_mem_subspace_grade hA b μ) (mem_relevantEigenvalues.1 hμ)
    rw [inner_apply_starProjection] at h1
    exact pos_of_mul_pos_left h1 (norm_sq_pos_of_mem hμ).le
  · intro h z hz hz0
    obtain ⟨p, -, rfl⟩ := (mem_subspace_iff_exists_aeval A b).1 hz
    rw [inner_apply_aeval_apply hA]
    have hz2 : 0 < ‖aeval A p b‖ ^ 2 := by have := norm_pos_iff.2 hz0; positivity
    rw [norm_aeval_apply_sq hA] at hz2
    obtain ⟨μ, hμ, hpos⟩ :=
      Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using hz2)
    refine Finset.sum_pos' (fun ν hν => ?_) ⟨μ, hμ, ?_⟩
    · have := h ν hν
      positivity
    · rw [mul_assoc]
      exact mul_pos (h μ hμ) hpos

/-- For symmetric $A$ with grade $g$ of $b$, the form $\langle A z, z\rangle$ is positive
semidefinite on $\mathcal{K}_g(A, b)$ if and only if every $b$-relevant eigenvalue is
nonnegative. If some $\mu \in \Psi(A, b)$ is negative, $P_\mu b \in \mathcal{K}_g(A, b)$ has
$\langle A P_\mu b, P_\mu b\rangle < 0$. -/
theorem isCopositiveOn_fullSubspace_iff (hA : A.IsSymmetric) (b : E) :
    A.IsCopositiveOn (subspace A b (grade A b) : Set E) ↔
      ∀ μ ∈ relevantEigenvalues A b, 0 ≤ μ := by
  constructor
  · intro h μ hμ
    have h1 := h _ (starProjection_mem_subspace_grade hA b μ)
    rw [inner_apply_starProjection] at h1
    exact nonneg_of_mul_nonneg_left h1 (norm_sq_pos_of_mem hμ)
  · intro h z hz
    obtain ⟨p, -, rfl⟩ := (mem_subspace_iff_exists_aeval A b).1 hz
    rw [inner_apply_aeval_apply hA]
    exact Finset.sum_nonneg fun ν hν => by have := h ν hν; positivity

end Curvature

section Kernel

/-- **The zero eigenvalue is relevant iff $b \notin \operatorname{range} A$.** For symmetric $A$ on
a finite-dimensional space, $0 \in \Psi(A, b)$ if and only if $b \notin \operatorname{range} A$:
$P_0$ projects onto $\ker A = (\operatorname{range} A)^\perp$. So $\psi_0 = 1$ iff
$g \notin \operatorname{Range}(H)$ (§2.2 of [liu2023newton]). -/
theorem zero_mem_relevantEigenvalues_iff (hA : A.IsSymmetric) (b : E) :
    0 ∈ relevantEigenvalues A b ↔ b ∉ LinearMap.range A := by
  rw [mem_relevantEigenvalues, not_iff_not, Submodule.starProjection_apply_eq_zero_iff,
    Module.End.eigenspace_zero, ← hA.orthogonal_range, Submodule.orthogonal_orthogonal]

/-- For symmetric $A$, $\Psi(A, b) \subseteq \{0\}$ if and only if $A b = 0$. -/
theorem relevantEigenvalues_subset_zero_iff (hA : A.IsSymmetric) (b : E) :
    relevantEigenvalues A b ⊆ {0} ↔ A b = 0 := by
  constructor
  · intro h
    rw [apply_eq_sum hA]
    exact Finset.sum_eq_zero fun μ hμ => by rw [Finset.mem_singleton.1 (h hμ), zero_smul]
  · intro h μ hμ
    have h2 := norm_aeval_apply_sq hA X b
    rw [aeval_X, h, norm_zero, eq_comm, zero_pow two_ne_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h2
    have := h2 μ hμ
    rw [eval_X, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at this
    rcases this with h0 | h0
    · exact Finset.mem_singleton.2 h0
    · exact absurd h0 (norm_sq_pos_of_mem hμ).ne'

/-- **The Ritz values at the grade.** For symmetric $A$ with grade $g$ of $b$, the eigenvalues of
the compression of $A$ to $\mathcal{K}_g(A, b)$ (the matrix $T_g$ of [liu2023newton]) are exactly
the $b$-relevant eigenvalues. In particular $T_g$ is invertible if and only if
$0 \notin \Psi(A, b)$, i.e. $b \in \operatorname{range} A$
(`Krylov.zero_mem_relevantEigenvalues_iff`); this replaces the citation of [20] in the proof of
Lemma 2 of [liu2023newton]. -/
theorem hasEigenvalue_compression_grade_iff (hA : A.IsSymmetric) (b : E) (θ : ℝ) :
    Module.End.HasEigenvalue (compression A (subspace A b (grade A b))) θ ↔
      θ ∈ relevantEigenvalues A b := by
  set K := subspace A b (grade A b)
  have hinv : K ∈ Module.End.invtSubmodule A := subspace_grade_mem_invtSubmodule A b
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hAx : A x = θ • (x : E) := by
      rw [← compression.apply_of_invt A K hinv x, Module.End.mem_eigenspace_iff.1 hx.1]
      rfl
    have hx0 : (x : E) ≠ 0 := fun h0 => hx.2 (Subtype.ext h0)
    obtain ⟨p, -, hp⟩ := (mem_subspace_iff_exists_aeval A b).1 x.2
    by_contra hθ
    apply hx0
    have h0 : aeval A ((X - C θ) * p) b = 0 := by
      rw [map_mul, Module.End.mul_apply, hp, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
        hAx, Module.algebraMap_end_apply, sub_self]
    have h2 := norm_aeval_apply_sq hA ((X - C θ) * p) b
    rw [h0, norm_zero, eq_comm, zero_pow two_ne_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h2
    rw [← hp, ← norm_eq_zero, ← sq_eq_zero_iff, norm_aeval_apply_sq hA]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have := h2 μ hμ
    rw [eval_mul, eval_sub, eval_X, eval_C, mul_pow, mul_assoc, mul_eq_zero,
      pow_eq_zero_iff two_ne_zero, sub_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd (h1 ▸ hμ) hθ
    · exact h1
  · intro hθ
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨_, starProjection_mem_subspace_grade
      hA b θ⟩) ⟨?_, fun h => mem_relevantEigenvalues.1 hθ (congrArg Subtype.val h)⟩
    rw [Module.End.mem_eigenspace_iff]
    refine Subtype.ext ?_
    rw [compression.apply_of_invt A K hinv]
    exact Module.End.mem_eigenspace_iff.1 (Submodule.starProjection_apply_mem _ b)

end Kernel

section Residual

/-- If $0 \notin \Psi(A, b)$, then $A$ is injective on every Krylov space $\mathcal{K}_m(A, b)$. -/
theorem eq_zero_of_apply_eq_zero (hA : A.IsSymmetric) (h0 : 0 ∉ relevantEigenvalues A b) {m : ℕ}
    {z : E} (hz : z ∈ subspace A b m) (hAz : A z = 0) : z = 0 := by
  obtain ⟨p, -, rfl⟩ := (mem_subspace_iff_exists_aeval A b).1 hz
  have h2 := norm_aeval_apply_sq hA (X * p) b
  rw [map_mul, aeval_X, Module.End.mul_apply, hAz, norm_zero, eq_comm, zero_pow two_ne_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h2
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_aeval_apply_sq hA]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have := h2 μ hμ
  rw [eval_mul, eval_X, mul_pow, mul_assoc, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at this
  rcases this with h1 | h1
  · exact absurd (h1 ▸ hμ) h0
  · exact h1

/-- If $0 \in \Psi(A, b)$ and $g$ is the grade, then $A \mathcal{K}_g(A, b) =
A \mathcal{K}_{g-1}(A, b)$: with $q = \prod_{\mu \in \Psi \setminus \{0\}} (X - \mu)$, monic of
degree $g - 1$, one has $A\, q(A) b = 0$, and $p(A) b \equiv (p \bmod q)(A) b$ modulo
$\ker A$. -/
theorem map_subspace_pred_grade_eq (hA : A.IsSymmetric) (h0 : 0 ∈ relevantEigenvalues A b) :
    (subspace A b (grade A b - 1)).map A = (subspace A b (grade A b)).map A := by
  refine le_antisymm (Submodule.map_mono (subspace_mono A b (Nat.sub_le _ 1))) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, -, rfl⟩ := (mem_subspace_iff_exists_aeval A b).1 hz
  set q : ℝ[X] := ∏ μ ∈ (relevantEigenvalues A b).erase 0, (X - C μ)
  have hq : q.Monic := monic_prod_X_sub_C _ _
  have hqdeg : q.natDegree = grade A b - 1 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem h0,
      grade_eq_card_relevantEigenvalues hA]
  have hXq : aeval A (X * q) b = 0 := by
    rw [aeval_apply_eq_sum hA]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    rw [eval_mul, eval_X]
    rcases eq_or_ne μ 0 with rfl | hμ0
    · rw [zero_mul, zero_smul]
    · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hμ0, hμ⟩) (by simp), mul_zero,
        zero_smul]
  have key : A (aeval A (q * (p /ₘ q)) b) = 0 := by
    have e1 : A (aeval A (q * (p /ₘ q)) b) = aeval A ((p /ₘ q) * (X * q)) b := by
      rw [show (p /ₘ q) * (X * q) = X * (q * (p /ₘ q)) by ring,
        map_mul (aeval A) X (q * (p /ₘ q)), aeval_X, Module.End.mul_apply]
    rw [e1, map_mul, Module.End.mul_apply, hXq, map_zero]
  have hsplit : A (aeval A p b) = A (aeval A (p %ₘ q) b) := by
    conv_lhs => rw [← modByMonic_add_div p q]
    rw [map_add, LinearMap.add_apply, map_add, key, add_zero]
  rw [hsplit]
  refine Submodule.mem_map_of_mem (aeval_apply_mem_subspace A b ?_)
  rw [← hqdeg, ← degree_eq_natDegree hq.ne_zero]
  exact degree_modByMonic_lt p hq

/-- **The residual at the grade (Lemma 2 of [liu2023newton]).** For symmetric $A$, $g$ the grade
of $b$ and a minimal-residual iterate $x$ for $A x = b$ from $0$ at step $g$: $b - A x = 0$ if
and only if $0 \notin \Psi(A, b)$. When $0 \in \Psi(A, b)$, the residuals at steps $g - 1$ and
$g$ coincide, are nonzero and have zero curvature
(`Krylov.IsMinResidualIterate.residual_pred_grade_eq`). -/
theorem IsMinResidualIterate.residual_grade_eq_zero_iff (hA : A.IsSymmetric) {x : E}
    (hx : IsMinResidualIterate A b 0 (grade A b) x) :
    b - A x = 0 ↔ 0 ∉ relevantEigenvalues A b := by
  rw [zero_mem_relevantEigenvalues_iff hA, not_not]
  constructor
  · intro h
    exact ⟨x, (sub_eq_zero.1 h).symm⟩
  · intro hb
    have h0 : 0 ∉ relevantEigenvalues A b := by
      rwa [zero_mem_relevantEigenvalues_iff hA, not_not]
    have hb0 : b - A 0 = b := by rw [map_zero, sub_zero]
    have hinj : Set.InjOn A (subspace A (b - A 0) (grade A (b - A 0))) := by
      rw [hb0]
      intro z hz w hw h
      exact sub_eq_zero.1 (eq_zero_of_apply_eq_zero hA h0
        (Submodule.sub_mem _ hz hw) (by rw [map_sub, h, sub_self]))
    rw [hx.apply_eq_of_grade_le (by rw [hb0]) hinj, sub_self]

/-- **Lemma 2(ii) of [liu2023newton] and Remark 3.10(ii) of [liu2022minres].** Let $A$ be
symmetric, $g$ the grade of $b$, and $0 \in \Psi(A, b)$ (that is, $b \notin \operatorname{range}
A$). Let $x$ and $x'$ be minimal-residual iterates for $A x = b$ from $0$ at steps $g$ and
$g - 1$. Then $r_{g-1} = r_g$, $r_g \ne 0$ and $\langle A r_{g-1}, r_{g-1}\rangle = 0$, where
$r_m$ is the residual at step $m$.

Since $A \mathcal{K}_{g-1} = A \mathcal{K}_g$ (`Krylov.map_subspace_pred_grade_eq`), both $A x'$ and
$A x$ are the orthogonal projection of $b$ onto this space; and $r_{g-1} \in \mathcal{K}_g$ is
orthogonal to $A \mathcal{K}_g \ni A r_{g-1}$. -/
theorem IsMinResidualIterate.residual_pred_grade_eq (hA : A.IsSymmetric)
    (h0 : 0 ∈ relevantEigenvalues A b) {x x' : E} (hx : IsMinResidualIterate A b 0 (grade A b) x)
    (hx' : IsMinResidualIterate A b 0 (grade A b - 1) x') :
    b - A x' = b - A x ∧ b - A x ≠ 0 ∧ ⟪A (b - A x'), b - A x'⟫ = 0 := by
  have hb0 : b - A 0 = b := by rw [map_zero, sub_zero]
  have hg : 1 ≤ grade A b := by
    rw [grade_eq_card_relevantEigenvalues hA]
    exact Finset.card_pos.2 ⟨0, h0⟩
  set W := (subspace A b (grade A b)).map A
  have hproj : ∀ {m : ℕ} {y : E}, IsMinResidualIterate A b 0 m y →
      (subspace A b m).map A = W → A y = W.starProjection b := by
    intro m y hy hW
    refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
    · rw [← hW]
      have := hy.mem
      rw [sub_zero, hb0] at this
      exact Submodule.mem_map_of_mem this
    · have := hy.residual_mem_orthogonal
      rwa [hb0, hW] at this
  have hAx : A x = W.starProjection b := hproj hx rfl
  have hAx' : A x' = W.starProjection b := hproj hx' (map_subspace_pred_grade_eq hA h0)
  have hres : b - A x' = b - A x := by rw [hAx, hAx']
  refine ⟨hres, ?_, ?_⟩
  · intro h
    exact (hx.residual_grade_eq_zero_iff hA).1 h h0
  · have hmem : b - A x' ∈ subspace A b (grade A b) := by
      have := residual_mem_subspace_succ hx'.mem
      rwa [hb0, Nat.sub_add_cancel hg] at this
    have horth := hx.residual_mem_orthogonal
    rw [hb0, ← hres] at horth
    exact (Submodule.mem_orthogonal _ _).1 horth _ (Submodule.mem_map_of_mem hmem)

end Residual

section Chebyshev

open Polynomial.Chebyshev

/-- **A Chebyshev filter polynomial.** For $0 < a \le c$ and $k \ge 1$ there is a real polynomial
$q$ of degree at most $k$ with $q(0) = 1$, $q(t)^2 \le 1$ on $[0, a]$, and
$|q(t)| \le 2 \rho^k$ on $[a, c]$, where $\rho = (\sqrt{c/a} - 1)/(\sqrt{c/a} + 1)$. For $a < c$
it is the Chebyshev polynomial of $[a, c]$ normalized at $0$,
$q(t) = T_k\big(\frac{c + a - 2t}{c - a}\big) / T_k\big(\frac{c + a}{c - a}\big)$; for $a = c$
it is $1 - t/a$. -/
theorem exists_chebyshev_filter {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℝ[X], q.natDegree ≤ k ∧ q.eval 0 = 1 ∧
      (∀ t, 0 ≤ t → t ≤ a → q.eval t ^ 2 ≤ 1) ∧
      ∀ t, a ≤ t → t ≤ c →
        q.eval t ^ 2 ≤ (2 * ((√(c / a) - 1) / (√(c / a) + 1)) ^ k) ^ 2 := by
  rcases hac.eq_or_lt with rfl | hac
  · refine ⟨1 - C a⁻¹ * X, ?_, by simp, fun t ht0 hta => ?_, fun t hat hta => ?_⟩
    · exact (by compute_degree : (1 - C a⁻¹ * X : ℝ[X]).natDegree ≤ 1).trans hk
    · have h1 : t / a ≤ 1 := (div_le_one ha).2 hta
      have h0 : 0 ≤ t / a := div_nonneg ht0 ha.le
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [← div_eq_inv_mul]
      nlinarith
    · have : t = a := le_antisymm hta hat
      subst this
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, inv_mul_cancel₀ ha.ne', sub_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  set x₀ : ℝ := (c + a) / (c - a)
  have hca : 0 < c - a := sub_pos.2 hac
  have hx₀ : 1 ≤ x₀ := by rw [le_div_iff₀ hca]; linarith
  set T₀ : ℝ := (T ℝ k).eval x₀
  have hT₀ : 1 ≤ T₀ := one_le_eval_T hx₀ k
  have hT₀' : 0 < T₀ := zero_lt_one.trans_le hT₀
  set q : ℝ[X] := C T₀⁻¹ * (T ℝ k).comp (C x₀ - C (2 / (c - a)) * X)
  have heval : ∀ t, q.eval t = (T ℝ k).eval (x₀ - 2 / (c - a) * t) / T₀ := by
    intro t
    simp only [q, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
    ring
  have hbound : 1 / T₀ ≤ 2 * ((√(c / a) - 1) / (√(c / a) + 1)) ^ k := by
    have hκ : 1 < c / a := (one_lt_div ha).2 hac
    have h := Polynomial.Chebyshev.one_div_eval_T_le_two_mul_pow hκ k
    have hx : (c / a + 1) / (c / a - 1) = x₀ := by
      simp only [x₀]
      field_simp
    rwa [hx] at h
  refine ⟨q, ?_, ?_, fun t ht0 hta => ?_, fun t hat htc => ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    have h1 : (C x₀ - C (2 / (c - a)) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    rw [natDegree_T]
    simpa using Nat.mul_le_mul_left k h1
  · rw [heval, mul_zero, sub_zero, div_self hT₀'.ne']
  · rw [heval]
    have hy1 : 1 ≤ x₀ - 2 / (c - a) * t := by
      have : 2 / (c - a) * t ≤ 2 / (c - a) * a := mul_le_mul_of_nonneg_left hta (by positivity)
      have hxa : x₀ - 2 / (c - a) * a = 1 := by
        simp only [x₀]
        field_simp
        ring
      linarith
    have hyx : x₀ - 2 / (c - a) * t ≤ x₀ := by
      have : 0 ≤ 2 / (c - a) * t := by positivity
      linarith
    have hT1 := one_le_eval_T hy1 k
    have hT2 := eval_T_le_eval_T hy1 hyx k
    have h01 : (T ℝ k).eval (x₀ - 2 / (c - a) * t) / T₀ ≤ 1 := (div_le_one hT₀').2 hT2
    have h00 : 0 ≤ (T ℝ k).eval (x₀ - 2 / (c - a) * t) / T₀ := by positivity
    nlinarith
  · rw [heval]
    have hy : |x₀ - 2 / (c - a) * t| ≤ 1 := by
      have e : x₀ - 2 / (c - a) * t = (c + a - 2 * t) / (c - a) := by
        simp only [x₀]
        field_simp
      rw [e, abs_div, abs_of_pos hca, div_le_one hca, abs_le]
      constructor <;> linarith
    have hT := abs_eval_T_real_le_one (k : ℤ) hy
    have h1 : |(T ℝ k).eval (x₀ - 2 / (c - a) * t) / T₀| ≤ 1 / T₀ := by
      rw [abs_div, abs_of_pos hT₀']
      exact div_le_div_of_nonneg_right hT hT₀'.le
    have h2 := h1.trans hbound
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2

/-- For $s \ge 1$, $\theta > 0$ and $k \ge \frac{s}{4}\log\frac{4}{\theta}$:
$\big(2 \big(\frac{s - 1}{s + 1}\big)^k\big)^2 \le \theta$, because
$\frac{s - 1}{s + 1} \le e^{-2/s}$. -/
theorem two_mul_pow_sq_le {s θ : ℝ} (hs : 1 ≤ s) (hθ : 0 < θ) {k : ℕ}
    (hk : s / 4 * Real.log (4 / θ) ≤ k) : (2 * ((s - 1) / (s + 1)) ^ k) ^ 2 ≤ θ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hρ0 : 0 ≤ (s - 1) / (s + 1) := div_nonneg (by linarith) (by linarith)
  have hρ : (s - 1) / (s + 1) ≤ Real.exp (-2 / s) := Real.sub_one_div_add_one_le_exp hs
  have h1 : ((s - 1) / (s + 1)) ^ k ≤ Real.exp (k * (-2 / s)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hρ0 hρ k
  have h2 : (2 * ((s - 1) / (s + 1)) ^ k) ^ 2 ≤ 4 * Real.exp (k * (-4 / s)) := by
    have : Real.exp (k * (-4 / s)) = Real.exp (k * (-2 / s)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [this, mul_pow]
    have := pow_le_pow_left₀ (by positivity) h1 2
    norm_num
    linarith
  refine h2.trans ?_
  have hlog : Real.log (4 / θ) ≤ 4 * k / s := by
    rw [le_div_iff₀ hs0]
    linarith
  have : k * (-4 / s) ≤ Real.log (θ / 4) := by
    rw [show θ / 4 = (4 / θ)⁻¹ by rw [inv_div], Real.log_inv]
    have : (k : ℝ) * (-4 / s) = -(4 * k / s) := by ring
    linarith
  rw [Real.le_log_iff_exp_le (by positivity)] at this
  linarith

end Chebyshev

section Convergence

omit [FiniteDimensional ℝ E] in
/-- The minimal-residual iterate from $0$ lies in the Krylov space $\mathcal{K}_m(A, b)$. -/
theorem IsMinResidualIterate.mem_subspace_of_zero {m : ℕ} {x : E}
    (hx : IsMinResidualIterate A b 0 m x) : x ∈ subspace A b m := by
  have := hx.mem
  rwa [sub_zero, map_zero, sub_zero] at this

/-- For symmetric $A$, a minimal-residual iterate $x$ of $A x = b$ from $0$ at step $m$ and a real
polynomial $p$ with $\deg p \le m$ and $p(0) = 1$:
$$\|b - A x\|^2 \le \sum_{\mu \in \Psi(A, b)} p(\mu)^2 \|P_\mu b\|^2.$$
This is the common core of the proofs of Lemma 4 and Corollary 1 of [liu2023newton]. -/
theorem IsMinResidualIterate.norm_residual_sq_le_sum (hA : A.IsSymmetric) {m : ℕ} {x : E}
    (hx : IsMinResidualIterate A b 0 m x) (p : ℝ[X]) (hp : p.natDegree ≤ m)
    (hp0 : p.eval 0 = 1) :
    ‖b - A x‖ ^ 2 ≤ ∑ μ ∈ relevantEigenvalues A b,
      p.eval μ ^ 2 * ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  have h := hx.norm_residual_le_norm_aeval p (degree_le_of_natDegree_le hp) hp0
  rw [map_zero, sub_zero] at h
  rw [← norm_aeval_apply_sq hA]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- A polynomial filter bound: if $p(\mu)^2 \le 1$ on the relevant eigenvalues outside a set
$S$ and $p(\mu)^2 \le \theta$ on those in $S$, then
$\|b - A x\|^2 \le \sum_{\mu \in \Psi \setminus S} \|P_\mu b\|^2 + \theta \sum_{\mu \in \Psi
\cap S} \|P_\mu b\|^2$. -/
theorem IsMinResidualIterate.norm_residual_sq_le_of_eval_sq_le (hA : A.IsSymmetric) {m : ℕ}
    {x : E} (hx : IsMinResidualIterate A b 0 m x) (p : ℝ[X]) (hp : p.natDegree ≤ m)
    (hp0 : p.eval 0 = 1) (S : ℝ → Prop) [DecidablePred S] {θ : ℝ}
    (h₁ : ∀ μ ∈ relevantEigenvalues A b, ¬ S μ → p.eval μ ^ 2 ≤ 1)
    (h₂ : ∀ μ ∈ relevantEigenvalues A b, S μ → p.eval μ ^ 2 ≤ θ) :
    ‖b - A x‖ ^ 2 ≤ ∑ μ ∈ relevantEigenvalues A b with ¬ S μ,
        ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 +
      θ * ∑ μ ∈ relevantEigenvalues A b with S μ,
        ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  refine (hx.norm_residual_sq_le_sum hA p hp hp0).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ S, add_comm, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun μ hμ => ?_) (Finset.sum_le_sum fun μ hμ => ?_)
  · rw [Finset.mem_filter] at hμ
    exact (mul_le_mul_of_nonneg_right (h₁ μ hμ.1 hμ.2) (by positivity)).trans_eq (one_mul _)
  · rw [Finset.mem_filter] at hμ
    exact mul_le_mul_of_nonneg_right (h₂ μ hμ.1 hμ.2) (by positivity)

open scoped Classical in
/-- **Lemma 4 of [liu2023newton], corrected.** Let $A$ be symmetric, $0 < a \le c$ with
$|\mu| \le c$ for every $\mu \in \Psi(A, b)$, $\kappa = c / a$ and $0 < \theta \le 1$. If
$m \ge \frac{\kappa}{2}\log\frac{4}{\theta} + 1$ and $x$ is a minimal-residual iterate of
$A x = b$ from $0$ at step $m$, then
$$\|b - A x\|^2 \le \sum_{\mu \in \Psi,\, |\mu| < a} \|P_\mu b\|^2 + \theta \sum_{\mu \in \Psi,\,
|\mu| \ge a} \|P_\mu b\|^2.$$

The proof applies `Krylov.IsMinResidualIterate.norm_residual_sq_le_sum` to $q(\mu) =
\tilde q(\mu^2)$, where $\tilde q$ is the Chebyshev filter of $[a^2, c^2]$ of degree
$k = \lfloor m/2 \rfloor$ (`Krylov.exists_chebyshev_filter`): $q(\mu)^2 \le 1$ for $|\mu| \le a$
and $q(\mu)^2 \le 4\rho^{2k}$ for $a \le |\mu| \le c$, with $\rho = (\kappa - 1)/(\kappa + 1) \le
e^{-2/\kappa}$.

The source prints the rate $\sqrt{\max\{\kappa_i^+, \kappa_j^-\}}$ instead of $\kappa$; this is
false. Its proof bounds the positive and the negative part of the spectrum by two different
polynomials, while one polynomial must serve both signs; the rate in $\kappa$ is the classical
one for indefinite problems. -/
theorem IsMinResidualIterate.norm_residual_sq_le_of_abs_le (hA : A.IsSymmetric) {a c θ : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hc : ∀ μ ∈ relevantEigenvalues A b, |μ| ≤ c)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) {m : ℕ} (hm : c / a / 2 * Real.log (4 / θ) + 1 ≤ m)
    {x : E}
    (hx : IsMinResidualIterate A b 0 m x) :
    ‖b - A x‖ ^ 2 ≤ ∑ μ ∈ relevantEigenvalues A b with |μ| < a,
        ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 +
      θ * ∑ μ ∈ relevantEigenvalues A b with a ≤ |μ|,
        ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  have hκ : 1 ≤ c / a := (one_le_div ha).2 hac
  have hlog : 0 < Real.log (4 / θ) :=
    Real.log_pos ((one_lt_div hθ).2 (by linarith))
  have hm2 : 2 ≤ m := by
    have : (1 : ℝ) < m := by nlinarith
    exact_mod_cast this
  have hk : 1 ≤ m / 2 := (Nat.le_div_iff_mul_le two_pos).2 hm2
  obtain ⟨q, hqdeg, hq0, hq1, hq2⟩ :=
    exists_chebyshev_filter (pow_pos ha 2) (pow_le_pow_left₀ ha.le hac 2) hk
  have hsq : √(c ^ 2 / a ^ 2) = c / a := by
    rw [← div_pow, Real.sqrt_sq (div_nonneg (ha.le.trans hac) ha.le)]
  have hkm : c / a / 4 * Real.log (4 / θ) ≤ ((m / 2 : ℕ) : ℝ) := by
    have h2 : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    linarith
  have hθq := two_mul_pow_sq_le hκ hθ hkm
  have hle := hx.norm_residual_sq_le_of_eval_sq_le hA (q.comp (X ^ 2)) ?_ ?_ (fun μ => a ≤ |μ|)
    (θ := θ) (fun μ _ hμ => ?_) (fun μ hμ hμa => ?_)
  · convert hle using 3
    exact Finset.filter_congr fun μ _ => not_le.symm
  · refine natDegree_comp_le.trans ?_
    rw [natDegree_X_pow]
    omega
  · rw [eval_comp, eval_pow, eval_X, zero_pow two_ne_zero, hq0]
  · rw [eval_comp, eval_pow, eval_X]
    refine hq1 _ (sq_nonneg _) ?_
    rw [← sq_abs μ]
    exact pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hμ).le 2
  · rw [eval_comp, eval_pow, eval_X]
    have h := hq2 (μ ^ 2) (by rw [← sq_abs μ]; exact pow_le_pow_left₀ ha.le hμa 2)
      (by rw [← sq_abs μ]; exact pow_le_pow_left₀ (abs_nonneg _) (hc μ hμ) 2)
    rw [hsq] at h
    exact h.trans hθq

open scoped Classical in
/-- **Corollary 1 of [liu2023newton], corrected** (and Lemma 4 for $\psi_- = 0$). Let $A$ be
symmetric with every $\mu \in \Psi(A, b)$ nonnegative, $0 < a \le c$ with $\mu \le c$ for
$\mu \in \Psi(A, b)$, $\kappa = c/a$ and $0 < \theta \le 1$. If
$m \ge \frac{\sqrt\kappa}{4}\log\frac{4}{\theta}$ and $x$ is a minimal-residual iterate of
$A x = b$ from $0$ at step $m$, then
$$\|b - A x\|^2 \le \sum_{\mu \in \Psi,\, \mu < a} \|P_\mu b\|^2 + \theta \sum_{\mu \in \Psi,\,
\mu \ge a} \|P_\mu b\|^2.$$

The proof uses the Chebyshev polynomial of $[a, c]$ normalized at $0$
(`Krylov.exists_chebyshev_filter`): $0 < q \le 1$ on $[0, a]$ and $|q| \le 2\rho^m$ on $[a, c]$,
$\rho = (\sqrt\kappa - 1)/(\sqrt\kappa + 1)$. The mirror statement for nonpositive $\Psi$ follows
by applying this to $-A$. The source states the corollary without the hypothesis that no
relevant eigenvalue is negative, which cannot be dropped. -/
theorem IsMinResidualIterate.norm_residual_sq_le_of_nonneg (hA : A.IsSymmetric) {a c θ : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hnn : ∀ μ ∈ relevantEigenvalues A b, 0 ≤ μ)
    (hc : ∀ μ ∈ relevantEigenvalues A b, μ ≤ c) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {m : ℕ}
    (hm : √(c / a) / 4 * Real.log (4 / θ) ≤ m) {x : E} (hx : IsMinResidualIterate A b 0 m x) :
    ‖b - A x‖ ^ 2 ≤ ∑ μ ∈ relevantEigenvalues A b with μ < a,
        ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 +
      θ * ∑ μ ∈ relevantEigenvalues A b with a ≤ μ,
        ‖(Module.End.eigenspace A μ).starProjection b‖ ^ 2 := by
  have hκ : 1 ≤ √(c / a) := Real.one_le_sqrt.2 ((one_le_div ha).2 hac)
  have hlog : 0 < Real.log (4 / θ) :=
    Real.log_pos ((one_lt_div hθ).2 (by linarith))
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this
  obtain ⟨q, hqdeg, hq0, hq1, hq2⟩ := exists_chebyshev_filter ha hac hm1
  have hθq := two_mul_pow_sq_le hκ hθ hm
  have hle := hx.norm_residual_sq_le_of_eval_sq_le hA q hqdeg hq0 (fun μ => a ≤ μ) (θ := θ)
    (fun μ hμ hμa => hq1 μ (hnn μ hμ) (not_le.1 hμa).le)
    (fun μ hμ hμa => (hq2 μ hμa (hc μ hμ)).trans hθq)
  convert hle using 3
  exact Finset.filter_congr fun μ _ => not_le.symm

/-- The projection `Krylov.relevantProjection A b` is symmetric. -/
theorem inner_relevantProjection_left_eq_right (u v : E) :
    ⟪relevantProjection A b u, v⟫ = ⟪u, relevantProjection A b v⟫ :=
  Submodule.inner_starProjection_left_eq_right _ u v

/-- **Lemma 5 of [liu2023newton].** Let $A$ be symmetric, $x$ a minimal-residual iterate of
$A x = b$ from $0$ at step $m$, $r = b - A x$, $P$ = `Krylov.relevantProjection A b`, $L \ge 0$
with $|\mu| \le L$ for every nonzero $\mu \in \Psi(A, b)$, and $\eta > 0$. If
$\|P r\|^2 \le \frac{\eta^2}{L^2 + \eta^2}\|P b\|^2$, then $\|A r\| \le \eta \|A x\|$, the
inexactness condition (6) of [liu2023newton].

The proof uses $\|P b\|^2 = \|P r\|^2 + \|A x\|^2$ (since $P r = P b - A x$ and $P r \perp A x$)
and $\|A r\| \le L \|P r\|$ (`Krylov.norm_apply_le_mul_norm_relevantProjection`). The source
states the lemma with $L = \|U^\top A U\|$; any upper bound works. -/
theorem norm_apply_residual_le_of_norm_relevantProjection_le (hA : A.IsSymmetric) {m : ℕ}
    {x : E} (hx : IsMinResidualIterate A b 0 m x) {L η : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ μ ∈ relevantEigenvalues A b, μ ≠ 0 → |μ| ≤ L) (hη : 0 < η)
    (h : ‖relevantProjection A b (b - A x)‖ ^ 2 ≤
      η ^ 2 / (L ^ 2 + η ^ 2) * ‖relevantProjection A b b‖ ^ 2) :
    ‖A (b - A x)‖ ≤ η * ‖A x‖ := by
  have hxK := hx.mem_subspace_of_zero
  have hPAx := relevantProjection_apply_of_mem_subspace hA hxK
  have hPr : relevantProjection A b (b - A x) = relevantProjection A b b - A x := by
    rw [map_sub, hPAx]
  have horth : ⟪relevantProjection A b (b - A x), A x⟫ = 0 := by
    rw [inner_relevantProjection_left_eq_right, hPAx]
    have := hx.residual_mem_orthogonal
    rw [map_zero, sub_zero] at this
    exact (Submodule.mem_orthogonal' _ _).1 this _ (Submodule.mem_map_of_mem hxK)
  have hpyth : ‖relevantProjection A b b‖ ^ 2 =
      ‖relevantProjection A b (b - A x)‖ ^ 2 + ‖A x‖ ^ 2 := by
    have : relevantProjection A b b = relevantProjection A b (b - A x) + A x := by
      rw [hPr, sub_add_cancel]
    rw [this, norm_add_sq_real, horth, mul_zero, add_zero]
  have hrK : b - A x ∈ subspace A b (m + 1) := by
    have := residual_mem_subspace_succ hx.mem
    rwa [map_zero, sub_zero] at this
  have hAr := norm_apply_le_mul_norm_relevantProjection hA hrK hL0 hL
  have hden : 0 < L ^ 2 + η ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, hpyth] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h1 : ‖A (b - A x)‖ ^ 2 ≤ L ^ 2 * ‖relevantProjection A b (b - A x)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hAr 2
  rw [mul_pow]
  nlinarith

end Convergence

end Krylov

namespace Lanczos

open Krylov Polynomial.Chebyshev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The smallest Ritz value is at most a Rayleigh quotient on the Krylov space.** For symmetric
`A : E →L[ℝ] E`, $b \in E$ and a real polynomial $p$ with $\deg p < m$ and $p(A) b \ne 0$:
$$\xi_{\min}(A, b, m) \le \frac{\sum_{\mu \in \Psi(A, b)} \mu\, p(\mu)^2 \|P_\mu b\|^2}
{\sum_{\mu \in \Psi(A, b)} p(\mu)^2 \|P_\mu b\|^2},$$
the Rayleigh quotient of $p(A) b \in \mathcal{K}_m(A, b)$. This is the first step of the proof of
Lemma 6 of [liu2023newton]. -/
theorem minRitz_le_of_aeval {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (b : E)
    {m : ℕ} {p : ℝ[X]} (hp : p.natDegree < m) (hpb : aeval (A : E →ₗ[ℝ] E) p b ≠ 0) :
    minRitz A b m ≤
      (∑ μ ∈ relevantEigenvalues (A : E →ₗ[ℝ] E) b,
        μ * p.eval μ ^ 2 *
          ‖(Module.End.eigenspace (A : E →ₗ[ℝ] E) μ).starProjection b‖ ^ 2) /
      ∑ μ ∈ relevantEigenvalues (A : E →ₗ[ℝ] E) b,
        p.eval μ ^ 2 *
          ‖(Module.End.eigenspace (A : E →ₗ[ℝ] E) μ).starProjection b‖ ^ 2 := by
  have hz : aeval (A : E →ₗ[ℝ] E) p b ∈ subspace (A : E →ₗ[ℝ] E) b m :=
    aeval_apply_mem_subspace _ b (degree_le_natDegree.trans_lt (by exact_mod_cast hp))
  have h := minRitz_mul_norm_sq_le (A := A) hz
  have hpos : 0 < ‖aeval (A : E →ₗ[ℝ] E) p b‖ ^ 2 := by
    have := norm_pos_iff.2 hpb
    positivity
  rw [norm_aeval_apply_sq hA] at hpos
  rw [le_div_iff₀ hpos, ← norm_aeval_apply_sq hA, ← inner_apply_aeval_apply hA]
  exact h

open scoped Classical in
/-- **Detection of nonpositive curvature in the Krylov space** (Corollary 2 of [liu2023newton],
new proof). Let `A : E →L[ℝ] E` be symmetric, $\lambda_1 > 0$ an upper bound of
$\Psi(A, b)$, and $\lambda \in \Psi(A, b)$ with $\lambda < 0$. Put
$\kappa = \lambda_1 / (-\lambda)$, $W = \sum_{\mu \in \Psi, \mu \ne 0} \|P_\mu b\|^2$ and
$\nu = \sum_{\mu \in \Psi, \mu \le \lambda} \|P_\mu b\|^2 / W$ ((13)–(14) of [liu2023newton]). If
$m \ge 1$ and
$$m \ge \frac{\sqrt{\kappa + 1}}{4} \log\Big(4\kappa \frac{1 - \nu}{\nu}\Big) + 1,$$
then $\xi_{\min}(A, b, m) \le 0$; in particular $A$ is not positive definite on
$\mathcal{K}_m(A, b)$ (`Krylov.isStrictlyCopositiveOn_subspace_iff_minRitz_pos`).

The proof applies `Lanczos.minRitz_le_of_aeval` to $p(x) = T_{m-1}(1 - 2x/\lambda_1)$: $|p| \le 1$
on $[0, \lambda_1]$, $p$ is at least $1$ and decreasing on $(-\infty, 0]$, and
$p(\lambda) \ge \frac12 \rho^{-(m-1)}$ with $\rho = (\sqrt{\kappa + 1} - 1)/(\sqrt{\kappa + 1} + 1)
\le e^{-2/\sqrt{\kappa + 1}}$. Then
$\sum_\mu \mu\, p(\mu)^2 \|P_\mu b\|^2 \le \lambda_1 (1 - \nu) W +
\lambda p(\lambda)^2 \nu W \le 0$.

The source takes $\lambda_1 = \max \Psi(A, b)$; any positive upper bound works. The proof replaces
Lemma 6 of the source, which is false, and holds for every negative relevant $\lambda$ and every
$\psi_0$. -/
theorem minRitz_nonpos_of_le {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {b : E}
    {lam₁ lam : ℝ} (hlam₁ : 0 < lam₁)
    (hle : ∀ μ ∈ relevantEigenvalues (A : E →ₗ[ℝ] E) b, μ ≤ lam₁)
    (hlam : lam ∈ relevantEigenvalues (A : E →ₗ[ℝ] E) b) (hlam0 : lam < 0) {κ ν : ℝ}
    (hκ : κ = lam₁ / -lam)
    (hν : ν = (∑ μ ∈ relevantEigenvalues (A : E →ₗ[ℝ] E) b with μ ≤ lam,
        ‖(Module.End.eigenspace (A : E →ₗ[ℝ] E) μ).starProjection b‖ ^ 2) /
      ∑ μ ∈ relevantEigenvalues (A : E →ₗ[ℝ] E) b with μ ≠ 0,
        ‖(Module.End.eigenspace (A : E →ₗ[ℝ] E) μ).starProjection b‖ ^ 2)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : √(κ + 1) / 4 * Real.log (4 * κ * (1 - ν) / ν) + 1 ≤ m) :
    minRitz A b m ≤ 0 := by
  set B : E →ₗ[ℝ] E := (A : E →ₗ[ℝ] E)
  set Ψ := relevantEigenvalues B b
  set w : ℝ → ℝ := fun μ => ‖(Module.End.eigenspace B μ).starProjection b‖ ^ 2 with hw
  have hw0 : ∀ μ, 0 ≤ w μ := fun μ => by positivity
  have hwlam : 0 < w lam := norm_sq_pos_of_mem hlam
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos hlam₁ (by linarith)
  have hl0 : lam ≠ 0 := hlam0.ne
  have hl0' : -lam ≠ 0 := neg_ne_zero.2 hl0
  have hl1 : lam₁ ≠ 0 := hlam₁.ne'
  set k := m - 1
  set p : ℝ[X] := (T ℝ k).comp (C 1 - C (2 / lam₁) * X)
  have heval : ∀ t, p.eval t = (T ℝ k).eval (1 - 2 / lam₁ * t) := fun t => by
    simp [p]
  have hpdeg : p.natDegree < m := by
    have h1 : (C 1 - C (2 / lam₁) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    refine natDegree_comp_le.trans_lt ?_
    rw [natDegree_T]
    have := Nat.mul_le_mul_left k h1
    simp only [Int.natAbs_natCast, mul_one] at this ⊢
    omega
  -- the value at `lam`
  have harg : 1 - 2 / lam₁ * lam = (κ + 1 + 1) / (κ + 1 - 1) := by
    have : (κ + 1 + 1) / (κ + 1 - 1) = 1 + 2 / κ := by
      rw [add_sub_cancel_right, add_assoc, add_div, div_self hκ0.ne', one_add_one_eq_two]
    rw [this, hκ, div_div_eq_mul_div]
    ring
  have harg1 : 1 ≤ 1 - 2 / lam₁ * lam := by
    have : 2 / lam₁ * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hlam0.le
    linarith
  have hplam1 : 1 ≤ p.eval lam := by rw [heval]; exact one_le_eval_T harg1 k
  -- the bounds on each term
  have hpos : ∀ μ ∈ Ψ, ¬ μ ≤ lam → μ * p.eval μ ^ 2 ≤ lam₁ := by
    intro μ hμ _
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · have := mul_nonpos_of_nonpos_of_nonneg hμ0 (sq_nonneg (p.eval μ))
      linarith
    · have hμ1 := hle μ hμ
      have hy : |1 - 2 / lam₁ * μ| ≤ 1 := by
        rw [abs_le]
        have : 2 / lam₁ * μ ≤ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hlam₁]
          linarith
        constructor <;> nlinarith [mul_pos (div_pos two_pos hlam₁) hμ0]
      have hT := abs_eval_T_real_le_one (k : ℤ) hy
      rw [← heval] at hT
      have : p.eval μ ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (p.eval μ)]
      nlinarith
  have hneg : ∀ μ ∈ Ψ, μ ≤ lam → μ * p.eval μ ^ 2 ≤ lam * p.eval lam ^ 2 := by
    intro μ _ hμ
    have hmono : p.eval lam ≤ p.eval μ := by
      rw [heval, heval]
      refine eval_T_le_eval_T harg1 ?_ k
      have : 2 / lam₁ * μ ≤ 2 / lam₁ * lam := mul_le_mul_of_nonneg_left hμ (by positivity)
      linarith
    have h2 : p.eval lam ^ 2 ≤ p.eval μ ^ 2 := pow_le_pow_left₀ (by linarith) hmono 2
    nlinarith
  -- the sums
  set Ψ' := Ψ.filter (· ≠ 0)
  set N := ∑ μ ∈ Ψ' with μ ≤ lam, w μ
  set R := ∑ μ ∈ Ψ' with ¬ μ ≤ lam, w μ
  have hN' : ∑ μ ∈ Ψ with μ ≤ lam, w μ = N := by
    simp only [N, Ψ', Finset.filter_filter]
    congr 1
    exact Finset.filter_congr fun μ _ => ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
  have hW : ∑ μ ∈ Ψ with μ ≠ 0, w μ = N + R :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hN : 0 < N := by
    refine lt_of_lt_of_le hwlam (Finset.single_le_sum (fun μ _ => hw0 μ) ?_)
    simp only [Ψ', Finset.mem_filter]
    exact ⟨⟨hlam, hlam0.ne⟩, le_rfl⟩
  have hR : 0 ≤ R := Finset.sum_nonneg fun μ _ => hw0 μ
  rw [hN', hW] at hν
  have hy : 4 * κ * (1 - ν) / ν = 4 * κ * R / N := by
    rw [hν]
    field_simp
    ring
  rw [hy] at hm
  -- the key inequality `κ R ≤ p(lam)² N`
  have hkey : κ * R ≤ p.eval lam ^ 2 * N := by
    rcases hR.eq_or_lt with hR0 | hR0
    · rw [← hR0, mul_zero]
      positivity
    have hs : 1 ≤ √(κ + 1) := Real.one_le_sqrt.2 (by linarith)
    have hθ : 0 < N / (κ * R) := by positivity
    have hk : √(κ + 1) / 4 * Real.log (4 / (N / (κ * R))) ≤ k := by
      have : 4 / (N / (κ * R)) = 4 * κ * R / N := by field_simp
      rw [this]
      have : ((k : ℕ) : ℝ) = m - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
      rw [this]
      linarith
    have h1 := Krylov.two_mul_pow_sq_le hs hθ hk
    have h2 := Polynomial.Chebyshev.one_div_eval_T_le_two_mul_pow
      (κ := κ + 1) (by linarith) k
    rw [← harg, ← heval] at h2
    have h3 : (1 / p.eval lam) ^ 2 ≤ N / (κ * R) :=
      (pow_le_pow_left₀ (by positivity) h2 2).trans h1
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h3
    nlinarith
  -- the Rayleigh quotient of `p(A) b` is nonpositive
  have hnum : ∑ μ ∈ Ψ, μ * p.eval μ ^ 2 * w μ ≤ 0 := by
    have e1 :
        ∑ μ ∈ Ψ, μ * p.eval μ ^ 2 * w μ = ∑ μ ∈ Ψ', μ * p.eval μ ^ 2 * w μ := by
      refine (Finset.sum_filter_of_ne fun μ _ h => ?_).symm
      rintro rfl
      simp at h
    rw [e1, ← Finset.sum_filter_add_sum_filter_not Ψ' (· ≤ lam)]
    have h1 :
        ∑ μ ∈ Ψ' with μ ≤ lam, μ * p.eval μ ^ 2 * w μ ≤ lam * p.eval lam ^ 2 * N := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun μ hμ => ?_
      simp only [Ψ', Finset.mem_filter] at hμ
      exact mul_le_mul_of_nonneg_right (hneg μ hμ.1.1 hμ.2) (hw0 μ)
    have h2 : ∑ μ ∈ Ψ' with ¬ μ ≤ lam, μ * p.eval μ ^ 2 * w μ ≤ lam₁ * R := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun μ hμ => ?_
      simp only [Ψ', Finset.mem_filter] at hμ
      exact mul_le_mul_of_nonneg_right (hpos μ hμ.1.1 hμ.2) (hw0 μ)
    have hlam₁' : lam₁ = κ * -lam := by
      rw [hκ, div_mul_cancel₀ _ hl0']
    have : lam₁ * R ≤ -lam * (p.eval lam ^ 2 * N) := by
      rw [hlam₁', mul_comm κ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hkey (by linarith)
    linarith
  have hpb : aeval B p b ≠ 0 := by
    intro h0
    have h := norm_aeval_apply_sq hA p b
    rw [h0, norm_zero, zero_pow two_ne_zero] at h
    have : p.eval lam ^ 2 * w lam ≤ ∑ μ ∈ Ψ, p.eval μ ^ 2 * w μ :=
      Finset.single_le_sum (f := fun μ => p.eval μ ^ 2 * w μ) (fun μ _ => by positivity) hlam
    have : 0 < p.eval lam ^ 2 * w lam := by
      have : 0 < p.eval lam := by linarith
      positivity
    linarith
  exact (minRitz_le_of_aeval hA b hpdeg hpb).trans (div_nonpos_of_nonpos_of_nonneg hnum
    (Finset.sum_nonneg fun μ _ => by positivity))

end Lanczos
