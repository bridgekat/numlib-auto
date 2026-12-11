/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.ComplexSymmetric
import Numlib.NumericalLinearAlgebra.Krylov.Singular

/-!
# Pseudoinverse solutions from MINRES: the minimum-norm refinement

Let $E$ be an inner product space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, $A : E \to E$
linear and $b \in E$. On an incompatible system ($b \notin \operatorname{range} A$) the final
MINRES iterate $x_g$ is a least-squares solution of $Ax = b$, but in general not the minimum-norm
one, the pseudoinverse solution $A^+ b$. The **minimum-norm (MN) refinement** of
[liu2025obtaining] removes the component of $x_g$ along the residual $r_g = b - Ax_g$:
$$\hat x^+ = x_g - \frac{\langle r_g, x_g \rangle}{\|r_g\|^2}\, r_g,$$
the orthogonal projection of $x_g$ onto $r_g^\perp$. For symmetric $A$ this is the minimum-norm
least-squares solution (Theorem 2.2 of [liu2025obtaining]), and for $A$ complex symmetric with
respect to a conjugation $C$ the same holds with $C r_g = \bar r_g$ in place of $r_g$ (Theorem
2.7). At every step $m$, with no hypothesis on $A$, the refinement of the minimal-residual iterate
$x_m$ is the orthogonal projection of $x_m$ onto $A\mathcal{K}_m(A, b)$ (Proposition 2.4), and in
the complex-symmetric setting the refinement with $C r_m$ is the projection onto
$CAC\,\mathcal{S}_m(A, b)$, that is $\bar A\,\mathcal{S}_m(A, b)$ for matrices (Proposition 2.9).

## Main definitions

* `Krylov.mnRefine`: the MN refinement $x - (\langle u, x \rangle / \|u\|^2)\, u$ of $x$ along
  $u$.

## Main results

* `Krylov.mnRefine_eq`: the formula for the refinement; it is $x$ when $u = 0$.
* `Krylov.IsMinResidualIterate.mnRefine_eq_starProjection`: Proposition 2.4.
* `Krylov.IsMinResidualIterate.isMinNormLeastSquaresSolution_mnRefine`: Theorem 2.2.
* `Krylov.IsMinResidualIterate.isMinNormMinResidualIterate_mnRefine`: at the grade, the refined
  MINRES iterate is the MINRES-QLP iterate.
* `Krylov.sub_mem_span_residual_of_mem_fullSubspace`: Remark 2.3.
* `Krylov.IsSaundersMinResidualIterate.mnRefine_conj_eq_starProjection`: Proposition 2.9.
* `Krylov.IsSaundersMinResidualIterate.isMinNormLeastSquaresSolution_mnRefine`: Theorem 2.7.

## Proof outline

All four results have the same pattern: $x \in \mathbb{K} u + U$ with $u \perp U$, where
$U = A\mathcal{K}_m(A, b)$ and $u = r$ (respectively $U = CAC\,\mathcal{S}_m(A, b)$ and $u = Cr$),
so the projections of $x$ onto $u^\perp$ and onto $U$ agree
(`Submodule.starProjection_orthogonal_span_singleton_eq`). This needs no symmetry: for instance
$x \in \mathcal{K}_m \le \mathbb{K} b + A\mathcal{K}_m$ and $b = r + Ax$. At the grade, symmetry
gives $U \le (\ker A)^\perp$ and $u \in \ker A$, and
`LinearMap.isMinNormLeastSquaresSolution_starProjection_orthogonal` turns the projection into the
minimum-norm least-squares solution.

## Implementation notes

* `Krylov.mnRefine 𝕜 u x` is defined as the projection `(𝕜 ∙ u)ᗮ.starProjection x`. Since division
  by $0$ is $0$ in Lean, the formula `Krylov.mnRefine_eq` also covers $u = 0$, where the
  refinement is $x$. So the two cases $r_g = 0$ and $r_g \ne 0$ of Theorems 2.2 and 2.7 are one
  statement here.
* The theorems are stated for every minimal-residual iterate (`Krylov.IsMinResidualIterate` from
  $x_0 = 0$, or `Krylov.IsSaundersMinResidualIterate`) at a step $m$ at least the grade, so they
  apply to the output of any implementation of MINRES. At the grade these iterates form a coset of
  $\mathcal{K}_m \cap \ker A$, and the refinement does not see the difference.
-/

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace Krylov

open InnerProductSpace

/-! ### The refinement -/

variable (𝕜) in
/-- The **minimum-norm (MN) refinement** of $x \in E$ along $u \in E$: the orthogonal projection
of $x$ onto $u^\perp = (\mathbb{K} u)^\perp$,
$$\operatorname{mnRefine}(u, x) = x - \frac{\langle u, x \rangle}{\|u\|^2}\, u
  = \Bigl(I - \frac{u u^*}{\|u\|^2}\Bigr) x$$
(`Krylov.mnRefine_eq`), which is $x$ when $u = 0$.

With $u = r_g$ this is the refinement (2.2) of [liu2025obtaining], with $u = r_t$ the vector
(2.3), and with $u = \bar r_g$ the refinement (2.5) for complex-symmetric systems. The definition
is `(𝕜 ∙ u)ᗮ.starProjection x`. -/
noncomputable def mnRefine (u x : E) : E :=
  (𝕜 ∙ u)ᗮ.starProjection x

/-- The MN refinement is the orthogonal projection onto $u^\perp$. -/
theorem mnRefine_def (u x : E) : mnRefine 𝕜 u x = (𝕜 ∙ u)ᗮ.starProjection x :=
  rfl

/-- The **formula for the MN refinement**: for all $u, x \in E$,
$$\operatorname{mnRefine}(u, x) = x - \frac{\langle u, x \rangle}{\|u\|^2}\, u.$$
For $u = 0$ the quotient is $0$ by the convention of division by zero, and both sides are $x$. -/
theorem mnRefine_eq (u x : E) :
    mnRefine 𝕜 u x = x - (⟪u, x⟫_𝕜 / ((‖u‖ ^ 2 : ℝ) : 𝕜)) • u := by
  rw [mnRefine_def, Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]

/-- The MN refinement along $0$ is the identity: $\operatorname{mnRefine}(0, x) = x$. -/
@[simp]
theorem mnRefine_zero_left (x : E) : mnRefine 𝕜 (0 : E) x = x := by
  simp [mnRefine_eq]

/-- The MN refinement removes a multiple of $u$: $x - \operatorname{mnRefine}(u, x) \in
\mathbb{K} u$. -/
theorem sub_mnRefine_mem_span (u x : E) : x - mnRefine 𝕜 u x ∈ 𝕜 ∙ u := by
  rw [mnRefine_eq, sub_sub_cancel]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

/-! ### Hermitian systems -/

/-- If $x \in \mathcal{K}_m(A, b)$, then $x \in \mathbb{K}(b - Ax) + A\mathcal{K}_m(A, b)$. This
is the decomposition behind Proposition 2.4 of [liu2025obtaining]. -/
theorem mem_span_residual_sup_map {A : E →ₗ[𝕜] E} {b x : E} {m : ℕ}
    (hx : x ∈ subspace A b m) : x ∈ (𝕜 ∙ (b - A x)) ⊔ (subspace A b m).map A := by
  have hAx : A x ∈ (subspace A b m).map A := Submodule.mem_map_of_mem hx
  have hle : subspace A b (m + 1) ≤ (𝕜 ∙ (b - A x)) ⊔ (subspace A b m).map A := by
    rw [subspace_succ_eq_span_singleton_sup_map]
    refine sup_le ?_ le_sup_right
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have h := Submodule.add_mem_sup (Submodule.mem_span_singleton_self (b - A x)) hAx
    rwa [sub_add_cancel] at h
  exact hle (subspace_mono A b m.le_succ hx)

/-- For symmetric $A$, the range of $A$ is orthogonal to its kernel:
$\operatorname{range} A \le (\ker A)^\perp$. This is
`LinearMap.IsSymmetric.range_le_orthogonal_ker`. -/
theorem range_le_orthogonal_ker_of_isSymmetric {A : E →ₗ[𝕜] E} (hA : A.IsSymmetric) :
    LinearMap.range A ≤ (LinearMap.ker A)ᗮ :=
  hA.range_le_orthogonal_ker

namespace IsMinResidualIterate

variable {A : E →ₗ[𝕜] E} {b x : E} {m : ℕ}

/-- A minimal-residual iterate from $x_0 = 0$ at step $m$ lies in $\mathcal{K}_m(A, b)$ and its
residual is orthogonal to $A\mathcal{K}_m(A, b)$. -/
private theorem mem_and_orth (hx : IsMinResidualIterate A b 0 m x) :
    x ∈ subspace A b m ∧ b - A x ∈ ((subspace A b m).map A)ᗮ := by
  have hx' := isMinResidual_of_isMinResidualIterate_zero hx
  exact ⟨by simpa using hx'.mem, hx'.isPetrovGalerkin.orth⟩

/-- **Proposition 2.4** of [liu2025obtaining]. Let $A : E \to E$ be linear, $b \in E$, and let $x$
be a minimal-residual iterate from $x_0 = 0$ at step $m$, with residual $r = b - Ax$. Then the MN
refinement of $x$ is the orthogonal projection of $x$ onto $A\mathcal{K}_m(A, b)$:
$$x - \frac{\langle r, x \rangle}{\|r\|^2}\, r = P_{A\mathcal{K}_m(A, b)}\, x.$$

**Generalization.** The source states this for Hermitian $A$ and $t \le g$; no symmetry and no
bound on $m$ are needed.

The left side is `Krylov.mnRefine 𝕜 (b - A x) x`. The proof: $x \in \mathcal{K}_m \le
\mathbb{K} b + A\mathcal{K}_m = \mathbb{K} r + A\mathcal{K}_m$ and $r \perp A\mathcal{K}_m$. -/
theorem mnRefine_eq_starProjection (hx : IsMinResidualIterate A b 0 m x) :
    mnRefine 𝕜 (b - A x) x = ((subspace A b m).map A).starProjection x := by
  obtain ⟨hxm, horth⟩ := hx.mem_and_orth
  exact ((subspace A b m).map A).starProjection_orthogonal_span_singleton_eq horth
    (mem_span_residual_sup_map hxm)

/-- **Theorem 2.2** of [liu2025obtaining] (MN refinement for Hermitian systems). Let $E$ be
finite-dimensional, let $A : E \to E$ be symmetric, let $b \in E$, let $m$ be at least the grade
$g$ of $b$ (`Krylov.grade A b`), and let $x$ be a minimal-residual iterate from $x_0 = 0$ at step
$m$, with residual $r = b - Ax$. Then
$$\hat x^+ = x - \frac{\langle r, x \rangle}{\|r\|^2}\, r$$
is the minimum-norm least-squares solution of $Ax = b$, that is, $A^+ b$. If $r = 0$, then
$\hat x^+ = x$ (`Krylov.mnRefine_zero_left`).

The left side is `Krylov.mnRefine 𝕜 (b - A x) x`. The statement holds for every minimal-residual
iterate at the grade, in particular for the final iterate of MINRES. The residual is in
$\ker A$ (`Krylov.IsMinResidualIterate.apply_residual_eq_zero_of_grade_le`),
$A\mathcal{K}_m \le \operatorname{range} A \le (\ker A)^\perp$, and the proof concludes by
`LinearMap.isMinNormLeastSquaresSolution_starProjection_orthogonal`. -/
theorem isMinNormLeastSquaresSolution_mnRefine [FiniteDimensional 𝕜 E] (hA : A.IsSymmetric)
    (hm : grade A b ≤ m) (hx : IsMinResidualIterate A b 0 m x) :
    A.IsMinNormLeastSquaresSolution b (mnRefine 𝕜 (b - A x) x) := by
  obtain ⟨hxm, -⟩ := hx.mem_and_orth
  refine LinearMap.isMinNormLeastSquaresSolution_starProjection_orthogonal
    (LinearMap.isLeastSquaresSolution_iff_residual_mem_orthogonal.2
      (hx.residual_mem_orthogonal_range_of_grade_le hA hm))
    (hx.apply_residual_eq_zero_of_grade_le hA hm) ?_
  have hle : (subspace A b m).map A ≤ (LinearMap.ker A)ᗮ :=
    LinearMap.map_le_range.trans (range_le_orthogonal_ker_of_isSymmetric hA)
  exact sup_le_sup_left hle _ (mem_span_residual_sup_map hxm)

/-- Let $A$ be symmetric, let $b$ have a finite-dimensional full Krylov space, and let $m$ be at
least the grade. Then the residual of a minimal-residual iterate from $x_0 = 0$ at step $m$ lies in
$\mathcal{K}_m(A, b) \cap \ker A$. -/
theorem residual_mem_subspace_inf_ker [FiniteDimensional 𝕜 (fullSubspace A b)]
    (hA : A.IsSymmetric) (hm : grade A b ≤ m) (hx : IsMinResidualIterate A b 0 m x) :
    b - A x ∈ subspace A b m ⊓ LinearMap.ker A := by
  refine ⟨?_, hx.apply_residual_eq_zero_of_grade_le hA hm⟩
  have h := residual_mem_subspace_succ (A := A) (b := b) (x₀ := 0) (m := m) (x := x)
    (by rw [sub_zero, map_zero, sub_zero]; exact hx.mem_and_orth.1)
  rw [map_zero, sub_zero, subspace_eq_of_grade_le A b (hm.trans m.le_succ)] at h
  rwa [subspace_eq_of_grade_le A b hm]

/-- **The refined MINRES iterate is the MINRES-QLP iterate.** Under the hypotheses of
`Krylov.IsMinResidualIterate.isMinNormLeastSquaresSolution_mnRefine` ($E$ finite-dimensional, $A$
symmetric, $m$ at least the grade, $x$ a minimal-residual iterate from $x_0 = 0$ at step $m$,
$r = b - Ax$), the MN refinement
$$x - \frac{\langle r, x \rangle}{\|r\|^2}\, r$$
is the minimum-norm minimal-residual iterate at step $m$ (`Krylov.IsMinNormMinResidualIterate`),
the iterate of MINRES-QLP.

The refinement differs from $x$ by a multiple of $r \in \mathcal{K}_m \cap \ker A$, so it is again
a minimal-residual iterate; every minimal-residual iterate at the grade is a least-squares
solution, and the refinement is the least-squares solution of least norm.

This is the exact-arithmetic fact behind the observation in the empirical Remark 4.1 of
[liu2025obtaining] that MINRES and MINRES-QLP agree after the MN refinement. -/
theorem isMinNormMinResidualIterate_mnRefine [FiniteDimensional 𝕜 E] (hA : A.IsSymmetric)
    (hm : grade A b ≤ m) (hx : IsMinResidualIterate A b 0 m x) :
    IsMinNormMinResidualIterate A b 0 m (mnRefine 𝕜 (b - A x) x) := by
  have hmin := hx.isMinNormLeastSquaresSolution_mnRefine hA hm
  refine ⟨(isMinResidualIterate_iff_sub_mem hx).2 ?_, fun y hy => hmin.2 y ?_⟩
  · have hr := hx.residual_mem_subspace_inf_ker hA hm
    rw [map_zero, sub_zero]
    rw [mnRefine_eq, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hr)
  · exact LinearMap.isLeastSquaresSolution_iff_residual_mem_orthogonal.2
      (hy.residual_mem_orthogonal_range_of_grade_le hA hm)

end IsMinResidualIterate

/-- **Remark 2.3** of [liu2025obtaining]. Let $E$ be finite-dimensional, let $A : E \to E$ be
symmetric and $b \in E$, and let $x$ be a least-squares solution of $Ax = b$ that lies in the full
Krylov space $\mathcal{K}(A, b) = \operatorname{span}\{A^i b : i \in \mathbb{N}\}$. If $x^+$ is the
minimum-norm least-squares solution, then
$$x - x^+ \in \mathbb{K}(b - Ax),$$
that is, $x = x^+ + \alpha r$ for a scalar $\alpha$ and $r = b - Ax$.

The full Krylov space is `Krylov.fullSubspace A b`. In fact $x^+$ is the MN refinement of $x$
along $r$. -/
theorem sub_mem_span_residual_of_mem_fullSubspace [FiniteDimensional 𝕜 E] {A : E →ₗ[𝕜] E}
    {b x xp : E} (hA : A.IsSymmetric) (hx : A.IsLeastSquaresSolution b x)
    (hxK : x ∈ fullSubspace A b) (hxp : A.IsMinNormLeastSquaresSolution b xp) :
    x - xp ∈ 𝕜 ∙ (b - A x) := by
  have hr : A (b - A x) = 0 := by
    have h := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self A (A (b - A x)))
      hx.residual_mem_orthogonal
    rwa [hA (A (b - A x)), inner_self_eq_zero] at h
  rw [← subspace_grade_eq_fullSubspace] at hxK
  have hmem := LinearMap.isMinNormLeastSquaresSolution_starProjection_orthogonal hx hr
    (sup_le_sup_left ((LinearMap.map_le_range).trans (range_le_orthogonal_ker_of_isSymmetric hA))
      _ (mem_span_residual_sup_map hxK))
  rw [← mnRefine_def] at hmem
  rw [hxp.unique hmem]
  exact sub_mnRefine_mem_span _ _

/-! ### Complex-symmetric systems -/

/-- Let $C$ be a conjugation and $x \in C\,\mathcal{S}_m(A, b)$. Then
$$x \in \mathbb{K}\, C(b - Ax) + CAC\,\mathcal{S}_m(A, b).$$
This is the decomposition behind Proposition 2.9 of [liu2025obtaining]. -/
theorem mem_span_conj_residual_sup_map {C : E →ₗ⋆[𝕜] E} {A : E →ₗ[𝕜] E} {b x : E} {m : ℕ}
    (hC : IsConjugation C) (hx : x ∈ (saundersSubspace C A b m).map C) :
    x ∈ (𝕜 ∙ C (b - A x)) ⊔ (((saundersSubspace C A b m).map C).map A).map C := by
  have hAx : A x ∈ ((saundersSubspace C A b m).map C).map A := Submodule.mem_map_of_mem hx
  have hle : saundersSubspace C A b (m + 1) ≤
      (𝕜 ∙ (b - A x)) ⊔ ((saundersSubspace C A b m).map C).map A := by
    rw [saundersSubspace_succ_eq_sup_map]
    refine sup_le ?_ le_sup_right
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have h := Submodule.add_mem_sup (Submodule.mem_span_singleton_self (b - A x)) hAx
    rwa [sub_add_cancel] at h
  have h1 := hle (saundersSubspace_mono C A b m.le_succ (hC.mem_map_iff.1 hx))
  have h2 := Submodule.mem_map_of_mem (f := C) h1
  rwa [hC.apply_apply, Submodule.map_sup, Submodule.map_span, Set.image_singleton] at h2

namespace IsSaundersMinResidualIterate

variable {C : E →ₗ⋆[𝕜] E} {A : E →ₗ[𝕜] E} {b x : E} {m : ℕ}

/-- **Proposition 2.9** of [liu2025obtaining]. Let $C$ be a conjugation, $A : E \to E$ linear,
$b \in E$, and let $x$ be a complex-symmetric minimal-residual iterate at step $m$, with residual
$r = b - Ax$. Then the MN refinement of $x$ along $Cr = \bar r$ is the orthogonal projection of $x$
onto $CAC\,\mathcal{S}_m(A, b)$:
$$x - \frac{\langle Cr, x \rangle}{\|Cr\|^2}\, Cr = P_{CAC\,\mathcal{S}_m(A, b)}\, x.$$
For matrices and entrywise conjugation, $CAC\,\mathcal{S}_m(A, b) = \bar A\,\mathcal{S}_m(A, b)$.

**Generalization.** The source states this for complex-symmetric $A$ and $t \le g$; no symmetry
and no bound on $m$ are needed.

The left side is `Krylov.mnRefine 𝕜 (C (b - A x)) x`. The proof: $x \in \mathbb{K}\,Cr +
CAC\,\mathcal{S}_m$ (`Krylov.mem_span_conj_residual_sup_map`), and $Cr \perp CAC\,\mathcal{S}_m$
because $r \perp AC\,\mathcal{S}_m$ (Lemma 2.8) and $C$ maps orthogonal complements to orthogonal
complements. -/
theorem mnRefine_conj_eq_starProjection (hC : IsConjugation C)
    (hx : IsSaundersMinResidualIterate C A b m x) :
    mnRefine 𝕜 (C (b - A x)) x =
      ((((saundersSubspace C A b m).map C).map A).map C).starProjection x := by
  have horth : C (b - A x) ∈ ((((saundersSubspace C A b m).map C).map A).map C)ᗮ := by
    rw [← hC.map_orthogonal]
    exact Submodule.mem_map_of_mem hx.residual_mem_orthogonal
  exact Submodule.starProjection_orthogonal_span_singleton_eq _ horth
    (mem_span_conj_residual_sup_map hC hx.mem)

/-- **Theorem 2.7** of [liu2025obtaining] (MN refinement for complex-symmetric systems). Let $E$ be
finite-dimensional, let $C$ be a conjugation of $E$, let $A : E \to E$ be complex symmetric with
respect to $C$, let $b \in E$, let $m$ be at least the grade `Krylov.saundersGrade C A b`, and let
$x$ be a complex-symmetric minimal-residual iterate at step $m$, with residual $r = b - Ax$. Then
$$\hat x^+ = x - \frac{\langle Cr, x \rangle}{\|Cr\|^2}\, Cr$$
is the minimum-norm least-squares solution of $Ax = b$, that is, $A^+ b$. If $r = 0$, then
$\hat x^+ = x$.

The left side is `Krylov.mnRefine 𝕜 (C (b - A x)) x`; for matrices $Cr$ is $\bar r$. The vector
$Cr$ is in $\ker A$
(`Krylov.IsSaundersMinResidualIterate.apply_conj_residual_eq_zero_of_saundersGrade_le`), and
$CAC\,\mathcal{S}_m \le C(\operatorname{range} A) = (\ker A)^\perp$
(`LinearMap.IsComplexSymmetric.orthogonal_ker_eq_map_range`); this replaces the Takagi
factorization used in the source. -/
theorem isMinNormLeastSquaresSolution_mnRefine [FiniteDimensional 𝕜 E] (hC : IsConjugation C)
    (hA : A.IsComplexSymmetric C) (hm : saundersGrade C A b ≤ m)
    (hx : IsSaundersMinResidualIterate C A b m x) :
    A.IsMinNormLeastSquaresSolution b (mnRefine 𝕜 (C (b - A x)) x) := by
  refine LinearMap.isMinNormLeastSquaresSolution_starProjection_orthogonal
    (hx.isLeastSquaresSolution_of_grade_le hC hA hm)
    (hx.apply_conj_residual_eq_zero_of_saundersGrade_le hC hA hm) ?_
  have hle : (((saundersSubspace C A b m).map C).map A).map C ≤ (LinearMap.ker A)ᗮ := by
    rw [hA.orthogonal_ker_eq_map_range hC]
    exact Submodule.map_mono LinearMap.map_le_range
  exact sup_le_sup_left hle _ (mem_span_conj_residual_sup_map hC hx.mem)

end IsSaundersMinResidualIterate

end Krylov
