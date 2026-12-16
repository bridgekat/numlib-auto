/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.LeastSquares

/-!
# Least-squares solutions of operator equations

Let $A : E \to F$ be a linear map between inner product spaces over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$, and let $b \in F$. A **least-squares solution** of $Ax = b$ minimizes the residual
norm $\|b - Ax\|$, and the **minimum-norm least-squares solution** is the least-squares solution of
least norm; for matrices it is the pseudoinverse solution $A^+ b$. This module is the operator form
of `Numlib.LinearAlgebra.Matrix.LeastSquares`, for use in the Krylov theory, which is stated for
operators.

When $E$ is finite-dimensional, $x$ is a least-squares solution if and only if
$b - Ax \perp \operatorname{range} A$; the least-squares solutions form the coset $x + \ker A$;
and the minimum-norm least-squares solution exists, is unique, and is the only least-squares
solution in $(\ker A)^\perp$. The **minimum-norm refinement** of [liu2025obtaining] rests on the
following fact: if $x$ is a least-squares solution, $u \in \ker A$ and
$x \in \mathbb{K} u + (\ker A)^\perp$, then the projection of $x$ onto $u^\perp$ is the
minimum-norm least-squares solution.

## Main definitions

* `LinearMap.IsLeastSquaresSolution`: $\|b - Ax\| \le \|b - Ay\|$ for all $y$.
* `LinearMap.IsMinNormLeastSquaresSolution`: a least-squares solution of least norm.

## Main results

* `LinearMap.isLeastSquaresSolution_iff_residual_mem_orthogonal`: $x$ is a least-squares
  solution if and only if $b - Ax \in (\operatorname{range} A)^\perp$.
* `LinearMap.IsLeastSquaresSolution.isLeastSquaresSolution_iff_sub_mem_ker`: the least-squares
  solutions are the coset $x + \ker A$.
* `LinearMap.isMinNormLeastSquaresSolution_iff`: the minimum-norm least-squares solution is the
  least-squares solution in $(\ker A)^\perp$.
* `LinearMap.existsUnique_isMinNormLeastSquaresSolution`: it exists and is unique.
* `Submodule.starProjection_orthogonal_span_singleton_eq`: if $u \perp U$ and
  $x \in \mathbb{K} u + U$, the projections of $x$ onto $u^\perp$ and onto $U$ agree.
* `LinearMap.isMinNormLeastSquaresSolution_starProjection_orthogonal`: the abstract minimum-norm
  refinement.
* `Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff`: for a matrix, the minimum-norm
  least-squares solution is $A^+ b$.

## Implementation notes

* The residual is written $b - Ax$, as in the Krylov modules, while
  `Matrix.IsLeastSquaresSolution` writes $Ax - b$;
  `Matrix.isLeastSquaresSolution_toEuclideanLin_iff` translates between the two.
* The characterizations assume that $E$ is finite-dimensional, which provides the orthogonal
  projections onto $\operatorname{range} A$ and $\ker A$.
* `LinearMap.isMinNormLeastSquaresSolution_iff_isLeast_norm` relates the definition to the form
  `IsLeast (norm '' {y | ∀ z, ‖b - A y‖ ≤ ‖b - A z‖}) ‖x‖` used in
  `Numlib.NumericalLinearAlgebra.Krylov.Singular`.
-/

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace Submodule

/-- Let $K$ be a submodule with an orthogonal projection. A vector $x$ is orthogonal to $K$ if and
only if $\|x\| \le \|x + k\|$ for every $k \in K$. -/
theorem mem_orthogonal_iff_forall_norm_le_norm_add (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    {x : E} : x ∈ Kᗮ ↔ ∀ k ∈ K, ‖x‖ ≤ ‖x + k‖ := by
  constructor
  · intro hx k hk
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x k
      ((K.mem_orthogonal' x).1 hx k hk)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [norm_nonneg k]
  · intro h
    set p := K.starProjection x
    have hxp : x - p ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
    have hle := h (-p) (K.neg_mem (K.starProjection_apply_mem x))
    have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - p) p
      ((K.mem_orthogonal' _).1 hxp p (K.starProjection_apply_mem x))
    rw [sub_add_cancel] at hsum
    rw [← sub_eq_add_neg] at hle
    have hp : ‖p‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x, norm_nonneg (x - p)]
    have hp0 : p = 0 := by
      rw [← norm_eq_zero]
      nlinarith [norm_nonneg p]
    exact K.starProjection_apply_eq_zero_iff.1 hp0

/-- Let $U$ be a submodule with an orthogonal projection, let $u \in U^\perp$, and let
$x \in \mathbb{K} u + U$. Then the orthogonal projection of $x$ onto
$u^\perp = (\mathbb{K} u)^\perp$ equals the orthogonal projection of $x$ onto $U$:
$$P_{(\mathbb{K} u)^\perp}\, x = P_U\, x.$$

The left side is $x - \frac{\langle u, x \rangle}{\|u\|^2}\, u$ (and $x$ when $u = 0$), by
Mathlib's formula for the projection onto a line; this formula is not part of the statement.
This is the projection fact behind Propositions 2.4 and 2.9 of [liu2025obtaining]. -/
theorem starProjection_orthogonal_span_singleton_eq (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    {u x : E} (hu : u ∈ Uᗮ) (hx : x ∈ (𝕜 ∙ u) ⊔ U) :
    (𝕜 ∙ u)ᗮ.starProjection x = U.starProjection x := by
  obtain ⟨a, ha, w, hw, rfl⟩ := mem_sup.1 hx
  have hw' : w ∈ (𝕜 ∙ u)ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_right]
    exact (U.mem_orthogonal' u).1 hu w hw
  have ha' : a ∈ Uᗮ := by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 ha
    exact Uᗮ.smul_mem c hu
  have ha'' : a ∈ (𝕜 ∙ u)ᗮᗮ := by rwa [orthogonal_orthogonal]
  rw [map_add, map_add, starProjection_eq_self_iff.2 hw', starProjection_eq_self_iff.2 hw,
    (starProjection_apply_eq_zero_iff _).2 ha', (starProjection_apply_eq_zero_iff _).2 ha'']

end Submodule

namespace LinearMap

/-! ### Least-squares solutions -/

/-- Let $A : E \to F$ be linear and $b \in F$. A vector $x \in E$ is a **least-squares
solution** of $Ax = b$ if it minimizes the residual norm:
$$\|b - Ax\| \le \|b - Ay\| \qquad \text{for all } y \in E.$$

This is problem (1.1) of [liu2025obtaining]. For matrices it agrees with
`Matrix.IsLeastSquaresSolution` (`Matrix.isLeastSquaresSolution_toEuclideanLin_iff`). -/
def IsLeastSquaresSolution (A : E →ₗ[𝕜] F) (b : F) (x : E) : Prop :=
  ∀ y, ‖b - A x‖ ≤ ‖b - A y‖

variable {A : E →ₗ[𝕜] F} {b : F} {x y : E}

/-- $x$ is a least-squares solution of $Ax = b$ if and only if $\|b - Ax\| \le \|b - Ay\|$ for
all $y$. -/
theorem isLeastSquaresSolution_def :
    A.IsLeastSquaresSolution b x ↔ ∀ y, ‖b - A x‖ ≤ ‖b - A y‖ :=
  Iff.rfl

/-- Let $E$ be finite-dimensional. A vector $x$ is a least-squares solution of $Ax = b$ if and only
if its residual is orthogonal to the range of $A$:
$$b - Ax \in (\operatorname{range} A)^\perp.$$

These are the normal equations $A^*(b - Ax) = 0$, written without the adjoint; see Lemma 2.1 of
[liu2025obtaining]. -/
theorem isLeastSquaresSolution_iff_residual_mem_orthogonal [FiniteDimensional 𝕜 E] :
    A.IsLeastSquaresSolution b x ↔ b - A x ∈ (range A)ᗮ := by
  rw [(range A).mem_orthogonal_iff_forall_norm_le_norm_add]
  constructor
  · rintro h _ ⟨z, rfl⟩
    simpa [sub_add, ← map_sub] using h (x - z)
  · intro h y
    simpa [sub_add, ← map_sub] using h _ (mem_range_self A (x - y))

/-- A least-squares solution has residual orthogonal to the range: $b - Ax \perp
\operatorname{range} A$. -/
theorem IsLeastSquaresSolution.residual_mem_orthogonal [FiniteDimensional 𝕜 E]
    (hx : A.IsLeastSquaresSolution b x) : b - A x ∈ (range A)ᗮ :=
  isLeastSquaresSolution_iff_residual_mem_orthogonal.1 hx

/-- Let $E$ be finite-dimensional and let $x$ be a least-squares solution of $Ax = b$. Then $y$ is
a least-squares solution if and only if
$$y - x \in \ker A.$$
In particular all least-squares solutions $y$ have the same image $Ay = Ax$ and the same residual.
This is the operator form of Lemma 2.1 of [liu2025obtaining]. -/
theorem IsLeastSquaresSolution.isLeastSquaresSolution_iff_sub_mem_ker [FiniteDimensional 𝕜 E]
    (hx : A.IsLeastSquaresSolution b x) : A.IsLeastSquaresSolution b y ↔ y - x ∈ ker A := by
  constructor
  · intro hy
    have h : A y - A x ∈ range A ⊓ (range A)ᗮ := by
      refine ⟨sub_mem (mem_range_self A y) (mem_range_self A x), ?_⟩
      have := sub_mem hx.residual_mem_orthogonal hy.residual_mem_orthogonal
      rwa [sub_sub_sub_cancel_left] at this
    rw [(range A).inf_orthogonal_eq_bot, Submodule.mem_bot] at h
    rwa [mem_ker, map_sub]
  · intro h z
    rw [mem_ker, map_sub, sub_eq_zero] at h
    rw [h]
    exact hx z

/-- Two least-squares solutions of $Ax = b$ have the same image: $Ay = Ax$. -/
theorem IsLeastSquaresSolution.apply_eq [FiniteDimensional 𝕜 E]
    (hx : A.IsLeastSquaresSolution b x) (hy : A.IsLeastSquaresSolution b y) : A y = A x := by
  have := (hx.isLeastSquaresSolution_iff_sub_mem_ker).1 hy
  rwa [mem_ker, map_sub, sub_eq_zero] at this

/-- Let $c \ne 0$. Then $x$ is a least-squares solution of $(cA)x = cb$ if and only if it is one of
$Ax = b$. -/
theorem isLeastSquaresSolution_smul_iff {c : 𝕜} (hc : c ≠ 0) :
    (c • A).IsLeastSquaresSolution (c • b) x ↔ A.IsLeastSquaresSolution b x := by
  have h : ∀ z, ‖c • b - (c • A) z‖ = ‖c‖ * ‖b - A z‖ := fun z => by
    rw [LinearMap.smul_apply, ← smul_sub, norm_smul]
  simp only [IsLeastSquaresSolution, h]
  exact forall_congr' fun z => mul_le_mul_iff_right₀ (norm_pos_iff.2 hc)

/-! ### The minimum-norm least-squares solution -/

/-- Let $A : E \to F$ be linear and $b \in F$. A vector $x \in E$ is the **minimum-norm
least-squares solution** of $Ax = b$ if it is a least-squares solution and $\|x\| \le \|y\|$ for
every least-squares solution $y$.

This is the pseudoinverse solution $A^+ b$ of Definition 1.1 of [liu2025obtaining]; for matrices
see `Matrix.isMinNormLeastSquaresSolution_toEuclideanLin_iff`. When $E$ is finite-dimensional it
exists and is unique (`LinearMap.existsUnique_isMinNormLeastSquaresSolution`). -/
def IsMinNormLeastSquaresSolution (A : E →ₗ[𝕜] F) (b : F) (x : E) : Prop :=
  A.IsLeastSquaresSolution b x ∧ ∀ y, A.IsLeastSquaresSolution b y → ‖x‖ ≤ ‖y‖

/-- $x$ is the minimum-norm least-squares solution of $Ax = b$ if and only if it is a least-squares
solution and $\|x\| \le \|y\|$ for every least-squares solution $y$. -/
theorem isMinNormLeastSquaresSolution_def :
    A.IsMinNormLeastSquaresSolution b x ↔
      A.IsLeastSquaresSolution b x ∧ ∀ y, A.IsLeastSquaresSolution b y → ‖x‖ ≤ ‖y‖ :=
  Iff.rfl

/-- The minimum-norm least-squares solution is a least-squares solution. -/
theorem IsMinNormLeastSquaresSolution.isLeastSquaresSolution
    (hx : A.IsMinNormLeastSquaresSolution b x) : A.IsLeastSquaresSolution b x :=
  hx.1

/-- Let $E$ be finite-dimensional. A vector $x$ is the minimum-norm least-squares solution of
$Ax = b$ if and only if $x$ is a least-squares solution and
$$x \in (\ker A)^\perp.$$
-/
theorem isMinNormLeastSquaresSolution_iff [FiniteDimensional 𝕜 E] :
    A.IsMinNormLeastSquaresSolution b x ↔
      A.IsLeastSquaresSolution b x ∧ x ∈ (ker A)ᗮ := by
  refine and_congr_right fun hx => ?_
  rw [(ker A).mem_orthogonal_iff_forall_norm_le_norm_add]
  constructor
  · intro h k hk
    refine h _ ((hx.isLeastSquaresSolution_iff_sub_mem_ker).2 ?_)
    rwa [add_sub_cancel_left]
  · intro h y hy
    simpa using h _ ((hx.isLeastSquaresSolution_iff_sub_mem_ker).1 hy)

/-- Let $E$ be finite-dimensional and let $x$ be a least-squares solution of $Ax = b$. Then the
orthogonal projection $P_{(\ker A)^\perp}\, x$ is the minimum-norm least-squares solution. -/
theorem IsLeastSquaresSolution.isMinNormLeastSquaresSolution_starProjection
    [FiniteDimensional 𝕜 E] (hx : A.IsLeastSquaresSolution b x) :
    A.IsMinNormLeastSquaresSolution b ((ker A)ᗮ.starProjection x) := by
  refine isMinNormLeastSquaresSolution_iff.2 ⟨(hx.isLeastSquaresSolution_iff_sub_mem_ker).2 ?_,
    (ker A)ᗮ.starProjection_apply_mem x⟩
  have h := (ker A)ᗮ.sub_starProjection_mem_orthogonal x
  rw [(ker A).orthogonal_orthogonal] at h
  rw [← neg_mem_iff, neg_sub]
  exact h

/-- Let $E$ be finite-dimensional. A least-squares solution of $Ax = b$ exists: for instance the
preimage of the projection of $b$ onto $\operatorname{range} A$. -/
theorem exists_isLeastSquaresSolution [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] F) (b : F) :
    ∃ x, A.IsLeastSquaresSolution b x := by
  obtain ⟨x, hx⟩ := (range A).starProjection_apply_mem b
  refine ⟨x, isLeastSquaresSolution_iff_residual_mem_orthogonal.2 ?_⟩
  rw [hx]
  exact (range A).sub_starProjection_mem_orthogonal b

/-- Let $E$ be finite-dimensional. For every $A : E \to F$ and $b \in F$ there is exactly one
minimum-norm least-squares solution of $Ax = b$. -/
theorem existsUnique_isMinNormLeastSquaresSolution [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] F)
    (b : F) : ∃! x, A.IsMinNormLeastSquaresSolution b x := by
  obtain ⟨x, hx⟩ := exists_isLeastSquaresSolution A b
  refine ⟨_, hx.isMinNormLeastSquaresSolution_starProjection, fun y hy => ?_⟩
  set z := (ker A)ᗮ.starProjection x
  have hz := isMinNormLeastSquaresSolution_iff.1 hx.isMinNormLeastSquaresSolution_starProjection
  have hy' := isMinNormLeastSquaresSolution_iff.1 hy
  have h : y - z ∈ ker A ⊓ (ker A)ᗮ :=
    ⟨(hz.1.isLeastSquaresSolution_iff_sub_mem_ker).1 hy'.1, sub_mem hy'.2 hz.2⟩
  rw [(ker A).inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h
  exact h

/-- Let $E$ be finite-dimensional. Two minimum-norm least-squares solutions of $Ax = b$ are
equal. -/
theorem IsMinNormLeastSquaresSolution.unique [FiniteDimensional 𝕜 E]
    (hx : A.IsMinNormLeastSquaresSolution b x) (hy : A.IsMinNormLeastSquaresSolution b y) :
    x = y :=
  (existsUnique_isMinNormLeastSquaresSolution A b).unique hx hy

/-- A vector $x$ is the minimum-norm least-squares solution of $Ax = b$ if and only if it is a
least-squares solution and $\|x\|$ is the least norm of a least-squares solution:
`IsLeast (norm '' {y | ∀ z, ‖b - A y‖ ≤ ‖b - A z‖}) ‖x‖`.

This relates the definition to the form of the minimum-norm statements of
`Numlib.NumericalLinearAlgebra.Krylov.Singular`. -/
theorem isMinNormLeastSquaresSolution_iff_isLeast_norm :
    A.IsMinNormLeastSquaresSolution b x ↔ A.IsLeastSquaresSolution b x ∧
      IsLeast (norm '' {y | ∀ z, ‖b - A y‖ ≤ ‖b - A z‖}) ‖x‖ := by
  refine and_congr_right fun hx => ⟨fun h => ⟨⟨x, hx, rfl⟩, ?_⟩, fun h y hy => h.2 ⟨y, hy, rfl⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

/-- Let $c \ne 0$. Then $x$ is the minimum-norm least-squares solution of $(cA)x = cb$ if and only
if it is that of $Ax = b$. For $c = i$ this relates skew-Hermitian and Hermitian systems, as in the
proof of Corollary 2.5 of [liu2025obtaining]. -/
theorem isMinNormLeastSquaresSolution_smul_iff {c : 𝕜} (hc : c ≠ 0) :
    (c • A).IsMinNormLeastSquaresSolution (c • b) x ↔ A.IsMinNormLeastSquaresSolution b x := by
  simp only [IsMinNormLeastSquaresSolution, isLeastSquaresSolution_smul_iff hc]

/-! ### The minimum-norm refinement -/

/-- The **abstract minimum-norm refinement.** Let $E$ be finite-dimensional, let $x$ be a
least-squares solution of $Ax = b$, and let $u \in \ker A$ with
$$x \in \mathbb{K} u + (\ker A)^\perp.$$
Then the orthogonal projection of $x$ onto $u^\perp$,
$P_{(\mathbb{K} u)^\perp}\, x$, is the minimum-norm least-squares solution of $Ax = b$. (For
$u \ne 0$ this projection is $x - \frac{\langle u, x \rangle}{\|u\|^2}\, u$.)

This is the core of the proofs of Theorems 2.2 and 2.7 of [liu2025obtaining], where $u$ is the
final MINRES residual or its conjugate. The projection equals $P_{(\ker A)^\perp}\, x$ by
`Submodule.starProjection_orthogonal_span_singleton_eq`. -/
theorem isMinNormLeastSquaresSolution_starProjection_orthogonal [FiniteDimensional 𝕜 E] {u : E}
    (hx : A.IsLeastSquaresSolution b x) (hu : u ∈ ker A) (hmem : x ∈ (𝕜 ∙ u) ⊔ (ker A)ᗮ) :
    A.IsMinNormLeastSquaresSolution b ((𝕜 ∙ u)ᗮ.starProjection x) := by
  rw [(ker A)ᗮ.starProjection_orthogonal_span_singleton_eq
    (by rwa [Submodule.orthogonal_orthogonal]) hmem]
  exact hx.isMinNormLeastSquaresSolution_starProjection

end LinearMap

/-! ### Matrices -/

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n 𝕜}
  {b : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n}

/-- For a matrix $A$, $x$ is a least-squares solution of $Ax = b$ in the sense of linear maps if
and only if it is one in the sense of `Matrix.IsLeastSquaresSolution`. -/
theorem isLeastSquaresSolution_toEuclideanLin_iff :
    (toEuclideanLin A).IsLeastSquaresSolution b x ↔ A.IsLeastSquaresSolution b x := by
  simp only [LinearMap.IsLeastSquaresSolution, IsLeastSquaresSolution, norm_sub_rev b]

/-- For a matrix $A$, $x$ is the minimum-norm least-squares solution of $Ax = b$ in the sense of
linear maps if and only if it is one in the sense of `Matrix.IsMinNormLeastSquaresSolution`. -/
theorem isMinNormLeastSquaresSolution_toEuclideanLin_iff' :
    (toEuclideanLin A).IsMinNormLeastSquaresSolution b x ↔
      A.IsMinNormLeastSquaresSolution b x := by
  simp only [LinearMap.IsMinNormLeastSquaresSolution, IsMinNormLeastSquaresSolution,
    isLeastSquaresSolution_toEuclideanLin_iff]

/-- Let $A \in \mathbb{K}^{m \times n}$ and $b \in \mathbb{K}^m$. A vector $x \in \mathbb{K}^n$ is
the minimum-norm least-squares solution of $Ax = b$ if and only if
$$x = A^+ b.$$

The left side is `LinearMap.IsMinNormLeastSquaresSolution` for `Matrix.toEuclideanLin A`, and
$A^+$ is `Matrix.pinv`. This is the pseudoinverse solution of Definition 1.1 of
[liu2025obtaining]. -/
theorem isMinNormLeastSquaresSolution_toEuclideanLin_iff [DecidableEq m] :
    (toEuclideanLin A).IsMinNormLeastSquaresSolution b x ↔ x = toEuclideanLin A.pinv b := by
  rw [isMinNormLeastSquaresSolution_toEuclideanLin_iff']
  exact ⟨IsMinNormLeastSquaresSolution.eq_pinv, fun h => h ▸ isMinNormLeastSquaresSolution_pinv A b⟩

end Matrix
