/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Conjugations and complex-symmetric operators

Let $E$ be an inner product space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$. A
**conjugation** of $E$ is a conjugate-linear map $C : E \to E$ with
$$C(Cx) = x, \qquad \langle Cx, Cy \rangle = \langle y, x \rangle \qquad (x, y \in E).$$
On $\mathbb{K}^n$ the model is entrywise complex conjugation $x \mapsto \bar x$. An operator
$A : E \to E$ is **complex symmetric** with respect to $C$ if the bilinear form
$(x, y) \mapsto \langle Cx, Ay \rangle$ is symmetric; for a matrix and entrywise conjugation this
is $A^\top = A$. Complex-symmetric systems are the setting of the complex-symmetric MINRES method
of [choi2013minimal] and of [liu2025obtaining].

A conjugation preserves norms and maps orthogonal complements to orthogonal complements, so it
commutes with orthogonal projections: $C P_K = P_{CK} C$. An operator $A$ is complex symmetric if
and only if $A^* = CAC$, and then $(\operatorname{range} A)^\perp = C(\ker A)$ and
$(\ker A)^\perp = C(\operatorname{range} A)$. For maps $S : F \to E$ between spaces with
conjugations $C_F$ and $C_E$, the transpose $S^\top = C_F S^* C_E$ satisfies
$\langle C_F y, S^\top x \rangle = \langle C_E x, S y \rangle$, and $S^\top A S$ is complex
symmetric whenever $A$ is.

## Main definitions

* `InnerProductSpace.IsConjugation`: a conjugate-linear map $C$ is a conjugation.
* `EuclideanSpace.conj`: entrywise conjugation of $\mathbb{K}^n$.
* `LinearMap.IsComplexSymmetric`: $\langle Cx, Ay \rangle = \langle Cy, Ax \rangle$ for all
  $x, y$.
* `LinearMap.transposeWith`: the transpose $S^\top = C_F S^* C_E$ of a linear map.

## Main results

* `InnerProductSpace.IsConjugation.map_orthogonal`: $C(K^\perp) = (CK)^\perp$.
* `InnerProductSpace.IsConjugation.apply_starProjection`: $C(P_K x) = P_{CK}(Cx)$.
* `LinearMap.isComplexSymmetric_iff_adjoint_eq`: $A$ is complex symmetric if and only if
  $A^* = CAC$.
* `LinearMap.IsComplexSymmetric.orthogonal_range_eq_map_ker`:
  $(\operatorname{range} A)^\perp = C(\ker A)$.
* `LinearMap.IsComplexSymmetric.orthogonal_ker_eq_map_range`:
  $(\ker A)^\perp = C(\operatorname{range} A)$.
* `Matrix.isComplexSymmetric_toEuclideanLin_iff`: a matrix is complex symmetric for entrywise
  conjugation if and only if $A^\top = A$.
* `LinearMap.IsComplexSymmetric.transposeWith_comp_comp`: $S^\top A S$ is complex symmetric.

## Implementation notes

* A conjugate-linear map is `E →ₗ⋆[𝕜] E`, a semilinear map over `starRingEnd 𝕜`. Over
  $\mathbb{R}$ a conjugation is a linear involutive isometry, for example the identity; nothing
  here needs $\mathbb{K} = \mathbb{C}$.
* The image of a submodule under $C$ is `Submodule.map C K`.
* `LinearMap.IsComplexSymmetric A C` takes the operator first, so that it reads as the predicate
  `A.IsComplexSymmetric C` on $A$, like `LinearMap.IsSymmetric`. The Krylov constructions built
  on a conjugation (the Saunders subspaces and complex-symmetric MINRES) take $C$ first instead,
  as data fixed before $A$ and $b$.
* The relation $(\operatorname{range} A)^\perp = C(\ker A)$ is the operator form of the
  consequences of the Takagi factorization $A = U \Sigma U^\top$ that §2.2 of
  [liu2025obtaining] uses to describe the pseudoinverse of a complex-symmetric matrix.
-/

open scoped InnerProductSpace Matrix

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A conjugate-linear map $C : E \to E$ is a **conjugation** if it is an involution that
conjugates inner products:
$$C(Cx) = x, \qquad \langle Cx, Cy \rangle = \langle y, x \rangle \qquad (x, y \in E).$$

On $\mathbb{K}^n$ the model is entrywise conjugation, `EuclideanSpace.conj`. This is the operator
form of the conjugation $x \mapsto \bar x$ of §1 of [liu2025obtaining]. -/
structure IsConjugation (C : E →ₗ⋆[𝕜] E) : Prop where
  /-- The conjugation is an involution: $C(Cx) = x$. -/
  apply_apply : ∀ x, C (C x) = x
  /-- The conjugation conjugates inner products: $\langle Cx, Cy \rangle = \langle y, x \rangle$. -/
  inner_apply_apply : ∀ x y, ⟪C x, C y⟫_𝕜 = ⟪y, x⟫_𝕜

namespace IsConjugation

variable {C : E →ₗ⋆[𝕜] E} (hC : IsConjugation C)
include hC

/-- A conjugation is injective. -/
theorem injective : Function.Injective C :=
  Function.LeftInverse.injective hC.apply_apply

/-- A conjugation is surjective. -/
theorem surjective : Function.Surjective C :=
  Function.RightInverse.surjective hC.apply_apply

/-- For a conjugation $C$, $Cx = Cy$ if and only if $x = y$. -/
theorem apply_eq_apply_iff {x y : E} : C x = C y ↔ x = y :=
  hC.injective.eq_iff

/-- For a conjugation $C$, $Cx = y$ if and only if $x = Cy$. -/
theorem apply_eq_iff_eq_apply {x y : E} : C x = y ↔ x = C y := by
  rw [← hC.apply_eq_apply_iff, hC.apply_apply]

/-- For a conjugation $C$, $\langle Cx, y \rangle = \langle Cy, x \rangle$. -/
theorem inner_apply_left (x y : E) : ⟪C x, y⟫_𝕜 = ⟪C y, x⟫_𝕜 := by
  conv_lhs => rw [← hC.apply_apply y]
  rw [hC.inner_apply_apply]

/-- For a conjugation $C$, $\langle x, Cy \rangle = \langle y, Cx \rangle$. -/
theorem inner_apply_right (x y : E) : ⟪x, C y⟫_𝕜 = ⟪y, C x⟫_𝕜 := by
  rw [← inner_conj_symm, hC.inner_apply_left, inner_conj_symm]

/-- A conjugation preserves norms: $\|Cx\| = \|x\|$. -/
theorem norm_apply (x : E) : ‖C x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜), hC.inner_apply_apply]

/-- For a conjugation $C$ and a submodule $K$, $x \in CK$ if and only if $Cx \in K$. -/
theorem mem_map_iff {K : Submodule 𝕜 E} {x : E} : x ∈ K.map C ↔ C x ∈ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hC.apply_apply]
  · exact fun h => ⟨C x, h, hC.apply_apply x⟩

/-- Applying a conjugation twice to a submodule gives it back: $C(CK) = K$. -/
theorem map_map (K : Submodule 𝕜 E) : (K.map C).map C = K := by
  ext x
  rw [hC.mem_map_iff, hC.mem_map_iff, hC.apply_apply]

/-- A conjugation maps orthogonal complements to orthogonal complements: for every submodule
$K$ of $E$,
$$C(K^\perp) = (CK)^\perp.$$

The image $CK$ is `Submodule.map C K`. Together with `InnerProductSpace.IsConjugation.norm_apply`
and `InnerProductSpace.IsConjugation.apply_starProjection` this says that $C$ is an isometry that
commutes with orthogonal projections. -/
theorem map_orthogonal (K : Submodule 𝕜 E) : Kᗮ.map C = (K.map C)ᗮ := by
  ext x
  rw [hC.mem_map_iff, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    rw [hC.inner_apply_left, inner_eq_zero_symm]
    exact h y hy
  · intro h y hy
    have := h (C y) ⟨y, hy, rfl⟩
    rwa [hC.inner_apply_left, inner_eq_zero_symm] at this

/-- If a submodule $K$ has an orthogonal projection, so does its image $CK$ under a
conjugation $C$. -/
theorem hasOrthogonalProjection_map (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] :
    (K.map C).HasOrthogonalProjection where
  exists_orthogonal v := by
    refine ⟨C (K.starProjection (C v)), ⟨_, K.starProjection_apply_mem _, rfl⟩, ?_⟩
    rw [← hC.map_orthogonal, hC.mem_map_iff, map_sub, hC.apply_apply]
    exact K.sub_starProjection_mem_orthogonal _

/-- A conjugation commutes with orthogonal projections: if a submodule $K$ and its image $CK$
have orthogonal projections, then for every $x \in E$
$$C(P_K x) = P_{CK}(Cx).$$

The projections are `Submodule.starProjection`. The projection onto $CK$ exists when the one onto
$K$ does (`InnerProductSpace.IsConjugation.hasOrthogonalProjection_map`), for example when $E$ is
finite-dimensional. -/
theorem apply_starProjection (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    [(K.map C).HasOrthogonalProjection] (x : E) :
    C (K.starProjection x) = (K.map C).starProjection (C x) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map_of_mem (K.starProjection_apply_mem x)) fun w hw => ?_).symm
  have h : C x - C (K.starProjection x) ∈ (K.map C)ᗮ := by
    rw [← hC.map_orthogonal, hC.mem_map_iff, map_sub, hC.apply_apply, hC.apply_apply]
    exact K.sub_starProjection_mem_orthogonal x
  exact (Submodule.mem_orthogonal' _ _).1 h w hw

end IsConjugation

end InnerProductSpace

/-! ### Entrywise conjugation -/

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*}

/-- **Entrywise conjugation** $x \mapsto \bar x$ of $\mathbb{K}^n$, as a conjugate-linear map:
$\bar x_i = \overline{x_i}$. It is a conjugation (`EuclideanSpace.isConjugation_conj`). -/
def conj : EuclideanSpace 𝕜 n →ₗ⋆[𝕜] EuclideanSpace 𝕜 n where
  toFun x := WithLp.toLp 2 fun i => star (x i)
  map_add' x y := by ext i; simp [star_add]
  map_smul' c x := by ext i; simp [star_mul']

/-- The entries of $\bar x$ are the conjugates of the entries of $x$. -/
@[simp]
theorem conj_apply (x : EuclideanSpace 𝕜 n) (i : n) : conj x i = star (x i) := rfl

/-- Entrywise conjugation is a conjugation of $\mathbb{K}^n$:
$\bar{\bar x} = x$ and $\langle \bar x, \bar y \rangle = \langle y, x \rangle$. -/
theorem isConjugation_conj [Fintype n] :
    InnerProductSpace.IsConjugation (conj (𝕜 := 𝕜) (n := n)) where
  apply_apply x := by ext i; simp
  inner_apply_apply x y := by
    simp only [inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]

/-- Conjugating a matrix-vector product conjugates the matrix: for $A \in \mathbb{K}^{m \times n}$
and $x \in \mathbb{K}^n$,
$$\overline{A\bar x} = \bar A x.$$ -/
theorem conj_toEuclideanLin_conj {m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    conj (Matrix.toEuclideanLin A (conj x)) = Matrix.toEuclideanLin (A.map star) x := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, star_sum, mul_comm]

/-- The square of the conjugate-linear map $Tx = A\bar x$ on $\mathbb{K}^n$ is the linear map
$x \mapsto A\bar A x$:
$$A\,\overline{A\bar x} = A\bar A x.$$
This is the operator $T^2$ whose Krylov subspaces make up the Saunders subspaces of $(A, b)$. -/
theorem toEuclideanLin_conj_toEuclideanLin_conj [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    Matrix.toEuclideanLin A (conj (Matrix.toEuclideanLin A (conj x))) =
      Matrix.toEuclideanLin (A * A.map star) x := by
  rw [conj_toEuclideanLin_conj, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

end EuclideanSpace

/-! ### Complex-symmetric operators -/

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

open InnerProductSpace

/-- Let $C : E \to E$ be conjugate-linear. A linear map $A : E \to E$ is **complex symmetric**
with respect to $C$ if the bilinear form $(x, y) \mapsto \langle Cx, Ay \rangle$ is symmetric:
$$\langle Cx, Ay \rangle = \langle Cy, Ax \rangle \qquad (x, y \in E).$$

For a matrix and entrywise conjugation this is $A^\top = A$
(`Matrix.isComplexSymmetric_toEuclideanLin_iff`), the class of complex-symmetric matrices of §1 of
[liu2025obtaining]. -/
def IsComplexSymmetric (A : E →ₗ[𝕜] E) (C : E →ₗ⋆[𝕜] E) : Prop :=
  ∀ x y, ⟪C x, A y⟫_𝕜 = ⟪C y, A x⟫_𝕜

variable {C : E →ₗ⋆[𝕜] E} {A : E →ₗ[𝕜] E}

/-- $A$ is complex symmetric with respect to $C$ if and only if
$\langle Cx, Ay\rangle = \langle Cy, Ax\rangle$ for all $x, y$. -/
theorem isComplexSymmetric_def :
    A.IsComplexSymmetric C ↔ ∀ x y, ⟪C x, A y⟫_𝕜 = ⟪C y, A x⟫_𝕜 :=
  Iff.rfl

/-- If $A$ is complex symmetric with respect to $C$, then
$\langle Cx, Ay \rangle = \langle Cy, Ax \rangle$. -/
theorem IsComplexSymmetric.inner_eq (hA : A.IsComplexSymmetric C) (x y : E) :
    ⟪C x, A y⟫_𝕜 = ⟪C y, A x⟫_𝕜 :=
  hA x y

/-- Let $C$ be a conjugation and $A$ complex symmetric. The conjugate-linear map
$T x = A(Cx)$ satisfies $\langle Tx, y \rangle = \langle Ty, x \rangle$. -/
theorem IsComplexSymmetric.inner_apply_apply_left (hC : IsConjugation C)
    (hA : A.IsComplexSymmetric C) (x y : E) : ⟪A (C x), y⟫_𝕜 = ⟪A (C y), x⟫_𝕜 := by
  rw [← inner_conj_symm, ← hC.apply_apply y, hC.apply_apply (C y), hA (C y) (C x),
    hC.apply_apply, inner_conj_symm]

/-- Let $C$ be a conjugation and $A$ complex symmetric. Then
$\langle CACx, y \rangle = \langle x, Ay \rangle$ for all $x, y$. -/
theorem IsComplexSymmetric.inner_conj_apply_conj (hC : IsConjugation C)
    (hA : A.IsComplexSymmetric C) (x y : E) : ⟪C (A (C x)), y⟫_𝕜 = ⟪x, A y⟫_𝕜 := by
  rw [hC.inner_apply_left, hA, hC.apply_apply]

/-- Let $E$ be finite-dimensional and $C$ a conjugation of $E$. A linear map $A : E \to E$ is
complex symmetric with respect to $C$ if and only if its adjoint is
$$A^* = CAC.$$

The map $CAC$ is the linear map `(C.comp A).comp C`. For a matrix and entrywise conjugation,
$CAC$ is $\bar A$ and the statement is that $A^\top = A$ if and only if $A^H = \bar A$. -/
theorem isComplexSymmetric_iff_adjoint_eq [FiniteDimensional 𝕜 E] (hC : IsConjugation C) :
    A.IsComplexSymmetric C ↔ adjoint A = (C.comp A).comp C := by
  constructor
  · intro hA
    refine ((LinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
    simpa using hA.inner_conj_apply_conj hC x y
  · intro h x y
    have : ⟪adjoint A (C x), y⟫_𝕜 = ⟪C x, A y⟫_𝕜 := adjoint_inner_left A y (C x)
    rw [← this, h]
    simp only [comp_apply, hC.apply_apply]
    rw [hC.inner_apply_left]

/-- Let $C$ be a conjugation and $A$ complex symmetric with respect to $C$. Then
$$(\operatorname{range} A)^\perp = C(\ker A).$$

This is the operator form of a consequence of the Takagi factorization $A = U \Sigma U^\top$ of a
complex-symmetric matrix, §2.2 of [liu2025obtaining]: $\ker A^H = \overline{\ker A}$. No finite
dimension is needed. The companion statement $(\ker A)^\perp = C(\operatorname{range} A)$ is
`LinearMap.IsComplexSymmetric.orthogonal_ker_eq_map_range`. -/
theorem IsComplexSymmetric.orthogonal_range_eq_map_ker (hC : IsConjugation C)
    (hA : A.IsComplexSymmetric C) : (range A)ᗮ = (ker A).map C := by
  ext v
  rw [hC.mem_map_iff, mem_ker, Submodule.mem_orthogonal]
  constructor
  · intro h
    have := h (A (C (A (C v)))) (mem_range_self _ _)
    rwa [hA.inner_apply_apply_left hC, inner_self_eq_zero] at this
  · rintro h _ ⟨x, rfl⟩
    rw [← hC.apply_apply x, hA.inner_apply_apply_left hC, h, inner_zero_left]

/-- Let $E$ be finite-dimensional, $C$ a conjugation and $A$ complex symmetric with respect to
$C$. Then
$$(\ker A)^\perp = C(\operatorname{range} A).$$

This is the operator form of a consequence of the Takagi factorization of a complex-symmetric
matrix, §2.2 of [liu2025obtaining]: $\operatorname{range} A^H = \overline{\operatorname{range}
A}$. -/
theorem IsComplexSymmetric.orthogonal_ker_eq_map_range [FiniteDimensional 𝕜 E]
    (hC : IsConjugation C) (hA : A.IsComplexSymmetric C) : (ker A)ᗮ = (range A).map C := by
  rw [← hC.map_map (ker A), ← hA.orthogonal_range_eq_map_ker hC, ← hC.map_orthogonal,
    Submodule.orthogonal_orthogonal]

end LinearMap

/-- Let $A \in \mathbb{K}^{n \times n}$. The operator $x \mapsto Ax$ on $\mathbb{K}^n$ is
complex symmetric with respect to entrywise conjugation if and only if $A$ is symmetric:
$$A^\top = A.$$

The condition $\langle \bar x, Ay \rangle = \langle \bar y, Ax \rangle$ is
$x^\top A y = y^\top A x$. -/
theorem Matrix.isComplexSymmetric_toEuclideanLin_iff {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) :
    (Matrix.toEuclideanLin A).IsComplexSymmetric EuclideanSpace.conj ↔ Aᵀ = A := by
  have key : ∀ x y : EuclideanSpace 𝕜 n,
      ⟪EuclideanSpace.conj x, Matrix.toEuclideanLin A y⟫_𝕜 = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
    intro x y
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  constructor
  · intro h
    ext i j
    have := h (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    simpa [key, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  · intro h x y
    rw [key, key, Matrix.dotProduct_mulVec, ← h, Matrix.vecMul_transpose, h, dotProduct_comm]

/-- Let $A \in \mathbb{K}^{n \times n}$. The operator $x \mapsto Ax$ on $\mathbb{K}^n$ is
complex symmetric with respect to entrywise conjugation if and only if $A$ is symmetric
(`Matrix.IsSymm`). This is `Matrix.isComplexSymmetric_toEuclideanLin_iff` with the right side
read as `A.IsSymm`. -/
theorem Matrix.isComplexSymmetric_toEuclideanLin_iff_isSymm {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) :
    (Matrix.toEuclideanLin A).IsComplexSymmetric EuclideanSpace.conj ↔ A.IsSymm :=
  Matrix.isComplexSymmetric_toEuclideanLin_iff A

/-! ### The transpose with respect to conjugations -/

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

open InnerProductSpace

/-- Let $E$ and $F$ be finite-dimensional with conjugate-linear maps $C_E$ and $C_F$, and let
$S : F \to E$ be linear. The **transpose** of $S$ with respect to $C_F$ and $C_E$ is the linear map
$$S^\top = C_F S^* C_E : E \to F.$$

When $C_F$ is a conjugation, $\langle C_F y, S^\top x \rangle = \langle C_E x, S y \rangle$
(`LinearMap.inner_conj_transposeWith`): the bilinear forms of $C_E$ and $C_F$ make $S^\top$ the
transpose of $S$. For matrices and entrywise conjugations $S^\top$ is the matrix transpose
(`LinearMap.transposeWith_toEuclideanLin`), and if $A$ is complex symmetric, so is $S^\top A S$
(`LinearMap.IsComplexSymmetric.transposeWith_comp_comp`); this is the preconditioned matrix (B.1)
of [liu2025obtaining]. -/
noncomputable def transposeWith (CF : F →ₗ⋆[𝕜] F) (CE : E →ₗ⋆[𝕜] E) (S : F →ₗ[𝕜] E) :
    E →ₗ[𝕜] F :=
  (CF.comp (adjoint S)).comp CE

variable {CF : F →ₗ⋆[𝕜] F} {CE : E →ₗ⋆[𝕜] E}

/-- The transpose is $S^\top x = C_F(S^*(C_E x))$. -/
theorem transposeWith_apply (S : F →ₗ[𝕜] E) (x : E) :
    transposeWith CF CE S x = CF (adjoint S (CE x)) :=
  rfl

/-- If $C_F$ is a conjugation, the transpose $S^\top = C_F S^* C_E$ satisfies
$$\langle C_F y, S^\top x \rangle = \langle C_E x, S y \rangle \qquad (x \in E,\ y \in F).$$
-/
theorem inner_conj_transposeWith (hCF : IsConjugation CF) (S : F →ₗ[𝕜] E) (x : E) (y : F) :
    ⟪CF y, transposeWith CF CE S x⟫_𝕜 = ⟪CE x, S y⟫_𝕜 := by
  rw [transposeWith_apply, hCF.inner_apply_apply, adjoint_inner_left]

/-- Let $C_E$ and $C_F$ be conjugations and let $A : E \to E$ be complex symmetric with respect
to $C_E$. For every linear map $S : F \to E$, the map $S^\top A S : F \to F$ is complex symmetric
with respect to $C_F$, where $S^\top$ = `LinearMap.transposeWith CF CE S`.

For matrices and entrywise conjugations this says that $S^\top A S$ is symmetric when $A$ is: the
preconditioned matrix (B.1) of [liu2025obtaining]. -/
theorem IsComplexSymmetric.transposeWith_comp_comp (hCE : IsConjugation CE)
    (hCF : IsConjugation CF) {A : E →ₗ[𝕜] E} (hA : A.IsComplexSymmetric CE) (S : F →ₗ[𝕜] E) :
    ((transposeWith CF CE S).comp (A.comp S)).IsComplexSymmetric CF := by
  intro x y
  simp only [comp_apply, inner_conj_transposeWith hCF]
  rw [hCE.inner_apply_left, hA, ← hCE.inner_apply_left]

/-- For matrices with entrywise conjugations, the transpose of $x \mapsto Sx$ is
$x \mapsto S^\top x$. -/
theorem transposeWith_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (S : Matrix m n 𝕜) :
    transposeWith EuclideanSpace.conj EuclideanSpace.conj (Matrix.toEuclideanLin S) =
      Matrix.toEuclideanLin Sᵀ := by
  ext x i
  simp [transposeWith_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.mulVec,
    dotProduct]

end LinearMap
