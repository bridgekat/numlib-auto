/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Decomposition.SVD
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Generalized inverses of rectangular matrices

An inner inverse satisfies $AXA=A$ and an outer inverse satisfies $XAX=X$. The Penrose
conditions include these two equations and require the two products $AX$ and $XA$ to be
Hermitian. Over real or complex scalars, their common solution is the Moore–Penrose inverse.
The uniqueness of this solution gives algebraic identities of the Moore–Penrose inverse
`Matrix.pinv`: its behaviour under scalar multiplication, entrywise conjugation and
transposition, and the pseudoinverse of a Gram matrix $S S^H$.

## Main results

* `Matrix.penroseInverses_univ`: the four Penrose equations have the unique solution $A^+$.
* `Matrix.pinv_smul`: $(cA)^+ = c^{-1} A^+$.
* `Matrix.pinv_map_star`: $(\bar A)^+ = \overline{A^+}$.
* `Matrix.pinv_transpose`: $(A^\top)^+ = (A^+)^\top$.
* `Matrix.pinv_self_mul_conjTranspose`: $(S S^H)^+ = (S^+)^H S^+$, Fact 3.0.1 of
  [liu2025obtaining].
-/

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

section Semiring

variable {R : Type*} [Semiring R] {A : Matrix m n R} {X Y Z : Matrix n m R}

/-- A matrix $X$ is an **inner inverse** of $A$ if $AXA=A$. -/
def IsInnerInverse (A : Matrix m n R) (X : Matrix n m R) : Prop :=
  A * X * A = A

/-- A matrix $X$ is an **outer inverse** of $A$ if $XAX=X$. -/
def IsOuterInverse (A : Matrix m n R) (X : Matrix n m R) : Prop :=
  X * A * X = X

/-- The inner inverse relation is the first Penrose equation. -/
theorem isInnerInverse_iff : A.IsInnerInverse X ↔ A * X * A = A :=
  Iff.rfl

/-- The outer inverse relation is the second Penrose equation. -/
theorem isOuterInverse_iff : A.IsOuterInverse X ↔ X * A * X = X :=
  Iff.rfl

/-- Being an outer inverse of $A$ is equivalent to having $A$ as an inner inverse. -/
theorem isOuterInverse_iff_isInnerInverse : A.IsOuterInverse X ↔ X.IsInnerInverse A :=
  Iff.rfl

/-- If $X$ is an inner inverse of $A$, then $AX$ is idempotent. -/
theorem IsInnerInverse.isIdempotentElem_mul (h : A.IsInnerInverse X) :
    IsIdempotentElem (A * X) := by
  change (A * X) * (A * X) = A * X
  rw [← Matrix.mul_assoc, isInnerInverse_iff.mp h]

/-- If $X$ is an inner inverse of $A$, then $XA$ is idempotent. -/
theorem IsInnerInverse.isIdempotentElem_mul_rev (h : A.IsInnerInverse X) :
    IsIdempotentElem (X * A) := by
  change (X * A) * (X * A) = X * A
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, isInnerInverse_iff.mp h]

/-- Multiplying $YAZ$ on the left by $A$ gives $AZ$ when $Y$ is an inner inverse. -/
theorem IsInnerInverse.mul_mul_inner (hY : A.IsInnerInverse Y) :
    A * (Y * A * Z) = A * Z := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, isInnerInverse_iff.mp hY]

/-- Multiplying $YAZ$ on the right by $A$ gives $YA$ when $Z$ is an inner inverse. -/
theorem IsInnerInverse.inner_mul_mul (hZ : A.IsInnerInverse Z) :
    (Y * A * Z) * A = Y * A := by
  calc
    (Y * A * Z) * A = Y * (A * Z * A) := by simp only [Matrix.mul_assoc]
    _ = Y * A := by rw [isInnerInverse_iff.mp hZ]

/-- The product $YAZ$ of two inner inverses with $A$ is an inner inverse of $A$. -/
theorem IsInnerInverse.isInnerInverse_mul (hY : A.IsInnerInverse Y)
    (hZ : A.IsInnerInverse Z) : A.IsInnerInverse (Y * A * Z) := by
  rw [isInnerInverse_iff, hY.mul_mul_inner]
  exact hZ

/-- The product $YAZ$ of two inner inverses with $A$ is also an outer inverse of $A$. -/
theorem IsInnerInverse.isOuterInverse_mul (hY : A.IsInnerInverse Y)
    (hZ : A.IsInnerInverse Z) : A.IsOuterInverse (Y * A * Z) := by
  rw [isOuterInverse_iff, hZ.inner_mul_mul]
  calc
    Y * A * (Y * A * Z) = Y * (A * (Y * A * Z)) := Matrix.mul_assoc _ _ _
    _ = Y * (A * Z) := by rw [hY.mul_mul_inner]
    _ = Y * A * Z := (Matrix.mul_assoc _ _ _).symm

end Semiring

section Field

variable {K : Type*} [Field K] {A : Matrix m n K} {X : Matrix n m K}

/-- An inner inverse has rank at least that of the original matrix. -/
theorem IsInnerInverse.rank_le (h : A.IsInnerInverse X) : A.rank ≤ X.rank := by
  calc
    A.rank = (A * X * A).rank := congrArg rank (isInnerInverse_iff.mp h).symm
    _ ≤ (A * X).rank := rank_mul_le_left _ _
    _ ≤ X.rank := rank_mul_le_right _ _

/-- An outer inverse has rank at most that of the original matrix. -/
theorem IsOuterInverse.rank_le (h : A.IsOuterInverse X) : X.rank ≤ A.rank :=
  (isOuterInverse_iff_isInnerInverse.mp h).rank_le

/-- If $X$ is an inner inverse of $A$, then $AX$ has rank equal to that of $A$. -/
theorem IsInnerInverse.rank_mul (h : A.IsInnerInverse X) : (A * X).rank = A.rank := by
  refine le_antisymm (rank_mul_le_left ..) ?_
  simpa only [isInnerInverse_iff.mp h] using rank_mul_le_left (A * X) A

/-- If $X$ is an inner inverse of $A$, then $XA$ has rank equal to that of $A$. -/
theorem IsInnerInverse.rank_mul_rev (h : A.IsInnerInverse X) : (X * A).rank = A.rank := by
  refine le_antisymm (rank_mul_le_right ..) ?_
  simpa only [← Matrix.mul_assoc, isInnerInverse_iff.mp h] using rank_mul_le_right A (X * A)

/-- An inner inverse makes $AX$ a projection onto the range of $A$. -/
theorem IsInnerInverse.range_mul (h : A.IsInnerInverse X) :
    LinearMap.range (A * X).mulVecLin = LinearMap.range A.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨v, rfl⟩
    refine ⟨A.mulVecLin v, ?_⟩
    rw [← LinearMap.comp_apply, ← mulVecLin_mul, isInnerInverse_iff.mp h]

/-- An inner inverse makes $XA$ a projection with the same kernel as $A$. -/
theorem IsInnerInverse.ker_mul_rev (h : A.IsInnerInverse X) :
    LinearMap.ker (X * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_mul, LinearMap.comp_apply]
  constructor
  · intro hv
    calc
      A.mulVecLin v = (A * X * A).mulVecLin v := by rw [isInnerInverse_iff.mp h]
      _ = A.mulVecLin (X.mulVecLin (A.mulVecLin v)) := by
        simp only [mulVecLin_mul, LinearMap.comp_apply]
      _ = 0 := by rw [hv, map_zero]
  · intro hv
    rw [hv, map_zero]

/-- An inner inverse is an outer inverse if and only if it has the same rank as the matrix. -/
theorem IsInnerInverse.isOuterInverse_iff_rank_eq (h : A.IsInnerInverse X) :
    A.IsOuterInverse X ↔ X.rank = A.rank := by
  refine ⟨fun h' => le_antisymm h'.rank_le h.rank_le, fun hRank => ?_⟩
  have hle : LinearMap.range (X * A).mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hrange := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_range_mulVecLin, finrank_range_mulVecLin]
    exact h.rank_mul_rev.trans hRank.symm)
  rw [isOuterInverse_iff, ext_iff_mulVec]
  intro v
  change (X * A * X).mulVecLin v = X.mulVecLin v
  have hv : X.mulVecLin v ∈ LinearMap.range (X * A).mulVecLin := by
    rw [hrange]
    exact LinearMap.mem_range_self _ _
  obtain ⟨u, hu⟩ := hv
  rw [mulVecLin_mul, LinearMap.comp_apply, ← hu, ← LinearMap.comp_apply, ← mulVecLin_mul,
    h.isIdempotentElem_mul_rev.eq]

end Field

/-- The four equations that characterize the Moore–Penrose inverse. -/
inductive PenroseCondition
  /-- The first Penrose equation, $AXA=A$. -/
  | inner
  /-- The second Penrose equation, $XAX=X$. -/
  | outer
  /-- The third Penrose equation, $(AX)^H=AX$. -/
  | hermitianMul
  /-- The fourth Penrose equation, $(XA)^H=XA$. -/
  | hermitianMulRev
  deriving DecidableEq

section Star

variable {R : Type*} [Semiring R] [Star R]

/-- The proposition that $X$ satisfies a specified Penrose equation for $A$. -/
def PenroseCondition.Holds (A : Matrix m n R) (X : Matrix n m R) :
    PenroseCondition → Prop
  | .inner => A.IsInnerInverse X
  | .outer => A.IsOuterInverse X
  | .hermitianMul => (A * X).IsHermitian
  | .hermitianMulRev => (X * A).IsHermitian

/-- The matrices that satisfy every Penrose equation in a given set. -/
def penroseInverses (A : Matrix m n R) (s : Set PenroseCondition) : Set (Matrix n m R) :=
  {X | ∀ c ∈ s, c.Holds A X}

/-- Membership in the class associated with $s$ means satisfying every condition in $s$. -/
theorem mem_penroseInverses_iff {A : Matrix m n R} {X : Matrix n m R}
    {s : Set PenroseCondition} : X ∈ A.penroseInverses s ↔ ∀ c ∈ s, c.Holds A X :=
  Iff.rfl

end Star

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [DecidableEq n] {A : Matrix m n 𝕜}
  {Y Z : Matrix n m 𝕜}

/-- The Moore–Penrose inverse satisfies every Penrose equation. -/
theorem penroseCondition_pinv (A : Matrix m n 𝕜) (c : PenroseCondition) :
    c.Holds A A.pinv := by
  cases c
  · exact A.mul_pinv_mul_self
  · exact A.pinv_mul_self_mul_pinv
  · exact A.isHermitian_mul_pinv
  · exact A.isHermitian_pinv_mul

/-- The matrices satisfying all four Penrose equations form the singleton containing $A^\dagger$. -/
theorem penroseInverses_univ (A : Matrix m n 𝕜) :
    A.penroseInverses Set.univ = {A.pinv} := by
  ext X
  rw [Set.mem_singleton_iff, mem_penroseInverses_iff]
  refine ⟨fun h => A.pinv_unique (h .inner trivial) (h .outer trivial)
    (h .hermitianMul trivial) (h .hermitianMulRev trivial), ?_⟩
  rintro rfl c _
  exact A.penroseCondition_pinv c

/-- If $Y$ and $Z$ are inner inverses and $AZ$ and $YA$ are Hermitian, then
$YAZ$ is the Moore–Penrose inverse of $A$. -/
theorem pinv_eq_of_innerInverse_mul (hY : A.IsInnerInverse Y) (hZ : A.IsInnerInverse Z)
    (hYA : (Y * A).IsHermitian) (hAZ : (A * Z).IsHermitian) : A.pinv = Y * A * Z := by
  refine (A.pinv_unique (hY.isInnerInverse_mul hZ) (hY.isOuterInverse_mul hZ) ?_ ?_).symm
  · rwa [hY.mul_mul_inner]
  · rwa [hZ.inner_mul_mul]

end RCLike

/-! ### Algebraic identities of the Moore–Penrose inverse -/

section PinvIdentities

variable {𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]

/-- The pseudoinverse of the zero matrix is zero: $0^+ = 0$. -/
theorem pinv_zero : (0 : Matrix m n 𝕜).pinv = 0 :=
  ((0 : Matrix m n 𝕜).pinv_unique (by simp) (by simp) (by simp) (by simp)).symm

/-- **The pseudoinverse of a scalar multiple.** For every $A \in \mathbb{K}^{m \times n}$ and every
scalar $c \in \mathbb{K}$,
$$(cA)^+ = c^{-1} A^+.$$
For $c = 0$ both sides are $0$, with the convention $0^{-1} = 0$. This is used in the proof of
Corollary 2.5 of [liu2025obtaining], for $c = i$. -/
theorem pinv_smul (A : Matrix m n 𝕜) (c : 𝕜) : (c • A).pinv = c⁻¹ • A.pinv := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [pinv_zero]
  have h : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  have h' : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  refine ((c • A).pinv_unique ?_ ?_ ?_ ?_).symm <;>
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, h', one_smul]
  · rw [mul_pinv_mul_self]
  · rw [pinv_mul_self_mul_pinv]
  · exact A.isHermitian_mul_pinv
  · exact A.isHermitian_pinv_mul

omit [Fintype m] [DecidableEq n] in
/-- Entrywise conjugation is multiplicative: $\overline{AB} = \bar A \bar B$. -/
private theorem map_star_mul {l : Type*} (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd 𝕜)

/-- **The pseudoinverse commutes with entrywise conjugation.** For every
$A \in \mathbb{K}^{m \times n}$,
$$(\bar A)^+ = \overline{A^+}.$$
Together with `Matrix.pinv_conjTranspose` this gives $(A^\top)^+ = (A^+)^\top$
(`Matrix.pinv_transpose`). Both are used in §2.2 and Appendix B of [liu2025obtaining]. -/
theorem pinv_map_star (A : Matrix m n 𝕜) : (A.map star).pinv = A.pinv.map star := by
  refine ((A.map star).pinv_unique ?_ ?_ ?_ ?_).symm
  · rw [← map_star_mul, ← map_star_mul, mul_pinv_mul_self]
  · rw [← map_star_mul, ← map_star_mul, pinv_mul_self_mul_pinv]
  · rw [← map_star_mul]
    exact A.isHermitian_mul_pinv.map star fun _ => rfl
  · rw [← map_star_mul]
    exact A.isHermitian_pinv_mul.map star fun _ => rfl

/-- **The pseudoinverse commutes with transposition.** For every $A \in \mathbb{K}^{m \times n}$,
$$(A^\top)^+ = (A^+)^\top.$$
-/
theorem pinv_transpose [DecidableEq m] (A : Matrix m n 𝕜) : Aᵀ.pinv = A.pinvᵀ := by
  have h1 : Aᵀ = Aᴴ.map star := by ext; simp
  have h2 : A.pinvᵀ = A.pinvᴴ.map star := by ext; simp
  rw [h1, h2, pinv_map_star, pinv_conjTranspose]

variable [DecidableEq m] {d : Type*} [Fintype d] [DecidableEq d] (S : Matrix d m 𝕜)

/-- **Fact 3.0.1** of [liu2025obtaining], the pseudoinverse of a Gram matrix. For every
$S \in \mathbb{K}^{d \times m}$ and $M = S S^H$,
$$M^+ = (S^+)^H S^+.$$

The other identities of Fact 3.0.1 are `Matrix.self_mul_conjTranspose_mul_pinv` and
`Matrix.pinv_self_mul_conjTranspose_mul` ($M M^+ = M^+ M = S S^+$),
`Matrix.mul_pinv_eq_pinv_conjTranspose_mul` ($S S^+ = (S^+)^H S^H$),
`Matrix.pinv_mul_eq_conjTranspose_mul_pinv_conjTranspose` ($S^+ S = S^H (S^+)^H$),
`Matrix.pinv_mul_self_mul_conjTranspose` ($S^+ M = S^H$) and
`Matrix.pinv_self_mul_conjTranspose_mul_self` ($(S^+)^H = M^+ S$). The product $S S^+$ is the
orthogonal projection onto the range of $S$ (`Matrix.mul_pinv_eq_starProjection`). -/
theorem pinv_self_mul_conjTranspose : (S * Sᴴ).pinv = S.pinvᴴ * S.pinv := by
  have h1 : Sᴴ * S.pinvᴴ = S.pinv * S := by
    rw [← conjTranspose_mul, S.isHermitian_pinv_mul.eq]
  have h2 : S.pinvᴴ * Sᴴ = S * S.pinv := by
    rw [← conjTranspose_mul, S.isHermitian_mul_pinv.eq]
  have hMB : S * Sᴴ * (S.pinvᴴ * S.pinv) = S * S.pinv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_pinv_mul_self]
  have hBM : S.pinvᴴ * S.pinv * (S * Sᴴ) = S * S.pinv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.pinv, pinv_mul_self_mul_conjTranspose, h2]
  refine ((S * Sᴴ).pinv_unique ?_ ?_ ?_ ?_).symm
  · rw [hMB, Matrix.mul_assoc, ← Matrix.mul_assoc S.pinv, pinv_mul_self_mul_conjTranspose]
  · rw [hBM, ← h2, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, h1, pinv_mul_self_mul_pinv]
  · rw [hMB]
    exact S.isHermitian_mul_pinv
  · rw [hBM]
    exact S.isHermitian_mul_pinv

omit [DecidableEq d] in
/-- For every $S \in \mathbb{K}^{d \times m}$, $S S^+ = (S^+)^H S^H$, because $S S^+$ is
Hermitian. -/
theorem mul_pinv_eq_pinv_conjTranspose_mul : S * S.pinv = S.pinvᴴ * Sᴴ := by
  rw [← conjTranspose_mul, S.isHermitian_mul_pinv.eq]

omit [DecidableEq d] in
/-- For every $S \in \mathbb{K}^{d \times m}$, $S^+ S = S^H (S^+)^H$, because $S^+ S$ is
Hermitian. -/
theorem pinv_mul_eq_conjTranspose_mul_pinv_conjTranspose : S.pinv * S = Sᴴ * S.pinvᴴ := by
  rw [← conjTranspose_mul, S.isHermitian_pinv_mul.eq]

/-- For every $S \in \mathbb{K}^{d \times m}$ and $M = S S^H$, $M M^+ = S S^+$. -/
theorem self_mul_conjTranspose_mul_pinv : S * Sᴴ * (S * Sᴴ).pinv = S * S.pinv := by
  rw [pinv_self_mul_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ,
    ← pinv_mul_eq_conjTranspose_mul_pinv_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_pinv_mul_self]

/-- For every $S \in \mathbb{K}^{d \times m}$ and $M = S S^H$, $M^+ M = S S^+$. -/
theorem pinv_self_mul_conjTranspose_mul : (S * Sᴴ).pinv * (S * Sᴴ) = S * S.pinv := by
  rw [pinv_self_mul_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc S.pinv,
    pinv_mul_self_mul_conjTranspose, mul_pinv_eq_pinv_conjTranspose_mul]

/-- For every $S \in \mathbb{K}^{d \times m}$ and $M = S S^H$, $M^+ S = (S^+)^H$. -/
theorem pinv_self_mul_conjTranspose_mul_self : (S * Sᴴ).pinv * S = S.pinvᴴ := by
  rw [pinv_self_mul_conjTranspose, Matrix.mul_assoc,
    pinv_mul_eq_conjTranspose_mul_pinv_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul,
    ← conjTranspose_mul, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

end PinvIdentities

end Matrix
