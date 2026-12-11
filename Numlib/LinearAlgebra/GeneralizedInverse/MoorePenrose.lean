/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Numlib.Analysis.InnerProductSpace.LeastSquares
import Numlib.LinearAlgebra.Matrix.Decomposition.SVD

/-!
# The Moore–Penrose inverse of a linear map

Let $E$ and $F$ be inner product spaces over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, with $E$
finite-dimensional, and let $T : E \to F$ be linear. The restriction of $T$ to $(\ker T)^\perp$ is
an isomorphism onto $\operatorname{range} T$. The **Moore–Penrose inverse** of $T$ is
$$T^\dagger y = \bigl(T|_{(\ker T)^\perp}\bigr)^{-1} P_{\operatorname{range} T}\, y ,$$
where $P_V$ is the orthogonal projection onto a subspace $V$. It is the coordinate-free form of the
matrix pseudoinverse `Matrix.pinv`. This file defines it and proves the Penrose conditions in
projection form,
$$T T^\dagger = P_{\operatorname{range} T}, \qquad T^\dagger T = P_{(\ker T)^\perp},$$
the least-squares characterization ($T^\dagger y$ is the minimizer of $\|Tx - y\|$ of least norm),
the spectral formula $T^\dagger y = \sum_{\lambda_i \neq 0} \lambda_i^{-1} \langle b_i, y \rangle
b_i$ for a symmetric operator with orthonormal eigenbasis $(b_i)$ and eigenvalues $(\lambda_i)$, and
the norm identity: for $c \ge 0$, $\|T^\dagger\| \le c$ if and only if $\|x\| \le c \|Tx\|$ for all
$x \in (\ker T)^\perp$ (for symmetric $T$, for all $x \in \operatorname{range} T$). It finally
identifies `Matrix.pinv` with it through `Matrix.toEuclideanLin`.

The pseudoinverse direction $p = -\tilde H^\dagger g$ of Newton-MR ([roosta2022newton],
[liu2021convergence]), the equivalence of (1.6) and (1.7) of [liu2021convergence] and its
Assumption 5 $\|\tilde H^\dagger\| \le C/\varepsilon$ use this operator, and so do the MINRES
pseudoinverse results of [liu2025obtaining].

## Main definitions

* `LinearMap.pinv`: the Moore–Penrose inverse $T^\dagger : F \to E$.
* `LinearMap.orthogonalKerEquivRange`: the restriction of $T$, an isomorphism
  $(\ker T)^\perp \cong \operatorname{range} T$.

## Main results

* `LinearMap.pinv_apply_eq_iff`: $x = T^\dagger y$ if and only if $x \in (\ker T)^\perp$ and
  $Tx = P_{\operatorname{range} T}\, y$. Every other result is proved from this characterization.
* `LinearMap.apply_pinv_apply` and `LinearMap.pinv_apply_apply`: $T T^\dagger y =
  P_{\operatorname{range} T}\, y$ and $T^\dagger T x = P_{(\ker T)^\perp}\, x$; with
  `LinearMap.ker_pinv` and `LinearMap.range_pinv`, $\ker T^\dagger = (\operatorname{range} T)^\perp$
  and $\operatorname{range} T^\dagger = (\ker T)^\perp$.
* `LinearMap.isMinNormLeastSquaresSolution_pinv_apply` and
  `LinearMap.isMinNormLeastSquaresSolution_iff_eq_pinv`: $T^\dagger y$ is the minimum-norm
  least-squares solution of $Tx = y$, and the only one.
* `LinearMap.comp_pinv_comp`, `LinearMap.pinv_comp_comp`, `LinearMap.isSymmetric_comp_pinv` and
  `LinearMap.isSymmetric_pinv_comp`: the four Penrose conditions.
* `LinearMap.IsSymmetric.pinv`: the Moore–Penrose inverse of a symmetric operator is symmetric;
  `LinearMap.IsSymmetric.pinv_comp` and `LinearMap.comp_pinv`: then
  $T^\dagger T = T T^\dagger = P_{\operatorname{range} T}$.
* `LinearMap.IsSymmetric.pinv_apply_eq_sum` and `LinearMap.IsSymmetric.norm_pinv_apply_sq`: the
  spectral formula and $\|T^\dagger y\|^2 = \sum_i |\langle b_i, y \rangle|^2 / \lambda_i^2$.
* `LinearMap.norm_pinv_apply_le_iff` and `LinearMap.norm_toContinuousLinearMap_pinv_le_iff`: the
  norm identity, pointwise and for the operator norm, with the symmetric forms
  `LinearMap.IsSymmetric.norm_pinv_apply_le_iff` and
  `LinearMap.IsSymmetric.norm_toContinuousLinearMap_pinv_le_iff`.
* `Matrix.toEuclideanLin_pinv`: `Matrix.pinv` is the Moore–Penrose inverse of the operator of the
  matrix.

## Implementation notes

* Only $E$ needs to be finite-dimensional: then $\ker T$ and $\operatorname{range} T$ are finite-
  dimensional, so both have orthogonal projections. The operator-norm statements take $F$
  finite-dimensional as well, so that `LinearMap.toContinuousLinearMap` applies to $T^\dagger$.
* The projections are `Submodule.starProjection`, continuous linear maps $F \to F$ and $E \to E$,
  coerced to linear maps in the identities between linear maps.
* The Lean convention $0^{-1} = 0$ removes the terms of the kernel from the spectral formula, so the
  sum runs over all eigenvalues.
* The solution predicates of least squares (`LinearMap.IsLeastSquaresSolution`,
  `LinearMap.IsMinNormLeastSquaresSolution`) are those of
  `Numlib.Analysis.InnerProductSpace.LeastSquares`; this file defines only the operator and
  characterizes it through them.
-/

open Submodule

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E]

section General

variable (T : E →ₗ[𝕜] F)

/-- Let $T : E \to F$ be linear. Then $T$ takes the same value at $x$ and at its orthogonal
projection onto $(\ker T)^\perp$: $T (P_{(\ker T)^\perp} x) = Tx$. -/
theorem apply_starProjection_orthogonal_ker (x : E) :
    T ((ker T)ᗮ.starProjection x) = T x := by
  have h : x - (ker T)ᗮ.starProjection x ∈ ker T := by
    simpa only [orthogonal_orthogonal] using (ker T)ᗮ.sub_starProjection_mem_orthogonal x
  rw [mem_ker, map_sub, sub_eq_zero] at h
  exact h.symm

omit [FiniteDimensional 𝕜 E] in
variable {T} in
/-- The map $T$ is injective on $(\ker T)^\perp$: if $x, x' \in (\ker T)^\perp$ and $Tx = Tx'$,
then $x = x'$. -/
theorem eq_of_mem_orthogonal_ker {x x' : E} (hx : x ∈ (ker T)ᗮ) (hx' : x' ∈ (ker T)ᗮ)
    (h : T x = T x') : x = x' := by
  have hk : x - x' ∈ ker T := by rw [mem_ker, map_sub, h, sub_self]
  have h0 : x - x' ∈ ker T ⊓ (ker T)ᗮ := ⟨hk, sub_mem hx hx'⟩
  rw [inf_orthogonal_eq_bot, mem_bot] at h0
  exact sub_eq_zero.1 h0

/-- The restriction of $T : E \to F$ to $(\ker T)^\perp$, as a linear isomorphism
$(\ker T)^\perp \cong \operatorname{range} T$. It sends $x$ to $Tx$
(`LinearMap.coe_orthogonalKerEquivRange_apply`). -/
noncomputable def orthogonalKerEquivRange : (ker T)ᗮ ≃ₗ[𝕜] range T :=
  LinearEquiv.ofBijective
    ((T ∘ₗ (ker T)ᗮ.subtype).codRestrict (range T) fun x => mem_range_self T x)
    ⟨fun x x' h => Subtype.ext (eq_of_mem_orthogonal_ker x.2 x'.2 (congrArg Subtype.val h)), by
      rintro ⟨_, z, rfl⟩
      exact ⟨⟨(ker T)ᗮ.starProjection z, starProjection_apply_mem _ z⟩,
        Subtype.ext (T.apply_starProjection_orthogonal_ker z)⟩⟩

/-- The isomorphism `LinearMap.orthogonalKerEquivRange T` sends $x \in (\ker T)^\perp$ to $Tx$. -/
@[simp]
theorem coe_orthogonalKerEquivRange_apply (x : (ker T)ᗮ) :
    (T.orthogonalKerEquivRange x : F) = T x :=
  rfl

/-- The **Moore–Penrose inverse** $T^\dagger : F \to E$ of a linear map $T : E \to F$, where $E$
is finite-dimensional: $T^\dagger y$ is the unique $x \in (\ker T)^\perp$ with
$$Tx = P_{\operatorname{range} T}\, y .$$

It is the composite of the orthogonal projection onto $\operatorname{range} T$, the inverse of the
isomorphism `LinearMap.orthogonalKerEquivRange T` and the inclusion of $(\ker T)^\perp$ in $E$. The
characterization `LinearMap.pinv_apply_eq_iff` describes it. -/
noncomputable def pinv : F →ₗ[𝕜] E :=
  (ker T)ᗮ.subtype ∘ₗ T.orthogonalKerEquivRange.symm.toLinearMap ∘ₗ
    ((range T).orthogonalProjectionOnto : F →ₗ[𝕜] range T)

/-- The value $T^\dagger y$ lies in $(\ker T)^\perp$. -/
theorem pinv_apply_mem_orthogonal_ker (y : F) : T.pinv y ∈ (ker T)ᗮ :=
  (T.orthogonalKerEquivRange.symm _).2

/-- Let $T : E \to F$ be linear. For every $y \in F$,
$$T (T^\dagger y) = P_{\operatorname{range} T}\, y .$$
In particular $T T^\dagger y = y$ for $y \in \operatorname{range} T$
(`LinearMap.apply_pinv_apply_of_mem_range`). -/
theorem apply_pinv_apply (y : F) : T (T.pinv y) = (range T).starProjection y := by
  have h := T.coe_orthogonalKerEquivRange_apply
    (T.orthogonalKerEquivRange.symm ((range T).orthogonalProjectionOnto y))
  rw [LinearEquiv.apply_symm_apply, coe_orthogonalProjectionOnto_apply] at h
  exact h.symm

/-- **Characterization of the Moore–Penrose inverse.** Let $T : E \to F$ be linear, $x \in E$ and
$y \in F$. Then $x = T^\dagger y$ if and only if $x \in (\ker T)^\perp$ and
$$Tx = P_{\operatorname{range} T}\, y .$$
-/
theorem pinv_apply_eq_iff {x : E} {y : F} :
    x = T.pinv y ↔ x ∈ (ker T)ᗮ ∧ T x = (range T).starProjection y := by
  constructor
  · rintro rfl
    exact ⟨T.pinv_apply_mem_orthogonal_ker y, T.apply_pinv_apply y⟩
  · rintro ⟨hx, hTx⟩
    exact eq_of_mem_orthogonal_ker hx (T.pinv_apply_mem_orthogonal_ker y)
      (by rw [hTx, apply_pinv_apply])

/-- If $y \in \operatorname{range} T$, then $T (T^\dagger y) = y$. -/
theorem apply_pinv_apply_of_mem_range {y : F} (hy : y ∈ range T) : T (T.pinv y) = y := by
  rw [apply_pinv_apply, starProjection_eq_self_iff.2 hy]

/-- Let $T : E \to F$ be linear. For every $x \in E$,
$$T^\dagger (T x) = P_{(\ker T)^\perp}\, x .$$
Together with `LinearMap.pinv_apply_mem_orthogonal_ker` ($T^\dagger y \in (\ker T)^\perp$),
`LinearMap.ker_pinv` ($\ker T^\dagger = (\operatorname{range} T)^\perp$) and
`LinearMap.range_pinv` ($\operatorname{range} T^\dagger = (\ker T)^\perp$), this describes
$T^\dagger$ on both sides. -/
theorem pinv_apply_apply (x : E) : T.pinv (T x) = (ker T)ᗮ.starProjection x := by
  symm
  rw [pinv_apply_eq_iff, apply_starProjection_orthogonal_ker,
    starProjection_eq_self_iff.2 (mem_range_self T x)]
  exact ⟨starProjection_apply_mem _ x, rfl⟩

/-- If $x \in (\ker T)^\perp$, then $T^\dagger (T x) = x$. -/
theorem pinv_apply_apply_of_mem {x : E} (hx : x ∈ (ker T)ᗮ) : T.pinv (T x) = x := by
  rw [pinv_apply_apply, starProjection_eq_self_iff.2 hx]

/-- The kernel of the Moore–Penrose inverse is $\ker T^\dagger = (\operatorname{range} T)^\perp$. -/
theorem ker_pinv : ker T.pinv = (range T)ᗮ := by
  ext y
  rw [mem_ker, ← starProjection_apply_eq_zero_iff]
  constructor
  · intro h
    rw [← apply_pinv_apply, h, map_zero]
  · intro h
    exact (T.pinv_apply_eq_iff.2 ⟨zero_mem _, by rw [map_zero, h]⟩).symm

/-- The range of the Moore–Penrose inverse is
$\operatorname{range} T^\dagger = (\ker T)^\perp$. -/
theorem range_pinv : range T.pinv = (ker T)ᗮ := by
  refine le_antisymm ?_ fun x hx => ⟨T x, T.pinv_apply_apply_of_mem hx⟩
  rintro _ ⟨y, rfl⟩
  exact T.pinv_apply_mem_orthogonal_ker y

/-- The first projection identity: $T T^\dagger = P_{\operatorname{range} T}$, as linear maps
$F \to F$. -/
theorem comp_pinv : T ∘ₗ T.pinv = ((range T).starProjection : F →ₗ[𝕜] F) := by
  ext y
  exact T.apply_pinv_apply y

/-- The second projection identity: $T^\dagger T = P_{(\ker T)^\perp}$, as linear maps
$E \to E$. -/
theorem pinv_comp : T.pinv ∘ₗ T = ((ker T)ᗮ.starProjection : E →ₗ[𝕜] E) := by
  ext x
  exact T.pinv_apply_apply x

/-- The first Penrose condition: $T T^\dagger T = T$. -/
theorem comp_pinv_comp : T ∘ₗ T.pinv ∘ₗ T = T := by
  ext x
  simp only [comp_apply, pinv_apply_apply, apply_starProjection_orthogonal_ker]

/-- The second Penrose condition: $T^\dagger T T^\dagger = T^\dagger$. -/
theorem pinv_comp_comp : T.pinv ∘ₗ T ∘ₗ T.pinv = T.pinv := by
  ext y
  simp only [comp_apply, pinv_apply_apply_of_mem T (T.pinv_apply_mem_orthogonal_ker y)]

/-- The third Penrose condition: $T T^\dagger$ is symmetric. -/
theorem isSymmetric_comp_pinv : (T ∘ₗ T.pinv).IsSymmetric := by
  rw [comp_pinv]
  exact (range T).starProjection_isSymmetric

/-- The fourth Penrose condition: $T^\dagger T$ is symmetric. -/
theorem isSymmetric_pinv_comp : (T.pinv ∘ₗ T).IsSymmetric := by
  rw [pinv_comp]
  exact (ker T)ᗮ.starProjection_isSymmetric

/-! ### Least squares -/

/-- **The Moore–Penrose inverse gives the minimum-norm least-squares solution.** Let $T : E \to F$
be linear and $y \in F$. Then $T^\dagger y$ is the least-squares solution of $Tx = y$ of least
norm: $\|y - T T^\dagger y\| \le \|y - Tz\|$ for all $z \in E$, and $\|T^\dagger y\| \le \|x\|$
for every other least-squares solution $x$. Conversely, the minimum-norm least-squares solution is
unique, so $x$ is one if and only if $x = T^\dagger y$
(`LinearMap.isMinNormLeastSquaresSolution_iff_eq_pinv`).

The predicate is `LinearMap.IsMinNormLeastSquaresSolution`; the proof checks the
characterization `LinearMap.isMinNormLeastSquaresSolution_iff`: a least-squares solution in
$(\ker T)^\perp$. -/
theorem isMinNormLeastSquaresSolution_pinv_apply (y : F) :
    T.IsMinNormLeastSquaresSolution y (T.pinv y) := by
  refine isMinNormLeastSquaresSolution_iff.2 ⟨?_, T.pinv_apply_mem_orthogonal_ker y⟩
  rw [isLeastSquaresSolution_iff_residual_mem_orthogonal, apply_pinv_apply]
  exact (range T).sub_starProjection_mem_orthogonal y

/-- Let $T : E \to F$ be linear, $x \in E$ and $y \in F$. Then $x$ is the minimum-norm
least-squares solution of $Tx = y$ if and only if $x = T^\dagger y$. -/
theorem isMinNormLeastSquaresSolution_iff_eq_pinv {x : E} {y : F} :
    T.IsMinNormLeastSquaresSolution y x ↔ x = T.pinv y := by
  constructor
  · intro h
    obtain ⟨hls, hx⟩ := isMinNormLeastSquaresSolution_iff.1 h
    rw [pinv_apply_eq_iff]
    exact ⟨hx, (eq_starProjection_of_mem_orthogonal (mem_range_self T x)
      hls.residual_mem_orthogonal).symm⟩
  · rintro rfl
    exact T.isMinNormLeastSquaresSolution_pinv_apply y

/-! ### The norm of the Moore–Penrose inverse -/

/-- **Norm of the Moore–Penrose inverse.** Let $T : E \to F$ be linear and $c \ge 0$. Then
$\|T^\dagger y\| \le c \|y\|$ for all $y \in F$ if and only if
$$\|x\| \le c \|Tx\| \quad \text{for all } x \in (\ker T)^\perp .$$
For a symmetric operator $(\ker T)^\perp = \operatorname{range} T$
(`LinearMap.IsSymmetric.norm_pinv_apply_le_iff`); this is then the equivalence of (1.6) and (1.7)
of [liu2021convergence].

The operator-norm form is `LinearMap.norm_toContinuousLinearMap_pinv_le_iff`. -/
theorem norm_pinv_apply_le_iff {c : ℝ} (hc : 0 ≤ c) :
    (∀ y, ‖T.pinv y‖ ≤ c * ‖y‖) ↔ ∀ x ∈ (ker T)ᗮ, ‖x‖ ≤ c * ‖T x‖ := by
  constructor
  · intro h x hx
    simpa only [T.pinv_apply_apply_of_mem hx] using h (T x)
  · intro h y
    calc ‖T.pinv y‖ ≤ c * ‖T (T.pinv y)‖ := h _ (T.pinv_apply_mem_orthogonal_ker y)
      _ = c * ‖(range T).starProjection y‖ := by rw [apply_pinv_apply]
      _ ≤ c * ‖y‖ := by gcongr; exact (range T).norm_starProjection_apply_le y

/-- **Operator norm of the Moore–Penrose inverse.** Let $E$ and $F$ be finite-dimensional, let
$T : E \to F$ be linear and $c \ge 0$. Then $\|T^\dagger\| \le c$ if and only if
$$\|x\| \le c \|Tx\| \quad \text{for all } x \in (\ker T)^\perp .$$

The operator norm is that of `LinearMap.toContinuousLinearMap T.pinv`. -/
theorem norm_toContinuousLinearMap_pinv_le_iff [FiniteDimensional 𝕜 F] {c : ℝ} (hc : 0 ≤ c) :
    ‖LinearMap.toContinuousLinearMap T.pinv‖ ≤ c ↔ ∀ x ∈ (ker T)ᗮ, ‖x‖ ≤ c * ‖T x‖ := by
  rw [ContinuousLinearMap.opNorm_le_iff hc, ← T.norm_pinv_apply_le_iff hc]
  rfl

end General

/-! ### Symmetric operators -/

namespace IsSymmetric

variable {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
include hT

/-- Let $T$ be a symmetric operator on $E$. Then $\operatorname{range} T = (\ker T)^\perp$. -/
theorem range_eq_orthogonal_ker : range T = (ker T)ᗮ := by
  rw [← hT.orthogonal_range, orthogonal_orthogonal]

/-- Let $T$ be a symmetric operator on $E$. Then $\ker T^\dagger = \ker T$. -/
theorem ker_pinv : ker T.pinv = ker T := by
  rw [LinearMap.ker_pinv, hT.orthogonal_range]

/-- Let $T$ be a symmetric operator on $E$. Then $\operatorname{range} T^\dagger =
\operatorname{range} T$. -/
theorem range_pinv : range T.pinv = range T := by
  rw [LinearMap.range_pinv, hT.range_eq_orthogonal_ker]

/-- **The Moore–Penrose inverse of a symmetric operator is symmetric.** Let $T$ be a symmetric
operator on $E$. Then $\langle T^\dagger x, y \rangle = \langle x, T^\dagger y \rangle$ for all
$x, y \in E$.

Moreover $\operatorname{range} T = (\ker T)^\perp$
(`LinearMap.IsSymmetric.range_eq_orthogonal_ker`) and
$T T^\dagger = T^\dagger T = P_{\operatorname{range} T}$ (`LinearMap.comp_pinv` and
`LinearMap.IsSymmetric.pinv_comp`). -/
theorem pinv : T.pinv.IsSymmetric := by
  intro x y
  have hu : T.pinv x ∈ range T := hT.range_pinv ▸ mem_range_self _ x
  have hv : T.pinv y ∈ range T := hT.range_pinv ▸ mem_range_self _ y
  calc inner 𝕜 (T.pinv x) y = inner 𝕜 ((range T).starProjection (T.pinv x)) y := by
        rw [starProjection_eq_self_iff.2 hu]
    _ = inner 𝕜 (T (T.pinv x)) (T.pinv y) := by
        rw [inner_starProjection_left_eq_right, ← apply_pinv_apply, hT]
    _ = inner 𝕜 x (T.pinv y) := by
        rw [apply_pinv_apply, inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hv]

/-- Let $T$ be a symmetric operator on $E$. Then $T^\dagger T = P_{\operatorname{range} T}$. -/
theorem pinv_comp : T.pinv ∘ₗ T = ((range T).starProjection : E →ₗ[𝕜] E) := by
  rw [LinearMap.pinv_comp]
  congr 2
  exact hT.range_eq_orthogonal_ker.symm

/-- Let $T$ be a symmetric operator on $E$. Then $T$ and $T^\dagger$ commute:
$T^\dagger T = T T^\dagger$. -/
theorem pinv_comp_eq_comp_pinv : T.pinv ∘ₗ T = T ∘ₗ T.pinv := by
  rw [hT.pinv_comp, LinearMap.comp_pinv]

/-- Let $T$ be a symmetric operator on $E$, let $\mu \in \mathbb{K}$ and $v \in E$ with
$Tv = \mu v$. Then $T^\dagger v = \mu^{-1} v$, with $0^{-1} = 0$. -/
theorem pinv_apply_of_apply_eq_smul {μ : 𝕜} {v : E} (hv : T v = μ • v) :
    T.pinv v = μ⁻¹ • v := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [inv_zero, zero_smul, ← mem_ker, hT.ker_pinv, mem_ker, hv, zero_smul]
  · have hmem : v ∈ range T := ⟨μ⁻¹ • v, by rw [map_smul, hv, smul_smul, inv_mul_cancel₀ hμ,
      one_smul]⟩
    symm
    rw [pinv_apply_eq_iff, ← hT.range_eq_orthogonal_ker, starProjection_eq_self_iff.2 hmem,
      map_smul, hv, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    exact ⟨smul_mem _ _ hmem, rfl⟩

variable {n : ℕ} (hn : Module.finrank 𝕜 E = n)

/-- **Spectral formula for the Moore–Penrose inverse.** Let $T$ be a symmetric operator on $E$, let
$n = \dim E$, and let $(b_i)_{i < n}$ and $(\lambda_i)_{i < n}$ be the orthonormal eigenvector
basis and the eigenvalues of $T$. Then for every $y \in E$,
$$T^\dagger y = \sum_{i < n} \lambda_i^{-1} \langle b_i, y \rangle \, b_i ,$$
with $0^{-1} = 0$, so that the terms of the zero eigenvalues vanish.

The basis and the eigenvalues are `hT.eigenvectorBasis hn` and `hT.eigenvalues hn`. The norm form
is `LinearMap.IsSymmetric.norm_pinv_apply_sq`. -/
theorem pinv_apply_eq_sum (y : E) :
    T.pinv y = ∑ i, ((hT.eigenvalues hn i : 𝕜)⁻¹ * inner 𝕜 (hT.eigenvectorBasis hn i) y) •
      hT.eigenvectorBasis hn i := by
  conv_lhs => rw [← (hT.eigenvectorBasis hn).sum_repr' y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hT.pinv_apply_of_apply_eq_smul (hT.apply_eigenvectorBasis hn i), smul_smul,
    mul_comm]

/-- Let $T$ be a symmetric operator on $E$, let $n = \dim E$, and let $(b_i)_{i < n}$ and
$(\lambda_i)_{i < n}$ be the orthonormal eigenvector basis and the eigenvalues of $T$. Then for
every $y \in E$,
$$\|T^\dagger y\|^2 = \sum_{i < n} \frac{|\langle b_i, y \rangle|^2}{\lambda_i^2} ,$$
with $a / 0 = 0$, so that only the nonzero eigenvalues contribute. -/
theorem norm_pinv_apply_sq (y : E) :
    ‖T.pinv y‖ ^ 2 = ∑ i, ‖inner 𝕜 (hT.eigenvectorBasis hn i) y‖ ^ 2 /
      hT.eigenvalues hn i ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hT.pinv, hT.pinv_apply_of_apply_eq_smul (hT.apply_eigenvectorBasis hn i), inner_smul_left,
    norm_mul, RCLike.norm_conj, norm_inv, RCLike.norm_ofReal, mul_pow, inv_pow, sq_abs,
    div_eq_inv_mul]

omit hT in
/-- **Norm of the Moore–Penrose inverse of a symmetric operator.** Let $T$ be a symmetric operator
on $E$ and $c \ge 0$. Then $\|T^\dagger y\| \le c \|y\|$ for all $y \in E$ if and only if
$$\|x\| \le c \|Tx\| \quad \text{for all } x \in \operatorname{range} T .$$
With $c = 1/\gamma$ this is the equivalence of (1.6) and (1.7) of [liu2021convergence]. -/
theorem norm_pinv_apply_le_iff (hT : T.IsSymmetric) {c : ℝ} (hc : 0 ≤ c) :
    (∀ y, ‖T.pinv y‖ ≤ c * ‖y‖) ↔ ∀ x ∈ range T, ‖x‖ ≤ c * ‖T x‖ := by
  rw [hT.range_eq_orthogonal_ker]
  exact T.norm_pinv_apply_le_iff hc

omit hT in
/-- **Operator norm of the Moore–Penrose inverse of a symmetric operator.** Let $T$ be a symmetric
operator on $E$ and $c \ge 0$. Then $\|T^\dagger\| \le c$ if and only if
$$\|x\| \le c \|Tx\| \quad \text{for all } x \in \operatorname{range} T .$$

The operator norm is that of `LinearMap.toContinuousLinearMap T.pinv`. -/
theorem norm_toContinuousLinearMap_pinv_le_iff (hT : T.IsSymmetric) {c : ℝ} (hc : 0 ≤ c) :
    ‖LinearMap.toContinuousLinearMap T.pinv‖ ≤ c ↔ ∀ x ∈ range T, ‖x‖ ≤ c * ‖T x‖ := by
  rw [hT.range_eq_orthogonal_ker]
  exact T.norm_toContinuousLinearMap_pinv_le_iff hc

end IsSymmetric

end LinearMap

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- **The matrix pseudoinverse is the Moore–Penrose inverse of the operator.** Let
$A \in \mathbb{K}^{m \times n}$. The operator of the pseudoinverse $A^+$ = `Matrix.pinv A` on
Euclidean space is the Moore–Penrose inverse of the operator of $A$:
`Matrix.toEuclideanLin A.pinv = (Matrix.toEuclideanLin A).pinv`.

The proof checks the characterization `LinearMap.pinv_apply_eq_iff` with the projection identities
`Matrix.mul_pinv_eq_starProjection` and `Matrix.pinv_mul_eq_starProjection`. -/
theorem toEuclideanLin_pinv (A : Matrix m n 𝕜) :
    toEuclideanLin A.pinv = (toEuclideanLin A).pinv := by
  ext1 y
  rw [LinearMap.pinv_apply_eq_iff, ← toEuclideanLin_mul_apply, mul_pinv_eq_starProjection]
  refine ⟨(mem_orthogonal _ _).2 fun w hw => ?_, rfl⟩
  have hx : toEuclideanLin A.pinv y = toEuclideanLin (A.pinv * A) (toEuclideanLin A.pinv y) := by
    rw [toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply A, ← toEuclideanLin_mul_apply,
      ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
  rw [hx, pinv_mul_eq_starProjection, ContinuousLinearMap.coe_coe,
    ← inner_starProjection_left_eq_right, ← ContinuousLinearMap.coe_coe,
    ← pinv_mul_eq_starProjection, toEuclideanLin_mul_apply, LinearMap.mem_ker.1 hw, map_zero,
    inner_zero_left]

end Matrix
