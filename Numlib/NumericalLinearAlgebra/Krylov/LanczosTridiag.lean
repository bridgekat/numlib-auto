/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.Lanczos
import Numlib.NumericalLinearAlgebra.Krylov.Singular
import Numlib.LinearAlgebra.Matrix.Decomposition.TridiagonalLDL

/-!
# The Lanczos matrix as a symmetric tridiagonal matrix

The Lanczos matrix $T_m$ (`Lanczos.tridiag`) has the diagonal $\alpha_0, \dots, \alpha_{m-1}$, and
the coefficient $\beta_j$ couples rows $j$ and $j + 1$. This file identifies $T_m$ with the
symmetric tridiagonal matrix `Matrix.symTridiag` $\alpha$ $\gamma$ $m$, whose off-diagonal entry
$\gamma_i$ couples rows $i - 1$ and $i$, for the shifted sequence $\gamma_i = \beta_{i-1}$. Through
this identification the $LDL^T$ factorization, the pivot test for positive definiteness and the
tridiagonal solver of `Numlib.LinearAlgebra.Matrix.Decomposition.TridiagonalLDL` apply to the
shifted Lanczos systems $(T_k + \lambda I) x = b$ of [cartis2022evaluation], §10.2.1.

For symmetric $A$ the matrix $T_k$ is the compression $V_k^H A V_k$ of $A$ to the Krylov space
$\mathcal{K}_k(A, b)$, so its definiteness is that of the quadratic form
$z \mapsto \operatorname{Re} \langle z, A z \rangle$ on $\mathcal{K}_k(A, b)$. For positive
semidefinite $A$ this gives Lemma 3.4 of [liu2022minres]: $T_k$ is positive definite below the
grade $g$ of $b$, and $T_g$ is positive definite if and only if $b \in \operatorname{range} A$.

## Main results

* `Lanczos.tridiag_eq_symTridiag`: $T_m$ is `Matrix.symTridiag` of the Lanczos coefficients with the
  off-diagonal sequence $\gamma_i = \beta_{i-1}$.
* `Lanczos.inner_sum_smul_vec_apply_eq`: $\langle z, A z \rangle = y^H T_k y$ for
  $z = \sum_j y_j v_j$.
* `Lanczos.posDef_tridiag_iff`, `Lanczos.posSemidef_tridiag_iff`: $T_k$ is positive (semi)definite
  if and only if $\operatorname{Re} \langle z, A z \rangle$ is positive (nonnegative) on
  $\mathcal{K}_k(A, b)$.
* `Lanczos.posSemidef_tridiag_of_isPositive`, `Lanczos.posDef_tridiag_of_isPositive_of_lt_grade`,
  `Lanczos.posDef_tridiag_grade_iff_mem_range`: for positive semidefinite $A$, $T_k$ is positive
  semidefinite, positive definite for $k < g$, and $T_g$ is positive definite if and only if
  $b \in \operatorname{range} A$ ([liu2022minres], Lemma 3.4).

## Implementation notes

* Positive (semi)definiteness of the real matrix $T_k$ is `Matrix.PosDef` (`Matrix.PosSemidef`)
  over $\mathbb{R}$, also when $\mathbb{K} = \mathbb{C}$. A real symmetric matrix is positive
  definite exactly when its Hermitian form is positive on complex vectors, since
  $\operatorname{Re}(y^H T y) = a^T T a + c^T T c$ for $y = a + i c$
  (`Matrix.re_star_dotProduct_map_mulVec`).
-/

namespace Lanczos

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Let $A$ be a linear operator on an inner product space $E$ over $\mathbb{K} = \mathbb{R}$ or
$\mathbb{C}$, let $b \in E$ and $m \in \mathbb{N}$. The Lanczos matrix $T_m$ of $(A, b)$ is the
symmetric tridiagonal matrix with diagonal $\alpha_0, \dots, \alpha_{m-1}$ and off-diagonal
entries $\gamma_i = \beta_{i-1}$ at the positions $(i, i - 1)$ and $(i - 1, i)$, for
$1 \le i < m$.

The identity holds for every operator $A$; symmetry is not needed. The right-hand side is
`Matrix.symTridiag (Lanczos.alpha A b) (fun i => Lanczos.beta A b (i - 1)) m`. At $i = 0$ the
natural-number subtraction gives $\gamma_0 = \beta_0$, but `Matrix.symTridiag` does not use
$\gamma_0$. -/
theorem tridiag_eq_symTridiag (A : E →ₗ[𝕜] E) (b : E) (m : ℕ) :
    tridiag A b m = Matrix.symTridiag (alpha A b) (fun i => beta A b (i - 1)) m := by
  ext i j
  rw [tridiag_apply, Matrix.symTridiag_apply]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-! ### Definiteness of the Lanczos matrix -/

section Definite

open Krylov Polynomial Matrix

omit [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] in
/-- Let $T$ be a real square matrix and $y \in \mathbb{K}^n$, with $T$ embedded entrywise in the
matrices over $\mathbb{K}$. Then
$$\operatorname{Re}(y^H T y) = a^T T a + c^T T c,$$
where $a = \operatorname{Re} y$ and $c = \operatorname{Im} y$ entrywise. -/
theorem _root_.Matrix.re_star_dotProduct_map_mulVec {n : Type*} [Fintype n] (T : Matrix n n ℝ)
    (y : n → 𝕜) :
    RCLike.re (star y ⬝ᵥ (T.map (algebraMap ℝ 𝕜)) *ᵥ y) =
      (fun i => RCLike.re (y i)) ⬝ᵥ T *ᵥ (fun i => RCLike.re (y i)) +
        (fun i => RCLike.im (y i)) ⬝ᵥ T *ᵥ (fun i => RCLike.im (y i)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, map_sum,
    ← Finset.sum_add_distrib, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.algebraMap_eq_ofReal, ← mul_assoc, mul_comm _ ((T i j : ℝ) : 𝕜), mul_assoc,
    RCLike.re_ofReal_mul, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]
  ring

variable {A : E →ₗ[𝕜] E} {b : E}

/-- The Lanczos matrix is the compression of $A$ to the Krylov space. Let $A$ be a symmetric
operator on $E$, let $b \in E$, $k \in \mathbb{N}$ and $y \in \mathbb{K}^k$, and let
$z = \sum_{j<k} y_j v_j$ be the combination of the Arnoldi vectors. Then
$$\langle z, A z \rangle = y^H T_k y.$$
This is $T_k = V_k^H A V_k$ ([liu2022minres], Remark 3.2).

The real matrix $T_k$ is embedded entrywise in the matrices over $\mathbb{K}$. No bound on $k$ is
needed: the entries of $T_k$ are the numbers $\langle v_i, A v_j \rangle$, also when some $v_j$
are $0$. -/
theorem inner_sum_smul_vec_apply_eq (hA : A.IsSymmetric) (k : ℕ) (y : Fin k → 𝕜) :
    inner 𝕜 (∑ j, y j • Arnoldi.vec A b j) (A (∑ j, y j • Arnoldi.vec A b j)) =
      star y ⬝ᵥ ((tridiag A b k).map (algebraMap ℝ 𝕜)) *ᵥ y := by
  rw [← hessenbergSq_eq_map_tridiag b hA k]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    dotProduct, Matrix.mulVec, Arnoldi.hessenbergSq, Matrix.of_apply, Arnoldi.coeff,
    Finset.mul_sum, Pi.star_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Let $A$ be a symmetric operator on $E$, $b \in E$, $k \in \mathbb{N}$ and $x \in \mathbb{R}^k$,
and let $z = \sum_{j<k} x_j v_j$. Then $x^T T_k x = \operatorname{Re} \langle z, A z \rangle$. -/
theorem dotProduct_tridiag_mulVec_eq (hA : A.IsSymmetric) (k : ℕ) (x : Fin k → ℝ) :
    x ⬝ᵥ (tridiag A b k) *ᵥ x =
      RCLike.re (inner 𝕜 (∑ j, (x j : 𝕜) • Arnoldi.vec A b j)
        (A (∑ j, (x j : 𝕜) • Arnoldi.vec A b j))) := by
  rw [inner_sum_smul_vec_apply_eq hA, Matrix.re_star_dotProduct_map_mulVec]
  simp

/-- For every operator $A$, the Lanczos matrix $T_k$ is Hermitian: it is real and symmetric. -/
theorem tridiag_isHermitian (A : E →ₗ[𝕜] E) (b : E) (k : ℕ) : (tridiag A b k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (tridiag_isSymm A b k)

/-- Below the grade, nonzero real coordinates give a nonzero combination of Arnoldi vectors. -/
private theorem sum_smul_vec_ne_zero [FiniteDimensional 𝕜 (fullSubspace A b)] {k : ℕ}
    (hk : k ≤ grade A b) {y : Fin k → 𝕜} (hy : y ≠ 0) :
    ∑ j, y j • Arnoldi.vec A b j ≠ 0 := by
  intro h0
  have hn := norm_sum_smul_vec_eq A b y fun i hi => absurd (lt_of_lt_of_le i.isLt hk) (not_lt.2 hi)
  rw [h0, norm_zero, eq_comm, norm_eq_zero] at hn
  exact hy (by simpa using congrArg WithLp.ofLp hn)

private theorem sum_smul_vec_mem (k : ℕ) (y : Fin k → 𝕜) :
    ∑ j, y j • Arnoldi.vec A b j ∈ subspace A b k :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Arnoldi.vec_mem_subspace_of_lt A b j.isLt)

/-- **Positive definiteness of the Lanczos matrix.** Let $A$ be a symmetric operator on $E$, let
$b \in E$ have a finite-dimensional Krylov space $\mathcal{K}_\infty(A, b)$, and let $k$ be at most
the grade of $b$. Then $T_k$ is positive definite if and only if
$$\operatorname{Re} \langle z, A z \rangle > 0 \quad \text{for every nonzero }
  z \in \mathcal{K}_k(A, b).$$
This is used in the proof of Theorem 3.3 of [liu2022minres].

Positive definiteness is `Matrix.PosDef` over $\mathbb{R}$. For $k$ at most the grade, the map
$y \mapsto \sum_j y_j v_j$ is a bijection $\mathbb{K}^k \to \mathcal{K}_k(A, b)$, and
$\operatorname{Re}(y^H T_k y) = a^T T_k a + c^T T_k c$ for $y = a + i c$. -/
theorem posDef_tridiag_iff (hA : A.IsSymmetric) [FiniteDimensional 𝕜 (fullSubspace A b)] {k : ℕ}
    (hk : k ≤ grade A b) :
    (tridiag A b k).PosDef ↔
      ∀ z ∈ subspace A b k, z ≠ 0 → 0 < RCLike.re (inner 𝕜 z (A z)) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp only [star_trivial, tridiag_isHermitian, true_and]
  constructor
  · intro hT z hz hz0
    obtain ⟨y, rfl⟩ := (mem_subspace_iff_exists_coeffs A b k z).1 hz
    have hy : y ≠ 0 := by
      rintro rfl
      simp at hz0
    have hnn : ∀ x : Fin k → ℝ, 0 ≤ x ⬝ᵥ (tridiag A b k) *ᵥ x := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · exact (hT hx).le
    rw [inner_sum_smul_vec_apply_eq hA, Matrix.re_star_dotProduct_map_mulVec]
    by_cases hre : (fun i => RCLike.re (y i)) = 0
    · have him : (fun i => RCLike.im (y i)) ≠ 0 := by
        intro him
        refine hy (funext fun i => ?_)
        rw [← RCLike.re_add_im (y i), show RCLike.re (y i) = 0 from congrFun hre i,
          show RCLike.im (y i) = 0 from congrFun him i]
        simp
      exact add_pos_of_nonneg_of_pos (hnn _) (hT him)
    · exact add_pos_of_pos_of_nonneg (hT hre) (hnn _)
  · intro h x hx
    rw [dotProduct_tridiag_mulVec_eq hA]
    refine h _ (sum_smul_vec_mem k _) (sum_smul_vec_ne_zero hk fun h0 => hx ?_)
    funext i
    simpa using congrFun h0 i

/-- **Positive semidefiniteness of the Lanczos matrix.** Let $A$ be a symmetric operator on $E$,
let $b \in E$ and $k \in \mathbb{N}$. Then $T_k$ is positive semidefinite if and only if
$\operatorname{Re} \langle z, A z \rangle \ge 0$ for every $z \in \mathcal{K}_k(A, b)$.

No bound on $k$ is needed: every $z \in \mathcal{K}_k(A, b)$ is a combination of $v_0, \dots,
v_{k-1}$, whether or not these are linearly independent. -/
theorem posSemidef_tridiag_iff (hA : A.IsSymmetric) (k : ℕ) :
    (tridiag A b k).PosSemidef ↔ ∀ z ∈ subspace A b k, 0 ≤ RCLike.re (inner 𝕜 z (A z)) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [star_trivial, tridiag_isHermitian, true_and]
  constructor
  · intro hT z hz
    obtain ⟨y, rfl⟩ := (mem_subspace_iff_exists_coeffs A b k z).1 hz
    rw [inner_sum_smul_vec_apply_eq hA, Matrix.re_star_dotProduct_map_mulVec]
    exact add_nonneg (hT _) (hT _)
  · intro h x
    rw [dotProduct_tridiag_mulVec_eq hA]
    exact h _ (sum_smul_vec_mem k _)

/-- Let $A$ be a positive semidefinite operator on $E$ (`LinearMap.IsPositive`) and $b \in E$.
Then the Lanczos matrix $T_k$ is positive semidefinite for every $k$. This is used in the proof
of Lemma 3.4 of [liu2022minres].

No bound on $k$ and no finite dimension are needed, since $x^T T_k x =
\operatorname{Re} \langle z, A z \rangle$ for $z = \sum_j x_j v_j$. -/
theorem posSemidef_tridiag_of_isPositive (hA : A.IsPositive) (k : ℕ) :
    (tridiag A b k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (tridiag_isHermitian A b k) fun x => ?_
  rw [star_trivial, dotProduct_tridiag_mulVec_eq hA.isSymmetric]
  exact hA.re_inner_nonneg_right _

/-- Let $A$ be a positive semidefinite operator on $E$ and $x \in E$. If
$\operatorname{Re} \langle x, A x \rangle = 0$, then $A x = 0$. -/
theorem _root_.LinearMap.IsPositive.apply_eq_zero_of_re_inner_eq_zero {T : E →ₗ[𝕜] E}
    (hT : T.IsPositive) {x : E} (hx : RCLike.re (inner 𝕜 x (T x)) = 0) : T x = 0 := by
  set a := ‖T x‖ ^ 2
  set c := RCLike.re (inner 𝕜 (T (T x)) (T x))
  have key : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * c := by
    intro t
    have h := hT.re_inner_nonneg_left (x + (t : 𝕜) • T x)
    have h1 : RCLike.re (inner 𝕜 (T x) x) = 0 := by rw [inner_re_symm]; exact hx
    have h2 : inner 𝕜 (T (T x)) x = inner 𝕜 (T x) (T x) := hT.isSymmetric (T x) x
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul, h1, h2,
      inner_self_eq_norm_sq] at h
    nlinarith
  have hc : 0 ≤ c := hT.re_inner_nonneg_left _
  have ha : a = 0 := by
    by_contra hne
    have hapos : 0 < a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have h := key (-a / (c + 1))
    have hc1 : 0 < c + 1 := by linarith
    have e : 2 * (-a / (c + 1)) * a + (-a / (c + 1)) ^ 2 * c
        = -(a ^ 2 * (c + 2) / (c + 1) ^ 2) := by field_simp; ring
    rw [e] at h
    have : 0 < a ^ 2 * (c + 2) / (c + 1) ^ 2 := by positivity
    linarith
  simpa [a] using ha

/-- Let $b$ have a finite-dimensional Krylov space, and let $k$ be less than the grade of $b$. If
$z \in \mathcal{K}_k(A, b)$ and $Az = 0$, then $z = 0$: otherwise $z = p(A) b$ with $p \neq 0$ and
$\deg p < k$, and $Xp$ would annihilate $b$. -/
theorem eq_zero_of_mem_subspace_of_apply_eq_zero [FiniteDimensional 𝕜 (fullSubspace A b)] {k : ℕ}
    (hk : k < grade A b) {z : E} (hz : z ∈ subspace A b k) (hAz : A z = 0) : z = 0 := by
  obtain ⟨p, hp, rfl⟩ := (mem_subspace_iff_exists_aeval A b).1 hz
  by_contra hne
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hne
  have hdeg : p.natDegree < k := (natDegree_lt_iff_degree_lt hp0).2 hp
  have hle := grade_le_of_aeval_eq_zero (A := A) (v := b) (s := X * p)
    (mul_ne_zero X_ne_zero hp0) (by rw [natDegree_X_mul hp0])
    (by rw [map_mul, aeval_X, Module.End.mul_apply, hAz])
  omega

/-- **Lemma 3.4(i)** of [liu2022minres]. Let $A$ be a positive semidefinite operator on $E$, let
$b \in E$ have a finite-dimensional Krylov space, and let $k$ be less than the grade of $b$. Then
$T_k$ is positive definite.

If $z \in \mathcal{K}_k(A, b)$ has $\langle z, A z \rangle = 0$, then $Az = 0$ by
semidefiniteness, so a polynomial of degree at most $k$ annihilates $b$, and $z = 0$ since $k$ is
less than the grade. This replaces the interlacing argument of the source. -/
theorem posDef_tridiag_of_isPositive_of_lt_grade (hA : A.IsPositive)
    [FiniteDimensional 𝕜 (fullSubspace A b)] {k : ℕ} (hk : k < grade A b) :
    (tridiag A b k).PosDef := by
  refine (posDef_tridiag_iff hA.isSymmetric hk.le).2 fun z hz hz0 => ?_
  refine (hA.re_inner_nonneg_right z).lt_of_ne fun h => hz0 ?_
  exact eq_zero_of_mem_subspace_of_apply_eq_zero hk hz (hA.apply_eq_zero_of_re_inner_eq_zero h.symm)

/-- Let $A$ be a symmetric operator on $E$ and let $b \in E$ have a finite-dimensional Krylov
space, with grade $g$. If $T_g$ is positive definite, then $b \in \operatorname{range} A$.

$A$ maps $\mathcal{K}_g(A, b) = \mathcal{K}_\infty(A, b)$ into itself, and it is injective there
because $\operatorname{Re} \langle z, A z \rangle > 0$ for $z \neq 0$. So it is onto
$\mathcal{K}_g(A, b) \ni b$. -/
theorem mem_range_of_posDef_tridiag_grade (hA : A.IsSymmetric)
    [FiniteDimensional 𝕜 (fullSubspace A b)] (h : (tridiag A b (grade A b)).PosDef) :
    b ∈ LinearMap.range A := by
  have hpos := (posDef_tridiag_iff hA le_rfl).1 h
  rw [subspace_grade_eq_fullSubspace] at hpos
  have hres : ∀ z ∈ fullSubspace A b, A z ∈ fullSubspace A b :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem A).1 (fullSubspace_mem_invtSubmodule A b)
  have hfinj : Function.Injective (A.restrict hres) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hAz : A z = 0 := congrArg Subtype.val hz
    by_contra hne
    have h' := hpos z z.2 fun h0 => hne (Subtype.ext h0)
    rw [hAz, inner_zero_right, map_zero] at h'
    exact lt_irrefl _ h'
  have hb : b ∈ fullSubspace A b :=
    subspace_le_fullSubspace A b 1 (self_mem_subspace A b one_pos)
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hfinj) ⟨b, hb⟩
  exact ⟨z, congrArg Subtype.val hz⟩

/-- **Lemma 3.4(ii)–(iii)** of [liu2022minres]. Let $A$ be a positive semidefinite operator on $E$,
and let $b \in E$ have a finite-dimensional Krylov space, with grade $g$. Then $T_g$ is positive
definite if and only if $b \in \operatorname{range} A$.

The source assumes $b \neq 0$, which is not needed: for $b = 0$ the grade is $0$, $T_0$ is the empty
matrix, and $0 \in \operatorname{range} A$. The forward direction holds for every symmetric $A$
(`Lanczos.mem_range_of_posDef_tridiag_grade`). For the converse, if $z \in \mathcal{K}_g(A, b)$
has $\langle z, A z \rangle = 0$, then $Az = 0$, and $A$ is injective on $\mathcal{K}_g(A, b)$
when $b \in \operatorname{range} A$ (`Krylov.injOn_subspace_of_mem_range`). -/
theorem posDef_tridiag_grade_iff_mem_range (hA : A.IsPositive)
    [FiniteDimensional 𝕜 (fullSubspace A b)] :
    (tridiag A b (grade A b)).PosDef ↔ b ∈ LinearMap.range A := by
  refine ⟨mem_range_of_posDef_tridiag_grade hA.isSymmetric, fun hb => ?_⟩
  refine (posDef_tridiag_iff hA.isSymmetric le_rfl).2 fun z hz hz0 => ?_
  refine (hA.re_inner_nonneg_right z).lt_of_ne fun h => hz0 ?_
  refine injOn_subspace_of_mem_range hA.isSymmetric hb _ hz (Submodule.zero_mem _) ?_
  rw [hA.apply_eq_zero_of_re_inner_eq_zero h.symm, map_zero]

end Definite

end Lanczos
