/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.Normalize
import Numlib.Analysis.InnerProductSpace.Orthogonality.Normalize
import Numlib.Data.Matrix.Mul
import Numlib.NumericalAnalysis.FloatingPoint.LU
import Numlib.LinearAlgebra.Matrix.Products
import Numlib.LinearAlgebra.Matrix.Decomposition.QR

/-!
# Rounding errors of Householder transformations

This module gives the backward error analysis of computations with Householder reflectors over
$\mathbb{R}$, in the rounding model of `Numlib.NumericalAnalysis.FloatingPoint.Model`. It follows
[higham2002accuracy], §19.3, Lemmas 19.1–19.3, which is the analysis behind the stability statements
of [quarteroni2000numerical], §5.6 (the Householder reduction to Hessenberg form, (5.46)), §5.8.3
and §5.9.2. A reflector is $P = I - \beta v v^T$. For $x \in \mathbb{R}^n$ and a pivot $i$, the
reflector data (19.1) of [higham2002accuracy] are $v = x + s e_i$ with
$s = \operatorname{sign}(x_i) \|x\|_2$ and $\beta = 1 / (s v_i) = 2 / (v^T v)$; then $Px = -s e_i$.
A value $\hat x$ is a relative perturbation of order $k$ of $x$ if $\hat x = x (1 + \theta)$ with
$|\theta| \le \gamma_k = ku / (1 - ku)$. Lemma 19.1: the computed $\hat\beta$ is a relative
perturbation of order $4n + 8$ of $\beta$, the computed $\hat v_i$ is one of order $n + 2$ of $v_i$,
and $\hat v_j = v_j$ for $j \neq i$. Lemma 19.2: if the data $(\hat\beta, \hat v)$ are relative
perturbations of order $k$ of $(\beta, v)$, then a computed $\hat y = \mathrm{fl}(Pb)$ satisfies
$\|\hat y - Pb\|_2 \le 3 \gamma_{3k+n+3} \|b\|_2$. Lemma 19.3: a sequence of nearly exact orthogonal
transformations is an exact orthogonal transformation of a nearby vector or matrix.

From these lemmas follows the backward stability of the Householder reductions to Hessenberg form
and to symmetric tridiagonal form: the computed matrix is $Q^T (A + E) Q$ with $Q$ orthogonal and
$\|E\|_F$ bounded by an explicit multiple of $u \|A\|_F$. The module also treats the variants of
[golub2013matrix]: the Householder vector of Algorithm 5.1.1 with Parlett's formula, and the
association $A - (\beta v)(v^T A)$ of the update. Finally it bounds the two-sided triangular solve
$\hat C = \mathrm{fl}(H^{-T} A H^{-1})$ of the QR–Cholesky algorithm of [quarteroni2000numerical],
§5.9.2. This bound contains the condition number of the Cholesky factor $H$, in addition to the
factor $u \|A\|_2 \|B^{-1}\|_2$ of the source. The rounding errors of Givens rotations
([higham2002accuracy] §19.6) are in `Numlib.NumericalAnalysis.FloatingPoint.Givens`.

## Main definitions

* `FloatingPoint.RoundsHouseholderVector`: the computed reflector data of (19.1) of
  [higham2002accuracy].
* `FloatingPoint.RoundsHouseholderVectorParlett`: the computed reflector data of [golub2013matrix],
  Algorithm 5.1.1, with Parlett's formula.
* `FloatingPoint.IsReflectorPert`: computed reflector data that are relative perturbations of exact
  reflector data, whatever the formula that computed them.
* `FloatingPoint.RoundsHouseholderApply` and `FloatingPoint.RoundsHouseholderApplyScaled`: the
  computed update $b - v (\beta (v^T b))$ and $b - (\beta v)(v^T b)$.
* `FloatingPoint.RoundsSymmRankTwoUpdate`: the computed symmetric rank-two update $P B P$ of
  [golub2013matrix], Algorithm 8.3.1.
* `FloatingPoint.RoundsHessenbergStepOf`: one computed step of the Householder reduction to
  Hessenberg form, for a given reflector formula and a given application.
* `FloatingPoint.RoundsHessenbergReduce` and `FloatingPoint.RoundsHessenbergReducePert`: the
  computed reduction to Hessenberg form, in the operation order of [higham2002accuracy] and for any
  reflector formula in the association of [golub2013matrix].
* `FloatingPoint.RoundsTridiagonalizePert`: the computed tridiagonalization of a symmetric matrix,
  for any reflector formula.
* `FloatingPoint.RoundsTwoSidedSolve`: the computed two-sided triangular solve $H^{-T} A H^{-1}$.
* `FloatingPoint.extendByZero`: a vector on a subset of the coordinates, extended by zero.

## Main results

* `FloatingPoint.RoundsHouseholderVector.isRelPert`: Lemma 19.1 of [higham2002accuracy].
* `FloatingPoint.RoundsHouseholderVectorParlett.isReflectorPert`: the analogue of Lemma 19.1 for
  Parlett's formula, with the order $18n + 31$.
* `FloatingPoint.norm_sub_le_of_roundsHouseholderApply` and
  `FloatingPoint.norm_sub_le_of_roundsHouseholderApplyScaled`: Lemma 19.2 of [higham2002accuracy],
  $\|\hat y - Pb\|_2 \le 3 \gamma_{3k+n+3} \|b\|_2$, for both associations.
* `FloatingPoint.l2_opNorm_reflector_sub_le`: a computed reflector is within $8 \gamma_K$ of the
  exact one in the spectral norm.
* `FloatingPoint.exists_eq_prodRev_mulVec_add`, `FloatingPoint.exists_eq_prodRev_mul_add` and
  `FloatingPoint.exists_eq_prodRev_mul_add_mul_prodFwd_rect`: Lemma 19.3 of [higham2002accuracy] for
  vectors, columnwise for matrices, and two-sided in the Frobenius norm.
* `FloatingPoint.exists_eq_transpose_mul_add_mul_of_forall_step`: the two-sided accumulation with a
  symmetric orthogonal transformation chosen at each step.
* `FloatingPoint.frobenius_norm_sub_le_of_roundsSymmRankTwoUpdate`: the computed symmetric rank-two
  update is within $9 \gamma_{6k+2n+8} \|B\|_F$ of $P B P$.
* `FloatingPoint.exists_roundsHessenbergReduce_eq`: (5.46) of [quarteroni2000numerical] with
  explicit constants; the computed Hessenberg matrix is $Q^T (A + E) Q$ with $\|E\|_F \le
  \gamma_{2(n-2)}(3 \gamma_{13n+27}) \|A\|_F$.
* `FloatingPoint.exists_roundsHessenbergReducePert_eq`: the same for any reflector formula, in the
  association of [golub2013matrix].
* `FloatingPoint.exists_roundsTridiagonalizePert_eq`: the computed tridiagonalization is
  $Q^T (A + E) Q$ with $E$ symmetric and $\|E\|_F$ of order $u \|A\|_F$.
* `FloatingPoint.frobenius_norm_sub_le_of_roundsTwoSidedSolve`: the forward error bound of the
  two-sided triangular solve.

## Proof outline

Lemma 19.2 has the same proof for both associations of the update,
`FloatingPoint.norm_sub_le_of_forall_rounds_sub_sum`. A step of a two-sided reduction applies the
reflector to the columns and then to the rows of the active block. Lemma 19.2 bounds each sweep
columnwise or rowwise, and `FloatingPoint.frobenius_norm_sub_mul_mul_le_of_col_of_row` combines the
two sweeps into a Frobenius bound on the step. The bound on the whole reduction then follows from
the two-sided accumulation lemma `FloatingPoint.exists_eq_transpose_mul_add_mul_of_forall_step`.

## Implementation notes

* The exact reflector data are `Matrix.householderAxis x i` and $2 / (v^T v)$. Their reflector is
  `Matrix.householder (Matrix.householderVec x i)` (`FloatingPoint.householder_householderVec_eq`).
  The sign is `Matrix.phase`, which is $1$ at $0$.
* All statements are about an explicit order of the operations, and hold for all admissible
  roundings at once.
* The reflector data of a step enter a reduction only through `FloatingPoint.IsReflectorPert`. Both
  `FloatingPoint.RoundsHouseholderVector` and `FloatingPoint.RoundsHouseholderVectorParlett` provide
  it, and `FloatingPoint.IsReflectorPert.mono` raises the order.
* Both Hessenberg steps are instances of `FloatingPoint.RoundsHessenbergStepOf`:
  `FloatingPoint.RoundsHessenbergStep` with `FloatingPoint.RoundsHouseholderVector` and
  `FloatingPoint.RoundsHouseholderApply` ([quarteroni2000numerical] §5.6.2, Program 29, in the
  conventions of [higham2002accuracy], Theorem 19.4), and `FloatingPoint.RoundsHessenbergStepPert`
  with `FloatingPoint.IsReflectorPert` data and `FloatingPoint.RoundsHouseholderApplyScaled`
  ([golub2013matrix], Algorithm 7.4.2). The step bound
  (`FloatingPoint.RoundsHessenbergStepOf.frobenius_norm_sub_le`) and the reduction bound
  (`FloatingPoint.exists_hessenbergReduce_eq_of_forall_step`) are proved once for the generic step.
* A step works on the active block $T = \{i : k + 1 \le i\}$ of the index set `Fin N`. Both
  application relations are invariant under a change of the index type
  (`FloatingPoint.roundsHouseholderApply_comp_equiv_iff`,
  `FloatingPoint.roundsHouseholderApplyScaled_comp_equiv_iff`), so a step on a block of coordinates
  can be stated over any index type of the block. A vector on the block is extended to all
  coordinates by `FloatingPoint.extendByZero`, and the step bound compares with the exact reflector
  of the block, extended by the identity. Rows and columns outside the active block are not rounded
  again.
* In the Hessenberg step, the entries of column $k$ below the first subdiagonal are set to zero
  explicitly. This is the convention of [higham2002accuracy] for the annihilated entries, and every
  implementation that stores the reflector in place follows it. Program 29 of
  [quarteroni2000numerical] leaves values of the size of the rounding error there.
* The tridiagonalization step follows [golub2013matrix], Algorithm 8.3.1. The trailing block is
  computed by the symmetric rank-two update `FloatingPoint.RoundsSymmRankTwoUpdate`: one triangle is
  computed and mirrored. The subdiagonal entry is the computed norm
  $\mathrm{fl}(\sqrt{\mathrm{fl}(x^T x)})$ of the tail of the column.
* With the order $k = 4n + 8$ of Lemma 19.1, the constant of Lemma 19.2 is $3 \gamma_{13n+27}$. It
  stands for the constant $\tilde\gamma_n$ of [higham2002accuracy].
* [golub2013matrix] prints $\beta = -2$ in one case of Algorithm 5.1.1. Then
  $I - \beta v v^T = I + 2 e_i e_i^T$ is not orthogonal.
  `FloatingPoint.RoundsHouseholderVectorParlett` uses the correct value $\beta = 2$.
* The accumulation lemmas (Lemma 19.3) do not refer to reflectors. They use the products
  `prodRev P r` and `prodFwd P r` of `Numlib.LinearAlgebra.Matrix.Products`, which are
  $P_{r-1} \cdots P_0$ and $P_0 \cdots P_{r-1}$. The two-sided form is the analogue that
  [higham2002accuracy], §19.10, attributes to Ortega and Wilkinson. It is stated for rectangular
  matrices, which covers [golub2013matrix] (5.1.11). The one-step forms
  `FloatingPoint.exists_eq_mulVec_add_of_step` and `FloatingPoint.exists_eq_mul_add_of_step` are the
  invariant step of a loop of nearly exact orthogonal transformations.
* The scalar calculus of the constants is that of `Numlib.NumericalAnalysis.FloatingPoint.Model`,
  including the one-step forms `FloatingPoint.IsRelPert.mul_one_add`,
  `FloatingPoint.IsRelPert.div_one_add`, `FloatingPoint.IsRelPert.rounds`,
  `FloatingPoint.IsRelPert.sqrt` and `FloatingPoint.isRelPert_of_abs_sub_le`.
* Everything is over $\mathbb{R}$, because the statements use the Euclidean and the Frobenius norms.
-/

open Finset Matrix WithLp

open scoped Matrix

namespace FloatingPoint

/-- For real $z$, $\operatorname{sign}(z)^2 = 1$, where the sign is `Matrix.phase`. -/
theorem phase_mul_phase (z : ℝ) : phase z * phase z = 1 := by
  have h := norm_phase z
  rw [Real.norm_eq_abs] at h
  nlinarith [abs_mul_abs_self (phase z)]

/-- For real $z$, $\operatorname{sign}(z)\, z = |z|$, where the sign is `Matrix.phase`. -/
theorem phase_mul_self_real (z : ℝ) : phase z * z = |z| := by
  have h := conj_phase_mul_self z
  simpa using h

/-- For real $z$, $|\operatorname{sign}(z)| = 1$, where the sign is `Matrix.phase`. -/
theorem abs_phase (z : ℝ) : |phase z| = 1 := by
  have h := norm_phase z
  rwa [Real.norm_eq_abs] at h

/-! ### Euclidean and Frobenius norms -/

section Norms

variable {ι κ : Type*} [Fintype ι] [Fintype κ]


/-- The entrywise absolute value of a vector has the same Euclidean norm: $\||x|\|_2 = \|x\|_2$. -/
theorem norm_toLp_abs (x : ι → ℝ) :
    ‖(toLp 2 |x| : EuclideanSpace ℝ ι)‖ = ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- The Cauchy–Schwarz inequality in the form $|x|^T |y| \le \|x\|_2 \|y\|_2$, for
$x, y \in \mathbb{R}^\iota$. -/
theorem abs_dotProduct_abs_le (x y : ι → ℝ) :
    |x| ⬝ᵥ |y| ≤ ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ * ‖(toLp 2 y : EuclideanSpace ℝ ι)‖ := by
  have h := abs_real_inner_le_norm (toLp 2 |x| : EuclideanSpace ℝ ι) (toLp 2 |y|)
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, norm_toLp_abs, norm_toLp_abs] at h
  refine le_trans (le_abs_self _) ?_
  rwa [dotProduct_comm] at h

/-- Let $a, c \ge 0$ and $z, b, v \in \mathbb{R}^\iota$. If $|z_i| \le a |b_i| + c |v_i|$ for every
$i$, then $\|z\|_2 \le a \|b\|_2 + c \|v\|_2$. -/
theorem norm_toLp_le_of_abs_le_add {z b v : ι → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ i, |z i| ≤ a * |b i| + c * |v i|) :
    ‖(toLp 2 z : EuclideanSpace ℝ ι)‖ ≤
      a * ‖(toLp 2 b : EuclideanSpace ℝ ι)‖ + c * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  calc ‖(toLp 2 z : EuclideanSpace ℝ ι)‖
      ≤ ‖(toLp 2 (a • |b| + c • |v|) : EuclideanSpace ℝ ι)‖ := by
        refine PiLp.norm_le_norm_of_forall_norm_le fun i => (h i).trans (le_of_eq ?_)
        rw [PiLp.toLp_apply, Real.norm_eq_abs]
        have hi : (a • |b| + c • |v|) i = a * |b i| + c * |v i| := rfl
        rw [hi]
        exact (abs_of_nonneg (by positivity)).symm
    _ ≤ ‖(toLp 2 (a • |b|) : EuclideanSpace ℝ ι)‖ + ‖(toLp 2 (c • |v|) : EuclideanSpace ℝ ι)‖ := by
        rw [WithLp.toLp_add]
        exact norm_add_le _ _
    _ = a * ‖(toLp 2 b : EuclideanSpace ℝ ι)‖ + c * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ := by
        rw [WithLp.toLp_smul, WithLp.toLp_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hc, norm_toLp_abs, norm_toLp_abs]

open scoped Matrix.Norms.Frobenius in
/-- Let $c \ge 0$ and $A, B \in \mathbb{R}^{\iota \times \kappa}$. If every column satisfies
$\|a_j\|_2 \le c \|b_j\|_2$, then $\|A\|_F \le c \|B\|_F$. This is Lemma 6.6(a) of
[higham2002accuracy]. -/
theorem frobenius_norm_le_of_forall_col_le {A B : Matrix ι κ ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ‖(toLp 2 (A.col j) : EuclideanSpace ℝ ι)‖ ≤
      c * ‖(toLp 2 (B.col j) : EuclideanSpace ℝ ι)‖) : ‖A‖ ≤ c * ‖B‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, frobenius_norm_sq_eq_sum_norm_sq_col, frobenius_norm_sq_eq_sum_norm_sq_col,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2

open scoped Matrix.Norms.Frobenius in
/-- Let $c \ge 0$ and $A, B \in \mathbb{R}^{\iota \times \kappa}$. If every row satisfies
$\|A_{i,:}\|_2 \le c \|B_{i,:}\|_2$, then $\|A\|_F \le c \|B\|_F$. -/
theorem frobenius_norm_le_of_forall_row_le {A B : Matrix ι κ ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖(toLp 2 (A.row i) : EuclideanSpace ℝ κ)‖ ≤
      c * ‖(toLp 2 (B.row i) : EuclideanSpace ℝ κ)‖) : ‖A‖ ≤ c * ‖B‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, frobenius_norm_sq_eq_sum_norm_sq_row, frobenius_norm_sq_eq_sum_norm_sq_row,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

end Norms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For $x \in \mathbb{R}^\iota$ and a pivot $i$, the Householder axis $v = x + s e_i$ with
$s = \operatorname{sign}(x_i) \|x\|_2$ satisfies
$$v^T v = 2 s (x_i + s).$$
The axis is `Matrix.householderAxis x i`, and the sign is `Matrix.phase`. -/
theorem householderAxis_dotProduct_self (x : ι → ℝ) (i : ι) :
    householderAxis x i ⬝ᵥ householderAxis x i =
      2 * (phase (x i) * ‖(toLp 2 x : EuclideanSpace ℝ ι)‖) *
        (x i + phase (x i) * ‖(toLp 2 x : EuclideanSpace ℝ ι)‖) := by
  set N := ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ with hN
  have hxx : x ⬝ᵥ x = N ^ 2 := by
    rw [hN, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hv : householderAxis x i = x + (phase (x i) * N) • Pi.single i 1 := by
    simp [householderAxis, hN]
  rw [hv, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_single, single_dotProduct, single_dotProduct, hxx]
  simp only [smul_eq_mul, mul_one, Pi.smul_apply, Pi.single_eq_same]
  have := phase_mul_phase (x i)
  linear_combination (-(N ^ 2)) * this

/-- The pivot entry of the Householder axis is $v_i = x_i + \operatorname{sign}(x_i) \|x\|_2$. -/
theorem householderAxis_apply_self (x : ι → ℝ) (i : ι) :
    householderAxis x i i = x i + phase (x i) * ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  simp [householderAxis]

/-- The pivot entry of the Householder axis satisfies
$$|x_i + \operatorname{sign}(x_i) \|x\|_2| = |x_i| + \|x\|_2,$$
so there is no cancellation in its computation. -/
theorem abs_householderAxis_apply_self (x : ι → ℝ) (i : ι) :
    |householderAxis x i i| = |x i| + ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  rw [householderAxis_apply_self]
  set N := ‖(toLp 2 x : EuclideanSpace ℝ ι)‖
  have h1 : phase (x i) * (x i + phase (x i) * N) = |x i| + N := by
    rw [mul_add, phase_mul_self_real, ← mul_assoc, phase_mul_phase, one_mul]
  have h2 : |phase (x i) * (x i + phase (x i) * N)| = |x i + phase (x i) * N| := by
    rw [abs_mul, abs_phase, one_mul]
  rw [← h2, h1, abs_of_nonneg (by positivity)]

/-- The reflector of the unit axis `Matrix.householderVec x i` is $I - \beta v v^T$, where $v$ is
the axis `Matrix.householderAxis x i` and $\beta = 2 / (v^T v)$.

When $v = 0$, both sides are the identity, because $2 / 0 = 0$ in Lean. -/
theorem householder_householderVec_eq (x : ι → ℝ) (i : ι) :
    householder (householderVec x i) =
      1 - (2 / (householderAxis x i ⬝ᵥ householderAxis x i)) •
        vecMulVec (householderAxis x i) (householderAxis x i) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h : householderAxis (0 : ι → ℝ) i = 0 := by simp [householderAxis]
    rw [householderVec_zero, householder_zero, h]
    simp
  · have hv : householderAxis x i ≠ 0 := householderAxis_ne_zero hx i
    have hn : ‖(toLp 2 (householderAxis x i) : EuclideanSpace ℝ ι)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (by simpa using hv)
    have hsq : ‖(toLp 2 (householderAxis x i) : EuclideanSpace ℝ ι)‖ ^ 2 =
        householderAxis x i ⬝ᵥ householderAxis x i :=
      (dotProduct_self_eq_norm_sq _).symm
    change householder ((‖(toLp 2 (householderAxis x i) : EuclideanSpace ℝ ι)‖)⁻¹ •
      householderAxis x i) = _
    rw [householder, star_trivial, smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, ← hsq]
    congr 2
    field_simp

/-! ### The computed Householder vector -/

/-- The **computed Householder vector** of [higham2002accuracy], Lemma 19.1, construction (19.1).
For $x \in \mathbb{R}^\iota$ and a pivot $i$, with $\sigma = \operatorname{sign}(x_i)$, the data
$(\hat v, \hat\beta)$ are computed if there are $\hat s_0$, $\hat\nu$, $\hat w$ and $\hat p$
with
$$\hat s_0 = \mathrm{fl}(x^T x), \quad \hat\nu = \mathrm{fl}(\sqrt{\hat s_0}), \quad \hat w =
  \mathrm{fl}(x_i + \sigma \hat\nu), \quad \hat p = \mathrm{fl}(\sigma \hat\nu \hat w), \quad
  \hat\beta = \mathrm{fl}(1 / \hat p),$$
and $\hat v_i = \hat w$ and $\hat v_j = x_j$ for $j \neq i$.

The inner product $\mathrm{fl}(x^T x)$ is a `FloatingPoint.RoundsDot`. The products with
$\sigma = \pm 1$ are exact. The sign is `Matrix.phase`. -/
def RoundsHouseholderVector (m : RoundingModel ℝ) (x : ι → ℝ) (i : ι) (vhat : ι → ℝ)
    (βhat : ℝ) : Prop :=
  ∃ s₀ nhat what phat : ℝ, RoundsDot m x x s₀ ∧ m.Rounds (√s₀) nhat ∧
    m.Rounds (x i + phase (x i) * nhat) what ∧
    m.Rounds (phase (x i) * nhat * what) phat ∧ m.Rounds (1 / phat) βhat ∧
    vhat i = what ∧ ∀ j, j ≠ i → vhat j = x j

/-- **Lemma 19.1** of [higham2002accuracy]. Let $\iota$ have $n$ elements and let $(4n + 8) u < 1$.
Let $(\hat v, \hat\beta)$ be the computed Householder vector of $x$ for the pivot $i$, and let
$v$ be the Householder axis `Matrix.householderAxis x i`. Then:

* $\hat\beta$ is a relative perturbation of order $4n + 8$ of $\beta = 2 / (v^T v)$;
* $\hat v_i$ is a relative perturbation of order $n + 2$ of $v_i$;
* $\hat v_j = v_j$ for every $j \neq i$.

These are the constants of the source. -/
theorem RoundsHouseholderVector.isRelPert {m : RoundingModel ℝ}
    (hcard : ((4 * Fintype.card ι + 8 : ℕ) : ℝ) * m.u < 1) {x : ι → ℝ} {i : ι} {vhat : ι → ℝ}
    {βhat : ℝ} (h : RoundsHouseholderVector m x i vhat βhat) :
    IsRelPert m.u (4 * Fintype.card ι + 8)
        (2 / (householderAxis x i ⬝ᵥ householderAxis x i)) βhat ∧
      IsRelPert m.u (Fintype.card ι + 2) (householderAxis x i i) (vhat i) ∧
      ∀ j, j ≠ i → vhat j = householderAxis x i j := by
  obtain ⟨s₀, nhat, what, phat, hs₀, hn, hw, hp, hβ, hvi, hvj⟩ := h
  set n := Fintype.card ι with hn_def
  have hu0 := m.u_nonneg
  have hlt : ∀ k : ℕ, k ≤ 4 * n + 8 → ((k : ℕ) : ℝ) * m.u < 1 := fun k hk =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hu0).trans_lt hcard
  have hu1 : m.u < 1 := by simpa using hlt 1 (by omega)
  have hγ : ∀ k : ℕ, k ≤ 4 * n + 8 → 0 ≤ gamma m.u k := fun k hk =>
    gamma_nonneg hu0 (hlt k hk)
  have hvj' : ∀ j, j ≠ i → vhat j = householderAxis x i j := fun j hj => by
    rw [hvj j hj, householderAxis_apply_of_ne x hj]
  rcases eq_or_ne x 0 with rfl | hx
  · -- the degenerate case `x = 0`: everything is zero
    have h0 : s₀ = 0 := by
      have := abs_sub_le_of_roundsDot hu1 (hlt n (by omega)) hs₀
      simp only [dotProduct_zero, sub_zero, abs_zero, mul_zero] at this
      exact abs_nonpos_iff.1 this
    subst h0
    rw [Real.sqrt_zero] at hn
    have h1 := hn.eq_zero_of_zero
    subst h1
    simp only [Pi.zero_apply, mul_zero, add_zero] at hw
    have h2 := hw.eq_zero_of_zero
    subst h2
    simp only [mul_zero] at hp
    have h3 := hp.eq_zero_of_zero
    subst h3
    simp only [div_zero] at hβ
    rw [hβ.eq_zero_of_zero]
    have hax : householderAxis (0 : ι → ℝ) i = 0 := by simp [householderAxis]
    refine ⟨?_, ?_, hvj'⟩
    · rw [hax]
      simpa using IsRelPert.zero (hγ _ le_rfl)
    · rw [hax, hvi]
      simpa using IsRelPert.zero (hγ _ (by omega))
  · -- the main case
    set N := ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ with hN_def
    set σ := phase (x i) with hσ_def
    have hNpos : 0 < N := norm_pos_iff.2 (by simpa using hx)
    have hvv : householderAxis x i ⬝ᵥ householderAxis x i = 2 * (σ * N) * (x i + σ * N) :=
      householderAxis_dotProduct_self x i
    have hvii : householderAxis x i i = x i + σ * N := householderAxis_apply_self x i
    have hwabs : |x i + σ * N| = |x i| + N := by
      rw [← hvii]
      exact abs_householderAxis_apply_self x i
    have hwne : x i + σ * N ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hwabs
      linarith [abs_nonneg (x i)]
    have hσne : σ ≠ 0 := by
      intro h0
      have := abs_phase (x i)
      rw [← hσ_def, h0, abs_zero] at this
      exact zero_ne_one this
    -- the computed norm
    have hxx : x ⬝ᵥ x = N ^ 2 := dotProduct_self_eq_norm_sq x
    have hxxabs : |x| ⬝ᵥ |x| = x ⬝ᵥ x := by
      simp only [dotProduct, Pi.abs_apply, abs_mul_abs_self]
    have hnn : 0 ≤ x ⬝ᵥ x := by rw [hxx]; positivity
    have h1 : IsRelPert m.u n (x ⬝ᵥ x) s₀ := by
      refine isRelPert_of_abs_sub_le (hγ n (by omega)) ?_
      have := abs_sub_le_of_roundsDot hu1 (hlt n (by omega)) hs₀
      rw [hxxabs] at this
      rwa [abs_of_nonneg hnn]
    have h2 : IsRelPert m.u n N (√s₀) := by
      have := h1.sqrt (gamma_lt_one (by
        have := hlt (2 * n) (by omega)
        push_cast at this
        linarith)).le (by rw [hxx]; positivity)
      rwa [hxx, Real.sqrt_sq hNpos.le] at this
    have h3 : IsRelPert m.u (n + 1) N nhat := h2.rounds (hlt _ (by omega)) hn
    have h4 : IsRelPert m.u (n + 1) (σ * N) (σ * nhat) := h3.const_mul σ
    -- the pivot entry: no cancellation
    have h5 : IsRelPert m.u (n + 1) (x i + σ * N) (x i + σ * nhat) := by
      obtain ⟨θ, hθ, hθe⟩ := h4
      refine ⟨σ * N * θ / (x i + σ * N), ?_, ?_⟩
      · rw [abs_div, div_le_iff₀ (abs_pos.2 hwne), hwabs, abs_mul, abs_mul, abs_phase, one_mul,
          abs_of_pos hNpos]
        have := abs_nonneg (x i)
        nlinarith [hγ (n + 1) (by omega)]
      · rw [mul_add, mul_one, mul_div_cancel₀ _ hwne, hθe]
        ring
    have h6 : IsRelPert m.u (n + 2) (x i + σ * N) what := h5.rounds (hlt _ (by omega)) hw
    have h7 : IsRelPert m.u (2 * n + 3) (σ * N * (x i + σ * N)) (σ * nhat * what) := by
      have := h4.mul hu0 (k := n + 1) (j := n + 2) (hlt _ (by omega)) h6
      rwa [show n + 1 + (n + 2) = 2 * n + 3 by ring] at this
    -- the reciprocal
    obtain ⟨δ₃, hδ₃, hpe⟩ := hp.exists_delta
    obtain ⟨δ₄, hδ₄, hβe⟩ := hβ.exists_delta
    have hδ₄' : IsRelPert m.u 1 1 (1 + δ₄) :=
      ⟨δ₄, hδ₄.trans (le_gamma_one hu0 hu1), by ring⟩
    have h8 : IsRelPert m.u (4 * n + 7) (1 / (σ * N * (x i + σ * N)))
        ((1 + δ₄) / (σ * nhat * what)) := by
      have := hδ₄'.div hu0 (k := 1) (j := 2 * n + 3) (hlt _ (by omega)) h7
      rwa [show 1 + 2 * (2 * n + 3) = 4 * n + 7 by ring] at this
    have h9 : IsRelPert m.u (4 * n + 8) (1 / (σ * N * (x i + σ * N))) βhat := by
      have := h8.div_one_add hu0 (hlt _ (by omega)) hδ₃
      rw [hβe, hpe]
      convert this using 1
      rw [div_div, mul_comm]
      field_simp
    refine ⟨?_, ?_, hvj'⟩
    · have hAB : 2 / (householderAxis x i ⬝ᵥ householderAxis x i) =
          1 / (σ * N * (x i + σ * N)) := by
        rw [hvv]
        field_simp
      rw [hAB]
      exact h9
    · rw [hvii, hvi]
      exact h6

/-! ### Reflector data, whatever the formula that produced them -/

/-- The entries of $(I - \beta v v^T) b$ are $b_i - \beta v_i (v^T b)$. -/
theorem one_sub_smul_vecMulVec_mulVec_apply (β : ℝ) (v b : ι → ℝ) (i : ι) :
    ((1 - β • vecMulVec v v) *ᵥ b) i = b i - β * v i * (v ⬝ᵥ b) := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, IsCentralScalar.op_smul_eq_smul,
    Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- If $v_p = 0$, then $I - \beta v v^T$ fixes the unit vector $e_p$. -/
theorem one_sub_smul_vecMulVec_mulVec_single {v : ι → ℝ} {p : ι} (hv : v p = 0) (β : ℝ) :
    (1 - β • vecMulVec v v) *ᵥ Pi.single p 1 = Pi.single p 1 := by
  funext i
  rw [one_sub_smul_vecMulVec_mulVec_apply, dotProduct_single, hv, zero_mul, mul_zero, sub_zero]

/-- **Computed reflector data, whatever the formula that computed them.** Let
$x \in \mathbb{R}^\iota$, let $i$ be a pivot, let $c \in \mathbb{R}$ be a target, and let
$K \in \mathbb{N}$. The computed data $(\hat v, \hat\beta)$ are reflector data of order $K$ if
there are exact data $(v, \beta)$ such that

* the matrix $P = I - \beta v v^T$ is orthogonal and $P x = c e_i$, so that $|c| = \|x\|_2$;
* $|\beta| \, v^T v \le 2$;
* $\hat\beta$ is a relative perturbation of order $K$ of $\beta$, and every $\hat v_j$ is one of
  order $K$ of $v_j$.

A Householder reduction needs nothing else from the formula that computes the vector, so the
reductions below are stated with this relation. Both (19.1) of [higham2002accuracy]
(`FloatingPoint.RoundsHouseholderVector.isReflectorPert`) and Algorithm 5.1.1 of
[golub2013matrix] with Parlett's formula
(`FloatingPoint.RoundsHouseholderVectorParlett.isReflectorPert`) provide it. -/
def IsReflectorPert (u : ℝ) (K : ℕ) (x : ι → ℝ) (i : ι) (c : ℝ) (vhat : ι → ℝ) (βhat : ℝ) :
    Prop :=
  ∃ (v : ι → ℝ) (β : ℝ), (1 - β • vecMulVec v v) ∈ Matrix.orthogonalGroup ι ℝ ∧
    (1 - β • vecMulVec v v) *ᵥ x = c • Pi.single i 1 ∧ |β| * (v ⬝ᵥ v) ≤ 2 ∧
    IsRelPert u K β βhat ∧ ∀ j, IsRelPert u K (v j) (vhat j)

/-- Reflector data of order $K$ are reflector data of every larger order $K'$ with $K' u < 1$, if
$u \ge 0$. -/
theorem IsReflectorPert.mono {u : ℝ} (hu : 0 ≤ u) {K K' : ℕ} (hK : K ≤ K')
    (hK' : (K' : ℝ) * u < 1) {x : ι → ℝ} {i : ι} {c : ℝ} {vhat : ι → ℝ} {βhat : ℝ}
    (h : IsReflectorPert u K x i c vhat βhat) : IsReflectorPert u K' x i c vhat βhat := by
  obtain ⟨v, β, hO, hmul, hβv, hβ, hv⟩ := h
  exact ⟨v, β, hO, hmul, hβv, hβ.mono hu hK hK', fun j => (hv j).mono hu hK hK'⟩

omit [DecidableEq ι] in
/-- For every $v \in \mathbb{R}^\iota$, $|2 / (v^T v)| \, v^T v \le 2$. This includes $v = 0$, where
$2 / 0 = 0$. -/
theorem abs_two_div_dotProduct_self_mul_le (v : ι → ℝ) : |2 / (v ⬝ᵥ v)| * (v ⬝ᵥ v) ≤ 2 := by
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  rcases eq_or_lt_of_le hvv with h0 | hpos
  · rw [← h0]; simp
  · rw [abs_of_pos (by positivity), div_mul_cancel₀ _ hpos.ne']

/-- Let $\iota$ have $n$ elements and let $(4n + 8) u < 1$. The computed Householder vector
$(\hat v, \hat\beta)$ of [higham2002accuracy], (19.1), for $x$ and the pivot $i$ is reflector
data of order $4n + 8$ (`FloatingPoint.IsReflectorPert`) with the target
$-\operatorname{sign}(x_i) \|x\|_2$.

The exact data are $v = $ `Matrix.householderAxis x i` and $\beta = 2 / (v^T v)$. The orders
come from Lemma 19.1, `FloatingPoint.RoundsHouseholderVector.isRelPert`. -/
theorem RoundsHouseholderVector.isReflectorPert {m : RoundingModel ℝ}
    (hcard : ((4 * Fintype.card ι + 8 : ℕ) : ℝ) * m.u < 1) {x : ι → ℝ} {i : ι} {vhat : ι → ℝ}
    {βhat : ℝ} (h : RoundsHouseholderVector m x i vhat βhat) :
    IsReflectorPert m.u (4 * Fintype.card ι + 8) x i
      (-(phase (x i) * ‖(toLp 2 x : EuclideanSpace ℝ ι)‖)) vhat βhat := by
  obtain ⟨hβ, hvi, hvj⟩ := h.isRelPert hcard
  have hu0 := m.u_nonneg
  have hP := householder_householderVec_eq x i
  refine ⟨householderAxis x i, 2 / (householderAxis x i ⬝ᵥ householderAxis x i), ?_, ?_,
    abs_two_div_dotProduct_self_mul_le _, hβ, fun j => ?_⟩
  · rw [← hP]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [householderVec_zero, householder_zero]
      exact one_mem _
    · exact householder_householderVec_mem_unitaryGroup hx i
  · rw [← hP]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [householder_mulVec_eq_smul_single hx i]
      simp
  · rcases eq_or_ne j i with rfl | hj
    · exact hvi.mono hu0 (by omega) hcard
    · rw [hvj j hj]
      exact (IsRelPert.refl _ _).mono hu0 (Nat.zero_le _) hcard

/-! ### The computed reflector is close to the exact one -/

section ReflectorPert

open scoped RealInnerProductSpace

open scoped Matrix.Norms.L2Operator in
/-- Let $v \neq 0$, and let every $\hat v_j$ be a relative perturbation of order $K$ of $v_j$. Then
the reflectors $\hat P$ of $\hat v$ and $P$ of $v$ (`Matrix.reflector`) satisfy
$$\|\hat P - P\|_2 \le 8 \gamma_K$$
in the spectral norm. This is the statement $\|\hat P - P\|_2 = O(u)$ of [golub2013matrix],
§5.1.5, and the reflector part of "orthogonal to working precision" in §5.1.12.

No smallness of $\gamma_K$ is needed: the bound is trivial when $\gamma_K \ge 1/4$, and
$\hat v = 0$ forces $\gamma_K \ge 1$. With $w = v / \|v\|_2$ and
$\hat w = \hat v / \|\hat v\|_2$, the bound $\|\hat v - v\|_2 \le \gamma_K \|v\|_2$ gives
$\|\hat w - w\|_2 \le 2 \gamma_K$, and the reflectors $I - 2 w w^T$ and $I - 2 \hat w \hat w^T$
differ by at most $4 \|\hat w - w\|_2$. -/
theorem l2_opNorm_reflector_sub_le {u : ℝ} {K : ℕ} {v vhat : ι → ℝ} (hv : v ≠ 0)
    (h : ∀ j, IsRelPert u K (v j) (vhat j)) :
    ‖reflector vhat - reflector v‖ ≤ 8 * gamma u K := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hv
  have hε : 0 ≤ gamma u K := by
    obtain ⟨θ, hθ, -⟩ := h j
    exact (abs_nonneg θ).trans hθ
  have hV : (toLp 2 v : EuclideanSpace ℝ ι) ≠ 0 := by simpa using hv
  have hpos : 0 < ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ := norm_pos_iff.2 hV
  have hd : ‖(toLp 2 vhat : EuclideanSpace ℝ ι) - toLp 2 v‖ ≤
      gamma u K * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ := by
    have := norm_toLp_le_of_abs_le_add (z := vhat - v) (b := v) (v := v) le_rfl hε fun i => by
      rw [zero_mul, zero_add]
      exact (h i).abs_sub_le
    rwa [zero_mul, zero_add, toLp_sub] at this
  have hw : ‖NormedSpace.normalize (toLp 2 vhat : EuclideanSpace ℝ ι) -
      NormedSpace.normalize (toLp 2 v)‖ ≤ 2 * gamma u K := by
    refine (NormedSpace.norm_normalize_sub_normalize_le hV _).trans ?_
    rw [div_le_iff₀ hpos]
    linarith
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le _ (by positivity) fun z => ?_
  rw [toEuclideanLin_apply, sub_mulVec, toLp_sub, toLp_reflector_mulVec, toLp_reflector_mulVec,
    toLp_ofLp, sub_sub_sub_cancel_left, mul_smul, mul_smul, ← smul_sub, norm_smul,
    Real.norm_two, norm_sub_rev]
  have := norm_inner_smul_sub_inner_smul_le
    (NormedSpace.norm_normalize_le_one (toLp 2 v : EuclideanSpace ℝ ι))
    (NormedSpace.norm_normalize_le_one (toLp 2 vhat : EuclideanSpace ℝ ι)) z
  nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg z)]

end ReflectorPert

/-! ### Parlett's formula: [golub2013matrix] Algorithm 5.1.1 -/

/-- The **computed Householder vector of [golub2013matrix], Algorithm 5.1.1** (`house`, with
Parlett's formula for the pivot entry). For $x \in \mathbb{R}^\iota$ and a pivot $i$, let
$\hat\sigma = \mathrm{fl}(\sum_{j \neq i} x_j^2)$, computed as a `FloatingPoint.RoundsDot`. The
data $(\hat v, \hat\beta)$ are computed if $\hat v_i = 1$ and one of three cases holds:

* $\hat\sigma = 0$, $x_i \ge 0$, $\hat\beta = 0$, and $\hat v_j = x_j$ for $j \neq i$;
* $\hat\sigma = 0$, $x_i < 0$, $\hat\beta = 2$, and $\hat v_j = x_j$ for $j \neq i$;
* $\hat\sigma \neq 0$, $\hat\mu = \mathrm{fl}(\sqrt{\mathrm{fl}(\mathrm{fl}(x_i^2) +
  \hat\sigma)})$, $\hat v_1 = \mathrm{fl}(x_i - \hat\mu)$ if $x_i \le 0$ and $\hat v_1 =
  \mathrm{fl}(-\hat\sigma / \mathrm{fl}(x_i + \hat\mu))$ if $x_i > 0$, $\hat\beta =
  \mathrm{fl}\bigl(\mathrm{fl}(2 \mathrm{fl}(\hat v_1^2)) / \mathrm{fl}(\hat\sigma +
  \mathrm{fl}(\hat v_1^2))\bigr)$, and $\hat v_j = \mathrm{fl}(x_j / \hat v_1)$ for $j \neq i$.

The source prints $\beta = -2$ in the second case. Then $I - \beta v v^T = I + 2 e_i e_i^T$ is
not orthogonal, and $\beta = 2$ is the correct value. -/
def RoundsHouseholderVectorParlett (m : RoundingModel ℝ) (x : ι → ℝ) (i : ι) (vhat : ι → ℝ)
    (βhat : ℝ) : Prop :=
  ∃ σhat, RoundsDot m (fun j : {j // j ≠ i} => x j) (fun j => x j) σhat ∧ vhat i = 1 ∧
    ((σhat = 0 ∧ 0 ≤ x i ∧ βhat = 0 ∧ ∀ j, j ≠ i → vhat j = x j) ∨
     (σhat = 0 ∧ x i < 0 ∧ βhat = 2 ∧ ∀ j, j ≠ i → vhat j = x j) ∨
     (σhat ≠ 0 ∧ ∃ p t μ v₁ q w d : ℝ, m.Rounds (x i * x i) p ∧
        m.Rounds (p + σhat) t ∧ m.Rounds (√t) μ ∧
        (x i ≤ 0 ∧ m.Rounds (x i - μ) v₁ ∨
          0 < x i ∧ ∃ e, m.Rounds (x i + μ) e ∧ m.Rounds (-σhat / e) v₁) ∧
        m.Rounds (v₁ * v₁) q ∧ m.Rounds (2 * q) w ∧ m.Rounds (σhat + q) d ∧
        m.Rounds (w / d) βhat ∧ ∀ j, j ≠ i → m.Rounds (x j / v₁) (vhat j)))

/-- For $x \in \mathbb{R}^\iota$ and an index $i$, $\|x\|_2^2 = x_i^2 + \sum_{j \neq i} x_j^2$. -/
theorem norm_toLp_sq_eq_mul_self_add_sum (x : ι → ℝ) (i : ι) :
    ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 = x i * x i + ∑ j : {j // j ≠ i}, x j * x j := by
  rw [← dotProduct_self_eq_norm_sq, dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ i]

/-- **The analogue of Lemma 19.1 of [higham2002accuracy] for Algorithm 5.1.1 of [golub2013matrix].**
Let $\iota$ have $n$ elements and let $(18n + 31) u < 1$. If $(\hat v, \hat\beta)$ is the
computed Householder vector of Parlett's formula for $x$ and the pivot $i$, then $\hat v_i = 1$,
and $(\hat v, \hat\beta)$ is reflector data of order $18n + 31$
(`FloatingPoint.IsReflectorPert`) with the target $+\|x\|_2$, the sign of the source.

The exact data $(v, \beta)$ are the exact output of the same branch. With $k = n - 1$ terms in
$\hat\sigma$, the orders are: $k + 2$ for $\hat\mu$; $k + 3$ for $\hat v_1$ when $x_i \le 0$ (a
sum of two terms of the same sign) and $3k + 7$ when $x_i > 0$ (Parlett's quotient); $6k + 15$
for $\hat v_1^2$ and for $\hat v_j$; and $18k + 49 = 18n + 31$ for $\hat\beta$. -/
theorem RoundsHouseholderVectorParlett.isReflectorPert {m : RoundingModel ℝ}
    (hcard : ((18 * Fintype.card ι + 31 : ℕ) : ℝ) * m.u < 1) {x : ι → ℝ} {i : ι}
    {vhat : ι → ℝ} {βhat : ℝ} (h : RoundsHouseholderVectorParlett m x i vhat βhat) :
    vhat i = 1 ∧ IsReflectorPert m.u (18 * Fintype.card ι + 31) x i
      ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ vhat βhat := by
  obtain ⟨σhat, hσ, hvi, hbr⟩ := h
  refine ⟨hvi, ?_⟩
  set n := Fintype.card ι with hn_def
  set K := 18 * n + 31 with hK_def
  set k := Fintype.card {j // j ≠ i} with hk_def
  have hkn : k + 1 ≤ n := Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)
  have hu0 := m.u_nonneg
  have hlt : ∀ j : ℕ, j ≤ K → ((j : ℕ) : ℝ) * m.u < 1 := fun j hj =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hu0).trans_lt hcard
  have hu1 : m.u < 1 := by simpa using hlt 1 (by omega)
  have hmono : ∀ {j : ℕ} {a b : ℝ}, j ≤ K → IsRelPert m.u j a b → IsRelPert m.u K a b :=
    fun hj h => h.mono hu0 hj (hlt K le_rfl)
  set σ := ∑ j : {j // j ≠ i}, x j * x j with hσ_def
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hσrel : IsRelPert m.u k σ σhat := by
    refine isRelPert_of_abs_sub_le (gamma_nonneg hu0 (hlt k (by omega))) ?_
    have := abs_sub_le_of_roundsDot hu1 (hlt k (by omega)) hσ
    have e2 : |(fun j : {j // j ≠ i} => x j)| ⬝ᵥ |(fun j : {j // j ≠ i} => x j)| = σ := by
      simp only [dotProduct, Pi.abs_apply, abs_mul_abs_self, hσ_def]
    rw [e2] at this
    rwa [abs_of_nonneg hσ0]
  set N := ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ with hN_def
  have hN0 : 0 ≤ N := norm_nonneg _
  have hN2 : N * N = x i * x i + σ := by rw [← sq]; exact norm_toLp_sq_eq_mul_self_add_sum x i
  -- the tail vanishes exactly when its computed square norm does
  have htail0 : σ = 0 → ∀ j, j ≠ i → x j = 0 := fun h0 j hj => by
    have := (Finset.sum_eq_zero_iff_of_nonneg
      fun (j : {j // j ≠ i}) _ => mul_self_nonneg (x j)).1 h0 ⟨j, hj⟩ (Finset.mem_univ _)
    exact mul_self_eq_zero.1 this
  have hσhat0 : σhat = 0 → σ = 0 := fun h0 => by
    obtain ⟨θ, hθ, he⟩ := hσrel
    rw [h0] at he
    have hg : gamma m.u k < 1 := gamma_lt_one (by
      have := hlt (2 * k) (by omega)
      push_cast at this
      linarith)
    have hθ1 : 0 < 1 + θ := by linarith [neg_le_of_abs_le hθ]
    rcases mul_eq_zero.1 he.symm with h | h
    · exact h
    · linarith
  have hσ0hat : σ = 0 → σhat = 0 := fun h0 => by
    obtain ⟨θ, -, he⟩ := hσrel
    rw [he, h0, zero_mul]
  have hxsingle : σ = 0 → x = x i • Pi.single i 1 := fun h0 => by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Pi.single_eq_of_ne hj, htail0 h0 j hj]
  have hNabs : σ = 0 → N = |x i| := fun h0 => by
    have h2 : N ^ 2 = |x i| ^ 2 := by rw [sq, hN2, h0, add_zero, sq_abs, sq]
    exact (pow_left_inj₀ hN0 (abs_nonneg _) two_ne_zero).1 h2
  rcases hbr with ⟨h0, hxi, hβ0, hvj⟩ | ⟨h0, hxi, hβ2, hvj⟩ |
      ⟨h0, p, t, μ, v₁, q, w, d, hp, ht, hμ, hv₁, hq, hw, hd, hβ, hvj⟩
  · -- `σ = 0`, `x_i ≥ 0`: `β = 0`, the identity
    have hσz := hσhat0 h0
    refine ⟨vhat, 0, one_sub_smul_vecMulVec_mem_orthogonalGroup (by ring), ?_, by simp, ?_,
      fun j => hmono (Nat.zero_le _) (IsRelPert.refl _ _)⟩
    · rw [zero_smul, sub_zero, one_mulVec, hNabs hσz, abs_of_nonneg hxi]
      exact hxsingle hσz
    · rw [hβ0]
      exact hmono (Nat.zero_le _) (IsRelPert.refl _ _)
  · -- `σ = 0`, `x_i < 0`: `β = 2`, the reflection in the pivot coordinate
    have hσz := hσhat0 h0
    have hv : vhat = Pi.single i 1 := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hvi]
      · rw [hvj j hj, htail0 hσz j hj, Pi.single_eq_of_ne hj]
    have hvv : vhat ⬝ᵥ vhat = 1 := by rw [hv]; simp
    refine ⟨vhat, 2, one_sub_smul_vecMulVec_mem_orthogonalGroup (by rw [hvv]; ring), ?_,
      le_of_eq (by rw [hvv]; norm_num), ?_,
      fun j => hmono (Nat.zero_le _) (IsRelPert.refl _ _)⟩
    · ext r
      rw [one_sub_smul_vecMulVec_mulVec_apply, hNabs hσz, abs_of_neg hxi, hv, single_dotProduct]
      rcases eq_or_ne r i with rfl | hr
      · simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
        ring
      · simp [Pi.single_eq_of_ne hr, htail0 hσz r hr]
    · rw [hβ2]
      exact hmono (Nat.zero_le _) (IsRelPert.refl _ _)
  · -- the main branch
    have hσpos : 0 < σ := lt_of_le_of_ne hσ0 fun h => h0 (hσ0hat h.symm)
    have hk1 : 1 ≤ k := by
      obtain ⟨j, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσpos.ne'
      exact Fintype.card_pos_iff.2 ⟨j⟩
    have hxN : x i < N := by
      by_contra hc
      have hc' := not_lt.1 hc
      nlinarith [mul_le_mul hc' hc' hN0 (hN0.trans hc')]
    set e := x i - N with he_def
    have he_neg : e < 0 := by linarith
    have he_ne : e ≠ 0 := he_neg.ne
    have hkey : e * (x i + N) = -σ := by
      rw [he_def]
      linear_combination (-1 : ℝ) * hN2
    -- the exact data
    set v : ι → ℝ := fun j => if j = i then 1 else x j / e with hv_def
    set β : ℝ := 2 * (e * e) / (σ + e * e) with hβ_def
    have hden : 0 < σ + e * e := add_pos_of_pos_of_nonneg hσpos (mul_self_nonneg e)
    have hvi' : v i = 1 := by simp [hv_def]
    have htail : ∀ j, j ≠ i → v j = x j / e := fun j hj => by simp [hv_def, hj]
    have hvv : v ⬝ᵥ v = 1 + σ / (e * e) := by
      rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ i, hvi', hσ_def, Finset.sum_div]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by rw [htail j j.2, div_mul_div_comm]
    have hβvv : β * (v ⬝ᵥ v) = 2 := by
      rw [hvv, hβ_def]
      field_simp
      ring
    have hβpos : 0 < β := div_pos (mul_pos two_pos (mul_self_pos.2 he_ne)) hden
    have hvx : v ⬝ᵥ x = -N := by
      rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ i, hvi']
      have hs : ∑ j : {j // j ≠ i}, v j * x j = σ / e := by
        rw [hσ_def, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by rw [htail j j.2]; ring
      rw [hs, eq_neg_iff_add_eq_zero]
      field_simp
      linear_combination hkey
    have hβN : β * N = -e := by
      rw [hβ_def, div_mul_eq_mul_div, div_eq_iff hden.ne']
      have hσe : σ = -(e * (x i + N)) := by linarith
      rw [hσe, he_def]
      ring
    have hPx : (1 - β • vecMulVec v v) *ᵥ x = N • Pi.single i 1 := by
      ext r
      rw [one_sub_smul_vecMulVec_mulVec_apply, hvx,
        show x r - β * v r * -N = x r + β * N * v r by ring, hβN]
      rcases eq_or_ne r i with rfl | hr
      · rw [hvi']
        simp [he_def]
      · rw [htail r hr, Pi.smul_apply, Pi.single_eq_of_ne hr, smul_zero]
        field_simp
        ring
    -- the computed quantities, one rounding at a time
    have hp1 : IsRelPert m.u k (x i * x i) p :=
      (hp.isRelPert hu1).mono hu0 hk1 (hlt k (by omega))
    have ht1 : IsRelPert m.u (k + 1) (x i * x i + σ) t :=
      (IsRelPert.add_of_nonneg (mul_self_nonneg _) hσ0 hp1 hσrel).rounds (hlt _ (by omega)) ht
    have hsqrt : IsRelPert m.u (k + 1) N (√t) := by
      have hg : gamma m.u (k + 1) ≤ 1 := (gamma_lt_one (by
        have := hlt (2 * (k + 1)) (by omega)
        push_cast at this ⊢
        linarith)).le
      have := ht1.sqrt hg (add_nonneg (mul_self_nonneg _) hσ0)
      rwa [← hN2, Real.sqrt_mul_self hN0] at this
    have hμ1 : IsRelPert m.u (k + 2) N μ := hsqrt.rounds (hlt _ (by omega)) hμ
    have hx0 : IsRelPert m.u (k + 2) (x i) (x i) :=
      (IsRelPert.refl _ _).mono hu0 (Nat.zero_le _) (hlt _ (by omega))
    have hv₁' : IsRelPert m.u (3 * k + 7) e v₁ := by
      rcases hv₁ with ⟨hxi, hr⟩ | ⟨hxi, e', he', hr⟩
      · have hmx : IsRelPert m.u (k + 2) (-x i) (-x i) :=
          (IsRelPert.refl _ _).mono hu0 (Nat.zero_le _) (hlt _ (by omega))
        obtain ⟨θ, hθ, hθe⟩ := IsRelPert.add_of_nonneg (by linarith) hN0 hmx hμ1
        have h2 : IsRelPert m.u (k + 2) e (x i - μ) :=
          ⟨θ, hθ, by rw [he_def]; linear_combination (-1 : ℝ) * hθe⟩
        exact (h2.rounds (hlt _ (by omega)) hr).mono hu0 (by omega) (hlt _ (by omega))
      · have h2 : IsRelPert m.u (k + 3) (x i + N) e' :=
          (IsRelPert.add_of_nonneg hxi.le hN0 hx0 hμ1).rounds (hlt _ (by omega)) he'
        have hneg : IsRelPert m.u k (-σ) (-σhat) := by simpa using hσrel.const_mul (-1)
        have h3 := hneg.div hu0 (k := k) (j := k + 3) (hlt _ (by omega)) h2
        have hval : -σ / (x i + N) = e := by
          rw [div_eq_iff (by linarith), hkey]
        rw [hval] at h3
        have h4 := h3.rounds (hlt _ (by omega)) hr
        rwa [show k + 2 * (k + 3) + 1 = 3 * k + 7 by ring] at h4
    have hq1 : IsRelPert m.u (6 * k + 15) (e * e) q := by
      have := (hv₁'.mul hu0 (k := 3 * k + 7) (j := 3 * k + 7) (hlt _ (by omega)) hv₁').rounds
        (hlt _ (by omega)) hq
      rwa [show 3 * k + 7 + (3 * k + 7) + 1 = 6 * k + 15 by ring] at this
    have hw1 : IsRelPert m.u (6 * k + 16) (2 * (e * e)) w :=
      (hq1.const_mul 2).rounds (hlt _ (by omega)) hw
    have hd1 : IsRelPert m.u (6 * k + 16) (σ + e * e) d :=
      (IsRelPert.add_of_nonneg hσ0 (mul_self_nonneg e)
        (hσrel.mono hu0 (by omega) (hlt _ (by omega))) hq1).rounds (hlt _ (by omega)) hd
    have hβ1 : IsRelPert m.u (18 * k + 49) β βhat := by
      have := (hw1.div hu0 (k := 6 * k + 16) (j := 6 * k + 16) (hlt _ (by omega)) hd1).rounds
        (hlt _ (by omega)) hβ
      rwa [show 6 * k + 16 + 2 * (6 * k + 16) + 1 = 18 * k + 49 by ring] at this
    have hvj1 : ∀ j, j ≠ i → IsRelPert m.u (6 * k + 15) (x j / e) (vhat j) := fun j hj => by
      have := ((IsRelPert.refl m.u (x j)).div hu0 (k := 0) (j := 3 * k + 7) (hlt _ (by omega))
        hv₁').rounds (hlt _ (by omega)) (hvj j hj)
      rwa [show 0 + 2 * (3 * k + 7) + 1 = 6 * k + 15 by ring] at this
    refine ⟨v, β, one_sub_smul_vecMulVec_mem_orthogonalGroup (by rw [hβvv]; ring), hPx,
      le_of_eq (by rw [abs_of_pos hβpos, hβvv]), hmono (by omega) hβ1, fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [hvi', hvi]
      exact hmono (Nat.zero_le _) (IsRelPert.refl _ _)
    · rw [htail j hj]
      exact hmono (by omega) (hvj1 j hj)

/-! ### The computed application of a reflector -/
/-- The **computed application of a reflector**, as in Lemma 19.2 of [higham2002accuracy] and
(5.49)–(5.50) of [quarteroni2000numerical]. For $\beta \in \mathbb{R}$ and
$v, b \in \mathbb{R}^\iota$, a vector $y$ is a computed value of $(I - \beta v v^T) b$,
evaluated as $b - v (\beta (v^T b))$, if there are $\hat s$, $\hat t$ and $\hat w$ with
$$\hat s = \mathrm{fl}(v^T b), \qquad \hat t = \mathrm{fl}(\beta \hat s), \qquad \hat w_i =
  \mathrm{fl}(v_i \hat t), \qquad y_i = \mathrm{fl}(b_i - \hat w_i).$$
The inner product is a `FloatingPoint.RoundsDot`. -/
def RoundsHouseholderApply (m : RoundingModel ℝ) (β : ℝ) (v b y : ι → ℝ) : Prop :=
  ∃ (s t : ℝ) (w : ι → ℝ), RoundsDot m v b s ∧ m.Rounds (β * s) t ∧
    (∀ i, m.Rounds (v i * t) (w i)) ∧ ∀ i, m.Rounds (b i - w i) (y i)

omit [Fintype ι] [DecidableEq ι] in
/-- One direction of `FloatingPoint.roundsHouseholderApply_comp_equiv_iff`. -/
private theorem roundsHouseholderApply_of_comp_equiv {κ : Type*} {m : RoundingModel ℝ}
    (e : κ ≃ ι) {β : ℝ} {v b y : ι → ℝ}
    (h : RoundsHouseholderApply m β (v ∘ e) (b ∘ e) (y ∘ e)) :
    RoundsHouseholderApply m β v b y := by
  obtain ⟨s, t, w, hdot, ht, hw, hy⟩ := h
  refine ⟨s, t, w ∘ e.symm, (roundsDot_comp_equiv_iff e).1 hdot, ht, fun i => ?_, fun i => ?_⟩
  · simpa using hw (e.symm i)
  · simpa using hy (e.symm i)

omit [Fintype ι] [DecidableEq ι] in
/-- Let $e \colon \kappa \to \iota$ be a bijection. Then $y \circ e$ is a computed application of
$(\beta, v \circ e)$ to $b \circ e$ if and only if $y$ is a computed application of $(\beta, v)$
to $b$. The order of summation of the inner product is carried along $e$
(`FloatingPoint.roundsDot_comp_equiv_iff`). -/
theorem roundsHouseholderApply_comp_equiv_iff {κ : Type*} {m : RoundingModel ℝ} (e : κ ≃ ι)
    {β : ℝ} {v b y : ι → ℝ} :
    RoundsHouseholderApply m β (v ∘ e) (b ∘ e) (y ∘ e) ↔ RoundsHouseholderApply m β v b y := by
  refine ⟨roundsHouseholderApply_of_comp_equiv e, fun h => ?_⟩
  refine roundsHouseholderApply_of_comp_equiv e.symm ?_
  simpa [Function.comp_assoc] using h

/-- **The common part of Lemma 19.2 of [higham2002accuracy]** for both associations of the update.
Let $(K + 1) u < 1$, let $\beta \in \mathbb{R}$ and $v, b \in \mathbb{R}^\iota$ with
$|\beta| \, v^T v \le 2$, and let $c_{ij}$ be relative perturbations of order $K$ of
$\beta v_i v_j$. If $w_i = \sum_j c_{ij} b_j$ and $y_i$ is an admissible rounding of $b_i - w_i$
for every $i$, then
$$\|y - (I - \beta v v^T) b\|_2 \le 3 \gamma_{K+1} \|b\|_2.$$
`FloatingPoint.norm_sub_le_of_roundsHouseholderApply` and
`FloatingPoint.norm_sub_le_of_roundsHouseholderApplyScaled` are its two applications. -/
theorem norm_sub_le_of_forall_rounds_sub_sum {m : RoundingModel ℝ} {K : ℕ}
    (hK : ((K + 1 : ℕ) : ℝ) * m.u < 1) {β : ℝ} {v b w y : ι → ℝ} {c : ι → ι → ℝ}
    (hc : ∀ i j, IsRelPert m.u K (β * v i * v j) (c i j)) (hwi : ∀ i, w i = ∑ j, c i j * b j)
    (hy : ∀ i, m.Rounds (b i - w i) (y i)) (hP : |β| * (v ⬝ᵥ v) ≤ 2) :
    ‖(toLp 2 (y - (1 - β • vecMulVec v v) *ᵥ b) : EuclideanSpace ℝ ι)‖ ≤
      3 * gamma m.u (K + 1) * ‖(toLp 2 b : EuclideanSpace ℝ ι)‖ := by
  have hu0 := m.u_nonneg
  have hKu : (K : ℝ) * m.u < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ K)) hu0).trans_lt hK
  have hu1 : m.u < 1 := by
    have := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.succ_le_succ (Nat.zero_le K))) hu0)
    simp only [Nat.cast_one, one_mul] at this
    linarith
  set γ' := gamma m.u K with hγ'_def
  set γ := gamma m.u (K + 1) with hγ_def
  have hγ'0 : 0 ≤ γ' := gamma_nonneg hu0 hKu
  have hγ0 : 0 ≤ γ := gamma_nonneg hu0 hK
  choose δ₃ hδ₃ hyeq using fun i => (hy i).exists_delta
  have hvb : v ⬝ᵥ b = ∑ j, v j * b j := rfl
  have habsdot : |v| ⬝ᵥ |b| = ∑ j, |v j| * |b j| := rfl
  have hD0 : 0 ≤ |v| ⬝ᵥ |b| := by
    rw [habsdot]
    exact Finset.sum_nonneg fun j _ => by positivity
  -- the error and the size of `w i`
  have hwerr : ∀ i, |w i - β * v i * (v ⬝ᵥ b)| ≤ γ' * (|β| * |v i| * (|v| ⬝ᵥ |b|)) := by
    intro i
    rw [hwi, hvb, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [habsdot, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hc i j).abs_sub_le
    rw [abs_mul, abs_mul] at this
    calc |c i j * b j - β * v i * (v j * b j)|
        = |c i j - β * v i * v j| * |b j| := by
          rw [← abs_mul]
          congr 1
          ring
      _ ≤ γ' * (|β| * |v i| * |v j|) * |b j| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = γ' * (|β| * |v i| * (|v j| * |b j|)) := by ring
  have hwsize : ∀ i, |w i| ≤ (1 + γ') * (|β| * |v i| * (|v| ⬝ᵥ |b|)) := by
    intro i
    have h1 : |β * v i * (v ⬝ᵥ b)| ≤ |β| * |v i| * (|v| ⬝ᵥ |b|) := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hvb, habsdot]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ =>
        abs_mul _ _))
    have h2 := hwerr i
    have h3 : |w i| ≤ |w i - β * v i * (v ⬝ᵥ b)| + |β * v i * (v ⬝ᵥ b)| := by
      simpa using abs_add_le (w i - β * v i * (v ⬝ᵥ b)) (β * v i * (v ⬝ᵥ b))
    nlinarith
  -- the entrywise error of `y`
  have hstep : γ' * (1 + m.u) + m.u ≤ γ := gamma_mul_one_add_add_le hu0 hu1 hK
  have hyerr : ∀ i, |y i - ((1 - β • vecMulVec v v) *ᵥ b) i| ≤
      m.u * |b i| + (γ * (|β| * (|v| ⬝ᵥ |b|))) * |v i| := by
    intro i
    rw [one_sub_smul_vecMulVec_mulVec_apply, hyeq i]
    have hsplit : (b i - w i) * (1 + δ₃ i) - (b i - β * v i * (v ⬝ᵥ b)) =
        (b i - w i) * δ₃ i + (β * v i * (v ⬝ᵥ b) - w i) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 : |b i - w i| ≤ |b i| + |w i| := abs_sub _ _
    have h2 := hwsize i
    have h3 : |β * v i * (v ⬝ᵥ b) - w i| ≤ γ' * (|β| * |v i| * (|v| ⬝ᵥ |b|)) := by
      rw [abs_sub_comm]
      exact hwerr i
    have h4 : |b i - w i| * |δ₃ i| ≤ (|b i| + (1 + γ') * (|β| * |v i| * (|v| ⬝ᵥ |b|))) * m.u :=
      mul_le_mul (h1.trans (by linarith)) (hδ₃ i) (abs_nonneg _) (by positivity)
    have hP0 : 0 ≤ |β| * |v i| * (|v| ⬝ᵥ |b|) := by positivity
    have h5 : (γ' * (1 + m.u) + m.u) * (|β| * |v i| * (|v| ⬝ᵥ |b|)) ≤
        γ * (|β| * |v i| * (|v| ⬝ᵥ |b|)) := mul_le_mul_of_nonneg_right hstep hP0
    nlinarith
  -- collect
  have hnorm := norm_toLp_le_of_abs_le_add hu0 (by positivity) hyerr
  refine hnorm.trans ?_
  have hCS := abs_dotProduct_abs_le v b
  have hvv : ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = v ⬝ᵥ v := (dotProduct_self_eq_norm_sq v).symm
  have hb0 : 0 ≤ ‖(toLp 2 b : EuclideanSpace ℝ ι)‖ := norm_nonneg _
  have hv0 : 0 ≤ ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ := norm_nonneg _
  have hβv : |β| * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 ≤ 2 := by rw [hvv]; exact hP
  have hug : m.u ≤ γ := (le_gamma_one hu0 hu1).trans (gamma_mono hu0 (by omega) hK)
  have h1 : γ * (|β| * (|v| ⬝ᵥ |b|)) * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ ≤
      γ * (|β| * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2) * ‖(toLp 2 b : EuclideanSpace ℝ ι)‖ := by
    have : |β| * (|v| ⬝ᵥ |b|) * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ ≤
        |β| * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 * ‖(toLp 2 b : EuclideanSpace ℝ ι)‖ := by
      have := mul_le_mul_of_nonneg_left hCS (abs_nonneg β)
      nlinarith [mul_le_mul_of_nonneg_right this hv0]
    nlinarith
  have h2 : γ * (|β| * ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2) * ‖(toLp 2 b : EuclideanSpace ℝ ι)‖
      ≤ γ * 2 * ‖(toLp 2 b : EuclideanSpace ℝ ι)‖ := by
    have := mul_le_mul_of_nonneg_left hβv hγ0
    exact mul_le_mul_of_nonneg_right this hb0
  nlinarith [mul_le_mul_of_nonneg_right hug hb0]

/-- **Lemma 19.2** of [higham2002accuracy]. Let $\iota$ have $n$ elements, let $k \in \mathbb{N}$
with $(3k + n + 3) u < 1$, and let $\beta \in \mathbb{R}$ and $v \in \mathbb{R}^\iota$ with
$|\beta| \, v^T v \le 2$. Let $\hat\beta$ and every $\hat v_i$ be relative perturbations of
order $k$ of $\beta$ and $v_i$. If $y$ is a computed application of $(\hat\beta, \hat v)$ to $b$
(`FloatingPoint.RoundsHouseholderApply`), then
$$\|y - (I - \beta v v^T) b\|_2 \le 3 \gamma_{3k+n+3} \|b\|_2.$$

The condition $|\beta| \, v^T v \le 2$ holds for a reflector, $\beta = 2 / (v^T v)$, and for the
degenerate data $(0, 0)$. With the order $k = 4n + 8$ of Lemma 19.1, the constant is
$3 \gamma_{13n+27}$. -/
theorem norm_sub_le_of_roundsHouseholderApply {m : RoundingModel ℝ} {k : ℕ}
    (hcard : ((3 * k + Fintype.card ι + 3 : ℕ) : ℝ) * m.u < 1) {β βhat : ℝ} {v vhat : ι → ℝ}
    (hβ : IsRelPert m.u k β βhat) (hv : ∀ i, IsRelPert m.u k (v i) (vhat i))
    (hP : |β| * (v ⬝ᵥ v) ≤ 2) {b y : ι → ℝ} (h : RoundsHouseholderApply m βhat vhat b y) :
    ‖(toLp 2 (y - (1 - β • vecMulVec v v) *ᵥ b) : EuclideanSpace ℝ ι)‖ ≤
      3 * gamma m.u (3 * k + Fintype.card ι + 3) * ‖(toLp 2 b : EuclideanSpace ℝ ι)‖ := by
  obtain ⟨s, t, w, hs, ht, hw, hy⟩ := h
  set n := Fintype.card ι with hn_def
  have hu0 := m.u_nonneg
  have hlt : ∀ j : ℕ, j ≤ 3 * k + n + 3 → ((j : ℕ) : ℝ) * m.u < 1 := fun j hj =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hu0).trans_lt hcard
  have hu1 : m.u < 1 := by simpa using hlt 1 (by omega)
  -- the rounding errors, one by one
  obtain ⟨dx, hdx, hseq⟩ := exists_roundsDot_eq_dotProduct_add hu1 (hlt n (by omega)) hs
  obtain ⟨δ₁, hδ₁, hteq⟩ := ht.exists_delta
  choose δ₂ hδ₂ hweq using fun i => (hw i).exists_delta
  -- the coefficients of `w i = ∑ j, c i j * b j` are relative perturbations of `β v i v j`
  have hβ' : IsRelPert m.u (k + 1) β (βhat * (1 + δ₁)) :=
    hβ.mul_one_add hu0 (hlt _ (by omega)) hδ₁
  have hvi' : ∀ i, IsRelPert m.u (k + 1) (v i) (vhat i * (1 + δ₂ i)) := fun i =>
    (hv i).mul_one_add hu0 (hlt _ (by omega)) (hδ₂ i)
  have hvj' : ∀ j, IsRelPert m.u (k + n) (v j) (vhat j + dx j) := fun j =>
    (hv j).trans hu0 (hlt _ (by omega))
      (isRelPert_of_abs_sub_le (gamma_nonneg hu0 (hlt n (by omega)))
        (by rw [add_sub_cancel_left]; exact hdx j))
  have hc : ∀ i j, IsRelPert m.u (3 * k + n + 2) (β * v i * v j)
      (βhat * (1 + δ₁) * (vhat i * (1 + δ₂ i)) * (vhat j + dx j)) := fun i j => by
    have h1 := hβ'.mul hu0 (k := k + 1) (j := k + 1) (hlt _ (by omega)) (hvi' i)
    have h2 := h1.mul hu0 (k := k + 1 + (k + 1)) (j := k + n) (hlt _ (by omega)) (hvj' j)
    rwa [show k + 1 + (k + 1) + (k + n) = 3 * k + n + 2 by ring] at h2
  have hwi : ∀ i, w i = ∑ j, βhat * (1 + δ₁) * (vhat i * (1 + δ₂ i)) * (vhat j + dx j) * b j := by
    intro i
    rw [hweq i, hteq, hseq, dotProduct]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply]
    ring
  have := norm_sub_le_of_forall_rounds_sub_sum (K := 3 * k + n + 2) (hlt _ (by omega)) hc hwi
    hy hP
  rwa [show 3 * k + n + 2 + 1 = 3 * k + n + 3 by ring] at this

/-- The **computed application of a reflector in the association of [golub2013matrix]**, §5.1.4,
$P A = A - (\beta v)(v^T A)$, in which the scaled vector $\beta v$ is formed once. For
$\beta \in \mathbb{R}$ and $v, b \in \mathbb{R}^\iota$, a vector $y$ is a computed value of
$b - (\beta v)(v^T b)$ if there are $\hat s$ and $\hat w$ with
$$\hat s = \mathrm{fl}(v^T b), \qquad \hat w_i = \mathrm{fl}(\beta v_i), \qquad y_i =
  \mathrm{fl}\bigl(b_i - \mathrm{fl}(\hat w_i \hat s)\bigr).$$
The inner product is a `FloatingPoint.RoundsDot`.

Compare `FloatingPoint.RoundsHouseholderApply`, which evaluates $b - v (\beta (v^T b))$. The row
application $A - (A v)(\beta v)^T$ is the same relation on each row. -/
def RoundsHouseholderApplyScaled (m : RoundingModel ℝ) (β : ℝ) (v b y : ι → ℝ) : Prop :=
  ∃ (s : ℝ) (w : ι → ℝ), RoundsDot m v b s ∧ (∀ i, m.Rounds (β * v i) (w i)) ∧
    ∀ i, ∃ t, m.Rounds (w i * s) t ∧ m.Rounds (b i - t) (y i)

omit [Fintype ι] [DecidableEq ι] in
/-- One direction of `FloatingPoint.roundsHouseholderApplyScaled_comp_equiv_iff`. -/
private theorem roundsHouseholderApplyScaled_of_comp_equiv {κ : Type*} {m : RoundingModel ℝ}
    (e : κ ≃ ι) {β : ℝ} {v b y : ι → ℝ}
    (h : RoundsHouseholderApplyScaled m β (v ∘ e) (b ∘ e) (y ∘ e)) :
    RoundsHouseholderApplyScaled m β v b y := by
  obtain ⟨s, w, hdot, hw, hy⟩ := h
  refine ⟨s, w ∘ e.symm, (roundsDot_comp_equiv_iff e).1 hdot, fun i => ?_, fun i => ?_⟩
  · simpa using hw (e.symm i)
  · simpa using hy (e.symm i)

omit [Fintype ι] [DecidableEq ι] in
/-- Let $e \colon \kappa \to \iota$ be a bijection. Then $y \circ e$ is a computed scaled
application of $(\beta, v \circ e)$ to $b \circ e$ if and only if $y$ is a computed scaled
application of $(\beta, v)$ to $b$. The order of summation of the inner product is carried along
$e$ (`FloatingPoint.roundsDot_comp_equiv_iff`). -/
theorem roundsHouseholderApplyScaled_comp_equiv_iff {κ : Type*} {m : RoundingModel ℝ}
    (e : κ ≃ ι) {β : ℝ} {v b y : ι → ℝ} :
    RoundsHouseholderApplyScaled m β (v ∘ e) (b ∘ e) (y ∘ e) ↔
      RoundsHouseholderApplyScaled m β v b y := by
  refine ⟨roundsHouseholderApplyScaled_of_comp_equiv e, fun h => ?_⟩
  refine roundsHouseholderApplyScaled_of_comp_equiv e.symm ?_
  simpa [Function.comp_assoc] using h

/-- **Lemma 19.2 of [higham2002accuracy] for the association** $b - (\beta v)(v^T b)$ of
[golub2013matrix]. Let $\iota$ have $n$ elements, let $k \in \mathbb{N}$ with
$(3k + n + 3) u < 1$, and let $\beta \in \mathbb{R}$ and $v \in \mathbb{R}^\iota$ with
$|\beta| \, v^T v \le 2$. Let $\hat\beta$ and every $\hat v_i$ be relative perturbations of
order $k$ of $\beta$ and $v_i$. If $y$ is a computed scaled application of $(\hat\beta, \hat v)$
to $b$ (`FloatingPoint.RoundsHouseholderApplyScaled`), then
$$\|y - (I - \beta v v^T) b\|_2 \le 3 \gamma_{3k+n+3} \|b\|_2.$$

The constant is that of `FloatingPoint.norm_sub_le_of_roundsHouseholderApply`: both associations
give coefficients of the same order $3k + n + 2$ and use
`FloatingPoint.norm_sub_le_of_forall_rounds_sub_sum`. -/
theorem norm_sub_le_of_roundsHouseholderApplyScaled {m : RoundingModel ℝ} {k : ℕ}
    (hcard : ((3 * k + Fintype.card ι + 3 : ℕ) : ℝ) * m.u < 1) {β βhat : ℝ} {v vhat : ι → ℝ}
    (hβ : IsRelPert m.u k β βhat) (hv : ∀ i, IsRelPert m.u k (v i) (vhat i))
    (hP : |β| * (v ⬝ᵥ v) ≤ 2) {b y : ι → ℝ} (h : RoundsHouseholderApplyScaled m βhat vhat b y) :
    ‖(toLp 2 (y - (1 - β • vecMulVec v v) *ᵥ b) : EuclideanSpace ℝ ι)‖ ≤
      3 * gamma m.u (3 * k + Fintype.card ι + 3) * ‖(toLp 2 b : EuclideanSpace ℝ ι)‖ := by
  obtain ⟨s, w, hs, hw, ht⟩ := h
  choose t ht hy using ht
  set n := Fintype.card ι with hn_def
  have hu0 := m.u_nonneg
  have hlt : ∀ j : ℕ, j ≤ 3 * k + n + 3 → ((j : ℕ) : ℝ) * m.u < 1 := fun j hj =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hu0).trans_lt hcard
  have hu1 : m.u < 1 := by simpa using hlt 1 (by omega)
  obtain ⟨dx, hdx, hseq⟩ := exists_roundsDot_eq_dotProduct_add hu1 (hlt n (by omega)) hs
  choose δ₂ hδ₂ hweq using fun i => (hw i).exists_delta
  choose δ₁ hδ₁ hteq using fun i => (ht i).exists_delta
  have hvj' : ∀ j, IsRelPert m.u (k + n) (v j) (vhat j + dx j) := fun j =>
    (hv j).trans hu0 (hlt _ (by omega))
      (isRelPert_of_abs_sub_le (gamma_nonneg hu0 (hlt n (by omega)))
        (by rw [add_sub_cancel_left]; exact hdx j))
  have hc : ∀ i j, IsRelPert m.u (3 * k + n + 2) (β * v i * v j)
      (βhat * vhat i * (1 + δ₂ i) * (1 + δ₁ i) * (vhat j + dx j)) := fun i j => by
    have h1 := hβ.mul hu0 (k := k) (j := k) (hlt _ (by omega)) (hv i)
    have h2 := h1.mul_one_add hu0 (hlt (k + k + 1) (by omega)) (hδ₂ i)
    have h3 := h2.mul_one_add hu0 (hlt (k + k + 1 + 1) (by omega)) (hδ₁ i)
    have h4 := h3.mul hu0 (k := k + k + 1 + 1) (j := k + n) (hlt _ (by omega)) (hvj' j)
    rwa [show k + k + 1 + 1 + (k + n) = 3 * k + n + 2 by ring] at h4
  have hti : ∀ i, t i = ∑ j, βhat * vhat i * (1 + δ₂ i) * (1 + δ₁ i) * (vhat j + dx j) * b j := by
    intro i
    rw [hteq i, hweq i, hseq, dotProduct]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply]
    ring
  have := norm_sub_le_of_forall_rounds_sub_sum (K := 3 * k + n + 2) (hlt _ (by omega)) hc hti
    hy hP
  rwa [show 3 * k + n + 2 + 1 = 3 * k + n + 3 by ring] at this


/-! ### Orthogonal transformations of vectors -/

/-- An orthogonal matrix $Q$ preserves the Euclidean norm: $\|Qx\|_2 = \|x\|_2$. -/
theorem norm_toLp_mulVec_of_mem_orthogonalGroup {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (x : ι → ℝ) :
    ‖(toLp 2 (Q *ᵥ x) : EuclideanSpace ℝ ι)‖ = ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ :=
  norm_toLp_mulVec_of_mem_unitaryGroup hQ x

/-- For an orthogonal matrix $Q$, $Q (Q^T x) = x$. -/
theorem mulVec_transpose_mulVec_of_mem_orthogonalGroup {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (x : ι → ℝ) : Q *ᵥ (Qᵀ *ᵥ x) = x := by
  rw [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).1 hQ, one_mulVec]

/-! ### Lemma 19.3 of [higham2002accuracy]: accumulation -/

/-- **One step of Lemma 19.3** of [higham2002accuracy]. Let $P$ and $Q$ be orthogonal, let
$\varepsilon \ge 0$, and let $y = Q (x + \Delta x)$ with $\|\Delta x\|_2 \le ((1 +
\varepsilon)^k - 1) \|x\|_2$. If $\|y' - P y\|_2 \le \varepsilon \|y\|_2$, then there is
$\Delta x'$ with
$$y' = (P Q)(x + \Delta x'), \qquad \|\Delta x'\|_2 \le ((1 + \varepsilon)^{k+1} - 1) \|x\|_2.$$

This is the invariant step of every loop of nearly exact orthogonal transformations, for example
with `SetM.forall_mem_run_foldlM_finRange`. -/
theorem exists_eq_mulVec_add_of_step {P Q : Matrix ι ι ℝ} (hP : P ∈ Matrix.orthogonalGroup ι ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) {x dx y y' : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hy : y = Q *ᵥ (x + dx))
    (hdx : ‖(toLp 2 dx : EuclideanSpace ℝ ι)‖ ≤
      ((1 + ε) ^ k - 1) * ‖(toLp 2 x : EuclideanSpace ℝ ι)‖)
    (hy' : ‖(toLp 2 (y' - P *ᵥ y) : EuclideanSpace ℝ ι)‖ ≤
      ε * ‖(toLp 2 y : EuclideanSpace ℝ ι)‖) :
    ∃ dx' : ι → ℝ, y' = (P * Q) *ᵥ (x + dx') ∧
      ‖(toLp 2 dx' : EuclideanSpace ℝ ι)‖ ≤
        ((1 + ε) ^ (k + 1) - 1) * ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  have hPQ : P * Q ∈ Matrix.orthogonalGroup ι ℝ := mul_mem hP hQ
  set e := y' - P *ᵥ y with he
  refine ⟨dx + (P * Q)ᵀ *ᵥ e, ?_, ?_⟩
  · calc y' = P *ᵥ y + e := by rw [he]; abel
      _ = (P * Q) *ᵥ (x + dx) + (P * Q) *ᵥ ((P * Q)ᵀ *ᵥ e) := by
        rw [mulVec_transpose_mulVec_of_mem_orthogonalGroup hPQ, hy, mulVec_mulVec]
      _ = (P * Q) *ᵥ (x + (dx + (P * Q)ᵀ *ᵥ e)) := by rw [← mulVec_add, add_assoc]
  · have h1 : ‖(toLp 2 ((P * Q)ᵀ *ᵥ e) : EuclideanSpace ℝ ι)‖ ≤
        ε * ‖(toLp 2 y : EuclideanSpace ℝ ι)‖ := by
      rw [norm_toLp_mulVec_of_mem_orthogonalGroup (transpose_mem_unitaryGroup_iff.2 hPQ)]
      exact hy'
    have h2 : ‖(toLp 2 y : EuclideanSpace ℝ ι)‖ ≤
        (1 + ε) ^ k * ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ := by
      rw [hy, norm_toLp_mulVec_of_mem_orthogonalGroup hQ, WithLp.toLp_add]
      refine (norm_add_le _ _).trans ?_
      linarith
    rw [WithLp.toLp_add]
    refine (norm_add_le _ _).trans ?_
    have h3 : ε * ‖(toLp 2 y : EuclideanSpace ℝ ι)‖ ≤
        ε * ((1 + ε) ^ k * ‖(toLp 2 x : EuclideanSpace ℝ ι)‖) :=
      mul_le_mul_of_nonneg_left h2 hε
    have h4 : ((1 + ε) ^ (k + 1) - 1) = ((1 + ε) ^ k - 1) + ε * (1 + ε) ^ k := by ring
    rw [h4]
    nlinarith

/-- **Lemma 19.3** of [higham2002accuracy], vector form: a sequence of nearly exact orthogonal
transformations of a vector is an exact one of a nearby vector. Let $P_0, P_1, \dots$ be
orthogonal, let $\varepsilon \ge 0$, and let $x_0, x_1, \dots \in \mathbb{R}^\iota$ satisfy
$\|x_{k+1} - P_k x_k\|_2 \le \varepsilon \|x_k\|_2$ for every $k < r$. Then there is $\Delta x$
with
$$x_r = P_{r-1} \cdots P_0 (x_0 + \Delta x), \qquad \|\Delta x\|_2 \le ((1 + \varepsilon)^r - 1)
  \|x_0\|_2.$$

The product $P_{r-1} \cdots P_0$ is `prodRev P r`. -/
theorem exists_eq_prodRev_mulVec_add {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ k, P k ∈ Matrix.orthogonalGroup ι ℝ) {x : ℕ → ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ)
    (hx : ∀ k, k < r → ‖(toLp 2 (x (k + 1) - P k *ᵥ x k) : EuclideanSpace ℝ ι)‖ ≤
      ε * ‖(toLp 2 (x k) : EuclideanSpace ℝ ι)‖) :
    ∃ dx : ι → ℝ, x r = prodRev P r *ᵥ (x 0 + dx) ∧
      ‖(toLp 2 dx : EuclideanSpace ℝ ι)‖ ≤
        ((1 + ε) ^ r - 1) * ‖(toLp 2 (x 0) : EuclideanSpace ℝ ι)‖ := by
  induction r with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨dx, hxr, hdx⟩ := ih fun k hk => hx k (by omega)
    obtain ⟨dx', h1, h2⟩ := exists_eq_mulVec_add_of_step (hP r)
      (prodRev_mem_orthogonalGroup (r := r) fun k _ => hP k)
      hε hxr hdx (hx r (Nat.lt_succ_self r))
    exact ⟨dx', by rw [prodRev_succ]; exact h1, h2⟩

/-- **Lemma 19.3** of [higham2002accuracy], vector form, with the transformation of each step
chosen. Let $\varepsilon \ge 0$, and let $x_0, x_1, \dots \in \mathbb{R}^\iota$. If for every
step $k < r$ there is an orthogonal $P$ with $\|x_{k+1} - P x_k\|_2 \le \varepsilon \|x_k\|_2$,
then there are an orthogonal $Q$ and a $\Delta x$ with
$$x_r = Q (x_0 + \Delta x), \qquad \|\Delta x\|_2 \le ((1 + \varepsilon)^r - 1) \|x_0\|_2.$$
-/
theorem exists_eq_mulVec_add_of_forall_step {x : ℕ → ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ)
    (h : ∀ k, k < r → ∃ P ∈ Matrix.orthogonalGroup ι ℝ,
      ‖(toLp 2 (x (k + 1) - P *ᵥ x k) : EuclideanSpace ℝ ι)‖ ≤
        ε * ‖(toLp 2 (x k) : EuclideanSpace ℝ ι)‖) :
    ∃ Q ∈ Matrix.orthogonalGroup ι ℝ, ∃ dx : ι → ℝ, x r = Q *ᵥ (x 0 + dx) ∧
      ‖(toLp 2 dx : EuclideanSpace ℝ ι)‖ ≤
        ((1 + ε) ^ r - 1) * ‖(toLp 2 (x 0) : EuclideanSpace ℝ ι)‖ := by
  have h' : ∀ k, ∃ P ∈ Matrix.orthogonalGroup ι ℝ, (k < r →
      ‖(toLp 2 (x (k + 1) - P *ᵥ x k) : EuclideanSpace ℝ ι)‖ ≤
        ε * ‖(toLp 2 (x k) : EuclideanSpace ℝ ι)‖) := fun k => by
    by_cases hk : k < r
    · obtain ⟨P, hP, hb⟩ := h k hk
      exact ⟨P, hP, fun _ => hb⟩
    · exact ⟨1, one_mem _, fun h => absurd h hk⟩
  choose P hP hb using h'
  obtain ⟨dx, hdx, hdxn⟩ := exists_eq_prodRev_mulVec_add hP hε r hb
  exact ⟨prodRev P r, prodRev_mem_orthogonalGroup (r := r) fun k _ => hP k, dx, hdx, hdxn⟩

/-- **Lemma 19.3** of [higham2002accuracy], vector form, with the constant $\gamma_r(\varepsilon) =
r \varepsilon / (1 - r \varepsilon)$. Under the hypotheses of
`FloatingPoint.exists_eq_prodRev_mulVec_add` and $r \varepsilon < 1$, there is $\Delta x$ with
$$x_r = P_{r-1} \cdots P_0 (x_0 + \Delta x), \qquad \|\Delta x\|_2 \le \frac{r \varepsilon}{1 -
  r \varepsilon} \|x_0\|_2.$$
-/
theorem exists_eq_prodRev_mulVec_add_gamma {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ k, P k ∈ Matrix.orthogonalGroup ι ℝ) {x : ℕ → ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {r : ℕ}
    (hx : ∀ k, k < r → ‖(toLp 2 (x (k + 1) - P k *ᵥ x k) : EuclideanSpace ℝ ι)‖ ≤
      ε * ‖(toLp 2 (x k) : EuclideanSpace ℝ ι)‖) (hr : (r : ℝ) * ε < 1) :
    ∃ dx : ι → ℝ, x r = prodRev P r *ᵥ (x 0 + dx) ∧
      ‖(toLp 2 dx : EuclideanSpace ℝ ι)‖ ≤ gamma ε r * ‖(toLp 2 (x 0) : EuclideanSpace ℝ ι)‖ := by
  obtain ⟨dx, h1, h2⟩ := exists_eq_prodRev_mulVec_add hP hε r hx
  exact ⟨dx, h1, h2.trans (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gamma hε hr)
    (norm_nonneg _))⟩

section Matrix

open scoped Matrix.Norms.Frobenius

variable {κ : Type*}

/-- **Lemma 19.3** of [higham2002accuracy], matrix form, columnwise. Let $P_0, P_1, \dots$ be
orthogonal, let $\varepsilon \ge 0$, and let $A_0, A_1, \dots \in \mathbb{R}^{\iota \times
\kappa}$. If every column $j$ satisfies $\|(A_{k+1} - P_k A_k)_{:, j}\|_2 \le \varepsilon
\|(A_k)_{:, j}\|_2$ for every $k < r$, then there is $\Delta A$ with
$$A_r = P_{r-1} \cdots P_0 (A_0 + \Delta A), \qquad \|\Delta A_{:, j}\|_2 \le ((1 +
  \varepsilon)^r - 1) \|(A_0)_{:, j}\|_2 \text{ for every column } j.$$
-/
theorem exists_eq_prodRev_mul_add {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ k, P k ∈ Matrix.orthogonalGroup ι ℝ) {A : ℕ → Matrix ι κ ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (r : ℕ) (hA : ∀ k, k < r → ∀ j,
      ‖(toLp 2 ((A (k + 1) - P k * A k).col j) : EuclideanSpace ℝ ι)‖ ≤
        ε * ‖(toLp 2 ((A k).col j) : EuclideanSpace ℝ ι)‖) :
    ∃ ΔA : Matrix ι κ ℝ, A r = prodRev P r * (A 0 + ΔA) ∧
      ∀ j, ‖(toLp 2 (ΔA.col j) : EuclideanSpace ℝ ι)‖ ≤
        ((1 + ε) ^ r - 1) * ‖(toLp 2 ((A 0).col j) : EuclideanSpace ℝ ι)‖ := by
  have hcol : ∀ j, ∃ dx : ι → ℝ, (A r).col j = prodRev P r *ᵥ ((A 0).col j + dx) ∧
      ‖(toLp 2 dx : EuclideanSpace ℝ ι)‖ ≤
        ((1 + ε) ^ r - 1) * ‖(toLp 2 ((A 0).col j) : EuclideanSpace ℝ ι)‖ := fun j =>
    exists_eq_prodRev_mulVec_add hP hε (x := fun k => (A k).col j) r fun k hk => by
      have := hA k hk j
      rwa [show (A (k + 1) - P k * A k).col j = (A (k + 1)).col j - P k *ᵥ (A k).col j from by
        ext i; simp [col_apply, Matrix.mul_apply, mulVec, dotProduct]] at this
  choose dx hdx hdxn using hcol
  refine ⟨Matrix.of fun i j => dx j i, ?_, fun j => hdxn j⟩
  ext i j
  have := congrFun (hdx j) i
  rw [col_apply] at this
  rw [this, Matrix.mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [col_apply]

/-- **One step of Lemma 19.3** of [higham2002accuracy], columnwise. Let $P$ and $Q$ be orthogonal,
let $\varepsilon \ge 0$, and let $B = Q (A + E)$ with $\|E_{:, j}\|_2 \le ((1 +
\varepsilon)^k - 1) \|A_{:, j}\|_2$ for every column $j$. If every column satisfies $\|(B' - P
B)_{:, j}\|_2 \le \varepsilon \|B_{:, j}\|_2$, then there is $E'$ with
$$B' = (P Q)(A + E'), \qquad \|E'_{:, j}\|_2 \le ((1 + \varepsilon)^{k+1} - 1) \|A_{:, j}\|_2
  \text{ for every column } j.$$
This is the invariant step of a loop of nearly exact orthogonal transformations of a matrix. -/
theorem exists_eq_mul_add_of_step {P Q : Matrix ι ι ℝ} (hP : P ∈ Matrix.orthogonalGroup ι ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) {A E B B' : Matrix ι κ ℝ} {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hB : B = Q * (A + E))
    (hE : ∀ j, ‖(toLp 2 (E.col j) : EuclideanSpace ℝ ι)‖ ≤
      ((1 + ε) ^ k - 1) * ‖(toLp 2 (A.col j) : EuclideanSpace ℝ ι)‖)
    (hB' : ∀ j, ‖(toLp 2 ((B' - P * B).col j) : EuclideanSpace ℝ ι)‖ ≤
      ε * ‖(toLp 2 (B.col j) : EuclideanSpace ℝ ι)‖) :
    ∃ E' : Matrix ι κ ℝ, B' = (P * Q) * (A + E') ∧
      ∀ j, ‖(toLp 2 (E'.col j) : EuclideanSpace ℝ ι)‖ ≤
        ((1 + ε) ^ (k + 1) - 1) * ‖(toLp 2 (A.col j) : EuclideanSpace ℝ ι)‖ := by
  have hcol : ∀ j, ∃ dx : ι → ℝ, B'.col j = (P * Q) *ᵥ (A.col j + dx) ∧
      ‖(toLp 2 dx : EuclideanSpace ℝ ι)‖ ≤
        ((1 + ε) ^ (k + 1) - 1) * ‖(toLp 2 (A.col j) : EuclideanSpace ℝ ι)‖ := fun j =>
    exists_eq_mulVec_add_of_step hP hQ hε (y := B.col j)
      (by rw [hB]; ext i; simp [col_apply, Matrix.mul_apply, mulVec, dotProduct]) (hE j) (by
        have := hB' j
        rwa [show (B' - P * B).col j = B'.col j - P *ᵥ B.col j from by
          ext i; simp [col_apply, Matrix.mul_apply, mulVec, dotProduct]] at this)
  choose dx hdx hdxn using hcol
  refine ⟨Matrix.of fun i j => dx j i, ?_, fun j => hdxn j⟩
  ext i j
  have := congrFun (hdx j) i
  rw [col_apply] at this
  rw [this, Matrix.mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [col_apply]

/-- **Lemma 19.3** of [higham2002accuracy], columnwise, with the transformation of each step chosen.
Let $\varepsilon \ge 0$ and $A_0, A_1, \dots \in \mathbb{R}^{\iota \times \kappa}$. If for every
step $k < r$ there is an orthogonal $P$ with $\|(A_{k+1} - P A_k)_{:, j}\|_2 \le \varepsilon
\|(A_k)_{:, j}\|_2$ for every column $j$, then there are an orthogonal $Q$ and a $\Delta A$ with
$$A_r = Q (A_0 + \Delta A), \qquad \|\Delta A_{:, j}\|_2 \le ((1 + \varepsilon)^r - 1)
  \|(A_0)_{:, j}\|_2 \text{ for every column } j.$$
This is the one-sided companion of
`FloatingPoint.exists_eq_transpose_mul_add_mul_of_forall_step`. -/
theorem exists_eq_mul_add_of_forall_step {A : ℕ → Matrix ι κ ℝ} {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ)
    (h : ∀ k, k < r → ∃ P ∈ Matrix.orthogonalGroup ι ℝ, ∀ j,
      ‖(toLp 2 ((A (k + 1) - P * A k).col j) : EuclideanSpace ℝ ι)‖ ≤
        ε * ‖(toLp 2 ((A k).col j) : EuclideanSpace ℝ ι)‖) :
    ∃ Q ∈ Matrix.orthogonalGroup ι ℝ, ∃ ΔA : Matrix ι κ ℝ, A r = Q * (A 0 + ΔA) ∧
      ∀ j, ‖(toLp 2 (ΔA.col j) : EuclideanSpace ℝ ι)‖ ≤
        ((1 + ε) ^ r - 1) * ‖(toLp 2 ((A 0).col j) : EuclideanSpace ℝ ι)‖ := by
  have h' : ∀ k, ∃ P ∈ Matrix.orthogonalGroup ι ℝ, (k < r → ∀ j,
      ‖(toLp 2 ((A (k + 1) - P * A k).col j) : EuclideanSpace ℝ ι)‖ ≤
        ε * ‖(toLp 2 ((A k).col j) : EuclideanSpace ℝ ι)‖) := fun k => by
    by_cases hk : k < r
    · obtain ⟨P, hP, hb⟩ := h k hk
      exact ⟨P, hP, fun _ => hb⟩
    · exact ⟨1, one_mem _, fun h => absurd h hk⟩
  choose P hP hb using h'
  obtain ⟨ΔA, hΔ, hΔn⟩ := exists_eq_prodRev_mul_add hP hε r hb
  exact ⟨prodRev P r, prodRev_mem_orthogonalGroup (r := r) fun k _ => hP k, ΔA, hΔ, hΔn⟩


/-- Orthogonal equivalence preserves the Frobenius norm: $\|U A V\|_F = \|A\|_F$ for orthogonal $U$
and $V$. -/
theorem frobenius_norm_orthogonal_mul_mul_orthogonal [Fintype κ] [DecidableEq κ]
    {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : U ∈ Matrix.orthogonalGroup ι ℝ) (A : Matrix ι κ ℝ)
    (hV : V ∈ Matrix.orthogonalGroup κ ℝ) : ‖U * A * V‖ = ‖A‖ :=
  frobenius_norm_unitary_mul_mul_unitary hU A hV

/-- For an orthogonal matrix $Q$, $Q (Q^T A) = A$. -/
theorem mul_transpose_mul_of_mem_orthogonalGroup {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (A : Matrix ι κ ℝ) : Q * (Qᵀ * A) = A := by
  rw [← Matrix.mul_assoc, (mem_orthogonalGroup_iff _ _).1 hQ, Matrix.one_mul]

/-- For an orthogonal matrix $Q$, $(A Q^T) Q = A$. -/
theorem mul_transpose_mul_of_mem_orthogonalGroup' {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (A : Matrix κ ι ℝ) : A * Qᵀ * Q = A := by
  rw [Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).1 hQ, Matrix.mul_one]

variable [Fintype κ] [DecidableEq κ]

/-- **Two-sided accumulation for rectangular matrices**, the two-sided analogue of Lemma 19.3 of
[higham2002accuracy] (§19.10), in the Frobenius norm. Let $L_0, L_1, \dots \in \mathbb{R}^{\iota
\times \iota}$ and $R_0, R_1, \dots \in \mathbb{R}^{\kappa \times \kappa}$ be orthogonal, let
$\varepsilon \ge 0$, and let $A_0, A_1, \dots \in \mathbb{R}^{\iota \times \kappa}$ satisfy
$\|A_{k+1} - L_k A_k R_k\|_F \le \varepsilon \|A_k\|_F$ for every $k < r$. Then there is $E$
with
$$A_r = (L_{r-1} \cdots L_0)(A_0 + E)(R_0 \cdots R_{r-1}), \qquad \|E\|_F \le ((1 +
  \varepsilon)^r - 1) \|A_0\|_F.$$
(5.1.11) of [golub2013matrix] is an instance.

The products are `prodRev L r` and `prodFwd R r`. -/
theorem exists_eq_prodRev_mul_add_mul_prodFwd_rect {L : ℕ → Matrix ι ι ℝ}
    {R : ℕ → Matrix κ κ ℝ} (hL : ∀ k, L k ∈ Matrix.orthogonalGroup ι ℝ)
    (hR : ∀ k, R k ∈ Matrix.orthogonalGroup κ ℝ) {A : ℕ → Matrix ι κ ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (r : ℕ) (hA : ∀ k, k < r → ‖A (k + 1) - L k * A k * R k‖ ≤ ε * ‖A k‖) :
    ∃ E : Matrix ι κ ℝ, A r = prodRev L r * (A 0 + E) * prodFwd R r ∧
      ‖E‖ ≤ ((1 + ε) ^ r - 1) * ‖A 0‖ := by
  induction r with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨E, hAr, hE⟩ := ih fun k hk => hA k (by omega)
    have hLr := prodRev_mem_orthogonalGroup (r := r + 1) fun k _ => hL k
    have hRr := prodFwd_mem_orthogonalGroup (r := r + 1) fun k _ => hR k
    set F := A (r + 1) - L r * A r * R r with hF
    refine ⟨E + (prodRev L (r + 1))ᵀ * F * (prodFwd R (r + 1))ᵀ, ?_, ?_⟩
    · have hFeq : prodRev L (r + 1) * ((prodRev L (r + 1))ᵀ * F * (prodFwd R (r + 1))ᵀ) *
          prodFwd R (r + 1) = F := by
        simp only [Matrix.mul_assoc]
        rw [(mem_orthogonalGroup_iff' _ _).1 hRr, Matrix.mul_one,
          mul_transpose_mul_of_mem_orthogonalGroup hLr]
      calc A (r + 1) = L r * A r * R r + F := by rw [hF]; abel
        _ = L r * (prodRev L r * (A 0 + E) * prodFwd R r) * R r + F := by rw [hAr]
        _ = prodRev L (r + 1) * (A 0 + E) * prodFwd R (r + 1) +
            prodRev L (r + 1) * ((prodRev L (r + 1))ᵀ * F * (prodFwd R (r + 1))ᵀ) *
              prodFwd R (r + 1) := by
          rw [hFeq, prodRev_succ, prodFwd_succ]
          simp only [Matrix.mul_assoc]
        _ = _ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
          abel
    · have h1 : ‖(prodRev L (r + 1))ᵀ * F * (prodFwd R (r + 1))ᵀ‖ ≤ ε * ‖A r‖ := by
        rw [frobenius_norm_orthogonal_mul_mul_orthogonal (transpose_mem_unitaryGroup_iff.2 hLr) _
          (transpose_mem_unitaryGroup_iff.2 hRr)]
        exact hA r (Nat.lt_succ_self r)
      have h2 : ‖A r‖ ≤ (1 + ε) ^ r * ‖A 0‖ := by
        rw [hAr, frobenius_norm_orthogonal_mul_mul_orthogonal
          (prodRev_mem_orthogonalGroup (r := r) fun k _ => hL k)
          _ (prodFwd_mem_orthogonalGroup (r := r) fun k _ => hR k)]
        refine (norm_add_le _ _).trans ?_
        linarith
      refine (norm_add_le _ _).trans ?_
      have h3 : ε * ‖A r‖ ≤ ε * ((1 + ε) ^ r * ‖A 0‖) := mul_le_mul_of_nonneg_left h2 hε
      have h4 : ((1 + ε) ^ (r + 1) - 1) = ((1 + ε) ^ r - 1) + ε * (1 + ε) ^ r := by ring
      rw [h4]
      nlinarith

/-- **Two-sided accumulation** for square matrices, the two-sided analogue of Lemma 19.3 of
[higham2002accuracy] (§19.10), in the Frobenius norm. Let $L_k$ and $R_k$ be orthogonal, let
$\varepsilon \ge 0$, and let $\|A_{k+1} - L_k A_k R_k\|_F \le \varepsilon \|A_k\|_F$ for every
$k < r$. Then there is $E$ with
$$A_r = (L_{r-1} \cdots L_0)(A_0 + E)(R_0 \cdots R_{r-1}), \qquad \|E\|_F \le ((1 +
  \varepsilon)^r - 1) \|A_0\|_F.$$
This is the square case of `FloatingPoint.exists_eq_prodRev_mul_add_mul_prodFwd_rect`. -/
theorem exists_eq_prodRev_mul_add_mul_prodFwd {L R : ℕ → Matrix ι ι ℝ}
    (hL : ∀ k, L k ∈ Matrix.orthogonalGroup ι ℝ) (hR : ∀ k, R k ∈ Matrix.orthogonalGroup ι ℝ)
    {A : ℕ → Matrix ι ι ℝ} {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ)
    (hA : ∀ k, k < r → ‖A (k + 1) - L k * A k * R k‖ ≤ ε * ‖A k‖) :
    ∃ E : Matrix ι ι ℝ, A r = prodRev L r * (A 0 + E) * prodFwd R r ∧
      ‖E‖ ≤ ((1 + ε) ^ r - 1) * ‖A 0‖ :=
  exists_eq_prodRev_mul_add_mul_prodFwd_rect hL hR hε r hA

/-- **Two-sided accumulation by symmetric orthogonal transformations**, such as reflectors. Let
every $P_k$ be orthogonal and symmetric, let $\varepsilon \ge 0$, and let $\|A_{k+1} - P_k A_k
P_k\|_F \le \varepsilon \|A_k\|_F$ for every $k < r$. Then there is $E$ with
$$A_r = Q^T (A_0 + E) Q, \qquad \|E\|_F \le ((1 + \varepsilon)^r - 1) \|A_0\|_F,$$
where $Q = P_0 \cdots P_{r-1}$ is orthogonal. -/
theorem exists_eq_transpose_mul_add_mul_prodFwd {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ k, P k ∈ Matrix.orthogonalGroup ι ℝ) (hPs : ∀ k, (P k)ᵀ = P k)
    {A : ℕ → Matrix ι ι ℝ} {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ)
    (hA : ∀ k, k < r → ‖A (k + 1) - P k * A k * P k‖ ≤ ε * ‖A k‖) :
    ∃ E : Matrix ι ι ℝ, A r = (prodFwd P r)ᵀ * (A 0 + E) * prodFwd P r ∧
      ‖E‖ ≤ ((1 + ε) ^ r - 1) * ‖A 0‖ := by
  obtain ⟨E, h1, h2⟩ := exists_eq_prodRev_mul_add_mul_prodFwd hP hP hε r hA
  refine ⟨E, ?_, h2⟩
  rw [h1, transpose_prodFwd]
  congr 2
  exact congrArg (fun Q => prodRev Q r) (funext hPs).symm

/-- **Two-sided accumulation with the transformation of each step chosen** (Lemma 19.3 of
[higham2002accuracy], two-sided, §19.10). Let $\varepsilon \ge 0$ and $A_0, A_1, \dots \in
\mathbb{R}^{\iota \times \iota}$. If for every step $k < r$ there is a symmetric orthogonal $P$
with $\|A_{k+1} - P A_k P\|_F \le \varepsilon \|A_k\|_F$, then there are an orthogonal $Q$ and
an $E$ with
$$A_r = Q^T (A_0 + E) Q, \qquad \|E\|_F \le ((1 + \varepsilon)^r - 1) \|A_0\|_F.$$

Every Householder reduction ends with this lemma, once its step bound is proved. -/
theorem exists_eq_transpose_mul_add_mul_of_forall_step {A : ℕ → Matrix ι ι ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (r : ℕ)
    (h : ∀ k, k < r → ∃ P ∈ Matrix.orthogonalGroup ι ℝ, Pᵀ = P ∧
      ‖A (k + 1) - P * A k * P‖ ≤ ε * ‖A k‖) :
    ∃ Q ∈ Matrix.orthogonalGroup ι ℝ, ∃ E : Matrix ι ι ℝ,
      A r = Qᵀ * (A 0 + E) * Q ∧ ‖E‖ ≤ ((1 + ε) ^ r - 1) * ‖A 0‖ := by
  have h' : ∀ k, ∃ P ∈ Matrix.orthogonalGroup ι ℝ, Pᵀ = P ∧
      (k < r → ‖A (k + 1) - P * A k * P‖ ≤ ε * ‖A k‖) := fun k => by
    by_cases hk : k < r
    · obtain ⟨P, hP, hPs, hb⟩ := h k hk
      exact ⟨P, hP, hPs, fun _ => hb⟩
    · exact ⟨1, one_mem _, by simp, fun h => absurd h hk⟩
  choose P hP hPs hb using h'
  obtain ⟨E, hE, hEn⟩ := exists_eq_transpose_mul_add_mul_prodFwd hP hPs hε r hb
  exact ⟨prodFwd P r, prodFwd_mem_orthogonalGroup (r := r) fun k _ => hP k, E, hE, hEn⟩

/-- **A two-sided step from its two sweeps.** Let $P$ be orthogonal and $\varepsilon \ge 0$. If
every column satisfies $\|(C - P A)_{:, j}\|_2 \le \varepsilon \|A_{:, j}\|_2$ and every row
satisfies $\|(B - C P)_{i, :}\|_2 \le \varepsilon \|C_{i, :}\|_2$, then
$$\|B - P A P\|_F \le ((1 + \varepsilon)^2 - 1) \|A\|_F.$$

This combines the two sweeps of every two-sided reduction that applies its transformations first
to the columns and then to the rows. -/
theorem frobenius_norm_sub_mul_mul_le_of_col_of_row {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.orthogonalGroup ι ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) {A B C : Matrix ι ι ℝ}
    (hcol : ∀ j, ‖(toLp 2 ((C - P * A).col j) : EuclideanSpace ℝ ι)‖ ≤
      ε * ‖(toLp 2 (A.col j) : EuclideanSpace ℝ ι)‖)
    (hrow : ∀ i, ‖(toLp 2 ((B - C * P).row i) : EuclideanSpace ℝ ι)‖ ≤
      ε * ‖(toLp 2 (C.row i) : EuclideanSpace ℝ ι)‖) :
    ‖B - P * A * P‖ ≤ ((1 + ε) ^ 2 - 1) * ‖A‖ := by
  have hCPA : ‖C - P * A‖ ≤ ε * ‖A‖ := frobenius_norm_le_of_forall_col_le hε0 hcol
  have hBCP : ‖B - C * P‖ ≤ ε * ‖C‖ := frobenius_norm_le_of_forall_row_le hε0 hrow
  have hPA : ‖P * A‖ = ‖A‖ := by
    simpa using frobenius_norm_orthogonal_mul_mul_orthogonal hP A (one_mem _)
  have hC : ‖C‖ ≤ (1 + ε) * ‖A‖ := by
    calc ‖C‖ = ‖P * A + (C - P * A)‖ := by congr 1; abel
      _ ≤ ‖P * A‖ + ‖C - P * A‖ := norm_add_le _ _
      _ ≤ ‖A‖ + ε * ‖A‖ := by rw [hPA]; linarith
      _ = (1 + ε) * ‖A‖ := by ring
  have hsplit : B - P * A * P = (B - C * P) + (C - P * A) * P := by
    rw [Matrix.sub_mul]
    abel
  have h2 : ‖(C - P * A) * P‖ = ‖C - P * A‖ := by
    simpa using frobenius_norm_orthogonal_mul_mul_orthogonal (one_mem _) (C - P * A) hP
  calc ‖B - P * A * P‖ ≤ ‖B - C * P‖ + ‖(C - P * A) * P‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ ε * ‖C‖ + ε * ‖A‖ := by rw [h2]; linarith
    _ ≤ ε * ((1 + ε) * ‖A‖) + ε * ‖A‖ := by gcongr
    _ = ((1 + ε) ^ 2 - 1) * ‖A‖ := by ring

omit [DecidableEq κ] in
/-- **The left application of a computed reflector to a matrix**, the premultiplication
$A - (\beta v)(v^T A)$ of [golub2013matrix], §5.1.4. Let $\iota$ have $n$ elements, let
$(3k + n + 3) u < 1$, let $|\beta| \, v^T v \le 2$, and let $\hat\beta$ and every $\hat v_i$ be
relative perturbations of order $k$ of $\beta$ and $v_i$. If every column of $B$ is a computed
scaled application of $(\hat\beta, \hat v)$ to the corresponding column of $A$
(`FloatingPoint.RoundsHouseholderApplyScaled`), then, with $P = I - \beta v v^T$ and
$\varepsilon = 3 \gamma_{3k+n+3}$,
$$\|(B - P A)_{:, q}\|_2 \le \varepsilon \|A_{:, q}\|_2 \text{ for every column } q, \qquad
  \|B - P A\|_F \le \varepsilon \|A\|_F.$$
-/
theorem frobenius_norm_sub_le_of_forall_roundsHouseholderApplyScaled_col {m : RoundingModel ℝ}
    {k : ℕ} (hcard : ((3 * k + Fintype.card ι + 3 : ℕ) : ℝ) * m.u < 1) {β βhat : ℝ}
    {v vhat : ι → ℝ} (hβ : IsRelPert m.u k β βhat) (hv : ∀ i, IsRelPert m.u k (v i) (vhat i))
    (hP : |β| * (v ⬝ᵥ v) ≤ 2) {A B : Matrix ι κ ℝ}
    (h : ∀ q, RoundsHouseholderApplyScaled m βhat vhat (A.col q) (B.col q)) :
    (∀ q, ‖(toLp 2 ((B - (1 - β • vecMulVec v v) * A).col q) : EuclideanSpace ℝ ι)‖ ≤
      3 * gamma m.u (3 * k + Fintype.card ι + 3) * ‖(toLp 2 (A.col q) : EuclideanSpace ℝ ι)‖) ∧
    ‖B - (1 - β • vecMulVec v v) * A‖ ≤ 3 * gamma m.u (3 * k + Fintype.card ι + 3) * ‖A‖ := by
  have hcol : ∀ q, ‖(toLp 2 ((B - (1 - β • vecMulVec v v) * A).col q) : EuclideanSpace ℝ ι)‖ ≤
      3 * gamma m.u (3 * k + Fintype.card ι + 3) *
        ‖(toLp 2 (A.col q) : EuclideanSpace ℝ ι)‖ := fun q => by
    rw [col_sub_mul]
    exact norm_sub_le_of_roundsHouseholderApplyScaled hcard hβ hv hP (h q)
  exact ⟨hcol, frobenius_norm_le_of_forall_col_le
    (by have := gamma_nonneg m.u_nonneg hcard; positivity) hcol⟩

omit [DecidableEq κ] in
/-- **The right application of a computed reflector to a matrix**, the postmultiplication
$A - (A v)(\beta v)^T$ of [golub2013matrix], §5.1.4. Let $\iota$ have $n$ elements, let
$(3k + n + 3) u < 1$, let $|\beta| \, v^T v \le 2$, and let $\hat\beta$ and every $\hat v_i$ be
relative perturbations of order $k$ of $\beta$ and $v_i$. If every row of $B$ is a computed
scaled application of $(\hat\beta, \hat v)$ to the corresponding row of $A$, then, with
$P = I - \beta v v^T$ and $\varepsilon = 3 \gamma_{3k+n+3}$,
$$\|(B - A P)_{r, :}\|_2 \le \varepsilon \|A_{r, :}\|_2 \text{ for every row } r, \qquad \|B - A
  P\|_F \le \varepsilon \|A\|_F.$$

The matrix $P$ is symmetric, so a row of $A P$ is $P$ applied to the row of $A$. -/
theorem frobenius_norm_sub_le_of_forall_roundsHouseholderApplyScaled_row {m : RoundingModel ℝ}
    {k : ℕ} (hcard : ((3 * k + Fintype.card ι + 3 : ℕ) : ℝ) * m.u < 1) {β βhat : ℝ}
    {v vhat : ι → ℝ} (hβ : IsRelPert m.u k β βhat) (hv : ∀ i, IsRelPert m.u k (v i) (vhat i))
    (hP : |β| * (v ⬝ᵥ v) ≤ 2) {A B : Matrix κ ι ℝ}
    (h : ∀ r, RoundsHouseholderApplyScaled m βhat vhat (A.row r) (B.row r)) :
    (∀ r, ‖(toLp 2 ((B - A * (1 - β • vecMulVec v v)).row r) : EuclideanSpace ℝ ι)‖ ≤
      3 * gamma m.u (3 * k + Fintype.card ι + 3) * ‖(toLp 2 (A.row r) : EuclideanSpace ℝ ι)‖) ∧
    ‖B - A * (1 - β • vecMulVec v v)‖ ≤ 3 * gamma m.u (3 * k + Fintype.card ι + 3) * ‖A‖ := by
  have hrow : ∀ r, ‖(toLp 2 ((B - A * (1 - β • vecMulVec v v)).row r) : EuclideanSpace ℝ ι)‖ ≤
      3 * gamma m.u (3 * k + Fintype.card ι + 3) *
        ‖(toLp 2 (A.row r) : EuclideanSpace ℝ ι)‖ := fun r => by
    rw [row_sub_mul, transpose_one_sub_smul_vecMulVec]
    exact norm_sub_le_of_roundsHouseholderApplyScaled hcard hβ hv hP (h r)
  exact ⟨hrow, frobenius_norm_le_of_forall_row_le
    (by have := gamma_nonneg m.u_nonneg hcard; positivity) hrow⟩

end Matrix

/-! ### Reflectors acting on a block of coordinates -/

section Block

open scoped Matrix.Norms.Frobenius

variable {p : ι → Prop} [DecidablePred p]

/-- **A vector on the coordinates $\{i : p(i)\}$, extended by zero** to all of $\iota$: the value at
$i$ is $v_i$ if $p(i)$ holds, and $0$ otherwise.

This is Mathlib's `Function.extend Subtype.val v 0` (`FloatingPoint.extendByZero_eq_extend`),
with a pointwise definition. -/
def extendByZero (p : ι → Prop) [DecidablePred p] (v : {i // p i} → ℝ) : ι → ℝ :=
  fun i => if h : p i then v ⟨i, h⟩ else 0

omit [Fintype ι] [DecidableEq ι] in
/-- The zero extension agrees with the vector on its coordinates. -/
@[simp]
theorem extendByZero_apply (v : {i // p i} → ℝ) (a : {i // p i}) :
    extendByZero p v a = v a := by
  simp [extendByZero, a.2]

omit [Fintype ι] [DecidableEq ι] in
/-- The zero extension vanishes off the coordinates of the vector. -/
theorem extendByZero_apply_of_not (v : {i // p i} → ℝ) {r : ι} (hr : ¬ p r) :
    extendByZero p v r = 0 := by
  simp [extendByZero, hr]

omit [Fintype ι] [DecidableEq ι] in
/-- The zero extension is Mathlib's `Function.extend Subtype.val v 0`. -/
theorem extendByZero_eq_extend (v : {i // p i} → ℝ) :
    extendByZero p v = Function.extend Subtype.val v 0 := by
  funext r
  by_cases hr : p r
  · rw [show r = ((⟨r, hr⟩ : {i // p i}) : ι) from rfl, extendByZero_apply,
      Subtype.val_injective.extend_apply]
  · rw [extendByZero_apply_of_not v hr, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hr (ha ▸ a.2),
      Pi.zero_apply]

omit [DecidableEq ι] in
/-- The inner product of a zero extension of $v$ with $w$ is the inner product of $v$ with the
restriction of $w$ to the coordinates of $v$. -/
theorem extendByZero_dotProduct (v : {i // p i} → ℝ) (w : ι → ℝ) :
    extendByZero p v ⬝ᵥ w = v ⬝ᵥ fun a : {i // p i} => w a := by
  rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype p]
  have h2 : ∑ a : {i // ¬ p i}, extendByZero p v a * w a = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [extendByZero_apply_of_not v a.2, zero_mul]
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun a _ => by rw [extendByZero_apply]

omit [DecidableEq ι] [DecidablePred p] in
/-- If $v$ vanishes off the coordinates $\{i : p(i)\}$, then $v^T x$ is the inner product of the
restrictions of $v$ and $x$ to these coordinates. This is the converse reading of
`FloatingPoint.extendByZero_dotProduct`.

Any `Fintype` instance on the subtype is allowed. -/
theorem dotProduct_eq_dotProduct_subtype [hp : Fintype {i // p i}] {v : ι → ℝ}
    (hv : ∀ i, ¬ p i → v i = 0) (x : ι → ℝ) :
    v ⬝ᵥ x = (fun i : {i // p i} => v i) ⬝ᵥ (fun i => x i) := by
  classical
  obtain rfl : hp = Subtype.fintype p := Subsingleton.elim _ _
  have hv' : extendByZero p (fun i : {i // p i} => v i) = v := by
    funext r
    by_cases hr : p r
    · exact extendByZero_apply _ ⟨r, hr⟩
    · rw [extendByZero_apply_of_not _ hr, hv r hr]
  rw [← extendByZero_dotProduct, hv']

/-- **A rank-one modification supported on $\{i : p(i)\}$ acts on those coordinates only.** If $v$
vanishes off $p$, then $(I - \beta v v^T) x$ is equal to $x$ off $p$, and on $p$ it is the
restricted matrix $I - \beta v v^T$ applied to the restriction of $x$.

Any `Fintype` instance on the subtype is allowed. -/
theorem one_sub_smul_vecMulVec_mulVec_apply_subtype [Fintype {i // p i}] {v : ι → ℝ}
    (hv : ∀ i, ¬ p i → v i = 0) (β : ℝ) (x : ι → ℝ) (i : ι) :
    ((1 - β • vecMulVec v v) *ᵥ x) i =
      if h : p i then
        ((1 - β • vecMulVec (fun j : {j // p j} => v j) (fun j : {j // p j} => v j) :
          Matrix {j // p j} {j // p j} ℝ) *ᵥ (fun j : {j // p j} => x j)) ⟨i, h⟩
      else x i := by
  rw [one_sub_smul_vecMulVec_mulVec_apply]
  split_ifs with h
  · rw [one_sub_smul_vecMulVec_mulVec_apply, dotProduct_eq_dotProduct_subtype hv]
  · rw [hv i h, mul_zero, zero_mul, sub_zero]

/-- On the coordinates of the block $\{i : p(i)\}$, the matrix $I - \beta \bar v \bar v^T$ of the
zero extension $\bar v$ of $v$ acts on $w$ as $I - \beta v v^T$ acts on the restriction of $w$
to the block.

Any `Fintype` instance on the subtype is allowed, for example `List.Subtype.fintype` for
$p = (\cdot \in l)$. -/
theorem one_sub_smul_vecMulVec_extendByZero_mulVec_apply [hp : Fintype {i // p i}] (β : ℝ)
    (v : {i // p i} → ℝ) (w : ι → ℝ) (a : {i // p i}) :
    ((1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) *ᵥ w) (a : ι) =
      ((1 - β • vecMulVec v v) *ᵥ fun b : {i // p i} => w b) a := by
  obtain rfl : hp = Subtype.fintype p := Subsingleton.elim _ _
  rw [one_sub_smul_vecMulVec_mulVec_apply, one_sub_smul_vecMulVec_mulVec_apply,
    extendByZero_apply, extendByZero_dotProduct]

/-- The matrix $I - \beta \bar v \bar v^T$ of the zero extension $\bar v$ of $v$ fixes the
coordinates off the block. -/
theorem one_sub_smul_vecMulVec_extendByZero_mulVec_apply_of_not (β : ℝ)
    (v : {i // p i} → ℝ) (w : ι → ℝ) {r : ι} (hr : ¬ p r) :
    ((1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) *ᵥ w) r = w r := by
  rw [one_sub_smul_vecMulVec_mulVec_apply, extendByZero_apply_of_not v hr]
  ring

/-- If $I - \beta v v^T$ is orthogonal on the block $\{i : p(i)\}$, then its extension by the
identity, $I - \beta \bar v \bar v^T$ with the zero extension $\bar v$ of $v$, is orthogonal.

Any `Fintype` instance on the subtype is allowed. -/
theorem one_sub_smul_vecMulVec_extendByZero_mem_orthogonalGroup [hp : Fintype {i // p i}]
    {β : ℝ} {v : {i // p i} → ℝ}
    (h : (1 - β • vecMulVec v v) ∈ Matrix.orthogonalGroup {i // p i} ℝ) :
    (1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) ∈ Matrix.orthogonalGroup ι ℝ := by
  obtain rfl : hp = Subtype.fintype p := Subsingleton.elim _ _
  rw [mem_orthogonalGroup_iff, transpose_one_sub_smul_vecMulVec,
    one_sub_smul_vecMulVec_mul_self] at h ⊢
  have h0 : (β * (β * (v ⬝ᵥ v) - 2)) • vecMulVec v v = 0 := by simpa using h
  have hvv : extendByZero p v ⬝ᵥ extendByZero p v = v ⬝ᵥ v := by
    rw [extendByZero_dotProduct]
    exact congrArg (v ⬝ᵥ ·) (funext fun a => extendByZero_apply v a)
  have h1 : (β * (β * (extendByZero p v ⬝ᵥ extendByZero p v) - 2)) •
      vecMulVec (extendByZero p v) (extendByZero p v) = 0 := by
    rw [hvv]
    ext a b
    simp only [Matrix.smul_apply, vecMulVec_apply, Matrix.zero_apply, smul_eq_mul]
    by_cases ha : p a
    · by_cases hb : p b
      · have := congrFun₂ h0 ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Matrix.smul_apply, vecMulVec_apply, Matrix.zero_apply, smul_eq_mul] at this
        rw [extendByZero_apply v ⟨a, ha⟩, extendByZero_apply v ⟨b, hb⟩]
        exact this
      · rw [extendByZero_apply_of_not v hb]
        ring
    · rw [extendByZero_apply_of_not v ha]
      ring
  rw [h1, add_zero]

omit [DecidableEq ι] [DecidablePred p] in
/-- The Euclidean norm of the restriction of $w$ to the coordinates $\{i : p(i)\}$ is at most
$\|w\|_2$.

Any `Fintype` instance on the subtype is allowed, for example `List.Subtype.fintype` for
$p = (\cdot \in l)$. -/
theorem norm_toLp_restrict_le [hp : Fintype {i // p i}] (w : ι → ℝ) :
    ‖(toLp 2 (fun a : {i // p i} => w a) : EuclideanSpace ℝ {i // p i})‖ ≤
      ‖(toLp 2 w : EuclideanSpace ℝ ι)‖ := by
  classical
  obtain rfl : hp = Subtype.fintype p := Subsingleton.elim _ _
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

omit [DecidableEq ι] [DecidablePred p] in
/-- A vector that vanishes off the coordinates $\{i : p(i)\}$ has the Euclidean norm of its
restriction to them.

Any `Fintype` instance on the subtype is allowed. -/
theorem norm_toLp_eq_restrict [hp : Fintype {i // p i}] {d : ι → ℝ}
    (h : ∀ r, ¬ p r → d r = 0) :
    ‖(toLp 2 d : EuclideanSpace ℝ ι)‖ =
      ‖(toLp 2 (fun a : {i // p i} => d a) : EuclideanSpace ℝ {i // p i})‖ := by
  classical
  obtain rfl : hp = Subtype.fintype p := Subsingleton.elim _ _
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Fintype.sum_subtype_add_sum_subtype p]
  have h2 : ∑ a : {i // ¬ p i}, ‖(toLp 2 d : EuclideanSpace ℝ ι) a‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [h a a.2]
  rw [h2, add_zero]

/-- **An update of a block of coordinates, against the extended reflector.** Let
$P = I - \beta v v^T$ on the block $S = \{i : p(i)\}$, let $\varepsilon \ge 0$, let
$w \in \mathbb{R}^\iota$, and write $w_S$ for the restriction of $w$ to $S$. Let $y$ be a vector
on $S$ with $\|y - P w_S\|_2 \le \varepsilon \|w_S\|_2$. If $z$ is equal to $w$ off $S$, and
$|z_a - (P w_S)_a| \le |y_a - (P w_S)_a|$ for every $a \in S$, then
$$\|z - P' w\|_2 \le \varepsilon \|w\|_2,$$
where $P'$ is the extension of $P$ by the identity.

Any `Fintype` instance on the subtype is allowed. -/
theorem norm_sub_one_sub_smul_vecMulVec_extendByZero_mulVec_le [Fintype {i // p i}] {β ε : ℝ}
    (hε : 0 ≤ ε) {v : {i // p i} → ℝ} {w z : ι → ℝ} {y : {i // p i} → ℝ}
    (hout : ∀ r, ¬ p r → z r = w r)
    (hin : ∀ a : {i // p i},
      |z (a : ι) - ((1 - β • vecMulVec v v) *ᵥ fun b : {i // p i} => w b) a| ≤
      |y a - ((1 - β • vecMulVec v v) *ᵥ fun b : {i // p i} => w b) a|)
    (hy : ‖(toLp 2 (y - (1 - β • vecMulVec v v) *ᵥ fun b : {i // p i} => w b) :
      EuclideanSpace ℝ {i // p i})‖ ≤
        ε * ‖(toLp 2 (fun b : {i // p i} => w b) : EuclideanSpace ℝ {i // p i})‖) :
    ‖(toLp 2 (z - (1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) *ᵥ w) :
      EuclideanSpace ℝ ι)‖ ≤ ε * ‖(toLp 2 w : EuclideanSpace ℝ ι)‖ := by
  rw [norm_toLp_eq_restrict fun r hr => by
    rw [Pi.sub_apply, one_sub_smul_vecMulVec_extendByZero_mulVec_apply_of_not β v w hr, hout r hr,
      sub_self]]
  refine (PiLp.norm_le_norm_of_forall_norm_le fun a => ?_).trans
    (hy.trans (mul_le_mul_of_nonneg_left (norm_toLp_restrict_le w) hε))
  simp only [Real.norm_eq_abs]
  rw [Pi.sub_apply, one_sub_smul_vecMulVec_extendByZero_mulVec_apply]
  exact hin a

omit [Fintype ι] in
/-- The extension of $I - \beta v v^T$ by the identity agrees with the identity in the rows off the
block. -/
private theorem one_sub_smul_vecMulVec_extendByZero_apply_of_not (β : ℝ)
    (v : {i // p i} → ℝ) {r : ι} (hr : ¬ p r) (j : ι) :
    (1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) r j = (1 : Matrix ι ι ℝ) r j := by
  simp [vecMulVec_apply, extendByZero_apply_of_not v hr]

/-- Left multiplication by the extension of $I - \beta v v^T$ by the identity fixes the rows off the
block. -/
private theorem one_sub_smul_vecMulVec_extendByZero_mul_apply_of_not (β : ℝ)
    (v : {i // p i} → ℝ) (M : Matrix ι ι ℝ) {r : ι} (hr : ¬ p r) (j : ι) :
    ((1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) * M) r j = M r j :=
  one_sub_smul_vecMulVec_extendByZero_mulVec_apply_of_not β v (fun b => M b j) hr

/-- Left multiplication by the extension of $I - \beta v v^T$ by the identity acts on each column
restricted to the block as $I - \beta v v^T$. -/
private theorem one_sub_smul_vecMulVec_extendByZero_mul_apply (β : ℝ) (v : {i // p i} → ℝ)
    (M : Matrix ι ι ℝ) (a : {i // p i}) (j : ι) :
    ((1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) * M) (a : ι) j =
      ((1 - β • vecMulVec v v) *ᵥ fun b : {i // p i} => M b j) a :=
  one_sub_smul_vecMulVec_extendByZero_mulVec_apply β v (fun b => M b j) a

/-- Right multiplication by the extension of $I - \beta v v^T$ by the identity fixes the columns off
the block. -/
private theorem mul_one_sub_smul_vecMulVec_extendByZero_apply_of_not (β : ℝ)
    (v : {i // p i} → ℝ) (M : Matrix ι ι ℝ) (i : ι) {r : ι} (hr : ¬ p r) :
    (M * (1 - β • vecMulVec (extendByZero p v) (extendByZero p v))) i r = M i r := by
  change (M * (1 - β • vecMulVec (extendByZero p v) (extendByZero p v)))ᵀ r i = Mᵀ r i
  rw [transpose_mul, transpose_one_sub_smul_vecMulVec]
  exact one_sub_smul_vecMulVec_extendByZero_mul_apply_of_not β v Mᵀ hr i

/-- Right multiplication by the extension of $I - \beta v v^T$ by the identity acts on each row
restricted to the block as $I - \beta v v^T$. -/
private theorem mul_one_sub_smul_vecMulVec_extendByZero_apply (β : ℝ) (v : {i // p i} → ℝ)
    (M : Matrix ι ι ℝ) (i : ι) (a : {i // p i}) :
    (M * (1 - β • vecMulVec (extendByZero p v) (extendByZero p v))) i (a : ι) =
      ((1 - β • vecMulVec v v) *ᵥ fun b : {i // p i} => M i b) a := by
  change (M * (1 - β • vecMulVec (extendByZero p v) (extendByZero p v)))ᵀ (a : ι) i = _
  rw [transpose_mul, transpose_one_sub_smul_vecMulVec]
  exact one_sub_smul_vecMulVec_extendByZero_mul_apply β v Mᵀ a i

/-- Conjugation by the extension $P'$ of $I - \beta v v^T$ fixes the entries whose row and column
are both off the block. -/
private theorem conj_extendByZero_apply_of_not_of_not (β : ℝ) (v : {i // p i} → ℝ)
    (M : Matrix ι ι ℝ) {i j : ι} (hi : ¬ p i) (hj : ¬ p j) :
    ((1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) * M *
      (1 - β • vecMulVec (extendByZero p v) (extendByZero p v))) i j = M i j := by
  rw [mul_one_sub_smul_vecMulVec_extendByZero_apply_of_not β v _ i hj,
    one_sub_smul_vecMulVec_extendByZero_mul_apply_of_not β v M hi j]

/-- Conjugation by the extension $P'$ of $P = I - \beta v v^T$, in a row of the block and a column
off it, is $P$ applied to that column restricted to the block. -/
private theorem conj_extendByZero_apply_of_not_right (β : ℝ) (v : {i // p i} → ℝ)
    (M : Matrix ι ι ℝ) (a : {i // p i}) {j : ι} (hj : ¬ p j) :
    ((1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) * M *
      (1 - β • vecMulVec (extendByZero p v) (extendByZero p v))) (a : ι) j =
      ((1 - β • vecMulVec v v) *ᵥ fun b : {i // p i} => M b j) a := by
  rw [mul_one_sub_smul_vecMulVec_extendByZero_apply_of_not β v _ _ hj,
    one_sub_smul_vecMulVec_extendByZero_mul_apply β v M a j]

/-- Conjugation by the extension $P'$ of $P = I - \beta v v^T$, in a row off the block and a column
of it, is $P$ applied to that row restricted to the block. -/
private theorem conj_extendByZero_apply_of_not_left (β : ℝ) (v : {i // p i} → ℝ)
    (M : Matrix ι ι ℝ) {i : ι} (hi : ¬ p i) (b : {i // p i}) :
    ((1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) * M *
      (1 - β • vecMulVec (extendByZero p v) (extendByZero p v))) i (b : ι) =
      ((1 - β • vecMulVec v v) *ᵥ fun c : {i // p i} => M i c) b := by
  rw [mul_one_sub_smul_vecMulVec_extendByZero_apply β v _ i b]
  congr 1
  funext c
  exact one_sub_smul_vecMulVec_extendByZero_mul_apply_of_not β v M hi c

/-- Conjugation by the extension $P'$ of $P = I - \beta v v^T$ on the block is the conjugation
$P M_{TT} P$ of the block $M_{TT}$. -/
private theorem conj_extendByZero_apply (β : ℝ) (v : {i // p i} → ℝ) (M : Matrix ι ι ℝ)
    (a b : {i // p i}) :
    ((1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) * M *
      (1 - β • vecMulVec (extendByZero p v) (extendByZero p v))) (a : ι) (b : ι) =
      ((1 - β • vecMulVec v v) *
        M.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι) *
        (1 - β • vecMulVec v v)) a b := by
  rw [mul_one_sub_smul_vecMulVec_extendByZero_apply β v _ (a : ι) b]
  have hc : (fun c : {i // p i} =>
      ((1 - β • vecMulVec (extendByZero p v) (extendByZero p v)) * M) (a : ι) (c : ι)) =
      fun c : {i // p i} => ((1 - β • vecMulVec v v) *ᵥ fun d : {i // p i} => M d c) a :=
    funext fun c => one_sub_smul_vecMulVec_extendByZero_mul_apply β v M a c
  rw [hc]
  have hs : ∀ c, (1 - β • vecMulVec v v) c b = (1 - β • vecMulVec v v) b c := fun c =>
    congrFun (congrFun (transpose_one_sub_smul_vecMulVec β v) b) c
  simp only [mulVec, dotProduct, Matrix.mul_apply, submatrix_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [hs c]; ring

omit [Fintype ι] in
/-- For $a \neq b$, the entries of $\delta (e_a e_b^T + e_b e_a^T)$ are $\delta$ at $(a, b)$ and
$(b, a)$, and $0$ elsewhere. -/
private theorem smul_vecMulVec_single_add_apply {a b : ι} (h : b ≠ a) (δ : ℝ) (i j : ι) :
    (δ • (vecMulVec (Pi.single a (1 : ℝ)) (Pi.single b 1) +
      vecMulVec (Pi.single b (1 : ℝ)) (Pi.single a 1))) i j =
      if i = a ∧ j = b then δ else if i = b ∧ j = a then δ else 0 := by
  simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.single_apply, smul_eq_mul]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : i = b <;>
    by_cases h4 : j = a <;> simp_all

/-- $\|\delta (e_a e_b^T + e_b e_a^T)\|_F \le 2 |\delta|$. -/
private theorem frobenius_norm_smul_vecMulVec_single_add_le (δ : ℝ) (a b : ι) :
    ‖δ • (vecMulVec (Pi.single a (1 : ℝ)) (Pi.single b 1) +
      vecMulVec (Pi.single b (1 : ℝ)) (Pi.single a 1))‖ ≤ 2 * |δ| := by
  rw [norm_smul, Real.norm_eq_abs]
  have e1 := frobenius_norm_vecMulVec_le (Pi.single a (1 : ℝ)) (Pi.single b 1)
  have e2 := frobenius_norm_vecMulVec_le (Pi.single b (1 : ℝ)) (Pi.single a 1)
  simp only [PiLp.toLp_single, PiLp.norm_single, norm_one] at e1 e2
  have := norm_add_le (vecMulVec (Pi.single a (1 : ℝ)) (Pi.single b 1))
    (vecMulVec (Pi.single b (1 : ℝ)) (Pi.single a 1))
  have hδ := abs_nonneg δ
  nlinarith

omit [DecidableEq ι] in
/-- The computed Euclidean norm $\hat\nu = \mathrm{fl}(\sqrt{\mathrm{fl}(x^T x)})$ of
$x \in \mathbb{R}^\kappa$: if $\kappa$ has at most $N$ elements and $(2N + 2) u < 1$, then
$|\hat\nu - \|x\|_2| \le \gamma_{N+1} a$ for every $a \ge \|x\|_2$. -/
private theorem abs_rounds_sqrt_sub_norm_le {κ : Type*} [Fintype κ] {m : RoundingModel ℝ}
    {N : ℕ} (hN : Fintype.card κ ≤ N) (hcard : ((2 * N + 2 : ℕ) : ℝ) * m.u < 1) {x : κ → ℝ}
    {σ ν : ℝ} (hσ : RoundsDot m x x σ) (hν : m.Rounds (√σ) ν) {a : ℝ}
    (hxa : ‖(toLp 2 x : EuclideanSpace ℝ κ)‖ ≤ a) :
    |ν - ‖(toLp 2 x : EuclideanSpace ℝ κ)‖| ≤ gamma m.u (N + 1) * a := by
  set n := Fintype.card κ
  have hu0 := m.u_nonneg
  have hlt : ∀ j : ℕ, j ≤ 2 * N + 2 → ((j : ℕ) : ℝ) * m.u < 1 := fun j hj =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hu0).trans_lt hcard
  have hu1 : m.u < 1 := by simpa using hlt 1 (by omega)
  have hxx : x ⬝ᵥ x = ‖(toLp 2 x : EuclideanSpace ℝ κ)‖ ^ 2 := dotProduct_self_eq_norm_sq x
  have h1 : IsRelPert m.u n (x ⬝ᵥ x) σ := by
    refine isRelPert_of_abs_sub_le (gamma_nonneg hu0 (hlt n (by omega))) ?_
    have := abs_sub_le_of_roundsDot hu1 (hlt n (by omega)) hσ
    have e : |x| ⬝ᵥ |x| = x ⬝ᵥ x := by simp only [dotProduct, Pi.abs_apply, abs_mul_abs_self]
    rw [e] at this
    rwa [abs_of_nonneg (show (0 : ℝ) ≤ x ⬝ᵥ x by rw [hxx]; positivity)]
  have h2 := h1.sqrt (gamma_lt_one (by
    have := hlt (2 * n) (by omega)
    push_cast at this
    linarith)).le (by rw [hxx]; positivity)
  rw [hxx, Real.sqrt_sq (norm_nonneg _)] at h2
  have h3 := (h2.rounds (hlt _ (by omega)) hν).abs_sub_le
  rw [abs_of_nonneg (norm_nonneg _)] at h3
  exact h3.trans (mul_le_mul (gamma_mono hu0 (by omega) (hlt _ (by omega))) hxa (norm_nonneg _)
    (gamma_nonneg hu0 (hlt _ (by omega))))

end Block

/-! ### The symmetric rank-two update of the tridiagonalization -/

section SymmRankTwo

open scoped Matrix.Norms.Frobenius

/-- The **computed symmetric rank-two update** of [golub2013matrix], §8.3.1, Algorithm 8.3.1. For
computed reflector data $(\beta, v)$ and a symmetric matrix $B$, the matrix $B'$ is a computed
update if there are $\hat p$, $\hat s$, $\hat t$ and $\hat w$ with
$$\hat p_i = \mathrm{fl}\bigl(\beta\, \mathrm{fl}(B_{i,:} v)\bigr), \quad \hat s =
  \mathrm{fl}(\hat p^T v), \quad \hat t = \mathrm{fl}\bigl(\mathrm{fl}(\beta \hat s) / 2\bigr),
  \quad \hat w_i = \mathrm{fl}\bigl(\hat p_i - \mathrm{fl}(\hat t v_i)\bigr),$$
where the inner products are `FloatingPoint.RoundsDot`, if every entry $B'_{ij}$ is
$\mathrm{fl}\bigl(\mathrm{fl}(B_{rs} - \mathrm{fl}(v_r \hat w_s)) - \mathrm{fl}(\hat w_r
v_s)\bigr)$ for $(r, s) = (i, j)$ or $(r, s) = (j, i)$, and if $B'$ is symmetric.

The exact counterpart is $P B P$ with $P = I - \beta v v^T$. As in the source, one triangle is
computed and mirrored; the relation does not fix which triangle. -/
def RoundsSymmRankTwoUpdate (m : RoundingModel ℝ) (β : ℝ) (v : ι → ℝ) (B B' : Matrix ι ι ℝ) :
    Prop :=
  ∃ (phat what : ι → ℝ) (shat that : ℝ),
    (∀ i, ∃ r, RoundsDot m (B i) v r ∧ m.Rounds (β * r) (phat i)) ∧
    RoundsDot m phat v shat ∧
    (∃ t₁, m.Rounds (β * shat) t₁ ∧ m.Rounds (t₁ / 2) that) ∧
    (∀ i, ∃ t, m.Rounds (that * v i) t ∧ m.Rounds (phat i - t) (what i)) ∧
    (∀ i j, ∃ r s, (r = i ∧ s = j ∨ r = j ∧ s = i) ∧ ∃ a b c : ℝ, m.Rounds (v r * what s) a ∧
      m.Rounds (B r s - a) b ∧ m.Rounds (what r * v s) c ∧ m.Rounds (b - c) (B' i j)) ∧
    ∀ i j, B' j i = B' i j

/-- If every $y_j$ is a relative perturbation of order $K$ of $x_j$, then $|\sum_j y_j - \sum_j x_j|
\le \gamma_K \sum_j |x_j|$. -/
private theorem abs_sum_sub_sum_le {κ : Type*} [Fintype κ] {u : ℝ} {K : ℕ} {x y : κ → ℝ}
    (h : ∀ j, IsRelPert u K (x j) (y j)) : |∑ j, y j - ∑ j, x j| ≤ gamma u K * ∑ j, |x j| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (h j).abs_sub_le)

/-- One entry of the computed symmetric rank-two update against its exact value: if
$\hat v_r, \hat v_s$ are relative perturbations of order $k$ of $v_r, v_s$, if
$|\hat w_r - w_r| \le \gamma_g W_r$ and $|w_r| \le W_r$ (and the same for $s$), and
$(g + k + 3) u < 1$, then
$$\bigl|\mathrm{fl}\bigl(\mathrm{fl}(B_{rs} - \mathrm{fl}(\hat v_r \hat w_s)) - \mathrm{fl}(\hat
  w_r \hat v_s)\bigr) - (B_{rs} - v_r w_s - w_r v_s)\bigr| \le \gamma_{g+k+3} (|B_{rs}| + |v_r|
  W_s + W_r |v_s|).$$
-/
private theorem abs_rounds_sub_sub_sub_le {m : RoundingModel ℝ} {k g : ℕ}
    (hcard : ((g + k + 3 : ℕ) : ℝ) * m.u < 1)
    {vr vs vhr vhs wr ws whr whs Wr Ws Brs a b c e : ℝ}
    (hvr : IsRelPert m.u k vr vhr) (hvs : IsRelPert m.u k vs vhs)
    (hwr : |whr - wr| ≤ gamma m.u g * Wr) (hws : |whs - ws| ≤ gamma m.u g * Ws)
    (hwr' : |wr| ≤ Wr) (hws' : |ws| ≤ Ws)
    (ha : m.Rounds (vhr * whs) a) (hb : m.Rounds (Brs - a) b) (hc : m.Rounds (whr * vhs) c)
    (he : m.Rounds (b - c) e) :
    |e - (Brs - vr * ws - wr * vs)| ≤
      gamma m.u (g + k + 3) * (|Brs| + |vr| * Ws + Wr * |vs|) := by
  have hu0 := m.u_nonneg
  have hlt : ∀ j : ℕ, j ≤ g + k + 3 → ((j : ℕ) : ℝ) * m.u < 1 := fun j hj =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hu0).trans_lt hcard
  have hu1 : m.u < 1 := by simpa using hlt 1 (by omega)
  have hγ : ∀ j : ℕ, j ≤ g + k + 3 → 0 ≤ gamma m.u j := fun j hj => gamma_nonneg hu0 (hlt j hj)
  set G := gamma m.u g with hG_def
  set G' := gamma m.u (k + 1 + g) with hG'_def
  set H := gamma m.u (g + k + 3) with hH_def
  have hG0 : 0 ≤ G := hγ g (by omega)
  have hG'0 : 0 ≤ G' := hγ _ (by omega)
  have hγk : 0 ≤ gamma m.u (k + 1) := hγ _ (by omega)
  have hWr : 0 ≤ Wr := (abs_nonneg _).trans hwr'
  have hWs : 0 ≤ Ws := (abs_nonneg _).trans hws'
  have hG' : gamma m.u (k + 1) + G + gamma m.u (k + 1) * G ≤ G' :=
    gamma_add_gamma_add_mul_le hu0 (hlt _ (by omega))
  -- a perturbed `v` times a perturbed `w`, rounded once
  have hprod : ∀ {vv vh ww wh WW δ : ℝ}, IsRelPert m.u k vv vh → |wh - ww| ≤ G * WW →
      |ww| ≤ WW → |δ| ≤ m.u → |vh * (1 + δ) * wh - vv * ww| ≤ G' * (|vv| * WW) := by
    intro vv vh ww wh WW δ hvv hww hww' hδ
    obtain ⟨θ, hθ, hθe⟩ := hvv.mul_one_add hu0 (hlt (k + 1) (by omega)) hδ
    have hWW : 0 ≤ WW := (abs_nonneg _).trans hww'
    rw [hθe, show vv * (1 + θ) * wh - vv * ww = vv * (θ * ww + (1 + θ) * (wh - ww)) by ring,
      abs_mul]
    have h1θ : |1 + θ| ≤ 1 + gamma m.u (k + 1) :=
      (abs_add_le 1 θ).trans (by rw [abs_one]; linarith)
    have h1 : |θ * ww + (1 + θ) * (wh - ww)| ≤
        gamma m.u (k + 1) * WW + (1 + gamma m.u (k + 1)) * (G * WW) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul hθ hww' (abs_nonneg _) hγk
      · rw [abs_mul]
        exact mul_le_mul h1θ hww (abs_nonneg _) (by linarith)
    calc |vv| * |θ * ww + (1 + θ) * (wh - ww)|
        ≤ |vv| * (gamma m.u (k + 1) * WW + (1 + gamma m.u (k + 1)) * (G * WW)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (gamma m.u (k + 1) + G + gamma m.u (k + 1) * G) * (|vv| * WW) := by ring
      _ ≤ G' * (|vv| * WW) := mul_le_mul_of_nonneg_right hG' (by positivity)
  obtain ⟨δa, hδa, haeq⟩ := ha.exists_delta
  obtain ⟨δb, hδb, hbeq⟩ := hb.exists_delta
  obtain ⟨δc, hδc, hceq⟩ := hc.exists_delta
  obtain ⟨δd, hδd, heeq⟩ := he.exists_delta
  have hα : |a - vr * ws| ≤ G' * (|vr| * Ws) := by
    rw [haeq, show vhr * whs * (1 + δa) = vhr * (1 + δa) * whs by ring]
    exact hprod hvr hws hws' hδa
  have hω : |c - wr * vs| ≤ G' * (|vs| * Wr) := by
    rw [hceq, show whr * vhs * (1 + δc) = vhs * (1 + δc) * whr by ring,
      show wr * vs = vs * wr by ring]
    exact hprod hvs hwr hwr' hδc
  have hαsz : |a| ≤ (1 + G') * (|vr| * Ws) := by
    have : |vr * ws| ≤ |vr| * Ws := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hws' (abs_nonneg _)
    have := abs_sub_abs_le_abs_sub a (vr * ws)
    linarith
  have hωsz : |c| ≤ (1 + G') * (|vs| * Wr) := by
    have : |wr * vs| ≤ |vs| * Wr := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hwr' (abs_nonneg _)
    have := abs_sub_abs_le_abs_sub c (wr * vs)
    linarith
  have hη : |(1 + δb) * (1 + δd) - 1| ≤ gamma m.u 2 :=
    abs_one_add_mul_one_add_sub_one_le_gamma hu0 hu1 (k := 1) (hlt 2 (by omega))
      (hδb.trans (le_gamma_one hu0 hu1)) hδd
  rw [heeq, hbeq, show ((Brs - a) * (1 + δb) - c) * (1 + δd) - (Brs - vr * ws - wr * vs) =
      (Brs - a) * ((1 + δb) * (1 + δd) - 1) - (a - vr * ws) - (c - wr * vs) - c * δd by ring]
  have hX : |Brs - a| ≤ |Brs| + (1 + G') * (|vr| * Ws) := (abs_sub _ _).trans (by linarith)
  have e1 : |(Brs - a) * ((1 + δb) * (1 + δd) - 1)| ≤
      (|Brs| + (1 + G') * (|vr| * Ws)) * gamma m.u 2 := by
    rw [abs_mul]
    exact mul_le_mul hX hη (abs_nonneg _) (by positivity)
  have e2 : |c * δd| ≤ (1 + G') * (|vs| * Wr) * m.u := by
    rw [abs_mul]
    exact mul_le_mul hωsz hδd (abs_nonneg _) (by positivity)
  have hγ2 : gamma m.u 2 ≤ H := gamma_mono hu0 (by omega) hcard
  have h2G' : gamma m.u 2 + G' + gamma m.u 2 * G' ≤ H := by
    have := gamma_add_gamma_add_mul_le hu0 (j := 2) (k := k + 1 + g) (hlt _ (by omega))
    rwa [show 2 + (k + 1 + g) = g + k + 3 by ring] at this
  have huG' : G' * (1 + m.u) + m.u ≤ H :=
    (gamma_mul_one_add_add_le hu0 hu1 (k := k + 1 + g) (hlt _ (by omega))).trans
      (gamma_mono hu0 (by omega) hcard)
  have hP0 : 0 ≤ |vr| * Ws := by positivity
  have hR0 : 0 ≤ |vs| * Wr := by positivity
  have t1 : gamma m.u 2 * |Brs| ≤ H * |Brs| := mul_le_mul_of_nonneg_right hγ2 (abs_nonneg _)
  have t2 : (gamma m.u 2 + G' + gamma m.u 2 * G') * (|vr| * Ws) ≤ H * (|vr| * Ws) :=
    mul_le_mul_of_nonneg_right h2G' hP0
  have t3 : (G' * (1 + m.u) + m.u) * (|vs| * Wr) ≤ H * (|vs| * Wr) :=
    mul_le_mul_of_nonneg_right huG' hR0
  calc |(Brs - a) * ((1 + δb) * (1 + δd) - 1) - (a - vr * ws) - (c - wr * vs) - c * δd|
      ≤ |(Brs - a) * ((1 + δb) * (1 + δd) - 1)| + |a - vr * ws| + |c - wr * vs| + |c * δd| :=
        (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans
          (add_le_add_left (abs_sub _ _) _)) _)
    _ ≤ (|Brs| + (1 + G') * (|vr| * Ws)) * gamma m.u 2 + G' * (|vr| * Ws) +
        G' * (|vs| * Wr) + (1 + G') * (|vs| * Wr) * m.u := by linarith
    _ = gamma m.u 2 * |Brs| + (gamma m.u 2 + G' + gamma m.u 2 * G') * (|vr| * Ws) +
        (G' * (1 + m.u) + m.u) * (|vs| * Wr) := by ring
    _ ≤ H * |Brs| + H * (|vr| * Ws) + H * (|vs| * Wr) := by linarith
    _ = H * (|Brs| + |vr| * Ws + Wr * |vs|) := by ring

/-- A Frobenius bound from an entrywise one: if $x, y \ge 0$ and
$|E_{ij}| \le c (|B_{ij}| + x_i y_j + y_i x_j)$ for all $i, j$, with $c \ge 0$, then
$\|E\|_F \le c (\|B\|_F + 2 \|x\|_2 \|y\|_2)$. -/
private theorem frobenius_norm_le_of_forall_abs_le_add_vecMulVec {E B : Matrix ι ι ℝ}
    {x y : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i j, |E i j| ≤ c * (|B i j| + x i * y j + y i * x j)) :
    ‖E‖ ≤ c * (‖B‖ + 2 * (‖(toLp 2 x : EuclideanSpace ℝ ι)‖ *
      ‖(toLp 2 y : EuclideanSpace ℝ ι)‖)) := by
  set M := B.map abs + vecMulVec x y + vecMulVec y x with hM_def
  have hMe : ∀ i j, M i j = |B i j| + x i * y j + y i * x j := fun i j => by
    simp [hM_def, vecMulVec_apply]
  have hM : ∀ i j, |E i j| ≤ c * |M i j| := fun i j => by
    have h0 : 0 ≤ |B i j| + x i * y j + y i * x j := by
      have := hx i; have := hy j; have := hx j; have := hy i
      positivity
    rw [hMe, abs_of_nonneg h0]
    exact h i j
  refine (frobenius_norm_le_of_forall_abs_le hc hM).trans (mul_le_mul_of_nonneg_left ?_ hc)
  calc ‖M‖ ≤ ‖B.map abs‖ + ‖vecMulVec x y‖ + ‖vecMulVec y x‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖B‖ + ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ * ‖(toLp 2 y : EuclideanSpace ℝ ι)‖ +
        ‖(toLp 2 y : EuclideanSpace ℝ ι)‖ * ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ := by
      rw [frobenius_norm_map_eq B abs fun a => by simp]
      gcongr
      · exact frobenius_norm_vecMulVec_le _ _
      · exact frobenius_norm_vecMulVec_le _ _
    _ = _ := by ring

/-- The error of $\hat w_i = \mathrm{fl}(\hat p_i - \hat\tau_i)$ in the symmetric rank-two update:
if $|\hat p - p| \le \gamma_A X$, $|\hat\tau - \tau| \le \gamma_C Y$, $|p| \le X$,
$|\tau| \le Y$, $0 \le \gamma_A \le \gamma_C$, $X, Y \ge 0$ and $|\delta| \le u$, then $|(\hat
p - \hat\tau)(1 + \delta) - (p - \tau)| \le (\gamma_C (1 + u) + u)(X + Y)$. -/
private theorem abs_sub_mul_one_add_sub_le {u γA γC X Y ph p τh τ δ : ℝ} (hγA : 0 ≤ γA)
    (hAC : γA ≤ γC) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hp : |ph - p| ≤ γA * X) (hτ : |τh - τ| ≤ γC * Y)
    (hpX : |p| ≤ X) (hτY : |τ| ≤ Y) (hδ : |δ| ≤ u) :
    |(ph - τh) * (1 + δ) - (p - τ)| ≤ (γC * (1 + u) + u) * (X + Y) := by
  have hγC : 0 ≤ γC := hγA.trans hAC
  have h4 : γA * X ≤ γC * X := mul_le_mul_of_nonneg_right hAC hX
  have hph : |ph| ≤ (1 + γC) * X := by
    have := abs_sub_abs_le_abs_sub ph p
    linarith
  have hτh : |τh| ≤ (1 + γC) * Y := by
    have := abs_sub_abs_le_abs_sub τh τ
    linarith
  have h3 : |(ph - τh) * δ| ≤ (1 + γC) * (X + Y) * u := by
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hδ (abs_nonneg _) (by positivity)
  rw [show (ph - τh) * (1 + δ) - (p - τ) = (ph - p) - (τh - τ) + (ph - τh) * δ by ring]
  calc |ph - p - (τh - τ) + (ph - τh) * δ|
      ≤ |ph - p| + |τh - τ| + |(ph - τh) * δ| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ γC * X + γC * Y + (1 + γC) * (X + Y) * u := by linarith
    _ = (γC * (1 + u) + u) * (X + Y) := by ring

/-- The size estimate of the symmetric rank-two update: if $b, x, N_B \ge 0$, $b x^2 \le 2$,
$b_v \le N_B x$, $Q \le x (N_B x)$ and $w \le b\, b_v + b^2 Q x / 2$, then $x w \le 4 N_B$. -/
private theorem mul_le_four_mul_of_le {b x NB bv Q wn : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hNB : 0 ≤ NB) (hbx : b * x ^ 2 ≤ 2) (hbv : bv ≤ NB * x) (hQ : Q ≤ x * (NB * x))
    (hwn : wn ≤ b * bv + b * b * Q / 2 * x) : x * wn ≤ 4 * NB := by
  set y := b * x ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : x * wn ≤ x * (b * bv) + b * b * x * x / 2 * Q := by
    have := mul_le_mul_of_nonneg_left hwn hx
    linarith
  have h2 : x * (b * bv) ≤ y * NB := by
    have := mul_le_mul_of_nonneg_left hbv (mul_nonneg hx hb)
    rw [hy]
    linarith
  have h3 : b * b * x * x / 2 * Q ≤ y ^ 2 * NB / 2 := by
    have := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ b * b * x * x / 2)
    rw [hy]
    linarith
  have h4 : y ^ 2 ≤ 4 := by nlinarith
  have h5 : y * NB ≤ 2 * NB := mul_le_mul_of_nonneg_right hbx hNB
  have h6 : y ^ 2 * NB ≤ 4 * NB := mul_le_mul_of_nonneg_right h4 hNB
  linarith

/-- **Backward error of the computed symmetric rank-two update** ([golub2013matrix], §8.3.1). Let
$\iota$ have $n$ elements, let $(6k + 2n + 8) u < 1$, let $\beta \in \mathbb{R}$ and
$v \in \mathbb{R}^\iota$ with $|\beta| \, v^T v \le 2$, and let $\hat\beta$ and every $\hat v_i$
be relative perturbations of order $k$ of $\beta$ and $v_i$. If $B$ is symmetric and $B'$ is a
computed symmetric rank-two update of $B$ with the data $(\hat\beta, \hat v)$, then $B'$ is
symmetric and
$$\|B' - P B P\|_F \le 9 \gamma_{6k+2n+8} \|B\|_F, \qquad P = I - \beta v v^T.$$

Entrywise, $|B'_{ij} - (P B P)_{ij}| \le \gamma (|B_{ij}| + |v_i| W_j + W_i |v_j|)$, where
$W_i = |\beta| (|B| |v|)_i + |\beta|^2 (|v|^T |B| |v|) |v_i| / 2$ bounds both $w$ and its
computed value. Since $|\beta| \, \|v\|_2^2 \le 2$, $\|v\|_2 \|W\|_2 \le 4 \|B\|_F$. -/
theorem frobenius_norm_sub_le_of_roundsSymmRankTwoUpdate {m : RoundingModel ℝ} {k : ℕ}
    (hcard : ((6 * k + 2 * Fintype.card ι + 8 : ℕ) : ℝ) * m.u < 1) {β βhat : ℝ}
    {v vhat : ι → ℝ} (hβ : IsRelPert m.u k β βhat) (hv : ∀ i, IsRelPert m.u k (v i) (vhat i))
    (hP : |β| * (v ⬝ᵥ v) ≤ 2) {B B' : Matrix ι ι ℝ} (hB : Bᵀ = B)
    (h : RoundsSymmRankTwoUpdate m βhat vhat B B') :
    B'ᵀ = B' ∧ ‖B' - (1 - β • vecMulVec v v) * B * (1 - β • vecMulVec v v)‖ ≤
      9 * gamma m.u (6 * k + 2 * Fintype.card ι + 8) * ‖B‖ := by
  obtain ⟨phat, what, shat, that, hp, hs, ⟨t₁, ht₁, ht⟩, hw, hent, hsym⟩ := h
  refine ⟨Matrix.ext fun i j => hsym i j, ?_⟩
  set n := Fintype.card ι with hn_def
  set L := 6 * k + 2 * n + 8 with hL_def
  have hu0 := m.u_nonneg
  have hlt : ∀ j : ℕ, j ≤ L → ((j : ℕ) : ℝ) * m.u < 1 := fun j hj =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hu0).trans_lt hcard
  have hu1 : m.u < 1 := by simpa using hlt 1 (by omega)
  have hγ : ∀ j : ℕ, j ≤ L → 0 ≤ gamma m.u j := fun j hj => gamma_nonneg hu0 (hlt j hj)
  -- `p̂_i`, as a sum of perturbed exact terms
  have hpc : ∀ i, ∃ c : ι → ℝ, phat i = ∑ j, c j ∧
      ∀ j, IsRelPert m.u (2 * k + n + 1) (β * B i j * v j) (c j) := fun i => by
    obtain ⟨r, hr, hpr⟩ := hp i
    obtain ⟨d, hd, hreq⟩ := exists_roundsDot_eq_dotProduct_add hu1 (hlt n (by omega)) hr
    obtain ⟨δ, hδ, hpeq⟩ := hpr.exists_delta
    refine ⟨fun j => βhat * (B i j + d j) * vhat j * (1 + δ), ?_, fun j => ?_⟩
    · rw [hpeq, hreq, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.add_apply]
      ring
    · have hBd : IsRelPert m.u n (B i j) (B i j + d j) :=
        isRelPert_of_abs_sub_le (hγ n (by omega)) (by rw [add_sub_cancel_left]; exact hd j)
      have h1 := hβ.mul hu0 (k := k) (j := n) (hlt _ (by omega)) hBd
      have h2 := h1.mul hu0 (k := k + n) (j := k) (hlt _ (by omega)) (hv j)
      have h3 := h2.mul_one_add hu0 (hlt (k + n + k + 1) (by omega)) hδ
      rwa [show k + n + k + 1 = 2 * k + n + 1 by ring] at h3
  choose c hc_sum hc_rel using hpc
  -- `ŝ`
  obtain ⟨e, he_sum, he_rel⟩ : ∃ e : ι → ι → ℝ, shat = ∑ a, ∑ b, e a b ∧
      ∀ a b, IsRelPert m.u (3 * k + 2 * n + 1) (β * B a b * v b * v a) (e a b) := by
    obtain ⟨d, hd, hseq⟩ := exists_roundsDot_eq_dotProduct_add hu1 (hlt n (by omega)) hs
    have hθ : ∀ a, IsRelPert m.u n (phat a) (phat a + d a) := fun a =>
      isRelPert_of_abs_sub_le (hγ n (by omega)) (by rw [add_sub_cancel_left]; exact hd a)
    choose θ hθb hθe using hθ
    refine ⟨fun a b => c a b * (vhat a * (1 + θ a)), ?_, fun a b => ?_⟩
    · rw [hseq, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.add_apply, hθe a, hc_sum a, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    · have hva : IsRelPert m.u (k + n) (v a) (vhat a * (1 + θ a)) :=
        (hv a).trans hu0 (hlt _ (by omega)) ⟨θ a, hθb a, rfl⟩
      have := (hc_rel a b).mul hu0 (k := 2 * k + n + 1) (j := k + n) (hlt _ (by omega)) hva
      rwa [show 2 * k + n + 1 + (k + n) = 3 * k + 2 * n + 1 by ring] at this
  -- `t̂`
  obtain ⟨δ₁, hδ₁, ht₁eq⟩ := ht₁.exists_delta
  obtain ⟨δ₂, hδ₂, hteq⟩ := ht.exists_delta
  set f := βhat * (1 + δ₁) * (1 + δ₂) / 2 with hf_def
  have hf : IsRelPert m.u (k + 2) (β / 2) f := by
    obtain ⟨θ, hθ, hθe⟩ := (hβ.mul_one_add hu0 (hlt (k + 1) (by omega)) hδ₁).mul_one_add
      hu0 (hlt (k + 1 + 1) (by omega)) hδ₂
    exact ⟨θ, hθ, by rw [hf_def, hθe]; ring⟩
  have hts : that = f * shat := by rw [hteq, ht₁eq, hf_def]; ring
  -- `τ̂_i = fl(t̂ v̂_i)` and `ŵ_i`
  choose τ hτ hwhat using hw
  choose δ₃ hδ₃ hτeq using fun i => (hτ i).exists_delta
  choose δ₄ hδ₄ hweq using fun i => (hwhat i).exists_delta
  have hτrel : ∀ i a b, IsRelPert m.u (5 * k + 2 * n + 4)
      (β / 2 * (β * B a b * v b * v a) * v i) (f * e a b * (vhat i * (1 + δ₃ i))) :=
    fun i a b => by
    have h1 := hf.mul hu0 (k := k + 2) (j := 3 * k + 2 * n + 1) (hlt _ (by omega)) (he_rel a b)
    have h2 := (hv i).mul_one_add hu0 (hlt (k + 1) (by omega)) (hδ₃ i)
    have h3 := h1.mul hu0 (k := k + 2 + (3 * k + 2 * n + 1)) (j := k + 1) (hlt _ (by omega)) h2
    rwa [show k + 2 + (3 * k + 2 * n + 1) + (k + 1) = 5 * k + 2 * n + 4 by ring] at h3
  have hτsum : ∀ i, τ i = ∑ a, ∑ b, f * e a b * (vhat i * (1 + δ₃ i)) := fun i => by
    rw [hτeq i, hts, he_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  -- the exact quantities and their sizes
  set p : ι → ℝ := fun i => ∑ j, β * B i j * v j with hp_def
  set tv : ι → ℝ := fun i => ∑ a, ∑ b, β / 2 * (β * B a b * v b * v a) * v i with htv_def
  set w : ι → ℝ := fun i => p i - tv i with hw_def
  set Bv : ι → ℝ := fun i => ∑ j, |B i j| * |v j| with hBv_def
  set Q : ℝ := ∑ a, |v a| * Bv a with hQ_def
  set W : ι → ℝ := fun i => |β| * Bv i + |β| * |β| * Q / 2 * |v i| with hW_def
  have hBv0 : ∀ i, 0 ≤ Bv i := fun i => Finset.sum_nonneg fun j _ => by positivity
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hBv0 a)
  have hW0 : ∀ i, 0 ≤ W i := fun i => by have := hBv0 i; positivity
  have hpabs : ∀ i, ∑ j, |β * B i j * v j| = |β| * Bv i := fun i => by
    rw [hBv_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_mul]; ring
  have htabs : ∀ i, ∑ a, ∑ b, |β / 2 * (β * B a b * v b * v a) * v i| =
      |β| * |β| * Q / 2 * |v i| := fun i => by
    rw [hQ_def, hBv_def]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_two]
    ring
  set γA := gamma m.u (2 * k + n + 1) with hγA_def
  set γC := gamma m.u (5 * k + 2 * n + 4) with hγC_def
  have hγAC : γA ≤ γC := gamma_mono hu0 (by omega) (hlt _ (by omega))
  have hγA0 : 0 ≤ γA := hγ _ (by omega)
  have hperr : ∀ i, |phat i - p i| ≤ γA * (|β| * Bv i) := fun i => by
    rw [hc_sum i, ← hpabs i]
    exact abs_sum_sub_sum_le (hc_rel i)
  have hpsz : ∀ i, |p i| ≤ |β| * Bv i := fun i => by
    rw [← hpabs i]
    exact Finset.abs_sum_le_sum_abs _ _
  have hτerr : ∀ i, |τ i - tv i| ≤ γC * (|β| * |β| * Q / 2 * |v i|) := fun i => by
    rw [hτsum i, ← htabs i, Finset.mul_sum, htv_def]
    simp only
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    exact (abs_sum_sub_sum_le (hτrel i a)).trans_eq rfl
  have htsz : ∀ i, |tv i| ≤ |β| * |β| * Q / 2 * |v i| := fun i => by
    rw [← htabs i]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
  set g := 5 * k + 2 * n + 5 with hg_def
  have hwerr : ∀ i, |what i - w i| ≤ gamma m.u g * W i := fun i => by
    rw [hweq i]
    have hstep : γC * (1 + m.u) + m.u ≤ gamma m.u g :=
      gamma_mul_one_add_add_le hu0 hu1 (hlt _ (by omega))
    have hX0 : 0 ≤ |β| * Bv i := by have := hBv0 i; positivity
    exact (abs_sub_mul_one_add_sub_le hγA0 hγAC hX0 (by have := hQ0; positivity) (hperr i)
      (hτerr i) (hpsz i) (htsz i) (hδ₄ i)).trans (mul_le_mul_of_nonneg_right hstep (hW0 i))
  have hwsz : ∀ i, |w i| ≤ W i := fun i =>
    (abs_sub _ _).trans (add_le_add (hpsz i) (htsz i))
  -- every entry
  have hentry : ∀ i j, |B' i j - (B i j - v i * w j - w i * v j)| ≤
      gamma m.u L * (|B i j| + |v i| * W j + W i * |v j|) := fun i j => by
    obtain ⟨r, s, hrs, a, b, c', ha, hb, hc, hbij⟩ := hent i j
    have key := abs_rounds_sub_sub_sub_le (k := k) (g := g) (hlt _ (by omega)) (hv r) (hv s)
      (hwerr r) (hwerr s) (hwsz r) (hwsz s) ha hb hc hbij
    rw [show g + k + 3 = L by omega] at key
    rcases hrs with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · rwa [hr, hs] at key
    · rw [hr, hs] at key
      have hBji : B j i = B i j := congrFun (congrFun hB i) j
      rw [hBji] at key
      convert key using 2
      · ring
      · ring
  -- the Frobenius norm
  have hPBP : (1 - β • vecMulVec v v) * B * (1 - β • vecMulVec v v) =
      B - vecMulVec v w - vecMulVec w v := by
    have hweq' : β • (B *ᵥ v) - (β * (v ⬝ᵥ β • (B *ᵥ v)) / 2) • v = w := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw_def, hp_def, htv_def, mulVec,
        dotProduct, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have h := Matrix.conj_one_sub_smul_vecMulVec_eq_sub (R := ℝ) two_ne_zero
      (B := B) (by rwa [conjTranspose_eq_transpose_of_trivial]) v (β := β) (star_trivial β)
      (p := β • (B *ᵥ v)) (w := w) rfl (by rw [star_trivial]; exact hweq'.symm)
    simpa only [star_trivial] using h
  have hE : ‖B' - (1 - β • vecMulVec v v) * B * (1 - β • vecMulVec v v)‖ ≤
      gamma m.u L * (‖B‖ + 2 * (‖(toLp 2 (fun i => |v i|) : EuclideanSpace ℝ ι)‖ *
        ‖(toLp 2 W : EuclideanSpace ℝ ι)‖)) := by
    rw [hPBP]
    refine frobenius_norm_le_of_forall_abs_le_add_vecMulVec (hγ L le_rfl)
      (fun i => abs_nonneg _) hW0 fun i j => ?_
    simp only [Matrix.sub_apply, vecMulVec_apply]
    convert hentry i j using 2
  refine hE.trans ?_
  -- the sizes: `‖v‖₂ ‖W‖₂ ≤ 4 ‖B‖_F`
  set x := ‖(toLp 2 v : EuclideanSpace ℝ ι)‖ with hx_def
  have hx0 : 0 ≤ x := norm_nonneg _
  have hvabs : ‖(toLp 2 (fun i => |v i|) : EuclideanSpace ℝ ι)‖ = x := norm_toLp_abs v
  have hbx : |β| * x ^ 2 ≤ 2 := by rw [hx_def, ← dotProduct_self_eq_norm_sq]; exact hP
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg _
  have hBvn : ‖(toLp 2 Bv : EuclideanSpace ℝ ι)‖ ≤ ‖B‖ * x := by
    have h1 := frobenius_norm_mulVec_le (B.map abs) (fun i => |v i|)
    rw [frobenius_norm_map_eq B abs fun a => by simp] at h1
    rw [← hvabs]
    exact h1
  have hQle : Q ≤ x * (‖B‖ * x) := by
    have h1 := abs_dotProduct_abs_le (fun i => |v i|) Bv
    have h2 : |(fun i => |v i|)| ⬝ᵥ |Bv| = Q := by
      rw [hQ_def, dotProduct]
      exact Finset.sum_congr rfl fun a _ => by
        simp only [Pi.abs_apply, abs_abs, abs_of_nonneg (hBv0 a)]
    rw [h2, hvabs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hBvn hx0)
  have hWn : ‖(toLp 2 W : EuclideanSpace ℝ ι)‖ ≤
      |β| * ‖(toLp 2 Bv : EuclideanSpace ℝ ι)‖ + |β| * |β| * Q / 2 * x := by
    have := norm_toLp_le_of_abs_le_add (z := W) (b := Bv) (v := v) (abs_nonneg β)
      (by positivity : 0 ≤ |β| * |β| * Q / 2) fun i => by
        rw [abs_of_nonneg (hW0 i), abs_of_nonneg (hBv0 i)]
    exact this
  have hxW : x * ‖(toLp 2 W : EuclideanSpace ℝ ι)‖ ≤ 4 * ‖B‖ :=
    mul_le_four_mul_of_le (abs_nonneg β) hx0 hB0 hbx hBvn hQle hWn
  rw [hvabs]
  have hγL := hγ L le_rfl
  calc gamma m.u L * (‖B‖ + 2 * (x * ‖(toLp 2 W : EuclideanSpace ℝ ι)‖))
      ≤ gamma m.u L * (9 * ‖B‖) := mul_le_mul_of_nonneg_left (by linarith) hγL
    _ = 9 * gamma m.u L * ‖B‖ := by ring

end SymmRankTwo

/-! ### The Householder reductions, for any reflector formula -/

section Pert

open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-- **One step of the Householder reduction to Hessenberg form, for a given reflector formula and a
given application of the reflector** (step $k$ of [golub2013matrix], Algorithm 7.4.2, and of
[quarteroni2000numerical], Program 29). Let $A, B \in \mathbb{R}^{N \times N}$ with $k + 1 < N$,
let $T = \{i : k + 1 \le i\}$ be the active rows, and let $x$ be the tail of column $k$ of $A$
on $T$. The matrix $B$ is a computed step from $A$ if there are $(\hat v, \hat\beta)$ and an
intermediate matrix $C$ such that:

* the reflector data satisfy $\mathrm{Refl}(x, \hat v, \hat\beta)$;
* for every column $j \ge k$, column $j$ of $C$ on $T$ is a computed application
  $\mathrm{App}(\hat\beta, \hat v)$ to column $j$ of $A$ on $T$, except that the entries of
  column $k$ in the rows $i \ge k + 2$ are $0$;
* $C_{ij} = A_{ij}$ for the rows $i < k + 1$ and for the columns $j < k$;
* for every row $i$, row $i$ of $B$ on the columns of $T$ is a computed application
  $\mathrm{App}(\hat\beta, \hat v)$ to row $i$ of $C$ on the columns of $T$;
* $B_{ij} = C_{ij}$ for the columns $j < k + 1$.

The zeroed entries are never read again. Rows and columns outside $T$ are not rounded again,
since no program touches them. `FloatingPoint.RoundsHessenbergStepPert` (any reflector formula,
the association of [golub2013matrix]) and `FloatingPoint.RoundsHessenbergStep` (the vector and
the association of [higham2002accuracy]) are instances. -/
def RoundsHessenbergStepOf {k : ℕ} (hk : k + 1 < N)
    (Refl : ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → ℝ →
      Prop)
    (App : ℝ → ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) →
      ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → Prop)
    (A B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (vhat : {i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) (βhat : ℝ) (C : Matrix (Fin N) (Fin N) ℝ),
    Refl (fun i : {i : Fin N // k + 1 ≤ (i : ℕ)} => A i ⟨k, by omega⟩) vhat βhat ∧
    (∀ j : Fin N, k ≤ (j : ℕ) → ∃ y : {i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ,
      App βhat vhat (fun i : {i : Fin N // k + 1 ≤ (i : ℕ)} => A i j) y ∧
      ∀ i : {i : Fin N // k + 1 ≤ (i : ℕ)},
        C i j = if (j : ℕ) = k ∧ k + 2 ≤ (i : ℕ) then 0 else y i) ∧
    (∀ i j : Fin N, ((i : ℕ) < k + 1 ∨ (j : ℕ) < k) → C i j = A i j) ∧
    (∀ i : Fin N, ∃ z : {i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ,
      App βhat vhat (fun j : {i : Fin N // k + 1 ≤ (i : ℕ)} => C i j) z ∧
      ∀ j : {i : Fin N // k + 1 ≤ (i : ℕ)}, B i j = z j) ∧
    (∀ i j : Fin N, (j : ℕ) < k + 1 → B i j = C i j)

/-- A computed step keeps the reduced columns: if $A$ vanishes below the first subdiagonal in the
columns $j < k$, then $B$ vanishes below the first subdiagonal in the columns $j < k + 1$. -/
theorem RoundsHessenbergStepOf.apply_eq_zero {k : ℕ} {hk : k + 1 < N}
    {Refl : ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → ℝ →
      Prop}
    {App : ℝ → ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) →
      ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → Prop} {A B : Matrix (Fin N) (Fin N) ℝ}
    (h : RoundsHessenbergStepOf hk Refl App A B)
    (hA : A.IsUpperHessenbergInCols k) (i j : Fin N)
    (hj : (j : ℕ) < k + 1) (hij : (j : ℕ) + 1 < (i : ℕ)) : B i j = 0 := by
  obtain ⟨vhat, βhat, C, -, hcol, hCA, -, hBC⟩ := h
  rw [hBC i j hj]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | hjk
  · rw [hCA i j (Or.inr hjk)]
    exact hA i j hjk hij
  · obtain ⟨y, -, hC⟩ := hcol j hjk.ge
    have := hC ⟨i, by omega⟩
    rw [ite_eq_left ⟨hjk, by simp; omega⟩] at this
    exact this

/-- **The backward error of one computed step of the Householder reduction to Hessenberg form, for a
given reflector formula and a given application.** Let $\varepsilon \ge 0$, and assume:

* every output $(\hat v, \hat\beta)$ of $\mathrm{Refl}$ for $x$ is reflector data of order $K$
  for $x$, the pivot $k + 1$ and some target (`FloatingPoint.IsReflectorPert`);
* every computed application $\mathrm{App}(\hat\beta, \hat v)$ to $b$, where
  $(\hat\beta, \hat v)$ are relative perturbations of order $K$ of exact data $(\beta, v)$ with
  $|\beta| \, v^T v \le 2$, is within $\varepsilon \|b\|_2$ of $(I - \beta v v^T) b$ in the
  Euclidean norm, as in Lemma 19.2 of [higham2002accuracy].

If $A$ vanishes below the first subdiagonal in the columns $j < k$ and $B$ is a computed step
from $A$, then there is a symmetric orthogonal $P$ that agrees with the identity in the rows
$i < k + 1$ with
$$\|B - P A P\|_F \le ((1 + \varepsilon)^2 - 1) \|A\|_F.$$

The matrix $P$ is the exact reflector of the step, extended by the identity. The bounds on each
column and on each row of the active block combine through the orthogonal invariance of the
Frobenius norm. -/
theorem RoundsHessenbergStepOf.frobenius_norm_sub_le {u : ℝ} {K k : ℕ} {hk : k + 1 < N}
    {Refl : ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → ℝ →
      Prop}
    {App : ℝ → ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) →
      ({i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) → Prop} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hRefl : ∀ x vhat βhat, Refl x vhat βhat →
      ∃ c, IsReflectorPert u K x ⟨⟨k + 1, hk⟩, le_rfl⟩ c vhat βhat)
    (hApp : ∀ (β βhat : ℝ) (v vhat b y : {i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ),
      IsRelPert u K β βhat → (∀ i, IsRelPert u K (v i) (vhat i)) → |β| * (v ⬝ᵥ v) ≤ 2 →
      App βhat vhat b y →
      ‖(toLp 2 (y - (1 - β • vecMulVec v v) *ᵥ b) :
        EuclideanSpace ℝ {i : Fin N // k + 1 ≤ (i : ℕ)})‖ ≤
        ε * ‖(toLp 2 b : EuclideanSpace ℝ {i : Fin N // k + 1 ≤ (i : ℕ)})‖)
    {A B : Matrix (Fin N) (Fin N) ℝ} (h : RoundsHessenbergStepOf hk Refl App A B)
    (hA : A.IsUpperHessenbergInCols k) :
    ∃ P ∈ Matrix.orthogonalGroup (Fin N) ℝ, Pᵀ = P ∧
      (∀ i j : Fin N, (i : ℕ) < k + 1 → P i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j) ∧
      ‖B - P * A * P‖ ≤ ((1 + ε) ^ 2 - 1) * ‖A‖ := by
  obtain ⟨vhat, βhat, C, hrefl, hcol, hCA, hrow, hBC⟩ := h
  obtain ⟨c, v, β, hPorth, hPx, hβv, hβ, hv⟩ := hRefl _ _ _ hrefl
  set P := 1 - β • vecMulVec (extendByZero (fun i : Fin N => k + 1 ≤ (i : ℕ)) v)
    (extendByZero (fun i : Fin N => k + 1 ≤ (i : ℕ)) v) with hP_def
  have hPo : P ∈ Matrix.orthogonalGroup (Fin N) ℝ :=
    one_sub_smul_vecMulVec_extendByZero_mem_orthogonalGroup hPorth
  have hPs : Pᵀ = P := transpose_one_sub_smul_vecMulVec _ _
  have happly : ∀ b y : {i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ, App βhat vhat b y →
      ‖(toLp 2 (y - (1 - β • vecMulVec v v) *ᵥ b) :
        EuclideanSpace ℝ {i : Fin N // k + 1 ≤ (i : ℕ)})‖ ≤
        ε * ‖(toLp 2 b : EuclideanSpace ℝ {i : Fin N // k + 1 ≤ (i : ℕ)})‖ := fun b y hy =>
    hApp β βhat v vhat b y hβ hv hβv hy
  -- the column sweep
  have hcolb : ∀ j, ‖(toLp 2 ((C - P * A).col j) : EuclideanSpace ℝ (Fin N))‖ ≤
      ε * ‖(toLp 2 (A.col j) : EuclideanSpace ℝ (Fin N))‖ := fun j => by
    rw [col_sub_mul]
    rcases lt_or_ge (j : ℕ) k with hj | hj
    · have hzero : (fun b : {i : Fin N // k + 1 ≤ (i : ℕ)} => A.col j b) = 0 := funext fun b => by
        rw [col_apply, hA b j hj (by omega), Pi.zero_apply]
      refine norm_sub_one_sub_smul_vecMulVec_extendByZero_mulVec_le hε0 (y := 0)
        (fun r _ => hCA r j (Or.inr hj)) (fun a => ?_) ?_
      · change |C a j - _| ≤ _
        rw [hCA a j (Or.inr hj), hA a j hj (by omega), hzero]
        simp
      · rw [hzero]
        simp
    · obtain ⟨y, hy, hCy⟩ := hcol j hj
      refine norm_sub_one_sub_smul_vecMulVec_extendByZero_mulVec_le hε0 (y := y)
        (fun r hr => hCA r j (Or.inl (not_le.1 hr))) (fun a => ?_) (happly _ _ hy)
      rw [col_apply, hCy a]
      split_ifs with hc
      · have hjk : j = ⟨k, by omega⟩ := Fin.ext hc.1
        have hx : (fun b : {i : Fin N // k + 1 ≤ (i : ℕ)} => A.col j b) =
            fun b : {i : Fin N // k + 1 ≤ (i : ℕ)} => A b ⟨k, by omega⟩ := by
          funext b
          simp only [col_apply]
          exact congrArg (A b) hjk
        have hne : a ≠ ⟨⟨k + 1, hk⟩, le_rfl⟩ := fun e => by
          have := congrArg (fun b : {i : Fin N // k + 1 ≤ (i : ℕ)} => ((b : Fin N) : ℕ)) e
          simp only at this
          omega
        rw [hx, hPx, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
        simp
      · exact le_rfl
  -- the row sweep
  have hrowb : ∀ i, ‖(toLp 2 ((B - C * P).row i) : EuclideanSpace ℝ (Fin N))‖ ≤
      ε * ‖(toLp 2 (C.row i) : EuclideanSpace ℝ (Fin N))‖ := fun i => by
    rw [row_sub_mul, hPs]
    obtain ⟨z, hz, hBz⟩ := hrow i
    refine norm_sub_one_sub_smul_vecMulVec_extendByZero_mulVec_le hε0 (y := z)
      (fun r hr => hBC i r (not_le.1 hr)) (fun a => ?_) (happly _ _ hz)
    rw [row_apply, hBz a]
  refine ⟨P, hPo, hPs, fun i j hi =>
    one_sub_smul_vecMulVec_extendByZero_apply_of_not β v (not_le.2 hi) j, ?_⟩
  clear_value P
  exact frobenius_norm_sub_mul_mul_le_of_col_of_row hPo hε0 hcolb hrowb

/-- **Wilkinson's bound from the bounds on each step** of a Householder reduction to Hessenberg form
([higham2002accuracy] Theorem 19.4, [golub2013matrix] §7.4.3). Let $\varepsilon \ge 0$ with
$2 (N - 2) \varepsilon < 1$, and let $\hat A_0, \hat A_1, \dots \in \mathbb{R}^{N \times N}$.
Assume that for every step $k < N - 2$ with $\hat A_k$ upper Hessenberg in the columns $j < k$:

* $\hat A_{k+1}$ is upper Hessenberg in the columns $j < k + 1$;
* there is a symmetric orthogonal $P$ with $\|\hat A_{k+1} - P \hat A_k P\|_F \le ((1 +
  \varepsilon)^2 - 1) \|\hat A_k\|_F$.

Then $\hat A_{N-2}$ is upper Hessenberg, and there are an orthogonal $Q$ and an $E$ with
$$\hat A_{N-2} = Q^T (\hat A_0 + E) Q, \qquad \|E\|_F \le \gamma_{2(N-2)}(\varepsilon) \|\hat
  A_0\|_F,$$
where $\gamma_r(\varepsilon) = r \varepsilon / (1 - r \varepsilon)$. The index $2 (N - 2)$
counts the two sweeps of each step. -/
theorem exists_hessenbergReduce_eq_of_forall_step {Ahat : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℝ} (hε0 : 0 ≤ ε) (hr : ((2 * (N - 2) : ℕ) : ℝ) * ε < 1)
    (hz : ∀ k, k < N - 2 →
      (Ahat k).IsUpperHessenbergInCols k → (Ahat (k + 1)).IsUpperHessenbergInCols (k + 1))
    (hb : ∀ k, k < N - 2 →
      (Ahat k).IsUpperHessenbergInCols k →
      ∃ P ∈ Matrix.orthogonalGroup (Fin N) ℝ, Pᵀ = P ∧
        ‖Ahat (k + 1) - P * Ahat k * P‖ ≤ ((1 + ε) ^ 2 - 1) * ‖Ahat k‖) :
    (Ahat (N - 2)).IsUpperHessenberg ∧ ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      ∃ E : Matrix (Fin N) (Fin N) ℝ, Ahat (N - 2) = Qᵀ * (Ahat 0 + E) * Q ∧
        ‖E‖ ≤ gamma ε (2 * (N - 2)) * ‖Ahat 0‖ := by
  have hhess : ∀ k, k ≤ N - 2 → (Ahat k).IsUpperHessenbergInCols k := by
    intro k
    induction k with
    | zero => exact fun _ => isUpperHessenbergInCols_zero _
    | succ k ih => exact fun hk => hz k (by omega) (ih (by omega))
  refine ⟨(hhess (N - 2) le_rfl).isUpperHessenberg le_rfl, ?_⟩
  have hε'0 : 0 ≤ (1 + ε) ^ 2 - 1 := by nlinarith
  obtain ⟨Q, hQ, E, hE, hEn⟩ := exists_eq_transpose_mul_add_mul_of_forall_step hε'0 (N - 2)
    fun k hk => hb k hk (hhess k hk.le)
  refine ⟨Q, hQ, E, hE, hEn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have hpow : (1 + ((1 + ε) ^ 2 - 1)) ^ (N - 2) = (1 + ε) ^ (2 * (N - 2)) := by
    rw [add_sub_cancel, pow_mul]
  rw [hpow]
  exact one_add_pow_sub_one_le_gamma hε0 hr

/-- **One step of the Householder reduction to Hessenberg form in the association of
[golub2013matrix], for any reflector-vector formula** (Algorithm 7.4.2, step $k$). It is
`FloatingPoint.RoundsHessenbergStepOf` in which the reflector data are reflector data of order
$K$ (`FloatingPoint.IsReflectorPert`) for the tail of column $k$, the pivot $k + 1$ and some
target, and every update is `FloatingPoint.RoundsHouseholderApplyScaled`. -/
def RoundsHessenbergStepPert (m : RoundingModel ℝ) (K : ℕ) {k : ℕ} (hk : k + 1 < N)
    (A B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  RoundsHessenbergStepOf hk
    (fun x vhat βhat => ∃ c, IsReflectorPert m.u K x ⟨⟨k + 1, hk⟩, le_rfl⟩ c vhat βhat)
    (RoundsHouseholderApplyScaled m) A B

/-- **The Householder reduction to Hessenberg form, for any reflector formula**: $\hat A_0 = A$, and
$\hat A_{k+1}$ is a computed step `FloatingPoint.RoundsHessenbergStepPert` from $\hat A_k$ for
each of the $N - 2$ steps $k < N - 2$. -/
def RoundsHessenbergReducePert (m : RoundingModel ℝ) (K : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (Ahat : ℕ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Ahat 0 = A ∧ ∀ k (hk : k < N - 2),
    RoundsHessenbergStepPert m K (show k + 1 < N by omega) (Ahat k) (Ahat (k + 1))

/-- A computed step of `FloatingPoint.RoundsHessenbergStepPert` keeps the reduced columns: if $A$
vanishes below the first subdiagonal in the columns $j < k$, then $B$ vanishes below the first
subdiagonal in the columns $j < k + 1$. -/
theorem RoundsHessenbergStepPert.apply_eq_zero {m : RoundingModel ℝ} {K k : ℕ}
    {hk : k + 1 < N} {A B : Matrix (Fin N) (Fin N) ℝ} (h : RoundsHessenbergStepPert m K hk A B)
    (hA : A.IsUpperHessenbergInCols k) (i j : Fin N)
    (hj : (j : ℕ) < k + 1) (hij : (j : ℕ) + 1 < (i : ℕ)) : B i j = 0 :=
  RoundsHessenbergStepOf.apply_eq_zero h hA i j hj hij

/-- **The backward error of one computed step of the Householder reduction to Hessenberg form, for
any reflector formula.** Let $(3K + N + 3) u < 1$ and $\varepsilon = 3 \gamma_{3K+N+3}$. If $A$
vanishes below the first subdiagonal in the columns $j < k$ and $B$ is a computed step
`FloatingPoint.RoundsHessenbergStepPert` from $A$, then there is a symmetric orthogonal $P$ that
agrees with the identity in the rows $i < k + 1$ with
$$\|B - P A P\|_F \le ((1 + \varepsilon)^2 - 1) \|A\|_F.$$

This is `FloatingPoint.RoundsHessenbergStepOf.frobenius_norm_sub_le` with Lemma 19.2 of
[higham2002accuracy] (`FloatingPoint.norm_sub_le_of_roundsHouseholderApplyScaled`) on the active
block. -/
theorem RoundsHessenbergStepPert.frobenius_norm_sub_le {m : RoundingModel ℝ} {K : ℕ}
    (hcard : ((3 * K + N + 3 : ℕ) : ℝ) * m.u < 1) {k : ℕ} {hk : k + 1 < N}
    {A B : Matrix (Fin N) (Fin N) ℝ} (h : RoundsHessenbergStepPert m K hk A B)
    (hA : A.IsUpperHessenbergInCols k) :
    ∃ P ∈ Matrix.orthogonalGroup (Fin N) ℝ, Pᵀ = P ∧
      (∀ i j : Fin N, (i : ℕ) < k + 1 → P i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j) ∧
      ‖B - P * A * P‖ ≤ ((1 + 3 * gamma m.u (3 * K + N + 3)) ^ 2 - 1) * ‖A‖ := by
  have hu0 := m.u_nonneg
  have hTcard : Fintype.card {i : Fin N // k + 1 ≤ (i : ℕ)} ≤ N :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hcardT :
      ((3 * K + Fintype.card {i : Fin N // k + 1 ≤ (i : ℕ)} + 3 : ℕ) : ℝ) * m.u < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hu0).trans_lt hcard
  exact RoundsHessenbergStepOf.frobenius_norm_sub_le
    (by have := gamma_nonneg hu0 hcard; positivity) (fun _ _ _ h => h)
    (fun _ _ _ _ _ _ hβ hv hβv hy =>
      (norm_sub_le_of_roundsHouseholderApplyScaled hcardT hβ hv hβv hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (gamma_mono hu0 (by omega) hcard) (by norm_num)) (norm_nonneg _))) h hA

/-- **Backward stability of the Householder reduction to Hessenberg form, for any reflector
formula** ([golub2013matrix] §7.4.3, citing Wilkinson; [higham2002accuracy] Theorem 19.4). Let
$(3K + N + 3) u < 1$ and $2 (N - 2) \varepsilon < 1$, where $\varepsilon = 3 \gamma_{3K+N+3}$.
If $\hat A$ is a computed reduction of $A$ (`FloatingPoint.RoundsHessenbergReducePert`), then
$\hat H = \hat A_{N-2}$ is upper Hessenberg, and there are an orthogonal $Q$ and an $E$ with
$$\hat H = Q^T (A + E) Q, \qquad \|E\|_F \le \gamma_{2(N-2)}(\varepsilon) \|A\|_F,$$
where $\gamma_r(\varepsilon) = r \varepsilon / (1 - r \varepsilon)$. This is the bound
$c n^2 u \|A\|_F$ of the source, with an explicit $c$. -/
theorem exists_roundsHessenbergReducePert_eq {m : RoundingModel ℝ} {K : ℕ}
    (hcard : ((3 * K + N + 3 : ℕ) : ℝ) * m.u < 1)
    (hr : ((2 * (N - 2) : ℕ) : ℝ) * (3 * gamma m.u (3 * K + N + 3)) < 1)
    {A : Matrix (Fin N) (Fin N) ℝ} {Ahat : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (h : RoundsHessenbergReducePert m K A Ahat) :
    (Ahat (N - 2)).IsUpperHessenberg ∧ ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      ∃ E : Matrix (Fin N) (Fin N) ℝ, Ahat (N - 2) = Qᵀ * (A + E) * Q ∧
        ‖E‖ ≤ gamma (3 * gamma m.u (3 * K + N + 3)) (2 * (N - 2)) * ‖A‖ := by
  obtain ⟨rfl, hstep⟩ := h
  exact exists_hessenbergReduce_eq_of_forall_step
    (by have := gamma_nonneg m.u_nonneg hcard; positivity) hr
    (fun k hk hA => (hstep k hk).apply_eq_zero hA) fun k hk hA => by
      obtain ⟨P, hP, hPs, -, hb⟩ := (hstep k hk).frobenius_norm_sub_le hcard hA
      exact ⟨P, hP, hPs, hb⟩

/-- **One step of the Householder reduction to Hessenberg form in the operation order of
[higham2002accuracy]** ([quarteroni2000numerical] §5.6.2, Program 29, step $k$, in the
conventions of [higham2002accuracy], Theorem 19.4). It is `FloatingPoint.RoundsHessenbergStepOf`
in which the reflector data are the computed Householder vector
`FloatingPoint.RoundsHouseholderVector` of the tail of column $k$ for the pivot $k + 1$, and
every update is `FloatingPoint.RoundsHouseholderApply`. -/
def RoundsHessenbergStep (m : RoundingModel ℝ) {k : ℕ} (hk : k + 1 < N)
    (A B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  RoundsHessenbergStepOf hk
    (fun x vhat βhat => RoundsHouseholderVector m x ⟨⟨k + 1, hk⟩, le_rfl⟩ vhat βhat)
    (RoundsHouseholderApply m) A B

/-- **The Householder reduction to Hessenberg form in floating-point arithmetic**
([quarteroni2000numerical] §5.6.2, Program 29): $\hat A_0 = A$, and $\hat A_{k+1}$ is a computed
step `FloatingPoint.RoundsHessenbergStep` from $\hat A_k$ for each of the $N - 2$ steps
$k < N - 2$. The computed Hessenberg matrix is $\hat H = \hat A_{N-2}$. -/
def RoundsHessenbergReduce (m : RoundingModel ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (Ahat : ℕ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Ahat 0 = A ∧ ∀ k (hk : k < N - 2),
    RoundsHessenbergStep m (show k + 1 < N by omega) (Ahat k) (Ahat (k + 1))

/-- A computed step of `FloatingPoint.RoundsHessenbergStep` keeps the reduced columns: if $A$
vanishes below the first subdiagonal in the columns $j < k$, then $B$ vanishes below the first
subdiagonal in the columns $j < k + 1$. -/
theorem RoundsHessenbergStep.apply_eq_zero {m : RoundingModel ℝ} {k : ℕ} {hk : k + 1 < N}
    {A B : Matrix (Fin N) (Fin N) ℝ} (h : RoundsHessenbergStep m hk A B)
    (hA : A.IsUpperHessenbergInCols k) (i j : Fin N)
    (hj : (j : ℕ) < k + 1) (hij : (j : ℕ) + 1 < (i : ℕ)) : B i j = 0 :=
  RoundsHessenbergStepOf.apply_eq_zero h hA i j hj hij

/-- **The backward error of one computed step of the Householder reduction to Hessenberg form.** Let
$(13N + 27) u < 1$ and $\varepsilon = 3 \gamma_{13N+27}$. If $A$ vanishes below the first
subdiagonal in the columns $j < k$ and $B$ is a computed step
`FloatingPoint.RoundsHessenbergStep` from $A$, then there is a symmetric orthogonal $P$ that
agrees with the identity in the rows $i < k + 1$ with
$$\|B - P A P\|_F \le ((1 + \varepsilon)^2 - 1) \|A\|_F.$$

This is `FloatingPoint.RoundsHessenbergStepOf.frobenius_norm_sub_le` with the computed vector as
reflector data of order $4N + 8$ (Lemma 19.1,
`FloatingPoint.RoundsHouseholderVector.isReflectorPert`) and Lemma 19.2
(`FloatingPoint.norm_sub_le_of_roundsHouseholderApply`); $3 (4N + 8) + N + 3 = 13N + 27$. -/
theorem RoundsHessenbergStep.frobenius_norm_sub_le {m : RoundingModel ℝ}
    (hcard : ((13 * N + 27 : ℕ) : ℝ) * m.u < 1) {k : ℕ} {hk : k + 1 < N}
    {A B : Matrix (Fin N) (Fin N) ℝ} (h : RoundsHessenbergStep m hk A B)
    (hA : A.IsUpperHessenbergInCols k) :
    ∃ P ∈ Matrix.orthogonalGroup (Fin N) ℝ, Pᵀ = P ∧
      (∀ i j : Fin N, (i : ℕ) < k + 1 → P i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j) ∧
      ‖B - P * A * P‖ ≤ ((1 + 3 * gamma m.u (13 * N + 27)) ^ 2 - 1) * ‖A‖ := by
  have hu0 := m.u_nonneg
  have hTcard : Fintype.card {i : Fin N // k + 1 ≤ (i : ℕ)} ≤ N :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hcard4 : ((4 * Fintype.card {i : Fin N // k + 1 ≤ (i : ℕ)} + 8 : ℕ) : ℝ) * m.u < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hu0).trans_lt hcard
  have hcardN : ((4 * N + 8 : ℕ) : ℝ) * m.u < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hu0).trans_lt hcard
  have hcardT : ((3 * (4 * N + 8) + Fintype.card {i : Fin N // k + 1 ≤ (i : ℕ)} + 3 : ℕ) : ℝ) *
      m.u < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hu0).trans_lt hcard
  exact RoundsHessenbergStepOf.frobenius_norm_sub_le (K := 4 * N + 8)
    (by have := gamma_nonneg hu0 hcard; positivity)
    (fun _ _ _ h => ⟨_, IsReflectorPert.mono hu0 (by omega) hcardN
      (RoundsHouseholderVector.isReflectorPert hcard4 h)⟩)
    (fun _ _ _ _ _ _ hβ hv hβv hy =>
      (norm_sub_le_of_roundsHouseholderApply hcardT hβ hv hβv hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (gamma_mono hu0 (by omega) hcard) (by norm_num)) (norm_nonneg _))) h hA

/-- **(5.46) of [quarteroni2000numerical], with explicit constants**: Wilkinson's backward error
bound for the Householder reduction to Hessenberg form ([higham2002accuracy] §19.10). Let
$(13N + 27) u < 1$ and $2 (N - 2) \varepsilon < 1$, where $\varepsilon = 3 \gamma_{13N+27}$. If
$\hat A$ is a computed reduction of $A$ (`FloatingPoint.RoundsHessenbergReduce`), then
$\hat H = \hat A_{N-2}$ is upper Hessenberg, and there are an orthogonal $Q$ and an $E$ with
$$\hat H = Q^T (A + E) Q, \qquad \|E\|_F \le \gamma_{2(N-2)}(\varepsilon) \|A\|_F = \frac{2
  (N - 2) \varepsilon}{1 - 2 (N - 2) \varepsilon} \|A\|_F.$$
For small $u$, this is $c N^2 u \|A\|_F$.

The matrix $Q$ is the product of the exact reflectors of the computed tail columns, extended by
the identity. The index $2 (N - 2)$ counts the column sweep and the row sweep of each of the
$N - 2$ steps. -/
theorem exists_roundsHessenbergReduce_eq {m : RoundingModel ℝ}
    (hcard : ((13 * N + 27 : ℕ) : ℝ) * m.u < 1)
    (hr : ((2 * (N - 2) : ℕ) : ℝ) * (3 * gamma m.u (13 * N + 27)) < 1)
    {A : Matrix (Fin N) (Fin N) ℝ} {Ahat : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (h : RoundsHessenbergReduce m A Ahat) :
    (Ahat (N - 2)).IsUpperHessenberg ∧ ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      ∃ E : Matrix (Fin N) (Fin N) ℝ, Ahat (N - 2) = Qᵀ * (A + E) * Q ∧
        ‖E‖ ≤ gamma (3 * gamma m.u (13 * N + 27)) (2 * (N - 2)) * ‖A‖ := by
  obtain ⟨rfl, hstep⟩ := h
  exact exists_hessenbergReduce_eq_of_forall_step
    (by have := gamma_nonneg m.u_nonneg hcard; positivity) hr
    (fun k hk hA => (hstep k hk).apply_eq_zero hA) fun k hk hA => by
      obtain ⟨P, hP, hPs, -, hb⟩ := (hstep k hk).frobenius_norm_sub_le hcard hA
      exact ⟨P, hP, hPs, hb⟩

/-- **One step of the Householder tridiagonalization of a symmetric matrix, for any reflector
formula** ([golub2013matrix] Algorithm 8.3.1, step $k$). Let $A, B \in \mathbb{R}^{N \times N}$
with $k + 1 < N$, let $T = \{i : k + 1 \le i\}$, and let $x$ be the tail of column $k$ of $A$ on
$T$. The matrix $B$ is a computed step from $A$ if there are $(\hat v, \hat\beta)$, $\hat\sigma$
and $\hat\nu$ such that:

* $(\hat v, \hat\beta)$ is reflector data of order $K$ (`FloatingPoint.IsReflectorPert`) for
  $x$, the pivot $k + 1$ and the target $+\|x\|_2$, the sign of the source;
* $\hat\sigma = \mathrm{fl}(x^T x)$ is a `FloatingPoint.RoundsDot` and
  $\hat\nu = \mathrm{fl}(\sqrt{\hat\sigma})$;
* $B_{k+1,k} = B_{k,k+1} = \hat\nu$;
* $B_{ik} = B_{ki} = 0$ for every $i \ge k + 2$;
* the trailing block $B_{TT}$ is a computed symmetric rank-two update
  (`FloatingPoint.RoundsSymmRankTwoUpdate`) of $A_{TT}$ with the data $(\hat\beta, \hat v)$;
* $B_{ij} = A_{ij}$ when $i < k$, when $j < k$, and when $i = j = k$.

The subdiagonal entry is the computed norm, as in the source, $A(k+1, k) = \|A(k+1{:}n, k)\|_2$.
It is not the value $\mu$ inside `house`, which `house` does not return. The source leaves the
Householder vector in the entries $(i, k)$ for $i \ge k + 2$; here they are $0$, since they are
never read again. -/
def RoundsTridiagonalizeStepPert (m : RoundingModel ℝ) (K : ℕ) {k : ℕ} (hk : k + 1 < N)
    (A B : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (vhat : {i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ) (βhat σhat νhat : ℝ),
    IsReflectorPert m.u K (fun i : {i : Fin N // k + 1 ≤ (i : ℕ)} => A i ⟨k, by omega⟩)
      ⟨⟨k + 1, hk⟩, le_rfl⟩
      ‖(toLp 2 (fun i : {i : Fin N // k + 1 ≤ (i : ℕ)} => A i ⟨k, by omega⟩) :
        EuclideanSpace ℝ {i : Fin N // k + 1 ≤ (i : ℕ)})‖ vhat βhat ∧
    RoundsDot m (fun i : {i : Fin N // k + 1 ≤ (i : ℕ)} => A i ⟨k, by omega⟩)
      (fun i : {i : Fin N // k + 1 ≤ (i : ℕ)} => A i ⟨k, by omega⟩) σhat ∧
    m.Rounds (√σhat) νhat ∧
    B ⟨k + 1, hk⟩ ⟨k, by omega⟩ = νhat ∧ B ⟨k, by omega⟩ ⟨k + 1, hk⟩ = νhat ∧
    (∀ i : Fin N, k + 2 ≤ (i : ℕ) → B i ⟨k, by omega⟩ = 0 ∧ B ⟨k, by omega⟩ i = 0) ∧
    RoundsSymmRankTwoUpdate m βhat vhat
      (A.submatrix (Subtype.val : {i : Fin N // k + 1 ≤ (i : ℕ)} → Fin N) Subtype.val)
      (B.submatrix (Subtype.val : {i : Fin N // k + 1 ≤ (i : ℕ)} → Fin N) Subtype.val) ∧
    ∀ i j : Fin N, ((i : ℕ) < k ∨ (j : ℕ) < k ∨ ((i : ℕ) = k ∧ (j : ℕ) = k)) → B i j = A i j

/-- **The Householder tridiagonalization of a symmetric matrix, for any reflector formula**:
$\hat A_0 = A$, and $\hat A_{k+1}$ is a computed step
`FloatingPoint.RoundsTridiagonalizeStepPert` from $\hat A_k$ for each of the $N - 2$ steps
$k < N - 2$. -/
def RoundsTridiagonalizePert (m : RoundingModel ℝ) (K : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (Ahat : ℕ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Ahat 0 = A ∧ ∀ k (hk : k < N - 2),
    RoundsTridiagonalizeStepPert m K (show k + 1 < N by omega) (Ahat k) (Ahat (k + 1))

/-- A computed tridiagonalization step from a symmetric matrix is symmetric: the trailing block is
mirrored, the two subdiagonal entries are both $\hat\nu$, the entries of row and column $k$
beyond them are both $0$, and the other entries are copied from the symmetric $A$. -/
theorem RoundsTridiagonalizeStepPert.transpose_eq {m : RoundingModel ℝ} {K k : ℕ}
    {hk : k + 1 < N} {A B : Matrix (Fin N) (Fin N) ℝ}
    (h : RoundsTridiagonalizeStepPert m K hk A B) (hAs : Aᵀ = A) : Bᵀ = B := by
  obtain ⟨vhat, βhat, σhat, νhat, -, -, -, hB1, hB2, hB0, hupd, hcopy⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hBTs⟩ := hupd
  ext i j
  rw [transpose_apply]
  have hA' : A j i = A i j := congrFun (congrFun hAs i) j
  rcases lt_or_ge (i : ℕ) k with hi | hi
  · rw [hcopy i j (Or.inl hi), hcopy j i (Or.inr (Or.inl hi)), hA']
  rcases lt_or_ge (j : ℕ) k with hj | hj
  · rw [hcopy i j (Or.inr (Or.inl hj)), hcopy j i (Or.inl hj), hA']
  rcases eq_or_lt_of_le hi with hi | hi <;> rcases eq_or_lt_of_le hj with hj | hj
  · rw [hcopy i j (Or.inr (Or.inr ⟨hi.symm, hj.symm⟩)),
      hcopy j i (Or.inr (Or.inr ⟨hj.symm, hi.symm⟩)), hA']
  · have hi' : i = ⟨k, by omega⟩ := Fin.ext hi.symm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hj' | hj'
    · have hj'' : j = ⟨k + 1, hk⟩ := Fin.ext hj'.symm
      rw [hi', hj'', hB1, hB2]
    · rw [hi', (hB0 j hj').1, (hB0 j hj').2]
  · have hj' : j = ⟨k, by omega⟩ := Fin.ext hj.symm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with hi' | hi'
    · have hi'' : i = ⟨k + 1, hk⟩ := Fin.ext hi'.symm
      rw [hj', hi'', hB1, hB2]
    · rw [hj', (hB0 i hi').1, (hB0 i hi').2]
  · exact hBTs ⟨i, hi⟩ ⟨j, hj⟩

/-- A computed tridiagonalization step keeps the reduced columns: if $A$ vanishes below the first
subdiagonal in the columns $j < k$, then $B$ vanishes below the first subdiagonal in the columns
$j < k + 1$. -/
theorem RoundsTridiagonalizeStepPert.apply_eq_zero {m : RoundingModel ℝ} {K k : ℕ}
    {hk : k + 1 < N} {A B : Matrix (Fin N) (Fin N) ℝ}
    (h : RoundsTridiagonalizeStepPert m K hk A B)
    (hA : A.IsUpperHessenbergInCols k) (i j : Fin N)
    (hj : (j : ℕ) < k + 1) (hij : (j : ℕ) + 1 < (i : ℕ)) : B i j = 0 := by
  obtain ⟨vhat, βhat, σhat, νhat, -, -, -, -, -, hB0, -, hcopy⟩ := h
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | hjk
  · rw [hcopy i j (Or.inr (Or.inl hjk))]
    exact hA i j hjk hij
  · have : j = ⟨k, by omega⟩ := Fin.ext hjk
    rw [this]
    exact (hB0 i (by omega)).1

/-- **One computed step of the Householder tridiagonalization.** Let $(6K + 2N + 8) u < 1$, and let
$A$ be symmetric and vanish below the first subdiagonal in the columns $j < k$. If $B$ is a
computed step `FloatingPoint.RoundsTridiagonalizeStepPert` from $A$, then there is a symmetric
orthogonal $P$ with
$$\|B - P A P\|_F \le (9 \gamma_{6K+2N+8} + 2 \gamma_{N+1}) \|A\|_F.$$

The matrix $P$ is the exact reflector of the step, extended by the identity. The trailing block
is bounded by `FloatingPoint.frobenius_norm_sub_le_of_roundsSymmRankTwoUpdate`, and the two
subdiagonal entries by the error of the computed norm against $P x = \|x\|_2 e_{k+1}$. All other
entries are exact. -/
theorem RoundsTridiagonalizeStepPert.frobenius_norm_sub_le {m : RoundingModel ℝ} {K : ℕ}
    (hcard : ((6 * K + 2 * N + 8 : ℕ) : ℝ) * m.u < 1) {k : ℕ} {hk : k + 1 < N}
    {A B : Matrix (Fin N) (Fin N) ℝ} (h : RoundsTridiagonalizeStepPert m K hk A B)
    (hAs : Aᵀ = A) (hA : A.IsUpperHessenbergInCols k) :
    ∃ P ∈ Matrix.orthogonalGroup (Fin N) ℝ, Pᵀ = P ∧
      ‖B - P * A * P‖ ≤ (9 * gamma m.u (6 * K + 2 * N + 8) + 2 * gamma m.u (N + 1)) * ‖A‖ := by
  obtain ⟨vhat, βhat, σhat, νhat, ⟨v, β, hPorth, hPx, hβv, hβ, hv⟩, hσ, hν, hB1, hB2, hB0,
    hupd, hcopy⟩ := h
  have hu0 := m.u_nonneg
  have hTcard : Fintype.card {i : Fin N // k + 1 ≤ (i : ℕ)} ≤ N :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hAT : (A.submatrix (Subtype.val : {i : Fin N // k + 1 ≤ (i : ℕ)} → Fin N)
      (Subtype.val : {i : Fin N // k + 1 ≤ (i : ℕ)} → Fin N))ᵀ =
        A.submatrix Subtype.val Subtype.val := by
    rw [transpose_submatrix, hAs]
  have hcardT : ((6 * K + 2 * Fintype.card {i : Fin N // k + 1 ≤ (i : ℕ)} + 8 : ℕ) : ℝ) *
      m.u < 1 := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hu0).trans_lt hcard
  obtain ⟨-, hBT⟩ := frobenius_norm_sub_le_of_roundsSymmRankTwoUpdate hcardT hβ hv hβv hAT hupd
  set kk : Fin N := ⟨k, by omega⟩ with hkk
  set k1 : Fin N := ⟨k + 1, hk⟩ with hk1
  have hkkv : (kk : ℕ) = k := rfl
  have hk1v : (k1 : ℕ) = k + 1 := rfl
  have hkT : ¬ k + 1 ≤ (kk : ℕ) := by omega
  have hkk1 : kk ≠ k1 := fun h => by
    omega
  -- the exact reflector, extended by the identity
  set P := 1 - β • vecMulVec (extendByZero (fun i : Fin N => k + 1 ≤ (i : ℕ)) v)
    (extendByZero (fun i : Fin N => k + 1 ≤ (i : ℕ)) v) with hP_def
  have hPo : P ∈ Matrix.orthogonalGroup (Fin N) ℝ :=
    one_sub_smul_vecMulVec_extendByZero_mem_orthogonalGroup hPorth
  refine ⟨P, hPo, transpose_one_sub_smul_vecMulVec _ _, ?_⟩
  set x : {i : Fin N // k + 1 ≤ (i : ℕ)} → ℝ := fun i => A i kk with hx_def
  set nx := ‖(toLp 2 x : EuclideanSpace ℝ {i : Fin N // k + 1 ≤ (i : ℕ)})‖ with hnx
  -- the reflected column `k` and the reduced columns `< k`, on the block
  have hcolk : ∀ a : {i : Fin N // k + 1 ≤ (i : ℕ)},
      ((1 - β • vecMulVec v v) *ᵥ fun b : {i : Fin N // k + 1 ≤ (i : ℕ)} => A b kk) a =
        if (a : Fin N) = k1 then nx else 0 := fun a => by
    rw [show (fun b : {i : Fin N // k + 1 ≤ (i : ℕ)} => A b kk) = x from rfl, hPx,
      Pi.smul_apply, smul_eq_mul]
    by_cases ha : (a : Fin N) = k1
    · rw [ite_eq_left ha, show a = ⟨k1, le_rfl⟩ from Subtype.ext ha, Pi.single_eq_same, mul_one]
    · rw [ite_eq_right ha, Pi.single_eq_of_ne (fun h => ha (congrArg Subtype.val h)), mul_zero]
  have hcollt : ∀ (a : {i : Fin N // k + 1 ≤ (i : ℕ)}) (j : Fin N), (j : ℕ) < k →
      ((1 - β • vecMulVec v v) *ᵥ fun b : {i : Fin N // k + 1 ≤ (i : ℕ)} => A b j) a = 0 :=
    fun a j hj => by
    have : (fun b : {i : Fin N // k + 1 ≤ (i : ℕ)} => A b j) = 0 := funext fun b => by
      rw [hA b j hj (by omega), Pi.zero_apply]
    rw [this, mulVec_zero, Pi.zero_apply]
  -- the error splits into the trailing block and the two subdiagonal entries
  set δ := νhat - nx with hδ_def
  set D₂ : Matrix (Fin N) (Fin N) ℝ := δ • (vecMulVec (Pi.single k1 1) (Pi.single kk 1) +
    vecMulVec (Pi.single kk 1) (Pi.single k1 1)) with hD₂_def
  have hD₂e : ∀ i j, D₂ i j =
      if i = k1 ∧ j = kk then δ else if i = kk ∧ j = k1 then δ else 0 := fun i j =>
    smul_vecMulVec_single_add_apply hkk1 δ i j
  set D₁ := B - P * A * P - D₂ with hD₁_def
  have hD₁out : ∀ i j : Fin N, ¬ (k + 1 ≤ (i : ℕ) ∧ k + 1 ≤ (j : ℕ)) → D₁ i j = 0 :=
    fun i j hij => by
    rw [hD₁_def, Matrix.sub_apply, Matrix.sub_apply, hD₂e]
    by_cases hi : k + 1 ≤ (i : ℕ)
    · have hj : ¬ k + 1 ≤ (j : ℕ) := fun hj => hij ⟨hi, hj⟩
      have hik : i ≠ kk := fun h => hkT (h ▸ hi)
      rw [show (P * A * P) i j = _ from
        conj_extendByZero_apply_of_not_right β v A ⟨i, hi⟩ hj]
      rcases lt_or_ge (j : ℕ) k with hjk | hjk
      · have hjkk : j ≠ kk := fun h => by rw [h] at hjk; omega
        rw [hcollt ⟨i, hi⟩ j hjk, hcopy i j (Or.inr (Or.inl hjk)), hA i j hjk (by omega)]
        simp only [hjkk, hik, and_false, false_and, ite_false]
        ring
      · have hjk' : j = kk := Fin.ext (by omega)
        rw [hjk', hcolk ⟨i, hi⟩]
        by_cases hik1 : i = k1
        · rw [ite_eq_left hik1, hik1, hB1, ite_eq_left ⟨rfl, rfl⟩, hδ_def]
          ring
        · have hi2 : k + 2 ≤ (i : ℕ) := by
            have : (i : ℕ) ≠ k + 1 := fun h => hik1 (Fin.ext h)
            omega
          rw [ite_eq_right hik1, (hB0 i hi2).1]
          simp only [hik1, hik, false_and, ite_false]
          ring
    · by_cases hj : k + 1 ≤ (j : ℕ)
      · have hjk : j ≠ kk := fun h => hkT (h ▸ hj)
        rw [show (P * A * P) i j = _ from
          conj_extendByZero_apply_of_not_left β v A hi ⟨j, hj⟩]
        have hAi : (fun c : {i : Fin N // k + 1 ≤ (i : ℕ)} => A i c) =
            fun c : {i : Fin N // k + 1 ≤ (i : ℕ)} => A c i :=
          funext fun c => (congrFun (congrFun hAs i) c).symm
        rw [hAi]
        rcases lt_or_ge (i : ℕ) k with hik | hik
        · have hikk : i ≠ kk := fun h => by rw [h] at hik; omega
          rw [hcollt ⟨j, hj⟩ i hik, hcopy i j (Or.inl hik),
            ← congrFun (congrFun hAs i) j, transpose_apply, hA j i hik (by omega)]
          simp only [hikk, hjk, and_false, false_and, ite_false]
          ring
        · have hik' : i = kk := Fin.ext (by omega)
          rw [hik', hcolk ⟨j, hj⟩]
          by_cases hjk1 : j = k1
          · rw [ite_eq_left hjk1, hjk1, hB2, ite_eq_right (fun h => hkk1 h.1),
              ite_eq_left ⟨rfl, rfl⟩, hδ_def]
            ring
          · have hj2 : k + 2 ≤ (j : ℕ) := by
              have : (j : ℕ) ≠ k + 1 := fun h => hjk1 (Fin.ext h)
              omega
            rw [ite_eq_right hjk1, (hB0 j hj2).2]
            simp only [hjk1, hjk, and_false, ite_false]
            ring
      · rw [conj_extendByZero_apply_of_not_of_not β v A hi hj]
        have hc : (i : ℕ) < k ∨ (j : ℕ) < k ∨ ((i : ℕ) = k ∧ (j : ℕ) = k) := by omega
        have hi1 : i ≠ k1 := fun h => by rw [h] at hi; omega
        have hj1 : j ≠ k1 := fun h => by rw [h] at hj; omega
        rw [hcopy i j hc]
        simp only [hi1, hj1, and_false, false_and, ite_false]
        ring
  have hD₁in : D₁.submatrix (Subtype.val : {i : Fin N // k + 1 ≤ (i : ℕ)} → Fin N)
      (Subtype.val : {i : Fin N // k + 1 ≤ (i : ℕ)} → Fin N) =
        B.submatrix Subtype.val Subtype.val -
          (1 - β • vecMulVec v v) * A.submatrix Subtype.val Subtype.val *
            (1 - β • vecMulVec v v) := by
    ext a b
    have ha : (a : Fin N) ≠ kk := fun h => hkT (h ▸ a.2)
    have hb : (b : Fin N) ≠ kk := fun h => hkT (h ▸ b.2)
    rw [submatrix_apply, hD₁_def, Matrix.sub_apply, Matrix.sub_apply, hD₂e,
      conj_extendByZero_apply β v A a b]
    simp only [ha, hb, and_false, false_and, ite_false, sub_zero, Matrix.sub_apply,
      submatrix_apply]
  -- the computed norm
  have hxA : nx ≤ ‖A‖ := by
    refine (norm_toLp_restrict_le (p := fun i : Fin N => k + 1 ≤ (i : ℕ)) (A.col kk)).trans ?_
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [frobenius_norm_sq_eq_sum_norm_sq_col]
    exact Finset.single_le_sum (f := fun j => ‖(toLp 2 (A.col j) : EuclideanSpace ℝ _)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ kk)
  have hδb : |δ| ≤ gamma m.u (N + 1) * ‖A‖ :=
    abs_rounds_sqrt_sub_norm_le hTcard
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hu0).trans_lt hcard) hσ hν hxA
  have hD₂n : ‖D₂‖ ≤ 2 * |δ| := frobenius_norm_smul_vecMulVec_single_add_le δ k1 kk
  have hD₁n : ‖D₁‖ ≤ 9 * gamma m.u (6 * K + 2 * N + 8) * ‖A‖ := by
    rw [frobenius_norm_eq_submatrix_val (p := fun i : Fin N => k + 1 ≤ (i : ℕ))
      (q := fun i : Fin N => k + 1 ≤ (i : ℕ)) hD₁out, hD₁in]
    refine hBT.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (gamma_mono hu0 (by omega) hcard) (by norm_num))
      (Matrix.frobenius_norm_submatrix_le A Subtype.val_injective Subtype.val_injective)
      (norm_nonneg _) (by have := gamma_nonneg hu0 hcard; positivity))
  calc ‖B - P * A * P‖ = ‖D₁ + D₂‖ := by rw [hD₁_def, sub_add_cancel]
    _ ≤ ‖D₁‖ + ‖D₂‖ := norm_add_le _ _
    _ ≤ 9 * gamma m.u (6 * K + 2 * N + 8) * ‖A‖ + 2 * (gamma m.u (N + 1) * ‖A‖) := by
        linarith
    _ = _ := by ring

/-- **Backward stability of the Householder tridiagonalization, for any reflector formula**
([golub2013matrix] §8.3.1 after Algorithm 8.3.1, citing Wilkinson; [higham2002accuracy] Theorem
19.4 for the two-sided form). Let $A$ be symmetric, let $(6K + 2N + 8) u < 1$, and let
$(N - 2) \varepsilon < 1$, where $\varepsilon = 9 \gamma_{6K+2N+8} + 2 \gamma_{N+1}$. If
$\hat A$ is a computed tridiagonalization of $A$ (`FloatingPoint.RoundsTridiagonalizePert`),
then $\hat T = \hat A_{N-2}$ is symmetric and tridiagonal, and there are an orthogonal $Q$ and a
symmetric $E$ with
$$\hat T = Q^T (A + E) Q, \qquad \|E\|_F \le \gamma_{N-2}(\varepsilon) \|A\|_F,$$
where $\gamma_r(\varepsilon) = r \varepsilon / (1 - r \varepsilon)$. This is the bound
$c u \|A\|_F$ of the source, with an explicit $c$. -/
theorem exists_roundsTridiagonalizePert_eq {m : RoundingModel ℝ} {K : ℕ}
    (hcard : ((6 * K + 2 * N + 8 : ℕ) : ℝ) * m.u < 1)
    (hr : ((N - 2 : ℕ) : ℝ) *
      (9 * gamma m.u (6 * K + 2 * N + 8) + 2 * gamma m.u (N + 1)) < 1)
    {A : Matrix (Fin N) (Fin N) ℝ} (hAs : Aᵀ = A) {Ahat : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (h : RoundsTridiagonalizePert m K A Ahat) :
    (Ahat (N - 2))ᵀ = Ahat (N - 2) ∧ (Ahat (N - 2)).IsTridiagonal ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ, ∃ E : Matrix (Fin N) (Fin N) ℝ, Eᵀ = E ∧
        Ahat (N - 2) = Qᵀ * (A + E) * Q ∧
        ‖E‖ ≤ gamma (9 * gamma m.u (6 * K + 2 * N + 8) + 2 * gamma m.u (N + 1)) (N - 2) * ‖A‖ := by
  obtain ⟨h0, hstep⟩ := h
  set ε := 9 * gamma m.u (6 * K + 2 * N + 8) + 2 * gamma m.u (N + 1) with hε_def
  have hu0 := m.u_nonneg
  have hε0 : 0 ≤ ε := by
    have := gamma_nonneg hu0 hcard
    have := gamma_nonneg hu0 ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega : N + 1 ≤
      6 * K + 2 * N + 8)) hu0).trans_lt hcard)
    positivity
  have hinv : ∀ k, k ≤ N - 2 → (Ahat k)ᵀ = Ahat k ∧ ∀ i j : Fin N, (j : ℕ) < k →
      (j : ℕ) + 1 < (i : ℕ) → Ahat k i j = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨h0 ▸ hAs, fun i j hj => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hs, hz⟩ := ih (by omega)
      exact ⟨(hstep k (by omega)).transpose_eq hs, (hstep k (by omega)).apply_eq_zero hz⟩
  obtain ⟨hsN, hzN⟩ := hinv (N - 2) le_rfl
  have hlow : ∀ i j : Fin N, (j : ℕ) + 1 < (i : ℕ) → Ahat (N - 2) i j = 0 := fun i j hij =>
    hzN i j (by omega) hij
  refine ⟨hsN, fun i j hij => ?_, ?_⟩
  · rcases hij with ⟨l, hjl, hli⟩ | ⟨l, hil, hlj⟩
    · exact hlow i j (by omega)
    · rw [← congrFun (congrFun hsN i) j, transpose_apply]
      exact hlow j i (by omega)
  obtain ⟨Q, hQ, E, hE, hEn⟩ := exists_eq_transpose_mul_add_mul_of_forall_step hε0 (N - 2)
    fun k hk => by
      exact (hstep k hk).frobenius_norm_sub_le hcard (hinv k hk.le).1 (hinv k hk.le).2
  rw [h0] at hE hEn
  have hEs : Eᵀ = E := by
    have hQQ : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hQ
    have hAE : A + E = Q * Ahat (N - 2) * Qᵀ := by
      rw [hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ, Matrix.one_mul, Matrix.mul_assoc,
        hQQ, Matrix.mul_one]
    have hsym : (A + E)ᵀ = A + E := by
      rw [hAE, transpose_mul, transpose_mul, transpose_transpose, hsN, Matrix.mul_assoc]
    rw [transpose_add, hAs] at hsym
    exact add_left_cancel hsym
  refine ⟨Q, hQ, E, hEs, hE, hEn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact one_add_pow_sub_one_le_gamma hε0 hr

end Pert

/-! ### Triangular solves with a matrix right-hand side -/

section TwoSided

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **The forward error of a triangular solve with a matrix right-hand side.** Let the index set be
finite and linearly ordered with $n$ elements, let $u < 1$ and $nu < 1$, and let $T$ be lower
triangular with nonzero diagonal entries. If every column of $Y$ is computed by forward
substitution with $T$ from the corresponding column of $A$ (`FloatingPoint.RoundsForwardSubst`),
then
$$\|Y - T^{-1} A\|_F \le \gamma_n \|T^{-1}\|_F \|T\|_F \|Y\|_F.$$

Column by column, Theorem 8.5 of [higham2002accuracy] gives $(T + \Delta T_j) y_j = a_j$ with
$|\Delta T_j| \le \gamma_n |T|$, so $y_j - T^{-1} a_j = -T^{-1} \Delta T_j y_j$. The
perturbation $\Delta T_j$ depends on the column. Therefore the result is a forward bound with
the condition number $\|T^{-1}\|_F \|T\|_F$, and not a single backward perturbation of $T$. -/
theorem frobenius_norm_sub_le_of_forall_roundsForwardSubst_col {m : RoundingModel ℝ}
    (hu : m.u < 1) (hcard : (Fintype.card n : ℝ) * m.u < 1) {T : Matrix n n ℝ}
    (hT : T.IsLowerTriangular) (hd : ∀ i, T i i ≠ 0) {A Y : Matrix n n ℝ}
    (h : ∀ j, RoundsForwardSubst m T (A.col j) (Y.col j)) :
    ‖Y - T⁻¹ * A‖ ≤ gamma m.u (Fintype.card n) * ‖T⁻¹‖ * ‖T‖ * ‖Y‖ := by
  have hγ := gamma_nonneg m.u_nonneg hcard
  have hTu : IsUnit T.det := hT.isUnit_det_of_diag_ne_zero hd
  refine frobenius_norm_le_of_forall_col_le (by positivity) fun j => ?_
  obtain ⟨ΔT, hΔ, hTy⟩ := exists_roundsForwardSubst_eq hu hcard hT hd (h j)
  have hΔn : ‖ΔT‖ ≤ gamma m.u (Fintype.card n) * ‖T‖ := frobenius_norm_le_of_forall_abs_le hγ hΔ
  have hcol : (Y - T⁻¹ * A).col j = -(T⁻¹ *ᵥ (ΔT *ᵥ Y.col j)) := by
    have h1 : T *ᵥ Y.col j + ΔT *ᵥ Y.col j = A.col j := by
      rw [← add_mulVec]; exact hTy
    have h2 : T⁻¹ *ᵥ (T *ᵥ Y.col j) = Y.col j := by
      rw [mulVec_mulVec, nonsing_inv_mul T hTu, one_mulVec]
    have h3 : (T⁻¹ * A).col j = T⁻¹ *ᵥ A.col j := by
      ext i; simp [col_apply, Matrix.mul_apply, mulVec, dotProduct]
    have h4 : (Y - T⁻¹ * A).col j = Y.col j - (T⁻¹ * A).col j := by
      ext i; simp [col_apply]
    rw [h4, h3, ← h1, mulVec_add, h2]
    abel
  rw [hcol, WithLp.toLp_neg, norm_neg]
  calc ‖(toLp 2 (T⁻¹ *ᵥ (ΔT *ᵥ Y.col j)) : EuclideanSpace ℝ n)‖
      ≤ ‖T⁻¹‖ * ‖(toLp 2 (ΔT *ᵥ Y.col j) : EuclideanSpace ℝ n)‖ := frobenius_norm_mulVec_le _ _
    _ ≤ ‖T⁻¹‖ * (‖ΔT‖ * ‖(toLp 2 (Y.col j) : EuclideanSpace ℝ n)‖) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mulVec_le _ _) (norm_nonneg _)
    _ ≤ ‖T⁻¹‖ * ((gamma m.u (Fintype.card n) * ‖T‖) *
          ‖(toLp 2 (Y.col j) : EuclideanSpace ℝ n)‖) := by gcongr
    _ = gamma m.u (Fintype.card n) * ‖T⁻¹‖ * ‖T‖ * ‖(toLp 2 (Y.col j) : EuclideanSpace ℝ n)‖ := by
        ring


/-- The row form of `FloatingPoint.frobenius_norm_sub_le_of_forall_roundsForwardSubst_col`. Let
$u < 1$ and $nu < 1$, and let $T$ be lower triangular with nonzero diagonal entries. If every
row of $C$ is computed by forward substitution with $T$ from the corresponding row of $Y$, then
$$\|C - Y T^{-T}\|_F \le \gamma_n \|T^{-1}\|_F \|T\|_F \|C\|_F.$$
-/
theorem frobenius_norm_sub_le_of_forall_roundsForwardSubst_row {m : RoundingModel ℝ}
    (hu : m.u < 1) (hcard : (Fintype.card n : ℝ) * m.u < 1) {T : Matrix n n ℝ}
    (hT : T.IsLowerTriangular) (hd : ∀ i, T i i ≠ 0) {Y C : Matrix n n ℝ}
    (h : ∀ i, RoundsForwardSubst m T (Y.row i) (C.row i)) :
    ‖C - Y * T⁻¹ᵀ‖ ≤ gamma m.u (Fintype.card n) * ‖T⁻¹‖ * ‖T‖ * ‖C‖ := by
  have := frobenius_norm_sub_le_of_forall_roundsForwardSubst_col hu hcard hT hd (A := Yᵀ)
    (Y := Cᵀ) fun j => h j
  rwa [← frobenius_norm_transpose, transpose_sub, transpose_transpose, transpose_mul,
    transpose_transpose, frobenius_norm_transpose C] at this

/-- **The two-sided triangular solve $C = H^{-T} A H^{-1}$ in floating-point arithmetic** (step 2 of
the QR–Cholesky algorithm of [quarteroni2000numerical], §5.9.2, where $H$ is the computed
Cholesky factor of $B$). The matrix $C$ is a computed solve if there is $Y$ such that every
column of $Y$ is computed by forward substitution with $H^T$ from the corresponding column of
$A$ (so $H^T Y = A$), and every row of $C$ is computed by forward substitution with $H^T$ from
the corresponding row of $Y$ (so $C H = Y$, that is $H^T C^T = Y^T$). -/
def RoundsTwoSidedSolve (m : RoundingModel ℝ) (H A C : Matrix n n ℝ) : Prop :=
  ∃ Y : Matrix n n ℝ, (∀ j, RoundsForwardSubst m Hᵀ (A.col j) (Y.col j)) ∧
    ∀ i, RoundsForwardSubst m Hᵀ (Y.row i) (C.row i)

/-- **The forward error of the two-sided triangular solve** $\hat C = \mathrm{fl}(H^{-T} A H^{-1})$.
Let the index set be finite and linearly ordered with $n$ elements, let $u < 1$ and $nu < 1$,
and let $H$ be upper triangular with nonzero diagonal entries and
$\theta = \gamma_n \|H^{-1}\|_F \|H\|_F < 1$. If $\hat C$ is a computed two-sided solve
(`FloatingPoint.RoundsTwoSidedSolve`), then
$$\|\hat C - H^{-T} A H^{-1}\|_F \le \frac{2 \theta}{(1 - \theta)^2} \|H^{-1}\|_F^2 \|A\|_F.$$

If $H$ is the Cholesky factor of $B$, then $\|H^{-1}\|_2^2 = \|B^{-1}\|_2$. So the bound is the
factor $u \|A\| \|B^{-1}\|$ of [quarteroni2000numerical], §5.9.2, times the condition number
$\kappa(H) = \kappa(B)^{1/2}$ that $\theta$ contains. The error of the computed $C$ thus depends
on $\kappa(H)$, and not on $\|B^{-1}\|$ alone; this is the precise form of the remark of the
source that the method "may become unstable if $B$ is ill-conditioned". Each solve is Theorem
8.5 of [higham2002accuracy] column by column
(`FloatingPoint.frobenius_norm_sub_le_of_forall_roundsForwardSubst_col` and
`FloatingPoint.frobenius_norm_sub_le_of_forall_roundsForwardSubst_row`). The two solves are
combined through $\hat C - H^{-T} A H^{-1} = (\hat C - Y H^{-1}) + (Y - H^{-T} A) H^{-1}$, and
the sizes of $Y$ and $\hat C$ are bounded by $\|Y\| \le \|H^{-1}\| \|A\| / (1 - \theta)$ and
$\|\hat C\| \le \|H^{-1}\| \|Y\| / (1 - \theta)$. -/
theorem frobenius_norm_sub_le_of_roundsTwoSidedSolve {m : RoundingModel ℝ} (hu : m.u < 1)
    (hcard : (Fintype.card n : ℝ) * m.u < 1) {H : Matrix n n ℝ} (hH : H.IsUpperTriangular)
    (hd : ∀ i, H i i ≠ 0) {A C : Matrix n n ℝ} (h : RoundsTwoSidedSolve m H A C)
    (hθ : gamma m.u (Fintype.card n) * ‖H⁻¹‖ * ‖H‖ < 1) :
    ‖C - H⁻¹ᵀ * A * H⁻¹‖ ≤
      2 * (gamma m.u (Fintype.card n) * ‖H⁻¹‖ * ‖H‖) /
        (1 - gamma m.u (Fintype.card n) * ‖H⁻¹‖ * ‖H‖) ^ 2 * (‖H⁻¹‖ ^ 2 * ‖A‖) := by
  obtain ⟨Y, hY, hC⟩ := h
  set θ := gamma m.u (Fintype.card n) * ‖H⁻¹‖ * ‖H‖ with hθ_def
  have hγ := gamma_nonneg m.u_nonneg hcard
  have hθ0 : 0 ≤ θ := by positivity
  have h1θ : 0 < 1 - θ := by linarith
  have hTl : Hᵀ.IsLowerTriangular := fun i j hij => by
    rw [transpose_apply]
    exact hH (i := j) (j := i) (OrderDual.toDual_lt_toDual.1 hij)
  have hdT : ∀ i, Hᵀ i i ≠ 0 := fun i => by rw [transpose_apply]; exact hd i
  have hinvT : Hᵀ⁻¹ = H⁻¹ᵀ := (transpose_nonsing_inv H).symm
  have hnormT : ‖H⁻¹ᵀ‖ = ‖H⁻¹‖ := frobenius_norm_transpose H⁻¹
  have hnormH : ‖Hᵀ‖ = ‖H‖ := frobenius_norm_transpose H
  -- the two solves
  have h1 : ‖Y - H⁻¹ᵀ * A‖ ≤ θ * ‖Y‖ := by
    have := frobenius_norm_sub_le_of_forall_roundsForwardSubst_col hu hcard hTl hdT hY
    rwa [hinvT, hnormT, hnormH] at this
  have h2 : ‖C - Y * H⁻¹‖ ≤ θ * ‖C‖ := by
    have := frobenius_norm_sub_le_of_forall_roundsForwardSubst_row hu hcard hTl hdT hC
    rwa [hinvT, transpose_transpose, hnormT, hnormH] at this
  -- the sizes of `Y` and `C`
  have hHi : 0 ≤ ‖H⁻¹‖ := norm_nonneg _
  have hYle : ‖Y‖ ≤ ‖H⁻¹‖ * ‖A‖ + θ * ‖Y‖ := by
    calc ‖Y‖ = ‖H⁻¹ᵀ * A + (Y - H⁻¹ᵀ * A)‖ := by congr 1; abel
      _ ≤ ‖H⁻¹ᵀ * A‖ + ‖Y - H⁻¹ᵀ * A‖ := norm_add_le _ _
      _ ≤ ‖H⁻¹‖ * ‖A‖ + θ * ‖Y‖ := by
          have := frobenius_norm_mul H⁻¹ᵀ A
          rw [hnormT] at this
          linarith
  have hCle : ‖C‖ ≤ ‖Y‖ * ‖H⁻¹‖ + θ * ‖C‖ := by
    calc ‖C‖ = ‖Y * H⁻¹ + (C - Y * H⁻¹)‖ := by congr 1; abel
      _ ≤ ‖Y * H⁻¹‖ + ‖C - Y * H⁻¹‖ := norm_add_le _ _
      _ ≤ ‖Y‖ * ‖H⁻¹‖ + θ * ‖C‖ := by linarith [frobenius_norm_mul Y H⁻¹]
  set S := ‖H⁻¹‖ ^ 2 * ‖A‖ with hS_def
  set Z := ‖Y‖ * ‖H⁻¹‖ with hZ_def
  have hS0 : 0 ≤ S := by positivity
  have hY'' : (1 - θ) * Z ≤ S := by
    have := mul_le_mul_of_nonneg_right (show (1 - θ) * ‖Y‖ ≤ ‖H⁻¹‖ * ‖A‖ by linarith) hHi
    rw [hZ_def, hS_def]
    linarith
  have hC'' : (1 - θ) * ‖C‖ ≤ Z := by rw [hZ_def]; linarith
  -- combine
  have hsplit : C - H⁻¹ᵀ * A * H⁻¹ = (C - Y * H⁻¹) + (Y - H⁻¹ᵀ * A) * H⁻¹ := by
    rw [Matrix.sub_mul]
    abel
  have hE : ‖C - H⁻¹ᵀ * A * H⁻¹‖ ≤ θ * ‖C‖ + θ * Z := by
    calc ‖C - H⁻¹ᵀ * A * H⁻¹‖ ≤ ‖C - Y * H⁻¹‖ + ‖(Y - H⁻¹ᵀ * A) * H⁻¹‖ := by
          rw [hsplit]
          exact norm_add_le _ _
      _ ≤ θ * ‖C‖ + ‖Y - H⁻¹ᵀ * A‖ * ‖H⁻¹‖ :=
          add_le_add h2 (frobenius_norm_mul _ _)
      _ ≤ θ * ‖C‖ + θ * Z := by
          have := mul_le_mul_of_nonneg_right h1 hHi
          rw [hZ_def]
          linarith
  -- `(1 - θ)² ‖E‖ ≤ θ (1 - θ) [(1 - θ) ‖C‖] + θ (1 - θ) [(1 - θ) Z] ≤ 2 θ S`
  have hsq : 0 < (1 - θ) ^ 2 := by positivity
  have hθ1θ : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 h1θ.le
  have e1 : (1 - θ) ^ 2 * ‖C - H⁻¹ᵀ * A * H⁻¹‖ ≤ (1 - θ) ^ 2 * (θ * ‖C‖ + θ * Z) :=
    mul_le_mul_of_nonneg_left hE hsq.le
  have e3 : θ * (1 - θ) * ((1 - θ) * ‖C‖) ≤ θ * (1 - θ) * Z :=
    mul_le_mul_of_nonneg_left hC'' hθ1θ
  have e4 : θ * (1 - θ) * Z ≤ θ * S := by
    have := mul_le_mul_of_nonneg_left hY'' hθ0
    linarith
  have e5 : θ * (1 - θ) * ((1 - θ) * Z) ≤ θ * (1 - θ) * S :=
    mul_le_mul_of_nonneg_left hY'' hθ1θ
  have e6 : θ * (1 - θ) * S ≤ θ * S := by
    have h7 : θ * (1 - θ) ≤ θ := by
      have := sq_nonneg θ
      linarith
    exact mul_le_mul_of_nonneg_right h7 hS0
  rw [div_mul_eq_mul_div, le_div_iff₀ hsq]
  linarith

end TwoSided

end FloatingPoint
