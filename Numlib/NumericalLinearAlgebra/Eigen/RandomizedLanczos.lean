/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Numlib.MeasureTheory.Constructions.UniformSphere
import Numlib.Analysis.InnerProductSpace.MinCurvature
import Numlib.Analysis.InnerProductSpace.Spectrum.CompactSpectral.Basis
import Numlib.Analysis.Normed.Operator.Spectrum.MinMax
import Numlib.NumericalLinearAlgebra.Eigen.Krylov
import Numlib.NumericalLinearAlgebra.Krylov.CG.PositivePrefix
import Numlib.NumericalLinearAlgebra.Krylov.Subspace
import Numlib.RingTheory.Polynomial.ChebyshevFourthKind

/-!
# The Lanczos method with a random start

Let $A$ be an operator on a finite-dimensional real inner product space $E$ of dimension $n$, and
$b \in E$. After $k$ steps the Lanczos method knows the Krylov subspace $\mathcal{K}_k(A, b) =
\operatorname{span}\{b, A b, \dots, A^{k-1} b\}$, and its extreme **Ritz values** are
$$\xi_{\min}(A, b, k) = \min_{0 \ne z \in \mathcal{K}_k} \frac{\langle A z, z\rangle}{\|z\|^2},
\qquad \xi_{\max}(A, b, k) = \max_{0 \ne z \in \mathcal{K}_k}
\frac{\langle A z, z\rangle}{\|z\|^2}.$$
Write $\lambda_{\min}(A)$ and $\lambda_{\max}(A)$ for the infimum and the supremum of the Rayleigh
quotient over $E \setminus 0$. For symmetric $A$ and $b$ uniformly distributed on the unit sphere,
Kuczyński and Woźniakowski ([kuczynski1992estimating], Theorem 4.2(a)) proved the gap-free bound
$$\mathbb{P}\big(\lambda_{\max}(A) - \xi_{\max}(A, b, k) > \bar\varepsilon (\lambda_{\max}(A) -
\lambda_{\min}(A))\big) \le 1.648\sqrt{n}\, e^{-\sqrt{\bar\varepsilon}(2k - 1)}.$$
This module proves it, the consequences used by [royer2020newton] in its Appendix B (Lemma 9 with
(44)–(47), Lemma 2, Corollary 3, Lemma 10 and Algorithm 5), and the deterministic theory of the
extreme Ritz values that they need.

## Main definitions

* `Lanczos.minRitz`, `Lanczos.maxRitz`: the extreme Ritz values $\xi_{\min}(A, b, k)$ and
  $\xi_{\max}(A, b, k)$ ((42) of [royer2020newton]).
* `Lanczos.SlabBound`: the bound $\mu\{|\langle u, b\rangle| \le s\} \le \sqrt{2(n-1)/\pi}\,
  s/\sqrt{1 - s^2}$ on slabs, the only property of the uniform distribution that is used.
* `CG.shiftedDirection`, `CG.DetectsNegCurvature`: the CG directions on the shifted system
  $(A + \frac{\varepsilon}{2} I)x = b$ and the detection event of Corollary 3.
* `Lanczos.normEstimate`: the norm estimate $2\max\{|\xi_{\max}|, |\xi_{\min}|\}$ ((53)).
* `Lanczos.normIterations`, `Lanczos.adaptiveIterations`: the iteration counts $j_M$ and
  $j_{total}(b)$ of Algorithm 5.

## Main results

* `Lanczos.minRitz_le`: $\lambda_{\min} \le \xi_{\min}(\cdot, l) \le \xi_{\min}(\cdot, k) \le
  \xi_{\max}(\cdot, k) \le \xi_{\max}(\cdot, l) \le \lambda_{\max}$ for $1 \le k \le l$.
* `Lanczos.minRitz_smul_add`, `Lanczos.subspace_smul_add`: the shift and scaling invariance (43).
* `Lanczos.maxRitz_eq_of_finrank_le`: $\xi_{\max}(A, b, k) = \lambda_{\max}(A)$ for $k \ge n$
  when $b$ is not orthogonal to a top eigenvector.
* `Lanczos.maxRitz_gap_le_of_abs_inner_ge`: the gap-free deterministic bound of
  [kuczynski1992estimating].
* `Lanczos.measure_maxRitz_gap_gt_le`, `Lanczos.measure_minRitz_gap_gt_le`: Theorem 4.2(a) of
  [kuczynski1992estimating], (44)–(45) and (47) of [royer2020newton].
* `Lanczos.measure_ritz_gap_gt_le_of_le`: the sufficient iteration count (46).
* `Lanczos.measure_minRitz_gt_le`: Lemma 2 of [royer2020newton].
* `CG.measure_not_detect_le`: Corollary 3 of [royer2020newton], CG with a random right-hand side
  detects negative curvature.
* `Lanczos.norm_le_normEstimate`, `Lanczos.measure_adaptive_fail_le`: Lemma 10 of
  [royer2020newton].

## Proof outline

Normalize the spectrum of a symmetric $A$ to $[\lambda_{\min}, \lambda_{\max}]$ and let
$a = \lambda_{\max} - \bar\varepsilon(\lambda_{\max} - \lambda_{\min})$. The vector
$z = W_{k-1}(x(A)) b \in \mathcal{K}_k$, with the Chebyshev polynomial of the fourth kind $W$ and
the affine map $x$ sending $[\lambda_{\min}, a]$ onto $[-1, 1]$, has $\langle (A - a)z, z\rangle
\ge 0$ as soon as $|\langle u, b\rangle| \ge \|b\|/\cosh((2k-1)\operatorname{artanh}
\sqrt{\bar\varepsilon})$ for a unit top eigenvector $u$, because $(1 - x) W_{k-1}(x)^2 \le 2$ on
$[-1, 1]$. Hence the failure event lies in a slab $|\langle u, b\rangle| < 1/\cosh X$ with $X =
(2k-1)\sqrt{\bar\varepsilon}$, whose probability is at most $\sqrt{2(n-1)/\pi}/\sinh X \le
1.648\sqrt n\, e^{-X}$ whenever the right side is below $1$ (using $\pi > 3.14$).

## Implementation notes

* An operator is `A : E →L[ℝ] E`, symmetric means `(A : E →ₗ[ℝ] E).IsSymmetric`, and the Krylov
  subspace is `Krylov.subspace (A : E →ₗ[ℝ] E) b k`. "$k$ iterations" of the Lanczos method means
  this $k$-dimensional Krylov subspace; [royer2020newton] writes
  $\mathcal{K}_t = \operatorname{span}\{b, \dots, A^t b\}$, which is `Krylov.subspace A b (t + 1)`.
* `Lanczos.minRitz A b k` is the least curvature `minCurvatureOn` of the form
  $\langle A \cdot, \cdot\rangle$ on the Krylov subspace, and $0$ when the subspace is zero;
  `Lanczos.minRitz_eq_iInf` gives its Rayleigh-quotient form. `Lanczos.maxRitz A b k` is
  $-\xi_{\min}(-A, b, k)$.
* `Lanczos.curvatureForm A` is the bilinear form $\langle A \cdot, \cdot\rangle$, written as the
  same term as the form of `Subproblem.leftmostOn`; so `Lanczos.minRitz A b k` is definitionally
  `Subproblem.leftmostOn A (Krylov.subspace A b k)` (`Lanczos.minRitz_eq_leftmostOn`, in
  `Numlib.Optimization.NewtonCG.MinEigOracle`).
* $\lambda_{\min}(A)$ and $\lambda_{\max}(A)$ are written
  `⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y` and the corresponding `⨆`.
* Probabilities are the outer measures under `MeasureTheory.Measure.uniformSphere E` of failure
  sets of points of the sphere `Metric.sphere (0 : E) 1`, so no measurability is needed. The
  probabilistic core is proved for any measure with `Lanczos.SlabBound` and total mass at most one.
* The bound of Theorem 4.2(a) holds for all $k$ and $n$ and for $\bar\varepsilon \in [0, 1)$; the
  ceilings in (46) and Lemma 2 are `Nat.ceil`, and $\delta \in (0, 1)$ throughout.
* Lemma 2 and Corollary 3 of [royer2020newton] are stated for every iteration count $k$ at least
  the printed bound $\bar J$ (`Lanczos.measure_minRitz_gt_le`, `CG.measure_not_detect_le`); in
  Corollary 3 the event is that CG does not detect negative curvature within $k$ iterations
  (`CG.DetectsNegCurvature`).
* The iteration count $j_{total}$ of Algorithm 5 of [royer2020newton] is
  $\min\{n, \dots\}$; the source prints $\min\{j_M, \dots\}$, a misprint
  (`Lanczos.adaptiveIterations`).
* The proof of Lemma 10 of [royer2020newton] applies Lemma 2 with $M = \|A\|$; the printed proof
  uses $M = 2\|A\|$, which needs more steps than $j_{total}$ (`Lanczos.measure_adaptive_fail_le`).
* The scaling invariance (43) of [royer2020newton] needs $a_2 \ne 0$
  (`Lanczos.subspace_smul_add`).
-/

open MeasureTheory Metric Module Polynomial Real Set
open scoped ENNReal RealInnerProductSpace

namespace Lanczos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Extreme Ritz values -/

/-- The quadratic form $(v, w) \mapsto \langle v, A w\rangle$ of an operator $A$, as a continuous
bilinear form. -/
noncomputable def curvatureForm (A : E →L[ℝ] E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  innerForm.compContinuousLinearMap ![ContinuousLinearMap.id ℝ E, A]

/-- The diagonal of `Lanczos.curvatureForm A` is the quadratic form $\langle A d, d\rangle$. -/
@[simp]
theorem curvatureForm_apply_diag (A : E →L[ℝ] E) (d : E) :
    curvatureForm A (fun _ => d) = ⟪A d, d⟫ := by
  simp [curvatureForm, real_inner_comm]

/-- Let $A$ be an operator on a real inner product space $E$, $b \in E$ and $k \in \mathbb{N}$.
The **smallest Ritz value** is
$$\xi_{\min}(A, b, k) = \inf\Big\{\frac{\langle A z, z\rangle}{\|z\|^2} \;\Big|\;
0 \ne z \in \mathcal{K}_k(A, b)\Big\},$$
the least Rayleigh quotient of $A$ on the Krylov subspace $\mathcal{K}_k(A, b) =
\operatorname{span}\{b, Ab, \dots, A^{k-1} b\}$; it is $0$ when this subspace is zero.

It is the least curvature `minCurvatureOn` of the form $\langle A \cdot, \cdot\rangle$ on
`Krylov.subspace A b k`. The Rayleigh-quotient form is `Lanczos.minRitz_eq_iInf`.

This is (42) of [royer2020newton]. -/
noncomputable def minRitz (A : E →L[ℝ] E) (b : E) (k : ℕ) : ℝ :=
  minCurvatureOn (curvatureForm A) (Krylov.subspace (A : E →ₗ[ℝ] E) b k)

/-- The largest Ritz value is $\xi_{\max}(A, b, k) = -\xi_{\min}(-A, b, k)$, the largest Rayleigh
quotient of $A$ on $\mathcal{K}_k(A, b)$ (and $0$ when this subspace is zero).

This is (42) of [royer2020newton]. -/
noncomputable def maxRitz (A : E →L[ℝ] E) (b : E) (k : ℕ) : ℝ := -minRitz (-A) b k

section Ritz

variable {A : E →L[ℝ] E} {b : E} {k l : ℕ}

/-- The defining formula of `Lanczos.minRitz`. -/
theorem minRitz_def (A : E →L[ℝ] E) (b : E) (k : ℕ) :
    minRitz A b k = minCurvatureOn (curvatureForm A) (Krylov.subspace (A : E →ₗ[ℝ] E) b k) := rfl

/-- The defining formula of `Lanczos.maxRitz`. -/
theorem maxRitz_def (A : E →L[ℝ] E) (b : E) (k : ℕ) : maxRitz A b k = -minRitz (-A) b k := rfl

/-- The Krylov subspaces of $-A$ are those of $A$. -/
theorem subspace_neg (A : E →L[ℝ] E) (b : E) (k : ℕ) :
    Krylov.subspace ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) b k = Krylov.subspace (A : E →ₗ[ℝ] E) b k := by
  rw [ContinuousLinearMap.toLinearMap_neg, Krylov.subspace_neg]

/-- $\xi_{\min}(-A, b, k) = -\xi_{\max}(A, b, k)$. -/
@[simp]
theorem minRitz_neg (A : E →L[ℝ] E) (b : E) (k : ℕ) : minRitz (-A) b k = -maxRitz A b k := by
  rw [maxRitz, neg_neg]

/-- $\xi_{\max}(-A, b, k) = -\xi_{\min}(A, b, k)$. -/
@[simp]
theorem maxRitz_neg (A : E →L[ℝ] E) (b : E) (k : ℕ) : maxRitz (-A) b k = -minRitz A b k := by
  rw [maxRitz, neg_neg]

/-- If $b \ne 0$ and $k \ge 1$, the Krylov subspace $\mathcal{K}_k(A, b)$ is nonzero. -/
theorem nontrivial_subspace (A : E →L[ℝ] E) (hb : b ≠ 0) (hk : 0 < k) :
    Nontrivial (Krylov.subspace (A : E →ₗ[ℝ] E) b k) :=
  ⟨⟨⟨b, Krylov.self_mem_subspace _ b hk⟩, 0, fun h => hb (congrArg Subtype.val h)⟩⟩

/-- For $z \in \mathcal{K}_k(A, b)$, $\xi_{\min}(A, b, k) \|z\|^2 \le \langle A z, z\rangle$. -/
theorem minRitz_mul_norm_sq_le {z : E} (hz : z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k) :
    minRitz A b k * ‖z‖ ^ 2 ≤ ⟪A z, z⟫ := by
  simpa [minRitz] using minCurvatureOn_mul_norm_sq_le (A := curvatureForm A) hz

/-- For $z \in \mathcal{K}_k(A, b)$, $\langle A z, z\rangle \le \xi_{\max}(A, b, k) \|z\|^2$. -/
theorem inner_le_maxRitz_mul_norm_sq {z : E} (hz : z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k) :
    ⟪A z, z⟫ ≤ maxRitz A b k * ‖z‖ ^ 2 := by
  have h := minRitz_mul_norm_sq_le (A := -A) (b := b) (k := k) (by rwa [subspace_neg])
  rw [maxRitz]
  simp only [neg_apply, inner_neg_left] at h
  linarith

/-- Let $b \ne 0$ and $k \ge 1$. Then $c \le \xi_{\min}(A, b, k)$ if and only if
$c\|z\|^2 \le \langle A z, z\rangle$ for all $z \in \mathcal{K}_k(A, b)$. -/
theorem le_minRitz_iff (hb : b ≠ 0) (hk : 0 < k) {c : ℝ} :
    c ≤ minRitz A b k ↔ ∀ z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k, c * ‖z‖ ^ 2 ≤ ⟪A z, z⟫ := by
  have := nontrivial_subspace A hb hk
  rw [minRitz, le_minCurvatureOn_iff]
  simp

/-- Let $b \ne 0$ and $k \ge 1$. Then $\xi_{\max}(A, b, k) \le c$ if and only if
$\langle A z, z\rangle \le c\|z\|^2$ for all $z \in \mathcal{K}_k(A, b)$. -/
theorem maxRitz_le_iff (hb : b ≠ 0) (hk : 0 < k) {c : ℝ} :
    maxRitz A b k ≤ c ↔ ∀ z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k, ⟪A z, z⟫ ≤ c * ‖z‖ ^ 2 := by
  rw [maxRitz, neg_le, le_minRitz_iff hb hk, subspace_neg]
  refine forall₂_congr fun z _ => ?_
  simp only [neg_apply, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Let $E$ be finite-dimensional, $b \ne 0$ and $k \ge 1$. Then the smallest Ritz value is
attained: there is a unit vector $v \in \mathcal{K}_k(A, b)$ with
$\langle A v, v\rangle = \xi_{\min}(A, b, k)$. -/
theorem exists_minRitz_eq [FiniteDimensional ℝ E] (hb : b ≠ 0) (hk : 0 < k) :
    ∃ v ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k, ‖v‖ = 1 ∧ ⟪A v, v⟫ = minRitz A b k := by
  have := nontrivial_subspace A hb hk
  obtain ⟨v, hv, hmin⟩ := exists_eq_minCurvature ((curvatureForm A).compContinuousLinearMap
    fun _ => (Krylov.subspace (A : E →ₗ[ℝ] E) b k).subtypeL)
  refine ⟨v, v.2, by simpa using hv, ?_⟩
  rw [minRitz, minCurvatureOn, ← hmin]
  simp

/-- Let $E$ be finite-dimensional, $b \ne 0$ and $k \ge 1$. Then the largest Ritz value is
attained: there is a unit vector $v \in \mathcal{K}_k(A, b)$ with
$\langle A v, v\rangle = \xi_{\max}(A, b, k)$. -/
theorem exists_maxRitz_eq [FiniteDimensional ℝ E] (hb : b ≠ 0) (hk : 0 < k) :
    ∃ v ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k, ‖v‖ = 1 ∧ ⟪A v, v⟫ = maxRitz A b k := by
  obtain ⟨v, hv, hv1, hq⟩ := exists_minRitz_eq (A := -A) hb hk
  refine ⟨v, by rwa [subspace_neg] at hv, hv1, ?_⟩
  rw [maxRitz, ← hq]
  simp

/-- The smallest Ritz value as an infimum of Rayleigh quotients: on a finite-dimensional space,
$$\xi_{\min}(A, b, k) = \inf_{0 \ne z \in \mathcal{K}_k(A, b)} \frac{\langle A z, z\rangle}
{\|z\|^2},$$
where the infimum over the empty set is $0$ in `ℝ`. -/
theorem minRitz_eq_iInf [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (b : E) (k : ℕ) :
    minRitz A b k = ⨅ z : {z : E // z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k ∧ z ≠ 0},
      A.rayleighQuotient z := by
  rcases eq_or_ne b 0 with rfl | hb
  · have hK : Krylov.subspace (A : E →ₗ[ℝ] E) (0 : E) k = ⊥ := by
      rw [Krylov.subspace, Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      simp
    have : IsEmpty {z : E // z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) 0 k ∧ z ≠ 0} :=
      ⟨fun z => z.2.2 (by simpa [hK] using z.2.1)⟩
    rw [Real.iInf_of_isEmpty, minRitz, hK]
    have : Subsingleton (⊥ : Submodule ℝ E) := inferInstance
    rw [minCurvatureOn, minCurvature_of_subsingleton]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : IsEmpty {z : E // z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b 0 ∧ z ≠ 0} :=
      ⟨fun z => z.2.2 (by simpa [Krylov.subspace_zero] using z.2.1)⟩
    rw [Real.iInf_of_isEmpty, minRitz, Krylov.subspace_zero]
    have : Subsingleton (⊥ : Submodule ℝ E) := inferInstance
    rw [minCurvatureOn, minCurvature_of_subsingleton]
  have hbdd : BddBelow (range fun z : {z : E // z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k ∧
      z ≠ 0} => A.rayleighQuotient z) := by
    refine ⟨minRitz A b k, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hz2 : 0 < ‖(z : E)‖ ^ 2 := by have := norm_pos_iff.2 z.2.2; positivity
    change minRitz A b k ≤ A.rayleighQuotient z
    rw [ContinuousLinearMap.rayleighQuotient_eq, le_div_iff₀ hz2]
    exact minRitz_mul_norm_sq_le z.2.1
  obtain ⟨v, hv, hv1, hq⟩ := exists_minRitz_eq (A := A) hb hk
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
  have : Nonempty {z : E // z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k ∧ z ≠ 0} := ⟨⟨v, hv, hv0⟩⟩
  refine le_antisymm (le_ciInf fun z => ?_) ?_
  · have hz2 : 0 < ‖(z : E)‖ ^ 2 := by have := norm_pos_iff.2 z.2.2; positivity
    change minRitz A b k ≤ A.rayleighQuotient z
    rw [ContinuousLinearMap.rayleighQuotient_eq, le_div_iff₀ hz2]
    exact minRitz_mul_norm_sq_le z.2.1
  · refine (ciInf_le hbdd ⟨v, hv, hv0⟩).trans ?_
    simp [ContinuousLinearMap.rayleighQuotient_eq, hv1, hq]

/-- Let $b \ne 0$ and $1 \le k \le l$. Then $\xi_{\min}(A, b, l) \le \xi_{\min}(A, b, k)$. -/
theorem minRitz_le_minRitz (hb : b ≠ 0) (hk : 0 < k) (hkl : k ≤ l) :
    minRitz A b l ≤ minRitz A b k :=
  (le_minRitz_iff hb hk).2 fun _ hz =>
    minRitz_mul_norm_sq_le (Krylov.subspace_mono _ b hkl hz)

/-- Let $b \ne 0$ and $1 \le k \le l$. Then $\xi_{\max}(A, b, k) \le \xi_{\max}(A, b, l)$. -/
theorem maxRitz_le_maxRitz (hb : b ≠ 0) (hk : 0 < k) (hkl : k ≤ l) :
    maxRitz A b k ≤ maxRitz A b l :=
  neg_le_neg (minRitz_le_minRitz (A := -A) hb hk hkl)

/-- Let $b \ne 0$ and $k \ge 1$. Then $\xi_{\min}(A, b, k) \le \xi_{\max}(A, b, k)$. -/
theorem minRitz_le_maxRitz (hb : b ≠ 0) (hk : 0 < k) : minRitz A b k ≤ maxRitz A b k := by
  have hbK := Krylov.self_mem_subspace (A : E →ₗ[ℝ] E) b hk
  have h1 := minRitz_mul_norm_sq_le hbK
  have h2 := inner_le_maxRitz_mul_norm_sq hbK
  have hb2 : 0 < ‖b‖ ^ 2 := by have := norm_pos_iff.2 hb; positivity
  exact le_of_mul_le_mul_right (h1.trans h2) hb2

/-- Let $E$ be finite-dimensional, $b \ne 0$ and $k \ge 1$. Then
$\lambda_{\min}(A) \le \xi_{\min}(A, b, k)$. -/
theorem iInf_rayleigh_le_minRitz [FiniteDimensional ℝ E] (hb : b ≠ 0) (hk : 0 < k) :
    (⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) ≤ minRitz A b k := by
  obtain ⟨v, -, hv1, hq⟩ := exists_minRitz_eq (A := A) hb hk
  have := ContinuousLinearMap.iInf_rayleigh_mul_norm_sq_le A v
  rwa [hv1, one_pow, mul_one, hq] at this

/-- Let $E$ be finite-dimensional, $b \ne 0$ and $k \ge 1$. Then
$\xi_{\max}(A, b, k) \le \lambda_{\max}(A)$. -/
theorem maxRitz_le_iSup_rayleigh [FiniteDimensional ℝ E] (hb : b ≠ 0) (hk : 0 < k) :
    maxRitz A b k ≤ ⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y := by
  obtain ⟨v, -, hv1, hq⟩ := exists_maxRitz_eq (A := A) hb hk
  have := ContinuousLinearMap.inner_le_iSup_rayleigh_mul_norm_sq A v
  rwa [hv1, one_pow, mul_one, hq] at this

/-- **Ordering of the Ritz values.** Let $E$ be a finite-dimensional real inner product space,
$A$ an operator on $E$, $b \ne 0$ and $1 \le k \le l$. Then
$$\lambda_{\min}(A) \le \xi_{\min}(A, b, l) \le \xi_{\min}(A, b, k) \le \xi_{\max}(A, b, k) \le
\xi_{\max}(A, b, l) \le \lambda_{\max}(A).$$

Here $\lambda_{\min}(A)$ and $\lambda_{\max}(A)$ are the infimum and the supremum of
`ContinuousLinearMap.rayleighQuotient A` over the nonzero vectors. No symmetry of $A$ is needed.
The attainment of the extreme Ritz values is `Lanczos.exists_minRitz_eq` and
`Lanczos.exists_maxRitz_eq`. -/
theorem minRitz_le [FiniteDimensional ℝ E] (hb : b ≠ 0) (hk : 0 < k) (hkl : k ≤ l) :
    (⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) ≤ minRitz A b l ∧
      minRitz A b l ≤ minRitz A b k ∧ minRitz A b k ≤ maxRitz A b k ∧
      maxRitz A b k ≤ maxRitz A b l ∧
      maxRitz A b l ≤ ⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y :=
  ⟨iInf_rayleigh_le_minRitz hb (hk.trans_le hkl), minRitz_le_minRitz hb hk hkl,
    minRitz_le_maxRitz hb hk, maxRitz_le_maxRitz hb hk hkl,
    maxRitz_le_iSup_rayleigh hb (hk.trans_le hkl)⟩

end Ritz

/-! ### Shift and scaling -/

section Shift

variable {A : E →L[ℝ] E} {b : E} {k : ℕ}

/-- If $a_2 \ne 0$, then for every $a_1$ and $k$, $\mathcal{K}_k(a_2 A + a_1 I, b) =
\mathcal{K}_k(A, b)$.

This is (43) of [royer2020newton]. -/
theorem subspace_smul_add (A : E →L[ℝ] E) (b : E) {a₂ : ℝ} (ha : a₂ ≠ 0) (a₁ : ℝ) (k : ℕ) :
    Krylov.subspace ((a₂ • A + a₁ • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) b k =
      Krylov.subspace (A : E →ₗ[ℝ] E) b k := by
  have : ((a₂ • A + a₁ • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      a₂ • (A : E →ₗ[ℝ] E) + algebraMap ℝ (Module.End ℝ E) a₁ := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  rw [this, Krylov.subspace_smul_add_algebraMap _ _ ha]

/-- The quadratic form of $a_2 A + a_1 I$. -/
theorem inner_smul_add_apply (A : E →L[ℝ] E) (a₂ a₁ : ℝ) (z : E) :
    ⟪(a₂ • A + a₁ • 1 : E →L[ℝ] E) z, z⟫ = a₂ * ⟪A z, z⟫ + a₁ * ‖z‖ ^ 2 := by
  simp [inner_add_left, inner_smul_left]

/-- **Shift and scaling of the Ritz values.** Let $b \ne 0$, $k \ge 1$, $a_2 > 0$ and $a_1 \in
\mathbb{R}$. Then
$$\xi_{\min}(a_2 A + a_1 I, b, k) = a_2\, \xi_{\min}(A, b, k) + a_1.$$
Together with `Lanczos.minRitz_neg` ($\xi_{\min}(-A, b, k) = -\xi_{\max}(A, b, k)$) this covers
every $a_2 \ne 0$. The Krylov identity behind it is `Lanczos.subspace_smul_add`.

This is the form of (43) of [royer2020newton] for the Ritz values. -/
theorem minRitz_smul_add (hb : b ≠ 0) (hk : 0 < k) {a₂ : ℝ} (ha : 0 < a₂) (a₁ : ℝ) :
    minRitz (a₂ • A + a₁ • 1) b k = a₂ * minRitz A b k + a₁ := by
  have hK := subspace_smul_add A b ha.ne' a₁ k
  apply le_antisymm
  · have : (minRitz (a₂ • A + a₁ • 1) b k - a₁) / a₂ ≤ minRitz A b k := by
      refine (le_minRitz_iff hb hk).2 fun z hz => ?_
      have h := minRitz_mul_norm_sq_le (A := a₂ • A + a₁ • 1) (b := b) (k := k) (hK ▸ hz)
      rw [inner_smul_add_apply] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ ha]
      linarith
    rw [div_le_iff₀ ha] at this
    linarith
  · refine (le_minRitz_iff hb hk).2 fun z hz => ?_
    rw [hK] at hz
    have h := minRitz_mul_norm_sq_le (A := A) hz
    rw [inner_smul_add_apply]
    nlinarith

/-- Let $b \ne 0$, $k \ge 1$, $a_2 > 0$ and $a_1 \in \mathbb{R}$. Then
$\xi_{\max}(a_2 A + a_1 I, b, k) = a_2\, \xi_{\max}(A, b, k) + a_1$. -/
theorem maxRitz_smul_add (hb : b ≠ 0) (hk : 0 < k) {a₂ : ℝ} (ha : 0 < a₂) (a₁ : ℝ) :
    maxRitz (a₂ • A + a₁ • 1) b k = a₂ * maxRitz A b k + a₁ := by
  have : -(a₂ • A + a₁ • 1 : E →L[ℝ] E) = a₂ • (-A) + (-a₁) • 1 := by
    rw [neg_add, smul_neg, neg_smul]
  rw [maxRitz, this, minRitz_smul_add hb hk ha, maxRitz]
  ring

/-- Let $b \ne 0$ and $k \ge 1$. Then $\xi_{\min}(A + cI, b, k) = \xi_{\min}(A, b, k) + c$. -/
theorem minRitz_add_smul_one (hb : b ≠ 0) (hk : 0 < k) (c : ℝ) :
    minRitz (A + c • 1) b k = minRitz A b k + c := by
  simpa using minRitz_smul_add (A := A) hb hk one_pos c

/-- Let $b \ne 0$ and $k \ge 1$. Then $\xi_{\max}(A + cI, b, k) = \xi_{\max}(A, b, k) + c$. -/
theorem maxRitz_add_smul_one (hb : b ≠ 0) (hk : 0 < k) (c : ℝ) :
    maxRitz (A + c • 1) b k = maxRitz A b k + c := by
  simpa using maxRitz_smul_add (A := A) hb hk one_pos c

end Shift

/-! ### Exact Ritz values after $n$ steps -/

section Spectral

variable [FiniteDimensional ℝ E] {A : E →L[ℝ] E}

/-- Let $A$ be symmetric on a finite-dimensional space, $p$ a real polynomial and $a, C \in
\mathbb{R}$ with $(a - \mu)\, p(\mu)^2 \le C$ for every eigenvalue $\mu$ of $A$. Then for every
$w \in E$, with $y = p(A) w$,
$$a \|y\|^2 - \langle A y, y\rangle \le C \|w\|^2.$$ -/
theorem mul_norm_sq_aeval_sub_inner_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (p : ℝ[X]) {a C : ℝ}
    (h : ∀ μ, Module.End.HasEigenvalue (A : E →ₗ[ℝ] E) μ → (a - μ) * p.eval μ ^ 2 ≤ C)
    (w : E) :
    a * ‖aeval (A : E →ₗ[ℝ] E) p w‖ ^ 2 -
        ⟪A (aeval (A : E →ₗ[ℝ] E) p w), aeval (A : E →ₗ[ℝ] E) p w⟫ ≤ C * ‖w‖ ^ 2 := by
  have hs := hA.mul_norm_sq_sub_re_inner_eq_sum rfl a (aeval (A : E →ₗ[ℝ] E) p w)
  simp only [RCLike.re_to_real, ContinuousLinearMap.coe_coe] at hs
  rw [hs, hA.norm_sq_eq_sum_norm_repr_sq rfl w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb := (hA.eigenvectorBasis rfl).repr_aeval_apply_of_apply_eq_smul
    (hA.apply_eigenvectorBasis rfl) p w i
  rw [hb, norm_mul, mul_pow, ← mul_assoc]
  have hμ := h _ (hA.hasEigenvalue_eigenvalues rfl i)
  simp only [Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id] at hμ ⊢
  exact mul_le_mul_of_nonneg_right hμ (sq_nonneg _)

/-- Let $A$ be symmetric and $K$ an $A$-invariant subspace. If $A u = \mu u$, then the orthogonal
projection $v$ of $u$ onto $K$ satisfies $A v = \mu v$. -/
theorem apply_starProjection_eq_smul (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {K : Submodule ℝ E}
    (hK : ∀ y ∈ K, A y ∈ K) {u : E} {μ : ℝ} (hu : A u = μ • u) :
    A (K.starProjection u) = μ • K.starProjection u := by
  set v := K.starProjection u
  have hv : v ∈ K := K.starProjection_apply_mem u
  have hw : u - v ∈ Kᗮ := K.sub_starProjection_mem_orthogonal u
  have hAw : A (u - v) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← ContinuousLinearMap.coe_coe A, ← hA y, ContinuousLinearMap.coe_coe]
    exact Submodule.inner_right_of_mem_orthogonal (hK y hy) hw
  have hd1 : A v - μ • v ∈ K := K.sub_mem (hK v hv) (K.smul_mem μ hv)
  have heq : A v - μ • v = μ • (u - v) - A (u - v) := by
    rw [map_sub, hu, smul_sub]; abel
  have hd2 : A v - μ • v ∈ Kᗮ := heq ▸ Kᗮ.sub_mem (Kᗮ.smul_mem μ hw) hAw
  have h0 : A v - μ • v = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal hd1 hd2
    exact inner_self_eq_zero.1 this
  exact sub_eq_zero.1 h0

/-- Let $A$ be symmetric on $E$ of dimension $n$, $u$ a unit eigenvector for $\lambda_{\max}(A)$,
$b \in E$ with $\langle u, b\rangle \ne 0$, and $k \ge n$. Then
$$\xi_{\max}(A, b, k) = \lambda_{\max}(A).$$

For $k \ge n$ the Krylov subspace $\mathcal{K}_k(A, b)$ is $A$-invariant, so the orthogonal
projection of $u$ onto it is again an eigenvector for $\lambda_{\max}(A)$, and it is nonzero since
its inner product with $b$ is $\langle u, b\rangle$. Here $\lambda_{\max}(A)$ is the supremum of
`ContinuousLinearMap.rayleighQuotient A` over the nonzero vectors. -/
theorem maxRitz_eq_of_finrank_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {u b : E}
    (hu : A u = (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) • u) (hu1 : ‖u‖ = 1)
    (hub : ⟪u, b⟫ ≠ 0) {k : ℕ} (hk : Module.finrank ℝ E ≤ k) :
    maxRitz A b k = ⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y := by
  set L := ⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  have hb : b ≠ 0 := by rintro rfl; simp at hub
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu1
  have : Nontrivial E := ⟨⟨u, 0, hu0⟩⟩
  have hk0 : 0 < k := lt_of_lt_of_le Module.finrank_pos hk
  set K := Krylov.subspace (A : E →ₗ[ℝ] E) b k
  have hgrade : Krylov.grade (A : E →ₗ[ℝ] E) b ≤ k :=
    (Krylov.grade_le_finrank _ b).trans hk
  have hsucc : Krylov.subspace (A : E →ₗ[ℝ] E) b (k + 1) = K := by
    rw [Krylov.subspace_eq_of_grade_le _ b (hgrade.trans k.le_succ)]
    exact (Krylov.subspace_eq_of_grade_le _ b hgrade).symm
  have hinv := Krylov.mem_invtSubmodule_of_subspace_succ_eq _ b hsucc
  have hK : ∀ y ∈ K, A y ∈ K := fun y hy => hinv hy
  set v := K.starProjection u
  have hv : v ∈ K := K.starProjection_apply_mem u
  have hAv := apply_starProjection_eq_smul hA hK hu
  have hvb : ⟪v, b⟫ = ⟪u, b⟫ := by
    have h := Submodule.inner_left_of_mem_orthogonal (Krylov.self_mem_subspace _ b hk0)
      (K.sub_starProjection_mem_orthogonal u)
    rw [inner_sub_left] at h
    linarith
  have hv0 : v ≠ 0 := by rintro h; rw [h, inner_zero_left] at hvb; exact hub hvb.symm
  refine le_antisymm (maxRitz_le_iSup_rayleigh hb hk0) ?_
  have h := inner_le_maxRitz_mul_norm_sq (A := A) hv
  rw [hAv, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hv2 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv0; positivity
  exact le_of_mul_le_mul_right h hv2

end Spectral

/-! ### The gap-free deterministic bound -/

section GapFree

/-- For $\varepsilon \in (0, 1)$, $\sqrt\varepsilon \in (0, 1)$. -/
theorem _root_.Real.sqrt_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : √ε ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.sqrt_pos.2 hε0, by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hε0.le hε1⟩

/-- Let $\varepsilon \in (0, 1)$ and $m \in \mathbb{N}$. At $x = (1 + \varepsilon)/(1 -
\varepsilon) = \cosh(2\operatorname{artanh}\sqrt\varepsilon)$, the Chebyshev polynomial of the
fourth kind satisfies
$$\varepsilon\, W_m(x)^2 = (1 - \varepsilon) \sinh^2\big((2m + 1)\operatorname{artanh}
\sqrt\varepsilon\big).$$ -/
theorem mul_W_eval_sq_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) :
    ε * ((Chebyshev.W ℝ m).eval ((1 + ε) / (1 - ε))) ^ 2 =
      (1 - ε) * sinh ((2 * m + 1) * artanh √ε) ^ 2 := by
  obtain ⟨hs0, hs1⟩ := sqrt_mem_Ioo hε0 hε1
  set s := √ε
  have hss : s ^ 2 = ε := Real.sq_sqrt hε0.le
  have hmem : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hs1⟩
  set α := artanh s
  have hc := cosh_artanh hmem
  have hsh := sinh_artanh hmem
  have hr : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hr2 : √(1 - s ^ 2) ^ 2 = 1 - ε := by rw [Real.sq_sqrt (by nlinarith), hss]
  have h1ε : (1 - ε) ≠ 0 := by linarith
  have hcosh : cosh (2 * α) = (1 + ε) / (1 - ε) := by
    rw [cosh_two_mul, hc, hsh, div_pow, div_pow, hr2, hss]
    field_simp
  have key := Chebyshev.W_real_cosh_mul_sinh (2 * α) m
  rw [hcosh, show 2 * α / 2 = α by ring, hsh] at key
  have e : (((m : ℤ) : ℝ) + 1 / 2) * (2 * α) = (2 * m + 1) * α := by push_cast; ring
  rw [e] at key
  rw [← key, mul_pow, div_pow, hr2, hss]
  field_simp

variable [FiniteDimensional ℝ E] {A : E →L[ℝ] E}

/-- **Gap-free deterministic bound.** Let $A$ be a symmetric operator on a finite-dimensional real
inner product space $E$, $u$ a unit eigenvector of $A$ for $\lambda_{\max}(A)$, $\bar\varepsilon \in
(0, 1)$, $k \ge 1$, and $b \ne 0$ with
$$|\langle u, b\rangle| \ge \frac{\|b\|}{\cosh\big((2k - 1)\operatorname{artanh}
\sqrt{\bar\varepsilon}\big)}.$$
Then
$$\lambda_{\max}(A) - \xi_{\max}(A, b, k) \le \bar\varepsilon\,(\lambda_{\max}(A) -
\lambda_{\min}(A)).$$

Here $\lambda_{\min}(A)$ and $\lambda_{\max}(A)$ are the infimum and the supremum of
`ContinuousLinearMap.rayleighQuotient A` over the nonzero vectors. The proof evaluates the Rayleigh
quotient at $z = W_{k-1}(2(A - \lambda_{\min})/((1 - \bar\varepsilon)(\lambda_{\max} -
\lambda_{\min})) - 1)\, b \in \mathcal{K}_k(A, b)$, with the Chebyshev polynomial of the fourth
kind `Polynomial.Chebyshev.W`.

This is a step of the proof of Theorem 4.2 of [kuczynski1992estimating]. -/
theorem maxRitz_gap_le_of_abs_inner_ge (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {u b : E}
    (hu : A u = (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) • u) (hu1 : ‖u‖ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ} (hk : 0 < k) (hb : b ≠ 0)
    (hub : ‖b‖ / cosh ((2 * k - 1) * artanh √ε) ≤ |⟪u, b⟫|) :
    (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) - maxRitz A b k ≤
      ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) := by
  set L := ⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  set ℓ := ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  have : Nontrivial E := ⟨⟨b, 0, hb⟩⟩
  have hD : 0 ≤ L - ℓ := sub_nonneg.2 (ContinuousLinearMap.iInf_rayleigh_le_iSup_rayleigh A)
  suffices h : ∃ z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k, z ≠ 0 ∧
      (L - ε * (L - ℓ)) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫ by
    obtain ⟨z, hz, hz0, hq⟩ := h
    have h2 := inner_le_maxRitz_mul_norm_sq (A := A) hz
    have hz2 : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz0; positivity
    have := le_of_mul_le_mul_right (hq.trans h2) hz2
    linarith
  rcases hD.eq_or_lt with hD0 | hDpos
  · refine ⟨b, Krylov.self_mem_subspace _ b hk, hb, ?_⟩
    have hLl : L = ℓ := by linarith
    have := ContinuousLinearMap.iInf_rayleigh_mul_norm_sq_le A b
    rw [hLl, sub_self, mul_zero, sub_zero]
    exact this
  obtain ⟨hs0, hs1⟩ := sqrt_mem_Ioo hε0 hε1
  set δ := (1 - ε) * (L - ℓ) with hδ
  have hδpos : 0 < δ := mul_pos (by linarith) hDpos
  set a := L - ε * (L - ℓ) with ha
  have haδ : a - ℓ = δ := by rw [ha, hδ]; ring
  set m := k - 1 with hm
  have hmk : (m : ℝ) = k - 1 := by rw [hm, Nat.cast_sub (by omega : 1 ≤ k)]; simp
  set q : ℝ[X] := C (2 / δ) * (X - C ℓ) - 1 with hq
  set p : ℝ[X] := (Chebyshev.W ℝ m).comp q with hp
  have hpeval : ∀ μ, p.eval μ = (Chebyshev.W ℝ m).eval (2 / δ * (μ - ℓ) - 1) := by
    intro μ; simp [p, q, eval_comp]
  have hpdeg : p.degree < k := by
    have hq1 : q.natDegree ≤ 1 := by rw [hq]; compute_degree
    have h1 : p.natDegree ≤ m :=
      natDegree_comp_le.trans ((Nat.mul_le_mul (Chebyshev.natDegree_W_le ℝ m) hq1).trans
        (by simp))
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < k by omega))
  set t := ⟪u, b⟫ with ht
  set w := b - t • u with hw
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  have huw : ⟪u, w⟫ = 0 := by simp [w, inner_sub_right, inner_smul_right, hu1, ← ht]
  have hbw : ‖w‖ ^ 2 = ‖b‖ ^ 2 - t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, huu,
      real_inner_comm u b, ← ht, RCLike.conj_to_real]
    ring
  have hAu' : (A : E →ₗ[ℝ] E) u = L • u := hu
  set y := aeval (A : E →ₗ[ℝ] E) p w with hy
  set P := p.eval L with hP
  have hpu : aeval (A : E →ₗ[ℝ] E) p u = P • u := Polynomial.aeval_apply_of_apply_eq_smul hAu' p
  have huy : ⟪u, y⟫ = 0 := by
    have := hA.inner_aeval_apply_of_apply_eq_smul (u := u) (μ := L) hAu' p w
    rw [hy]
    simpa [huw] using this
  have hyu : ⟪y, u⟫ = 0 := by rw [real_inner_comm, huy]
  have hAyu : ⟪A y, u⟫ = 0 := by
    rw [← ContinuousLinearMap.coe_coe A, hA y u, ContinuousLinearMap.coe_coe, hu,
      inner_smul_right, hyu, mul_zero]
  set c := t * P with hc
  have hz : aeval (A : E →ₗ[ℝ] E) p b = c • u + y := by
    have hbe : b = t • u + w := by simp [w]
    rw [hbe, map_add, map_smul, hpu, smul_smul]
  set z := aeval (A : E →ₗ[ℝ] E) p b with hzdef
  have hzK : z ∈ Krylov.subspace (A : E →ₗ[ℝ] E) b k := Krylov.aeval_apply_mem_subspace _ b hpdeg
  have hquad : ⟪A z, z⟫ - a * ‖z‖ ^ 2 = c ^ 2 * (L - a) + (⟪A y, y⟫ - a * ‖y‖ ^ 2) := by
    rw [hz, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hu, huu, huy, hyu, hAyu, RCLike.conj_to_real]
    ring
  have hspec : a * ‖y‖ ^ 2 - ⟪A y, y⟫ ≤ δ * ‖w‖ ^ 2 := by
    refine mul_norm_sq_aeval_sub_inner_le hA p (fun μ hμ => ?_) w
    have hμA : μ ∈ spectrum ℝ A := by
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      rw [spectrum.mem_iff]
      rintro ⟨u, hu⟩
      have h0 : (algebraMap ℝ (E →L[ℝ] E) μ - A) v = 0 := by
        rw [sub_apply, ContinuousLinearMap.algebraMap_apply,
          ← ContinuousLinearMap.coe_coe A, Module.End.mem_eigenspace_iff.1 hv.1, sub_self]
      have h1 : (↑u⁻¹ : E →L[ℝ] E) ((u : E →L[ℝ] E) v) = v := by
        change ((↑u⁻¹ * ↑u : E →L[ℝ] E)) v = v
        rw [Units.inv_mul]; rfl
      rw [hu, h0, map_zero] at h1
      exact hv.2 h1.symm
    obtain ⟨h1, h2⟩ := A.mem_Icc_of_ofReal_mem_spectrum (t := μ) (by simpa using hμA)
    rw [hpeval]
    by_cases hμa : a ≤ μ
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans hδpos.le
    · push Not at hμa
      set x := 2 / δ * (μ - ℓ) - 1 with hx
      have hx1 : -1 ≤ x := by
        rw [hx]; have : 0 ≤ 2 / δ * (μ - ℓ) := by positivity
        linarith
      have hx2 : x ≤ 1 := by
        rw [hx, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hδpos]; linarith
      have hW := Chebyshev.one_sub_mul_W_sq_le (m : ℤ) ⟨hx1, hx2⟩
      have hamu : a - μ = δ / 2 * (1 - x) := by
        rw [hx]; field_simp; linarith
      rw [hamu]
      calc δ / 2 * (1 - x) * (Chebyshev.W ℝ m).eval x ^ 2
          = δ / 2 * ((1 - x) * (Chebyshev.W ℝ m).eval x ^ 2) := by ring
        _ ≤ δ / 2 * 2 := by gcongr
        _ = δ := by ring
  set Y := (2 * (k : ℝ) - 1) * artanh √ε with hY
  have hPsq : ε * P ^ 2 = (1 - ε) * sinh Y ^ 2 := by
    have hxL : 2 / δ * (L - ℓ) - 1 = (1 + ε) / (1 - ε) := by
      rw [hδ]; field_simp; ring
    rw [hP, hpeval L, hxL, mul_W_eval_sq_eq hε0 hε1 m, hmk, hY]
    ring_nf
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hYpos : 0 < Y := mul_pos (by linarith) (artanh_pos ⟨hs0, hs1⟩)
  have hcY : 0 < cosh Y := cosh_pos Y
  have htb : ‖b‖ ≤ |t| * cosh Y := by rwa [div_le_iff₀ hcY] at hub
  have htb2 : ‖b‖ ^ 2 ≤ t ^ 2 * cosh Y ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg b) htb 2
    rwa [mul_pow, sq_abs] at this
  refine ⟨z, hzK, ?_, ?_⟩
  · intro h0
    have huz : ⟪u, z⟫ = c := by
      rw [hz, inner_add_right, inner_smul_right, huu, huy]; ring
    rw [h0, inner_zero_right] at huz
    have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
    have ht0 : t ≠ 0 := by
      rintro h; rw [h, abs_zero, zero_mul] at htb; linarith
    have hP0 : P ≠ 0 := by
      rintro h
      rw [h] at hPsq
      have h1 : 0 < sinh Y := sinh_pos_iff.2 hYpos
      have h2 : 0 < (1 - ε) * sinh Y ^ 2 := mul_pos (by linarith) (by positivity)
      rw [zero_pow two_ne_zero, mul_zero] at hPsq
      linarith
    exact mul_ne_zero ht0 hP0 huz.symm
  · have hsY := cosh_sq Y
    have key : δ * (‖b‖ ^ 2 - t ^ 2) ≤ δ * (t ^ 2 * sinh Y ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδpos.le
    have hLa : L - a = ε * (L - ℓ) := by rw [ha]; ring
    have hc2 : c ^ 2 * (L - a) = t ^ 2 * (ε * P ^ 2) * (L - ℓ) := by rw [hc, hLa]; ring
    rw [hPsq] at hc2
    have : 0 ≤ ⟪A z, z⟫ - a * ‖z‖ ^ 2 := by
      rw [hquad, hc2]
      rw [hbw] at hspec
      have : δ * (t ^ 2 * sinh Y ^ 2) = t ^ 2 * ((1 - ε) * sinh Y ^ 2) * (L - ℓ) := by
        rw [hδ]; ring
      linarith
    linarith

end GapFree

/-! ### Arithmetic for the probabilistic bound -/

section Arith

/-- For $0 \le t < 1$, $t \le \operatorname{artanh} t$. -/
theorem _root_.Real.le_artanh {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : t ≤ artanh t := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := t) (by rw [abs_of_nonneg h0]; exact h1)
  have hle := le_hasSum hs 0 (fun j _ => by positivity)
  rw [artanh_eq_half_log ⟨by linarith, h1.le⟩, Real.log_div (by linarith) (by linarith)]
  simp at hle
  linarith

/-- The numerical core of Theorem 4.2(a) of [kuczynski1992estimating]. Let $n \ge 2$, $X > 0$ and
$1.648\sqrt n\, e^{-X} < 1$. Then, with $s = 1/\cosh X$,
$$\sqrt{\frac{2(n-1)}{\pi}}\,\frac{s}{\sqrt{1 - s^2}} \le 1.648\sqrt n\, e^{-X}.$$
The left side is $\sqrt{2(n-1)/\pi}/\sinh X$; the proof uses $\pi > 3.14$. -/
theorem sqrt_mul_div_le {n : ℕ} (hn : 2 ≤ n) {X : ℝ} (hX : 0 < X)
    (h : 1.648 * √n * exp (-X) < 1) :
    √(2 * (n - 1) / π) * ((cosh X)⁻¹ / √(1 - (cosh X)⁻¹ ^ 2)) ≤ 1.648 * √n * exp (-X) := by
  have hsh : 0 < sinh X := sinh_pos_iff.2 hX
  have hch : 0 < cosh X := cosh_pos X
  have hfrac : (cosh X)⁻¹ / √(1 - (cosh X)⁻¹ ^ 2) = (sinh X)⁻¹ := by
    have : 1 - (cosh X)⁻¹ ^ 2 = (sinh X / cosh X) ^ 2 := by
      rw [div_pow, sinh_sq]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
    field_simp
  rw [hfrac]
  set y := exp (-X) with hy
  have hy0 : 0 < y := exp_pos _
  have hy1 : y < 1 := by rw [hy, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hsinh : sinh X = (1 - y ^ 2) / (2 * y) := by
    rw [sinh_eq, show exp X = y⁻¹ by rw [hy, exp_neg, inv_inv], ← hy]
    field_simp
  set r := √(n : ℝ) with hr
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr2 : r ^ 2 = n := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  set z := y ^ 2 with hz
  have hz0 : 0 ≤ z := sq_nonneg y
  have hz1 : z < 1 := by nlinarith
  -- `2.715904 n z < 1`
  have hcz : 2.715904 * n * z < 1 := by
    have h2 : (1.648 * r * y) ^ 2 < 1 := by
      have h0 : 0 ≤ 1.648 * r * y := by positivity
      nlinarith
    have : (1.648 * r * y) ^ 2 = 2.715904 * n * z := by rw [hz, ← hr2]; ring
    linarith
  have key : √(2 * (n - 1) / π) ≤ 1.648 * r * (1 - z) / 2 := by
    have hpos : 0 ≤ 1.648 * r * (1 - z) / 2 := by
      have : 0 ≤ 1 - z := by linarith
      positivity
    rw [show 1.648 * r * (1 - z) / 2 = √((1.648 * r * (1 - z) / 2) ^ 2) from
      (Real.sqrt_sq hpos).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ pi_pos]
    set N : ℝ := (n : ℝ)
    set w := 1 - z
    have hw : 2.715904 * N - 1 < 2.715904 * N * w := by rw [show w = 1 - z from rfl]; linarith
    have hpos1 : 0 < 2.715904 * N - 1 := by linarith
    have hsq : (2.715904 * N - 1) ^ 2 ≤ (2.715904 * N * w) ^ 2 := by
      have := hw.le; nlinarith
    have hpoly : 8 * 2.715904 * N * (N - 1) ≤ 3.14 * (2.715904 * N - 1) ^ 2 := by nlinarith
    have hπ : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hRHS : (1.648 * r * w / 2) ^ 2 = 2.715904 * N * w ^ 2 / 4 := by
      rw [show N = r ^ 2 from hr2.symm]; ring
    rw [hRHS]
    have hmain : 8 * (N - 1) ≤ 3.14 * (2.715904 * N * w ^ 2) := by
      have hcN : 0 < 2.715904 * N := by linarith
      have : 8 * (N - 1) * (2.715904 * N) ≤ 3.14 * (2.715904 * N * w ^ 2) * (2.715904 * N) := by
        nlinarith
      exact le_of_mul_le_mul_right this hcN
    have hnn : 0 ≤ 2.715904 * N * w ^ 2 := by positivity
    nlinarith
  rw [hsinh, inv_div]
  have h1z : 0 < 1 - z := by linarith
  calc √(2 * (n - 1) / π) * (2 * y / (1 - y ^ 2))
      ≤ 1.648 * r * (1 - z) / 2 * (2 * y / (1 - y ^ 2)) := by gcongr
    _ = 1.648 * r * y := by rw [← hz]; field_simp

end Arith

/-! ### The Kuczyński–Woźniakowski probability bound, for a measure with a slab bound -/

section Probability

variable [FiniteDimensional ℝ E] [MeasurableSpace E] {A : E →L[ℝ] E}

/-- A measure $\mu$ on the unit sphere of $E$, with $n = \dim E$, has the **slab bound** if, for
$n \ge 2$, every unit vector $u$ and every $0 \le s < 1$,
$$\mu\{b \mid |\langle u, b\rangle| \le s\} \le \sqrt{\frac{2(n-1)}{\pi}}\,
\frac{s}{\sqrt{1 - s^2}}.$$
The uniform distribution `MeasureTheory.Measure.uniformSphere E` has it
(`MeasureTheory.Measure.uniformSphere_abs_inner_le`). -/
def SlabBound (μ : Measure (sphere (0 : E) 1)) : Prop :=
  2 ≤ finrank ℝ E → ∀ u : E, ‖u‖ = 1 → ∀ s : ℝ, 0 ≤ s → s < 1 →
    μ {b | |⟪u, (b : E)⟫| ≤ s} ≤
      ENNReal.ofReal (√(2 * (finrank ℝ E - 1) / π) * (s / √(1 - s ^ 2)))

omit [MeasurableSpace E] in
/-- A symmetric operator on a nonzero finite-dimensional space has a unit eigenvector for
$\lambda_{\max}(A)$. -/
theorem exists_unit_eigenvector_iSup [Nontrivial E] (hA : (A : E →ₗ[ℝ] E).IsSymmetric) :
    ∃ u : E, ‖u‖ = 1 ∧ A u = (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) • u := by
  have h := hA.hasEigenvalue_iSup_of_finiteDimensional
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv.2
  refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0], ?_⟩
  have hAv := Module.End.mem_eigenspace_iff.1 hv.1
  rw [map_smul]
  change ‖v‖⁻¹ • (A : E →ₗ[ℝ] E) v = _
  rw [hAv, smul_comm]
  rfl

/-- Let $\mu$ be a measure on the unit sphere with the slab bound, $A$ symmetric, $\bar\varepsilon
\ge 0$ and $k \ge n$. Then
$$\mu\{b \mid \lambda_{\max}(A) - \xi_{\max}(A, b, k) > \bar\varepsilon(\lambda_{\max}(A) -
\lambda_{\min}(A))\} = 0.$$

This is the exact case $k = n$ of (45) in Lemma 9 of [royer2020newton]. -/
theorem measure_maxRitz_gap_gt_eq_zero_of_slabBound {μ : Measure (sphere (0 : E) 1)}
    (hμ : SlabBound μ) (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : finrank ℝ E ≤ k) :
    μ {b | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) - maxRitz A b k} = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) := inferInstance
    convert measure_empty (μ := μ)
  obtain ⟨u, hu1, hu⟩ := exists_unit_eigenvector_iSup hA
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu1
  have hsub : {b : sphere (0 : E) 1 | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) - maxRitz A b k} ⊆
      {b | |⟪u, (b : E)⟫| ≤ 0} := by
    intro b hb
    simp only [mem_ofPred_eq, abs_nonpos_iff]
    by_contra hub
    rw [mem_ofPred_eq, maxRitz_eq_of_finrank_le hA hu hu1 hub hk, sub_self] at hb
    have := sub_nonneg.2 (ContinuousLinearMap.iInf_rayleigh_le_iSup_rayleigh A)
    nlinarith
  refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
  rcases le_or_gt 2 (finrank ℝ E) with h2 | h2
  · refine (hμ h2 u hu1 0 le_rfl zero_lt_one).trans ?_
    simp
  · have h1 : finrank ℝ E = 1 := by have := Module.finrank_pos (R := ℝ) (M := E); omega
    have : {b : sphere (0 : E) 1 | |⟪u, (b : E)⟫| ≤ 0} = ∅ := by
      ext b
      simp only [mem_ofPred_eq, abs_nonpos_iff, mem_empty_iff_false, iff_false]
      intro hb
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu0).1 h1 b
      rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, hu1] at hb
      have hb1 : ‖(b : E)‖ = 1 := by simp
      rw [← hc, norm_smul, hu1] at hb1
      simp only [one_pow, mul_one] at hb hb1
      rw [hb, norm_zero] at hb1
      exact zero_ne_one hb1
    rw [this, measure_empty]

/-- Let $\mu$ be a measure on the unit sphere of $E$, $n = \dim E$, that is zero or a probability
measure and has the slab bound, let $A$ be symmetric, $\bar\varepsilon \in [0, 1)$ and $k \in
\mathbb{N}$. Then
$$\mu\{b \mid \lambda_{\max}(A) - \xi_{\max}(A, b, k) > \bar\varepsilon(\lambda_{\max}(A) -
\lambda_{\min}(A))\} \le 1.648\sqrt{n}\, e^{-\sqrt{\bar\varepsilon}(2k - 1)}.$$

This is Theorem 4.2(a) of [kuczynski1992estimating], for a measure with the slab bound. -/
theorem measure_maxRitz_gap_gt_le_of_slabBound {μ : Measure (sphere (0 : E) 1)}
    [IsZeroOrProbabilityMeasure μ] (hμ : SlabBound μ) (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (k : ℕ) :
    μ {b | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) - maxRitz A b k} ≤
      ENNReal.ofReal (1.648 * √(finrank ℝ E) * exp (-(√ε * (2 * k - 1)))) := by
  set n := finrank ℝ E with hn
  set X := √ε * (2 * (k : ℝ) - 1) with hX
  rcases le_or_gt 1 (1.648 * √(n : ℝ) * exp (-X)) with hR | hR
  · exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hR)
  rcases le_or_gt n k with hkn | hkn
  · rw [measure_maxRitz_gap_gt_eq_zero_of_slabBound hμ hA hε0 hkn]
    exact zero_le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hXpos : 0 < X := by
    by_contra hX0
    push Not at hX0
    have h1 : 1 ≤ exp (-X) := one_le_exp (by linarith)
    have h2 : 1 ≤ √(n : ℝ) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hn1
    have : 1 ≤ √(n : ℝ) * exp (-X) := by nlinarith
    linarith
  have hsε : 0 < √ε := by
    by_contra h
    push Not at h
    have : X ≤ 0 := by
      rw [hX, le_antisymm h (Real.sqrt_nonneg ε), zero_mul]
    linarith
  have hε0' : 0 < ε := Real.sqrt_pos.1 hsε
  have hk1 : 0 < k := by
    by_contra h
    push Not at h
    have : k = 0 := by omega
    rw [hX, this] at hXpos
    simp at hXpos
    linarith
  have hn2 : 2 ≤ n := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  obtain ⟨u, hu1, hu⟩ := exists_unit_eigenvector_iSup hA
  set s := (cosh X)⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ (one_lt_cosh.2 hXpos.ne')
  have hsub : {b : sphere (0 : E) 1 | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) - maxRitz A b k} ⊆
      {b | |⟪u, (b : E)⟫| ≤ s} := by
    intro b hb
    simp only [mem_ofPred_eq] at hb ⊢
    by_contra hlt
    push Not at hlt
    have hb1 : ‖(b : E)‖ = 1 := by simp
    have hb0 : (b : E) ≠ 0 := by rintro h; rw [h, norm_zero] at hb1; exact zero_ne_one hb1
    obtain ⟨hs0', hs1'⟩ := sqrt_mem_Ioo hε0' hε1
    have hXY : X ≤ (2 * k - 1) * artanh √ε := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      rw [hX, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_artanh hs0'.le hs1') (by linarith)
    have hcosh : cosh X ≤ cosh ((2 * k - 1) * artanh √ε) := by
      rw [cosh_le_cosh, abs_of_pos hXpos, abs_of_pos (hXpos.trans_le hXY)]
      exact hXY
    have hub : ‖(b : E)‖ / cosh ((2 * k - 1) * artanh √ε) ≤ |⟪u, (b : E)⟫| := by
      rw [hb1, one_div]
      exact (inv_anti₀ (cosh_pos X) hcosh).trans hlt.le
    have := maxRitz_gap_le_of_abs_inner_ge hA hu hu1 hε0' hε1 hk1 hb0 hub
    linarith
  refine (measure_mono hsub).trans ((hμ hn2 u hu1 s hs0 hs1).trans ?_)
  exact ENNReal.ofReal_le_ofReal (sqrt_mul_div_le hn2 hXpos hR)

end Probability

/-! ### The smallest Ritz value through the largest one of $-A$ -/

section Neg

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The failure set of the smallest Ritz value of $A$ is the failure set of the largest Ritz value
of $-A$:
$\xi_{\min}(A, b, k) - \lambda_{\min}(A) = \lambda_{\max}(-A) - \xi_{\max}(-A, b, k)$ and
$\lambda_{\max}(A) - \lambda_{\min}(A) = \lambda_{\max}(-A) - \lambda_{\min}(-A)$. -/
theorem setOf_minRitz_gap_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (ε : ℝ) (k : ℕ) :
    {b : sphere (0 : E) 1 | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      minRitz A b k - ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y} =
    {b : sphere (0 : E) 1 | ε * ((⨆ y : {y : E // y ≠ 0}, (-A).rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, (-A).rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, (-A).rayleighQuotient y) - maxRitz (-A) b k} := by
  ext b
  simp only [mem_ofPred_eq, maxRitz_neg]
  rw [ContinuousLinearMap.iInf_rayleigh_eq_neg_iSup_neg A,
    ContinuousLinearMap.iSup_rayleigh_eq_neg_iInf_neg A]
  constructor <;> intro h <;> linarith

end Neg

/-! ### The uniform distribution on the sphere -/

section Uniform

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] E}

open MeasureTheory.Measure

/-- The uniform distribution on the unit sphere has the slab bound. -/
theorem slabBound_uniformSphere : SlabBound (uniformSphere E) :=
  fun hn _ hu _ hs0 hs1 => uniformSphere_abs_inner_le hn hu hs0 hs1

/-- Let $A$ be a symmetric operator on a finite-dimensional real inner product space $E$ of
dimension $n$, $\bar\varepsilon \in [0, 1)$ and $k \in \mathbb{N}$. For $b$ uniformly distributed on
the unit sphere,
$$\mathbb{P}\big(\lambda_{\max}(A) - \xi_{\max}(A, b, k) > \bar\varepsilon(\lambda_{\max}(A) -
\lambda_{\min}(A))\big) \le 1.648\sqrt{n}\, e^{-\sqrt{\bar\varepsilon}(2k - 1)}.$$

The source assumes $k \ge 1$ and $n \ge 1$; the bound holds for all $k$ and
$n$, since its right side is at least $1$ when $k = 0$, and the sphere is empty when $n = 0$.

The probability is the outer measure `MeasureTheory.Measure.uniformSphere E` of the failure set,
so no measurability is needed; $\lambda_{\min}(A)$ and $\lambda_{\max}(A)$ are the infimum and
the supremum of `ContinuousLinearMap.rayleighQuotient A` over the nonzero vectors. The same bound
for $\xi_{\min}$ is `Lanczos.measure_minRitz_gap_gt_le`, and the case $k \ge n$ is
`Lanczos.measure_maxRitz_gap_gt_eq_zero`. The proof combines
`Lanczos.maxRitz_gap_le_of_abs_inner_ge` with the slab bound
`MeasureTheory.Measure.uniformSphere_abs_inner_le`.

This is Theorem 4.2(a) of [kuczynski1992estimating], and (44)–(45) of Lemma 9 of
[royer2020newton]. -/
theorem measure_maxRitz_gap_gt_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (k : ℕ) :
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) - maxRitz A b k} ≤
      ENNReal.ofReal (1.648 * √(finrank ℝ E) * exp (-(√ε * (2 * k - 1)))) :=
  measure_maxRitz_gap_gt_le_of_slabBound slabBound_uniformSphere hA hε0 hε1 k

/-- Let $A$ be symmetric on $E$ of dimension $n$, $\bar\varepsilon \ge 0$ and $k \ge n$. For $b$
uniformly distributed on the unit sphere,
$$\mathbb{P}\big(\lambda_{\max}(A) - \xi_{\max}(A, b, k) > \bar\varepsilon(\lambda_{\max}(A) -
\lambda_{\min}(A))\big) = 0.$$

This is the case $k = n$ of (45) in Lemma 9 of [royer2020newton]. -/
theorem measure_maxRitz_gap_gt_eq_zero (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {ε : ℝ} (hε : 0 ≤ ε)
    {k : ℕ} (hk : finrank ℝ E ≤ k) :
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) - maxRitz A b k} = 0 :=
  measure_maxRitz_gap_gt_eq_zero_of_slabBound slabBound_uniformSphere hA hε hk

/-- Let $A$ be symmetric on $E$ of dimension $n$, $\bar\varepsilon \in [0, 1)$ and $k \in
\mathbb{N}$. For $b$ uniformly distributed on the unit sphere,
$$\mathbb{P}\big(\xi_{\min}(A, b, k) - \lambda_{\min}(A) > \bar\varepsilon(\lambda_{\max}(A) -
\lambda_{\min}(A))\big) \le 1.648\sqrt{n}\, e^{-\sqrt{\bar\varepsilon}(2k - 1)}.$$
This is `Lanczos.measure_maxRitz_gap_gt_le` for $-A$.

This is (47) under (45) in Lemma 9 of [royer2020newton]. -/
theorem measure_minRitz_gap_gt_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (k : ℕ) :
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      minRitz A b k - ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y} ≤
      ENNReal.ofReal (1.648 * √(finrank ℝ E) * exp (-(√ε * (2 * k - 1)))) := by
  rw [setOf_minRitz_gap_eq]
  exact measure_maxRitz_gap_gt_le (by rw [ContinuousLinearMap.toLinearMap_neg]; exact hA.neg)
    hε0 hε1 k

/-- The probability that $\xi_{\min}(A, b, k) - \lambda_{\min}(A) >
\bar\varepsilon(\lambda_{\max}(A) - \lambda_{\min}(A))$ is $0$ when $A$ is symmetric,
$\bar\varepsilon \ge 0$ and $k \ge n$.

This is (47) for $k \ge n$ in Lemma 9 of [royer2020newton]. -/
theorem measure_minRitz_gap_gt_eq_zero (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {ε : ℝ} (hε : 0 ≤ ε)
    {k : ℕ} (hk : finrank ℝ E ≤ k) :
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      minRitz A b k - ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y} = 0 := by
  rw [setOf_minRitz_gap_eq]
  exact measure_maxRitz_gap_gt_eq_zero (by rw [ContinuousLinearMap.toLinearMap_neg]; exact hA.neg)
    hε hk

/-- The arithmetic of (46): if $n \ge 1$, $\bar\varepsilon, \delta \in (0, 1)$ and
$k \ge 1 + \lceil \ln(2.75 n/\delta^2)/(4\sqrt{\bar\varepsilon})\rceil$, then
$1.648\sqrt n\, e^{-\sqrt{\bar\varepsilon}(2k-1)} \le \delta$. -/
theorem kw_bound_le_of_le {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {k : ℕ} (hk : 1 + ⌈1 / (4 * √ε) * log (2.75 * n / δ ^ 2)⌉₊ ≤ k) :
    1.648 * √(n : ℝ) * exp (-(√ε * (2 * k - 1))) ≤ δ := by
  set c := 1 / (4 * √ε) * log (2.75 * n / δ ^ 2) with hc
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set Q := 2.75 * (n : ℝ) / δ ^ 2 with hQ
  have hQpos : 0 < Q := by positivity
  have hkc : 1 + c ≤ (k : ℝ) := by
    have h1 : (((1 + ⌈c⌉₊ : ℕ)) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h1
    linarith [Nat.le_ceil c]
  have hc4 : 4 * √ε * c = log Q := by rw [hc]; field_simp
  have hX : log Q ≤ 2 * (√ε * (2 * k - 1)) := by
    rw [← hc4]
    have : 2 * c + 1 ≤ 2 * k - 1 := by linarith
    have hlogpos : 0 ≤ log Q := Real.log_nonneg (by
      rw [hQ, le_div_iff₀ (by positivity)]; nlinarith)
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    nlinarith
  set e := exp (-(√ε * (2 * k - 1))) with he
  have he2 : e ^ 2 ≤ Q⁻¹ := by
    rw [he, ← Real.exp_natCast_mul, ← Real.exp_log hQpos, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hsq : (1.648 * √(n : ℝ) * e) ^ 2 ≤ δ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    calc 1.648 ^ 2 * (n : ℝ) * e ^ 2 ≤ 1.648 ^ 2 * n * Q⁻¹ := by gcongr
      _ = 1.648 ^ 2 / 2.75 * δ ^ 2 := by rw [hQ]; field_simp
      _ ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have he0 : 0 ≤ 1.648 * √(n : ℝ) * e := by positivity
  exact (pow_le_pow_iff_left₀ he0 hδ0.le two_ne_zero).1 hsq

/-- Let $A$ be symmetric on $E$ of dimension $n$, $\bar\varepsilon \in (0, 1)$, $\delta \in (0, 1)$
and
$$k \ge \min\Big\{n, 1 + \Big\lceil \frac{1}{4\sqrt{\bar\varepsilon}}\ln\frac{2.75\, n}{\delta^2}
\Big\rceil\Big\}.$$
For $b$ uniformly distributed on the unit sphere, each of the events
$\lambda_{\max}(A) - \xi_{\max}(A, b, k) > \bar\varepsilon(\lambda_{\max}(A) -
\lambda_{\min}(A))$ and $\xi_{\min}(A, b, k) - \lambda_{\min}(A) > \bar\varepsilon
(\lambda_{\max}(A) - \lambda_{\min}(A))$ has probability at most $\delta$.

The ceiling is `Nat.ceil`. The proof uses $1.648^2 < 2.75$.

This is the sufficient iteration count (46) in Lemma 9 of [royer2020newton]. -/
theorem measure_ritz_gap_gt_le_of_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {ε δ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : min (finrank ℝ E) (1 + ⌈1 / (4 * √ε) * log (2.75 * finrank ℝ E / δ ^ 2)⌉₊) ≤ k) :
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) - maxRitz A b k} ≤ ENNReal.ofReal δ ∧
    uniformSphere E {b | ε * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) <
      minRitz A b k - ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y} ≤ ENNReal.ofReal δ := by
  rcases le_or_gt (finrank ℝ E) k with hkn | hkn
  · rw [measure_maxRitz_gap_gt_eq_zero hA hε0.le hkn, measure_minRitz_gap_gt_eq_zero hA hε0.le hkn]
    exact ⟨zero_le, zero_le⟩
  have hk' : 1 + ⌈1 / (4 * √ε) * log (2.75 * finrank ℝ E / δ ^ 2)⌉₊ ≤ k := by
    rcases le_total (finrank ℝ E) (1 + ⌈1 / (4 * √ε) * log (2.75 * finrank ℝ E / δ ^ 2)⌉₊)
      with h | h
    · rw [min_eq_left h] at hk; omega
    · rwa [min_eq_right h] at hk
  have hb := ENNReal.ofReal_le_ofReal (kw_bound_le_of_le (by omega) hε0 hδ0 hδ1 hk')
  exact ⟨(measure_maxRitz_gap_gt_le hA hε0.le hε1 k).trans hb,
    (measure_minRitz_gap_gt_le hA hε0.le hε1 k).trans hb⟩

/-- The identity
$\frac{1}{4\sqrt{\varepsilon/(4M)}} = \frac12\sqrt{M/\varepsilon}$ for $\varepsilon, M > 0$. -/
theorem one_div_four_mul_sqrt_div {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    1 / (4 * √(ε / (4 * M))) = 1 / 2 * √(M / ε) := by
  have h1 : √(ε / (4 * M)) = √(ε / M) / 2 := by
    rw [show ε / (4 * M) = ε / M / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  have h2 : √(M / ε) = (√(ε / M))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have h3 : 0 < √(ε / M) := Real.sqrt_pos.2 (by positivity)
  rw [h1, h2]
  field_simp
  ring

/-- Let $A$ be a symmetric operator on $E$ of dimension $n$ with $\|A\| \le M$, let $\varepsilon >
0$, $\delta \in (0, 1)$ and
$$k \ge \min\Big\{n, 1 + \Big\lceil \frac12 \ln\frac{2.75\, n}{\delta^2}\sqrt{\frac{M}
{\varepsilon}}\Big\rceil\Big\}.$$
For $b$ uniformly distributed on the unit sphere,
$$\mathbb{P}\big(\xi_{\min}(A, b, k) > \lambda_{\min}(A) + \varepsilon/2\big) \le \delta.$$

The source says that the Lanczos method finds $\lambda_{\min}(A)$ to absolute
precision $\varepsilon/2$ in at most the displayed number of iterations with probability at least
$1 - \delta$; here "$k$ iterations" is the $k$-dimensional Krylov subspace `Krylov.subspace A b k`,
and the statement holds for every $k$ at least that number. The source allows $\delta = 0$, for
which the bound is vacuous in its own proof; here $\delta \in (0, 1)$.

When $\varepsilon \ge 4M$ every unit $b$ already has $\langle A b, b\rangle \le M \le
\lambda_{\min}(A) + \varepsilon/2$; otherwise the result is (47) with $\bar\varepsilon =
\varepsilon/(4M)$ (`Lanczos.measure_ritz_gap_gt_le_of_le`).

This is Lemma 2 of [royer2020newton]. -/
theorem measure_minRitz_gt_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {M ε δ : ℝ} (hAM : ‖A‖ ≤ M)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : min (finrank ℝ E) (1 + ⌈1 / 2 * log (2.75 * finrank ℝ E / δ ^ 2) * √(M / ε)⌉₊) ≤ k) :
    uniformSphere E {b | (⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) + ε / 2 <
      minRitz A b k} ≤ ENNReal.ofReal δ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) := inferInstance
    refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := uniformSphere E)
  set L := ⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  set ℓ := ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  have hL := ContinuousLinearMap.iSup_rayleigh_le_norm A
  have hℓ := ContinuousLinearMap.neg_norm_le_iInf_rayleigh A
  have hk1 : 0 < k := by
    have : 0 < finrank ℝ E := Module.finrank_pos
    omega
  rcases le_or_gt (4 * M) ε with hεM | hεM
  · -- every unit vector already gives a good estimate
    have : {b : sphere (0 : E) 1 | ℓ + ε / 2 < minRitz A b k} = ∅ := by
      ext b
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hb1 : ‖(b : E)‖ = 1 := by simp
      have h1 := minRitz_mul_norm_sq_le (A := A) (Krylov.self_mem_subspace _ (b : E) hk1)
      have h2 : ⟪A b, (b : E)⟫ ≤ ‖A‖ := by
        have := real_inner_le_norm (A b) (b : E)
        have := A.le_opNorm (b : E)
        rw [hb1] at *
        nlinarith [norm_nonneg (A b)]
      rw [hb1] at h1
      linarith
    rw [this, measure_empty]
    exact zero_le
  have hM : 0 < M := by linarith
  set εb := ε / (4 * M) with hεb
  have hεb0 : 0 < εb := by positivity
  have hεb1 : εb < 1 := by rw [hεb, div_lt_one (by positivity)]; exact hεM
  have hk' : min (finrank ℝ E) (1 + ⌈1 / (4 * √εb) * log (2.75 * finrank ℝ E / δ ^ 2)⌉₊) ≤ k := by
    have : 1 / (4 * √εb) * log (2.75 * finrank ℝ E / δ ^ 2) =
        1 / 2 * log (2.75 * finrank ℝ E / δ ^ 2) * √(M / ε) := by
      rw [hεb, one_div_four_mul_sqrt_div hε hM]; ring
    rwa [this]
  refine (measure_mono ?_).trans (measure_ritz_gap_gt_le_of_le hA hεb0 hεb1 hδ0 hδ1 hk').2
  intro b hb
  simp only [mem_ofPred_eq] at hb ⊢
  have : εb * (L - ℓ) ≤ ε / 2 := by
    rw [hεb, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end Uniform

/-! ### Corollary 3: CG with a random right-hand side -/

section CG

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] E}

open MeasureTheory.Measure

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The search directions $p_j$ of CG (`CG.iterate`) applied to the shifted system
$(A + \frac{\varepsilon}{2} I)x = b$ from $x_0 = 0$, as in Corollary 3 of [royer2020newton]. -/
noncomputable def _root_.CG.shiftedDirection (A : E →L[ℝ] E) (ε : ℝ) (b : E) (j : ℕ) : E :=
  (CG.iterate ((A + (ε / 2) • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) b 0 j).p

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- CG applied to $\bar A x = b$, $\bar A = A + \frac{\varepsilon}{2} I$, from $x_0 = 0$ detects
negative curvature of $A$ within $k$ iterations: with $p_j$ =
`CG.shiftedDirection A ε b j`, there is $j < k$ with $p_j \ne 0$, $\langle \bar A p_j, p_j\rangle
\le 0$, $\langle \bar A p_i, p_i\rangle > 0$ for all $i < j$, and
$\langle A p_j, p_j\rangle \le -\frac{\varepsilon}{2}\|p_j\|^2$. This is the event of Corollary 3
of [royer2020newton]. -/
def _root_.CG.DetectsNegCurvature (A : E →L[ℝ] E) (ε : ℝ) (b : E) (k : ℕ) : Prop :=
  ∃ j < k, CG.shiftedDirection A ε b j ≠ 0 ∧
    ⟪(A + (ε / 2) • 1) (CG.shiftedDirection A ε b j), CG.shiftedDirection A ε b j⟫ ≤ 0 ∧
    (∀ i < j, 0 < ⟪(A + (ε / 2) • 1) (CG.shiftedDirection A ε b i),
      CG.shiftedDirection A ε b i⟫) ∧
    ⟪A (CG.shiftedDirection A ε b j), CG.shiftedDirection A ε b j⟫ ≤
      -(ε / 2) * ‖CG.shiftedDirection A ε b j‖ ^ 2

/-- Let $A$ be a symmetric operator on $E$ of dimension $n$ with $\|A\| \le M$, let $\varepsilon >
0$, $\delta \in (0, 1)$, $\bar A = A + \frac{\varepsilon}{2} I$, suppose $\lambda_{\min}(A) <
-\varepsilon$, and let $k \ge \bar J$ where
$$\bar J = \min\Big\{n, 1 + \Big\lceil \frac12 \ln\frac{2.75\, n}{\delta^2}\sqrt{\frac{M}
{\varepsilon}}\Big\rceil\Big\}.$$
For $b$ uniformly distributed on the unit sphere, the probability that CG applied to
$\bar A x = b$ from $x_0 = 0$ does not detect negative curvature within $k$ iterations
(`CG.DetectsNegCurvature`) is at most $\delta$.

This is Corollary 3 (a) of [royer2020newton], which proves Theorem 1: the source's $g = -b$ and its
residual sign give the same directions $p_j$. Its iteration bound $j \le \bar J$ in its indexing
$\mathcal{K}_j = \operatorname{span}\{b, \dots, A^j b\}$ is $j < \bar J$ here, and any
$k \ge \bar J$ is allowed. Part (b) is the contrapositive statement about the same event. The
source allows $\delta = 0$; here $\delta \in (0, 1)$.

The proof applies `Lanczos.measure_minRitz_gt_le` and the detection theorem
`CG.inner_apply_direction_nonpos_of_isLeast`, through the shift invariance
`Lanczos.subspace_smul_add` of the Krylov subspaces. -/
theorem _root_.CG.measure_not_detect_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {M ε δ : ℝ}
    (hAM : ‖A‖ ≤ M) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hneg : (⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) < -ε) {k : ℕ}
    (hk : min (finrank ℝ E) (1 + ⌈1 / 2 * log (2.75 * finrank ℝ E / δ ^ 2) * √(M / ε)⌉₊) ≤ k) :
    uniformSphere E {b | ¬CG.DetectsNegCurvature A ε (b : E) k} ≤ ENNReal.ofReal δ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) := inferInstance
    refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := uniformSphere E)
  set B : E →L[ℝ] E := A + (ε / 2) • 1 with hB
  have hBin : ∀ z, ⟪B z, z⟫ = ⟪A z, z⟫ + ε / 2 * ‖z‖ ^ 2 := fun z => by
    rw [hB]; simpa using inner_smul_add_apply A 1 (ε / 2) z
  have hBs : (B : E →ₗ[ℝ] E).IsSymmetric := by
    intro x y
    have h := hA x y
    simp only [ContinuousLinearMap.coe_coe] at h ⊢
    rw [hB]
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h]
  have hk1 : 0 < k := by
    have : 0 < finrank ℝ E := Module.finrank_pos
    omega
  refine (measure_mono ?_).trans (Lanczos.measure_minRitz_gt_le hA hAM hε hδ0 hδ1 hk)
  intro b hb
  have hp : ∀ i, CG.shiftedDirection A ε b i = (CG.iterate (B : E →ₗ[ℝ] E) (b : E) 0 i).p :=
    fun i => rfl
  simp only [mem_ofPred_eq, CG.DetectsNegCurvature, hp, ← hB] at hb ⊢
  by_contra hnot
  push Not at hnot
  have hb1 : ‖(b : E)‖ = 1 := by simp
  have hb0 : (b : E) ≠ 0 := by rintro h; rw [h, norm_zero] at hb1; exact zero_ne_one hb1
  obtain ⟨v, hv, hv1, hq⟩ := exists_minRitz_eq (A := A) hb0 hk1
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
  have hK : Krylov.subspace (B : E →ₗ[ℝ] E) (b : E) k = Krylov.subspace (A : E →ₗ[ℝ] E) b k := by
    simpa [hB] using subspace_smul_add A (b : E) one_ne_zero (ε / 2) k
  have hvB : ⟪B v, v⟫ < 0 := by rw [hBin, hv1, hq]; linarith
  have hex : ∃ t, ∃ z ∈ Krylov.subspace (B : E →ₗ[ℝ] E) (b : E) (t + 1), z ≠ 0 ∧
      RCLike.re (inner ℝ ((B : E →ₗ[ℝ] E) z) z) ≤ 0 :=
    ⟨k - 1, v, by rw [Nat.sub_add_cancel hk1, hK]; exact hv, hv0, by simpa using hvB.le⟩
  classical
  have hleast : IsLeast {t | ∃ z ∈ Krylov.subspace (B : E →ₗ[ℝ] E) (b : E) (t + 1), z ≠ 0 ∧
      RCLike.re (inner ℝ ((B : E →ₗ[ℝ] E) z) z) ≤ 0} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun t ht => Nat.find_min' hex ht⟩
  have hfind : Nat.find hex ≤ k - 1 :=
    Nat.find_min' hex ⟨v, by rw [Nat.sub_add_cancel hk1, hK]; exact hv, hv0, by simpa using hvB.le⟩
  obtain ⟨hpos, -, hp0, hpB⟩ := CG.inner_apply_direction_nonpos_of_isLeast (b := (b : E)) hBs hleast
  have hpB' : ⟪B (CG.iterate (B : E →ₗ[ℝ] E) (b : E) 0 (Nat.find hex)).p,
      (CG.iterate (B : E →ₗ[ℝ] E) (b : E) 0 (Nat.find hex)).p⟫ ≤ 0 := by simpa using hpB
  refine hb ⟨Nat.find hex, by omega, hp0, hpB', fun i hi => by simpa using (hpos i hi).1, ?_⟩
  rw [hBin] at hpB'
  linarith

end CG

/-! ### Lanczos with an estimated norm bound (Algorithm 5) -/

section Adaptive

/-- The norm estimate
$$M(b, j) = 2\max\{|\xi_{\max}(A, b, j)|, |\xi_{\min}(A, b, j)|\}.$$

This is (53) of [royer2020newton]. -/
noncomputable def normEstimate (A : E →L[ℝ] E) (b : E) (j : ℕ) : ℝ :=
  2 * max |maxRitz A b j| |minRitz A b j|

/-- The defining formula of `Lanczos.normEstimate`. -/
theorem normEstimate_def (A : E →L[ℝ] E) (b : E) (j : ℕ) :
    normEstimate A b j = 2 * max |maxRitz A b j| |minRitz A b j| := rfl

variable [FiniteDimensional ℝ E] {A : E →L[ℝ] E}

/-- Proof of **Lemma 10** of [royer2020newton], the norm estimate. Let $A$ be symmetric on a
finite-dimensional space, $b \ne 0$, $j \ge 1$, and suppose (56a)–(56b):
$$\lambda_{\max} - \xi_{\max}(A, b, j) \le \tfrac14(\lambda_{\max} - \lambda_{\min}),\qquad
\xi_{\min}(A, b, j) - \lambda_{\min} \le \tfrac14(\lambda_{\max} - \lambda_{\min}).$$
Then $\|A\| \le M(b, j) \le 2\|A\|$ for the estimate $M(b, j)$ = `Lanczos.normEstimate A b j`.

The proof distinguishes the signs of $\lambda_{\max} + \lambda_{\min}$ (the four cases of the
source collapse to two) and uses $\|A\| = \max\{|\lambda_{\min}|, |\lambda_{\max}|\}$. -/
theorem norm_le_normEstimate (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {b : E} (hb : b ≠ 0) {j : ℕ}
    (hj : 0 < j)
    (h56a : (⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) - maxRitz A b j ≤
      1 / 4 * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y))
    (h56b : minRitz A b j - ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y ≤
      1 / 4 * ((⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y) -
        ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y)) :
    ‖A‖ ≤ normEstimate A b j ∧ normEstimate A b j ≤ 2 * ‖A‖ := by
  have : Nontrivial E := ⟨⟨b, 0, hb⟩⟩
  have hnorm :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hA).norm_eq_max_abs_iInf_abs_iSup
  set L := ⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  set ℓ := ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  obtain ⟨h1, -, h3, -, h5⟩ := minRitz_le (A := A) hb hj le_rfl
  rw [normEstimate, hnorm]
  constructor
  · rcases le_or_gt 0 (L + ℓ) with h | h
    · have e1 : max |ℓ| |L| ≤ L :=
        max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, le_rfl⟩)
      have e2 := le_abs_self (maxRitz A b j)
      have e3 := le_max_left |maxRitz A b j| |minRitz A b j|
      linarith
    · have e1 : max |ℓ| |L| ≤ -ℓ :=
        max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      have e2 := neg_abs_le (minRitz A b j)
      have e3 := le_max_right |maxRitz A b j| |minRitz A b j|
      linarith
  · have e1 : |maxRitz A b j| ≤ max |ℓ| |L| := abs_le_max_abs_abs (h1.trans (h3)) h5
    have e2 : |minRitz A b j| ≤ max |ℓ| |L| := abs_le_max_abs_abs h1 (h3.trans h5)
    have := max_le e1 e2
    linarith

/-- The first-phase iteration count of Algorithm 5 of [royer2020newton]:
$$j_M = \min\Big\{n, 1 + \Big\lceil \tfrac12 \ln\frac{25 n}{\delta^2}\Big\rceil\Big\}.$$ -/
noncomputable def normIterations (n : ℕ) (δ : ℝ) : ℕ :=
  min n (1 + ⌈1 / 2 * log (25 * n / δ ^ 2)⌉₊)

/-- The defining formula of `Lanczos.normIterations`. -/
theorem normIterations_def (n : ℕ) (δ : ℝ) :
    normIterations n δ = min n (1 + ⌈1 / 2 * log (25 * n / δ ^ 2)⌉₊) := rfl

/-- Let $E$ have dimension $n$, $\varepsilon > 0$, $\delta \in (0, 1)$ and $b \in E$. With $j_M$ =
`Lanczos.normIterations n δ` and the norm estimate $M(b)$ = `Lanczos.normEstimate A b j_M`,
$$j_{total}(b) = \min\Big\{n, 1 + \Big\lceil\tfrac12\ln\frac{25 n}{\delta^2}
\sqrt{\frac{M(b)}{\varepsilon}}\Big\rceil\Big\}.$$
Algorithm 5 performs $\max\{j_M, j_{total}(b)\}$ Lanczos steps and returns
$\lambda = \xi_{\min}(A, b, j_{total}(b))$.

The source prints $j_{total} = \min\{j_M, \dots\}$, a misprint, which makes the second phase
("perform $\max\{0, j_{total} - j_M\}$ additional iterations") empty, so that only the fixed
accuracy $\bar\varepsilon = \frac14$ of the first phase is reached and (54) can fail; the second
term of (55) shows that $\min\{n, \dots\}$ is meant.

This is the iteration count of Algorithm 5 of [royer2020newton]. -/
noncomputable def adaptiveIterations (A : E →L[ℝ] E) (ε δ : ℝ) (b : E) : ℕ :=
  min (finrank ℝ E) (1 + ⌈1 / 2 * log (25 * finrank ℝ E / δ ^ 2) *
    √(normEstimate A b (normIterations (finrank ℝ E) δ) / ε)⌉₊)

omit [FiniteDimensional ℝ E] in
/-- The defining formula of `Lanczos.adaptiveIterations`. -/
theorem adaptiveIterations_def (A : E →L[ℝ] E) (ε δ : ℝ) (b : E) :
    adaptiveIterations A ε δ b = min (finrank ℝ E) (1 + ⌈1 / 2 * log (25 * finrank ℝ E / δ ^ 2) *
      √(normEstimate A b (normIterations (finrank ℝ E) δ) / ε)⌉₊) := rfl

variable [MeasurableSpace E] [BorelSpace E]

open MeasureTheory.Measure

/-- Let $A$ be symmetric on $E$ of dimension $n$, $\varepsilon > 0$ and $\delta \in (0, 1)$. For $b$
uniformly distributed on the unit sphere, the probability that Algorithm 5 fails, that is, that its
output $\lambda = \xi_{\min}(A, b, j_{total}(b))$ satisfies $\lambda > \lambda_{\min}(A) +
\varepsilon/2$, or that its number of steps $\max\{j_M, j_{total}(b)\}$ exceeds
$$\min\Big\{n, 1 + \max\Big\{\Big\lceil\tfrac12\ln\tfrac{25n}{\delta^2}\Big\rceil,
\Big\lceil\tfrac12\ln\tfrac{25n}{\delta^2}\sqrt{\tfrac{2\|A\|}{\varepsilon}}\Big\rceil\Big\}
\Big\},$$
is at most $\delta$.

The printed proof applies Lemma 2 with $M \leftarrow 2\|A\|$, which needs
$\min\{n, 1 + \lceil\frac12\ln(24.75n/\delta^2)\sqrt{2\|A\|/\varepsilon}\rceil\}$ steps; this can
exceed $j_{total}(b)$, which is built from $\sqrt{M(b)/\varepsilon}$ with $M(b) \in [\|A\|,
2\|A\|]$. The proof here applies Lemma 2 with $M = \|A\|$ and probability $\delta/3$, whose step
count is at most $j_{total}(b)$ when $\|A\| \le M(b)$, and the union bound with (56a), (56b) at
$\bar\varepsilon = \frac14$ and $\delta/3$. The definition of $j_{total}$ is corrected as in
`Lanczos.adaptiveIterations`.

This is Lemma 10 of [royer2020newton]. -/
theorem measure_adaptive_fail_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    uniformSphere E {b | (⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y) + ε / 2 <
        minRitz A b (adaptiveIterations A ε δ b) ∨
      min (finrank ℝ E) (1 + max ⌈1 / 2 * log (25 * finrank ℝ E / δ ^ 2)⌉₊
          ⌈1 / 2 * log (25 * finrank ℝ E / δ ^ 2) * √(2 * ‖A‖ / ε)⌉₊) <
        max (normIterations (finrank ℝ E) δ) (adaptiveIterations A ε δ b)} ≤
      ENNReal.ofReal δ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) := inferInstance
    refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := uniformSphere E)
  set n := finrank ℝ E with hn
  have hn1 : 0 < n := Module.finrank_pos
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set L := ⨆ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  set ℓ := ⨅ y : {y : E // y ≠ 0}, A.rayleighQuotient y
  set jM := normIterations n δ with hjM
  have hδ3 : 0 < δ / 3 := by positivity
  have hδ3' : δ / 3 < 1 := by linarith
  have hQ : 2.75 * (n : ℝ) / (δ / 3) ^ 2 ≤ 25 * n / δ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg δ]
  have hQ1 : 1 ≤ 2.75 * (n : ℝ) / (δ / 3) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlog : log (2.75 * n / (δ / 3) ^ 2) ≤ log (25 * n / δ ^ 2) :=
    Real.log_le_log (by linarith) hQ
  have hlog0 : 0 ≤ log (2.75 * n / (δ / 3) ^ 2) := Real.log_nonneg hQ1
  have hsq : (1 : ℝ) / (4 * √(1 / 4)) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hjM' : min n (1 + ⌈1 / (4 * √(1 / 4 : ℝ)) * log (2.75 * n / (δ / 3) ^ 2)⌉₊) ≤ jM := by
    rw [hsq, hjM, normIterations]
    have := Nat.ceil_mono (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1 / 2))
    omega
  have h12 := measure_ritz_gap_gt_le_of_le hA (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hδ3 hδ3' hjM'
  set k₀ := min n (1 + ⌈1 / 2 * log (2.75 * n / (δ / 3) ^ 2) * √(‖A‖ / ε)⌉₊) with hk₀
  have h3 := measure_minRitz_gt_le hA le_rfl hε hδ3 hδ3' (k := k₀) le_rfl
  have hk₀1 : 0 < k₀ := by omega
  have hjM1 : 0 < jM := by rw [hjM, normIterations]; omega
  refine (measure_mono (t := {b : sphere (0 : E) 1 | 1 / 4 * (L - ℓ) < L - maxRitz A b jM} ∪
      {b | 1 / 4 * (L - ℓ) < minRitz A b jM - ℓ} ∪ {b | ℓ + ε / 2 < minRitz A b k₀}) ?_).trans ?_
  · intro b hb
    simp only [mem_ofPred_eq, mem_union] at hb ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨ha, hb'⟩, hc⟩ := hcon
    have hb1 : ‖(b : E)‖ = 1 := by simp
    have hb0 : (b : E) ≠ 0 := by rintro h; rw [h, norm_zero] at hb1; exact zero_ne_one hb1
    obtain ⟨hlo, hhi⟩ := norm_le_normEstimate hA hb0 hjM1 ha hb'
    set Mb := normEstimate A b jM
    have hadef : adaptiveIterations A ε δ b =
        min n (1 + ⌈1 / 2 * log (25 * n / δ ^ 2) * √(Mb / ε)⌉₊) := rfl
    have hL25 : 0 ≤ 1 / 2 * log (25 * (n : ℝ) / δ ^ 2) := by
      have := hlog0.trans hlog; positivity
    have hk₀le : k₀ ≤ adaptiveIterations A ε δ b := by
      rw [hadef, hk₀]
      have : 1 / 2 * log (2.75 * n / (δ / 3) ^ 2) * √(‖A‖ / ε) ≤
          1 / 2 * log (25 * n / δ ^ 2) * √(Mb / ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num))
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlo hε.le)) (Real.sqrt_nonneg _) hL25
      have := Nat.ceil_mono this
      omega
    have hupper : adaptiveIterations A ε δ b ≤
        min n (1 + ⌈1 / 2 * log (25 * n / δ ^ 2) * √(2 * ‖A‖ / ε)⌉₊) := by
      rw [hadef]
      have : 1 / 2 * log (25 * n / δ ^ 2) * √(Mb / ε) ≤
          1 / 2 * log (25 * n / δ ^ 2) * √(2 * ‖A‖ / ε) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hhi hε.le)) hL25
      have := Nat.ceil_mono this
      omega
    rcases hb with h | h
    · have := minRitz_le_minRitz (A := A) hb0 hk₀1 hk₀le
      linarith
    · have hjMle : jM ≤ min n (1 + ⌈1 / 2 * log (25 * n / δ ^ 2)⌉₊) := le_rfl
      omega
  · refine (measure_union_le _ _).trans ?_
    refine (add_le_add (measure_union_le _ _) h3).trans ?_
    refine (add_le_add (add_le_add h12.1 h12.2) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add hδ3.le hδ3.le, ← ENNReal.ofReal_add (by positivity) hδ3.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end Adaptive

end Lanczos
