/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Krylov.MINRES.Subpreconditioned.ComplexSymmetric
import NumlibSurface.Papers.LiuMilzarekRoosta.Section02
import NumlibSurface.Papers.LiuMilzarekRoosta.Section03.Hermitian

/-!
# Liu, Milzarek and Roosta, Appendix B: Preconditioned MINRES for complex-symmetric systems

Appendix B of [liu2025obtaining], with the complex-symmetric column of Algorithm 3.1. Let
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $S \in \mathbb{C}^{d \times m}$,
$b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^\top AS$ and $\tilde b = S^\top b$ (B.1), and let
$\tilde g$ be the Saunders grade of $\tilde b$ for $\tilde A$. Preconditioned complex-symmetric
MINRES minimizes $\|b - Ax\|_{\bar M}$ over $M\mathcal{S}_t(\bar A\bar M, \bar b)$, and its
iterates are $x_t = S\tilde x_t$ for the complex-symmetric MINRES iterates $\tilde x_t$ of
$(\tilde A, \tilde b)$. Lemmas B.1–B.5 and Remark B.6 describe the vectors of the algorithm.

## Main definitions

* `LiuMilzarekRoosta.algorithm_3_1_cs`: Algorithm 3.1, complex-symmetric column, with its
  vectors `LiuMilzarekRoosta.algorithm_3_1_cs.z`, `LiuMilzarekRoosta.algorithm_3_1_cs.w`,
  `LiuMilzarekRoosta.algorithm_3_1_cs.d`, `LiuMilzarekRoosta.algorithm_3_1_cs.rHat`,
  `LiuMilzarekRoosta.algorithm_3_1_cs.rCheck` and the refinement
  `LiuMilzarekRoosta.algorithm_3_1_cs.refine`.
* `LiuMilzarekRoosta.algorithm_3_1_cs.rHatPrinted`: the vectors $\hat r_t$ with the printed
  initialization $\hat r_0 = w_1$.
* `LiuMilzarekRoosta.appendix_B_display_printed`, `LiuMilzarekRoosta.lemma_B_2_printed`,
  `LiuMilzarekRoosta.lemma_B_5_printed`, `LiuMilzarekRoosta.remark_B_6_printed`: the false printed
  statements.

## Main results

* `LiuMilzarekRoosta.appendix_B_display`: the first display of Appendix B, corrected, with (B.1);
  `LiuMilzarekRoosta.appendix_B_display_counterexample` refutes the printed one.
* `LiuMilzarekRoosta.eq_B_2`: (B.2).
* `LiuMilzarekRoosta.lemma_B_1`, `LiuMilzarekRoosta.lemma_B_2` (with (B.3), (B.4)),
  `LiuMilzarekRoosta.lemma_B_3`, `LiuMilzarekRoosta.lemma_B_4` (with (B.8a), (B.8b)):
  Lemmas B.1–B.4; `LiuMilzarekRoosta.lemma_B_2_counterexample` refutes the printed Lemma B.2.
* `LiuMilzarekRoosta.eq_B_7`: (B.6), (B.7) and $x_t = S\tilde x_t$.
* `LiuMilzarekRoosta.lemma_B_5`: Lemma B.5, corrected;
  `LiuMilzarekRoosta.lemma_B_5_counterexample` refutes the printed one.
* `LiuMilzarekRoosta.remark_B_6`: Remark B.6, with (B.9);
  `LiuMilzarekRoosta.remark_B_6_counterexample` refutes its membership of $\hat r_{t-1}$ for the
  printed initialization of Algorithm 3.1.

## Conventions

* $\bar x$ is `EuclideanSpace.conj x` and $\bar A$ is `A.map star`; the Saunders subspaces
  $\mathcal{S}_t$ are `Krylov.saundersSubspace` for `EuclideanSpace.conj`.
* The step $t \ge 1$ of a recurrence is written $t + 1$.

## Implementation notes

The algorithm is `Krylov.subprecondSaundersMinres` for the operators of $A$ and $M$ and the
entrywise conjugation, and the results specialize
`Numlib.NumericalLinearAlgebra.Krylov.MINRES.Subpreconditioned.ComplexSymmetric`, with $S^\top$
the operator `LinearMap.transposeWith` of $S$ (`LiuMilzarekRoosta.toEuclideanLin_transpose`) and
$\overline{S\bar u} = \bar Su$ (`EuclideanSpace.conj_toEuclideanLin_conj`).

## Deviations from the source

* **Algorithm 3.1, complex-symmetric column** (correction). The initialization is
  $\hat r_0 = \bar w_1$, not $\hat r_0 = w_1$; with the printed one the membership
  $\hat r_0 \in \bar M\mathcal{S}_1(AM, b)$ of Remark B.6 fails. See
  `LiuMilzarekRoosta.remark_B_6_counterexample`.
* **Algorithm 3.1, complex-symmetric column** (reading). The loop is replaced by its recurrences,
  which stop at $\tilde g$, with $x/0 = 0$ and $\beta_0 = 0$.
* **First display of Appendix B** (correction). Both printed expressions,
  $\mathcal{S}_t(\bar MA, \bar Mb)$ and $\bar S\mathcal{S}_t(\tilde A, \tilde b)$, are the
  conjugates of the search space
  $M\mathcal{S}_t(\bar A\bar M, \bar b) = S\,\overline{\mathcal{S}_t(\tilde A, \tilde b)}$.
* **Lemma B.2** (correction). $z_{\tilde g + 1} \in \operatorname{Null}(\bar M)$, not
  $\operatorname{Null}(M)$. See `LiuMilzarekRoosta.lemma_B_2_counterexample`.
* **Lemma B.5** (correction). The span of $\hat r_0, \dots, \hat r_{t-1}$ is only contained in
  $\bar M\mathcal{S}_t(AM, b)$; equality holds when $c_1, \dots, c_{t-1} \ne 0$ and fails when
  MINRES stagnates.
* **Lemma B.1, Lemma B.4, (B.9)** (typo). $\tilde b$ for $b$ in the proof of Lemma B.1; the
  references (B.4) and (3.2) in Lemma B.4 are swapped; $\check r_t p$ for $\check r_{t-1}$.
* **Remark B.6** (reading). That the vectors depend on $M$ only is true by construction.
* **(B.2), Lemmas B.1–B.4, (B.6)–(B.8a)** (generalization). The recurrences, memberships and
  identities with the quantities of $(\tilde A, \tilde b)$ hold for every $t$ (and (B.2) and
  Lemma B.1 for every $A$), not only for $1 \le t \le \tilde g$; the spans of Lemma B.2, (B.8b)
  and the minimality of $x_t$ keep $t \le \tilde g$.
-/

open Matrix LinearMap Krylov
open scoped InnerProductSpace

namespace LiuMilzarekRoosta

local notation "𝔼" d => EuclideanSpace ℂ (Fin d)

local notation "𝒞" => EuclideanSpace.conj

section

variable {d m : ℕ}

/-! ### Matrices as operators -/

/-- The operator of $S^\top$ is the transpose $S^\top = \bar{} \circ S^* \circ \bar{}$ of the
operator of $S$. -/
theorem toEuclideanLin_transpose (S : Matrix (Fin d) (Fin m) ℂ) :
    toEuclideanLin Sᵀ = transposeWith 𝒞 𝒞 (toEuclideanLin S) :=
  (transposeWith_toEuclideanLin S).symm

/-- The operator of $\tilde A = S^\top A S$ is $S^\top \circ A \circ S$. -/
theorem toEuclideanLin_transpose_mul_mul (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin m) ℂ) :
    toEuclideanLin (Sᵀ * A * S) =
      transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ toEuclideanLin S := by
  rw [toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_transpose, LinearMap.comp_assoc]

/-- The conjugate of a Saunders subspace: $\overline{\mathcal{S}_t(B, b)} =
\mathcal{S}_t(\bar B, \bar b)$. -/
theorem map_conj_saundersSubspace_eq (B : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) :
    (saundersSubspace 𝒞 (toEuclideanLin B) b t).map 𝒞 =
      saundersSubspace 𝒞 (toEuclideanLin (B.map star)) (𝒞 b) t := by
  have hsc : Function.Semiconj 𝒞 (toEuclideanLin B ∘ₛₗ 𝒞)
      (toEuclideanLin (B.map star) ∘ₛₗ 𝒞) := fun x => by
    simp only [LinearMap.comp_apply, EuclideanSpace.conj_toEuclideanLin_conj,
      EuclideanSpace.isConjugation_conj.apply_apply]
  rw [saundersSubspace, saundersSubspace, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  exact hsc.iterate_right i b

/-- $\overline{M\,\overline K} = \bar M K$ for a subspace $K$. -/
theorem map_conj_map_map_conj_eq (M : Matrix (Fin d) (Fin d) ℂ) (K : Submodule ℂ (𝔼 d)) :
    ((K.map 𝒞).map (toEuclideanLin M)).map 𝒞 = K.map (toEuclideanLin (M.map star)) := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    exact ⟨w, hw, (EuclideanSpace.conj_toEuclideanLin_conj M w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, EuclideanSpace.conj_toEuclideanLin_conj M w⟩

/-- The search space $M\mathcal{S}_t(\bar A\bar M, \bar b)$ is
$M\,\overline{\mathcal{S}_t(AM, b)}$. -/
theorem map_saundersSubspace_map_star (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) :
    (saundersSubspace 𝒞 (toEuclideanLin ((A * M).map star)) (𝒞 b) t).map (toEuclideanLin M) =
      ((saundersSubspace 𝒞 (toEuclideanLin A ∘ₗ toEuclideanLin M) b t).map 𝒞).map
        (toEuclideanLin M) := by
  rw [← toEuclideanLin_mul, map_conj_saundersSubspace_eq]

/-- $\bar M\mathcal{S}_t(AM, b) = \overline{M\,\overline{\mathcal{S}_t(AM, b)}}$. -/
theorem map_star_saundersSubspace (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) :
    (saundersSubspace 𝒞 (toEuclideanLin (A * M)) b t).map (toEuclideanLin (M.map star)) =
      (((saundersSubspace 𝒞 (toEuclideanLin A ∘ₗ toEuclideanLin M) b t).map 𝒞).map
        (toEuclideanLin M)).map 𝒞 := by
  rw [map_conj_map_map_conj_eq, toEuclideanLin_mul]

/-- $\bar M = \overline{SS^*} = (S^\top)^* S^\top$. -/
theorem map_star_mul_conjTranspose (S : Matrix (Fin d) (Fin m) ℂ) :
    (S * Sᴴ).map star = Sᵀᴴ * Sᵀᴴᴴ := by
  ext i j
  simp [Matrix.mul_apply]

/-- $\bar P P^\top = \overline{SS^\dagger} = (S^\dagger)^\top S^\top$. -/
theorem map_star_mul_pinv (S : Matrix (Fin d) (Fin m) ℂ) :
    (S * S.pinv).map star = S.pinvᵀ * Sᵀ := by
  rw [mul_pinv_eq_pinv_conjTranspose_mul]
  ext i j
  simp [Matrix.mul_apply, mul_comm]

/-- A matrix with $A^\top = A$ acts as a complex-symmetric operator. -/
private theorem isComplexSymmetric_of_transpose {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A) :
    (toEuclideanLin A).IsComplexSymmetric 𝒞 :=
  (Matrix.isComplexSymmetric_toEuclideanLin_iff A).2 hA

end

/-! ### Algorithm 3.1, complex-symmetric column -/

/-- **Algorithm 3.1** of [liu2025obtaining], complex-symmetric column: the iterates $x_t$ of
preconditioned complex-symmetric MINRES. Let $A, M \in \mathbb{C}^{d \times d}$ and
$b \in \mathbb{C}^d$. The algorithm runs the preconditioned Saunders recurrence (B.5),
$$z_0 = 0, \quad z_1 = b, \quad z_{t+1} = \frac{1}{\beta_t} A w_t - \frac{\alpha_t}{\beta_t} z_t
  - \frac{\beta_t}{\beta_{t-1}} z_{t-1},$$
with $w_t = M\bar z_t$, $\beta_t = \sqrt{\langle\bar z_t, w_t\rangle}$ and
$\alpha_t = \langle\bar w_t, Aw_t\rangle/\beta_t^2$; the reflectors with
$\begin{bmatrix}\bar c_{t-1} & s_{t-1} \\ s_{t-1} & -c_{t-1}\end{bmatrix}$ and
$\tau_t = \bar c_t\phi_{t-1}$; the directions (B.7)
$d_t = (w_t/\beta_t - \delta^{[2]}_t d_{t-1} - \epsilon_t d_{t-2})/\gamma^{[2]}_t$; and the iterates
$x_0 = 0$, $x_t = x_{t-1} + \tau_t d_t$. The other vectors of the algorithm are
`LiuMilzarekRoosta.algorithm_3_1_cs.z`, `LiuMilzarekRoosta.algorithm_3_1_cs.w`,
`LiuMilzarekRoosta.algorithm_3_1_cs.d`, `LiuMilzarekRoosta.algorithm_3_1_cs.rHat` (B.8a) and
`LiuMilzarekRoosta.algorithm_3_1_cs.rCheck` (B.9); the MN refinement of Theorem 3.9 is
`LiuMilzarekRoosta.algorithm_3_1_cs.refine`.

**Correction.** The complex-symmetric column keeps the initialization $\hat r_0 = w_1$ of the
Hermitian column. With $\hat r_t = \bar S\tilde r_t$ (Lemma B.4), the initial value is
$\hat r_0 = \bar S\tilde b = \overline{SS^*\bar b} = \bar w_1$: for $S = (1, i)^\top$,
$M = \begin{bmatrix}1 & -i \\ i & 1\end{bmatrix}$ and $b = e_1$ one has $w_1 = (1, i)$ but
$\hat r_0 = (1, -i)$. With the printed initialization
(`LiuMilzarekRoosta.algorithm_3_1_cs.rHatPrinted`) the membership
$\hat r_0 \in \bar M\mathcal{S}_1(AM, b)$ of Remark B.6 fails on this example
(`LiuMilzarekRoosta.remark_B_6_counterexample`). Here $\hat r_0 = \bar w_1$, consistent with the
update (B.8a).

**Reading.** As for `LiuMilzarekRoosta.algorithm_3_1`, the loop is replaced by its recurrences,
which are total functions of $t$ with $x/0 = 0$ and stop at the Saunders grade $\tilde g$
(`LiuMilzarekRoosta.lemma_B_3`), and $\beta_0 = 0$.

The iterate is `Krylov.subprecondSaundersMinres` for the operators of $A$ and $M$ and the entrywise
conjugation `EuclideanSpace.conj`. -/
noncomputable abbrev algorithm_3_1_cs {d : ℕ} (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) :
    𝔼 d :=
  subprecondSaundersMinres 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t

namespace algorithm_3_1_cs

variable {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℂ) (b : 𝔼 n) (t : ℕ)

/-- The vectors $z_t$ of (B.5) in Algorithm 3.1 (complex-symmetric column) of
[liu2025obtaining]. -/
noncomputable abbrev z : 𝔼 n := subprecondSaunders 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t

/-- The vectors $w_t = M\bar z_t$ of (B.4). -/
noncomputable abbrev w : 𝔼 n :=
  subprecondSaunders.w 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t

/-- The coefficients $\alpha_t = \langle\bar w_t, Aw_t\rangle/\beta_t^2$ of (B.5). -/
noncomputable abbrev alpha : ℂ :=
  subprecondSaunders.alpha 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t

/-- The coefficients $\beta_t = \sqrt{\operatorname{Re}\langle\bar z_t, w_t\rangle}$ of (B.5). -/
noncomputable abbrev beta : ℝ :=
  subprecondSaunders.beta 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t

/-- The scalars $c_t, s_t, \gamma^{[2]}_t, \tau_t, \phi_t, \dots$ at step $t$. -/
noncomputable abbrev coeffs : MINRES.QRCoeffs ℂ :=
  subprecondSaunders.coeffs 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t

/-- The directions $d_t$ of (B.7). -/
noncomputable abbrev d : 𝔼 n :=
  subprecondSaundersMinres.d 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t

/-- The vectors $\hat r_t$ of (B.8a): $\hat r_0 = \bar w_1$ and
$\hat r_t = s_t^2\hat r_{t-1} - \phi_t\bar c_t\bar w_{t+1}/\beta_{t+1}$. -/
noncomputable abbrev rHat : 𝔼 n :=
  subprecondSaundersMinres.rHat 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t

/-- The vectors $\check r_t$ of (B.9): $\check r_0 = b$ and
$\check r_t = s_t^2\check r_{t-1} - \phi_t\bar c_t z_{t+1}/\beta_{t+1}$. -/
noncomputable abbrev rCheck : 𝔼 n :=
  subprecondSaundersMinres.rCheck 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t

/-- The MN refinement of Theorem 3.9 of [liu2025obtaining] at step $t$:
$$\hat x^+_t = x_t - \frac{\langle\bar{\check r}_t, x_t\rangle}
{\langle\bar{\hat r}_t, \bar{\check r}_t\rangle}\,\bar{\hat r}_t,$$
with $x/0 = 0$. -/
noncomputable abbrev refine : 𝔼 n :=
  algorithm_3_1_cs A M b t -
    (⟪𝒞 (rCheck A M b t), algorithm_3_1_cs A M b t⟫_ℂ /
      ⟪𝒞 (rHat A M b t), 𝒞 (rCheck A M b t)⟫_ℂ) • 𝒞 (rHat A M b t)

end algorithm_3_1_cs

section

variable {d m : ℕ}

/-! ### The first display of Appendix B, (B.1) and (B.2) -/

/-- **The first display of Appendix B** of [liu2025obtaining], corrected, with (B.1). Let
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $S \in \mathbb{C}^{d \times m}$,
$b \in \mathbb{C}^d$, $M = SS^*$, and
$$\tilde A = S^\top A S, \qquad \tilde b = S^\top b. \tag{B.1}$$
Then

* $\tilde A^\top = \tilde A$;
* $\|u\|_{\bar M}^2 = \operatorname{Re}\langle u, \bar M u\rangle = \|S^\top u\|^2$ for every $u$;
* $M\mathcal{S}_t(\bar A\bar M, \bar b) = S\,\overline{\mathcal{S}_t(\tilde A, \tilde b)}$ for every
  $t$;
* for every $t$, $x$ minimizes $\|S^\top(b - Ax)\| = \|b - Ax\|_{\bar M}$ over
  $M\mathcal{S}_t(\bar A\bar M, \bar b)$ if and only if $x = S\tilde x$ for a minimizer $\tilde x$
  of $\|\tilde b - \tilde A\tilde y\|$ over $\overline{\mathcal{S}_t(\tilde A, \tilde b)}$, the
  complex-symmetric MINRES problem (3.7a) for $(\tilde A, \tilde b)$.

**Correction.** The source writes the search space as
$\mathcal{S}_t(\bar MA, \bar Mb) = \bar S\mathcal{S}_t(S^\top AS, S^\top b)$. Both expressions are
the conjugates of the search space of the iterates $x_t = S\tilde x_t$, which is
$M\mathcal{S}_t(\bar A\bar M, \bar b) = S\,\overline{\mathcal{S}_t(\tilde A, \tilde b)}$, as in
Lemmas B.2 and B.5. The printed claim is false
(`LiuMilzarekRoosta.appendix_B_display_counterexample`).

The matrix $\bar A\bar M$ is written `(A * M).map star`. The minimization is `Krylov.IsMinResidual`
for `Matrix.toEuclideanLin (Sᵀ * A)` from $0$, and (3.7a) is `Krylov.IsSaundersMinResidualIterate`.
The proof specializes `Krylov.isMinResidual_subpreconditionedCS_iff` and
`Krylov.map_conj_saundersSubspace_subpreconditioned_eq`, with
$\overline{\mathcal{S}_t(B, b)} = \mathcal{S}_t(\bar B, \bar b)$
(`LiuMilzarekRoosta.map_conj_saundersSubspace_eq`). -/
theorem appendix_B_display {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A)
    (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d) :
    (Sᵀ * A * S)ᵀ = Sᵀ * A * S ∧
    (∀ u : 𝔼 d, (⟪u, toEuclideanLin ((S * Sᴴ).map star) u⟫_ℂ).re = ‖toEuclideanLin Sᵀ u‖ ^ 2) ∧
    (∀ t, (saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
        (toEuclideanLin (S * Sᴴ)) =
      ((saundersSubspace 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) t).map 𝒞).map
        (toEuclideanLin S)) ∧
    ∀ (t : ℕ) (x : 𝔼 d), IsMinResidual (toEuclideanLin (Sᵀ * A)) (toEuclideanLin Sᵀ b) 0
        ((saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
          (toEuclideanLin (S * Sᴴ))) x ↔
      ∃ y, IsSaundersMinResidualIterate 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) t y ∧
        toEuclideanLin S y = x := by
  have hCF := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  have hM := toEuclideanLin_mul_conjTranspose S
  refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc],
    fun u => ?_, fun t => ?_, fun t x => ?_⟩
  · rw [map_star_mul_conjTranspose, re_inner_mul_conjTranspose, conjTranspose_conjTranspose]
  · rw [map_saundersSubspace_map_star, toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S,
      map_conj_saundersSubspace_subpreconditioned_eq _ _ _ hCF t, hM]
  · rw [toEuclideanLin_mul Sᵀ A, toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S,
      map_saundersSubspace_map_star, hM]
    exact isMinResidual_subpreconditionedCS_iff _ _ _ hCF t x

/-- **The first display of Appendix B** of [liu2025obtaining], as printed. For all
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $S \in \mathbb{C}^{d \times m}$,
$b \in \mathbb{C}^d$, $M = SS^*$ and $t \le \tilde g$, the iterate $x_t = S\tilde x_t$, with
$\tilde x_t$ the iterate of complex-symmetric MINRES (Algorithm 2.1) on
$(\tilde A, \tilde b) = (S^\top AS, S^\top b)$, lies in $\mathcal{S}_t(\bar MA, \bar Mb)$.

This is false: see `LiuMilzarekRoosta.appendix_B_display_counterexample`, and
`LiuMilzarekRoosta.appendix_B_display` for the corrected search space. -/
def appendix_B_display_printed : Prop :=
  ∀ (d m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ), Aᵀ = A → ∀ (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ),
    t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) →
    toEuclideanLin S (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t) ∈
      saundersSubspace 𝒞 (toEuclideanLin ((S * Sᴴ).map star * A))
        (toEuclideanLin ((S * Sᴴ).map star) b) t

/-- A counterexample to `LiuMilzarekRoosta.appendix_B_display_printed`: the first display of
Appendix B of [liu2025obtaining] as printed is false. Take $d = m = 2$, $S = A = I_2$,
$b = (1, 2i)$ and $t = 1$. Then $\mathcal{S}_1(\bar MA, \bar Mb) = \operatorname{span}\{b\}$,
while the first iterate of complex-symmetric MINRES lies in $\operatorname{span}\{\bar b\}$ and is
$x_1 = -\frac35\bar b \ne 0$. The proof shows only $x_1 \notin \operatorname{span}\{b\}$:
otherwise $x_1 = 0$, and the residual $b$ would be orthogonal to $\bar b$, while
$\langle \bar b, b\rangle = 1 + (2i)^2 = -3$. -/
theorem appendix_B_display_counterexample : ¬ appendix_B_display_printed := by
  intro h
  set b : 𝔼 2 := WithLp.toLp 2 ![1, 2 * Complex.I] with hbdef
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin 2)
  have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * 1 * 1) = 1 := by simp
  have hb1 : toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ b = b := by simp
  have hb0 : b ≠ 0 := fun h0 => by
    have := congrArg (· 0) h0
    simp [hbdef] at this
  have hg : 1 ≤ saundersGrade 𝒞 (toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ)) b :=
    saundersGrade_pos_of_ne_zero _ _ _ hb0
  have key := h 2 2 1 (by simp) 1 b 1 (by rw [h1, hb1]; exact hg)
  have hstar : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by simp [Matrix.map_one]
  simp only [transpose_one, conjTranspose_one, Matrix.mul_one, hstar,
    saundersSubspace_one, toEuclideanLin_one, LinearMap.id_apply] at key
  have hy := isSaundersMinResidualIterate_csMinres hC (isComplexSymmetric_of_transpose
    (by simp : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = 1)) hg
  set x := csMinres 𝒞 (toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ)) b 1 with hxdef
  -- `x ∈ span {b̄}` and `x ∈ span {b}` force `x = 0`.
  have hmem := hy.mem
  rw [saundersSubspace_one] at hmem
  obtain ⟨y, hy1, hyx⟩ := hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 key
  have hx0 : x = 0 := by
    have hxa : 𝒞 (c • b) = a • b := hyx.trans ha.symm
    have h0 := congrArg (· 0) hxa
    have h1 := congrArg (· 1) hxa
    simp only [Fin.isValue, EuclideanSpace.conj, RCLike.star_def, hbdef, LinearMap.map_smulₛₗ,
      coe_mk, AddHom.coe_mk, PiLp.smul_apply, cons_val_zero, map_one, smul_eq_mul, mul_one,
      cons_val_one, cons_val_fin_one, map_mul, map_ofNat, Complex.conj_I, mul_neg] at h0 h1
    rw [h0] at h1
    have ha0 : a = 0 := by
      have : (4 * Complex.I) * a = 0 := by linear_combination -h1
      simpa [Complex.I_ne_zero] using this
    have hc : c = 0 := by simpa [ha0] using h0
    rw [← hyx, hc, zero_smul, map_zero]
  have horth := hy.residual_mem_orthogonal
  rw [hx0, map_zero, sub_zero, saundersSubspace_one] at horth
  have hin := (Submodule.mem_orthogonal _ _).1 horth (toEuclideanLin 1 (𝒞 b))
    (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self b)))
  simp only [inner, hbdef, toLpLin_one, EuclideanSpace.conj, RCLike.star_def, coe_mk,
    AddHom.coe_mk, id_coe, id_eq, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Fin.sum_univ_two, Fin.isValue, cons_val_zero, mul_one, cons_val_one, cons_val_fin_one] at hin
  rw [show (1 : ℂ) + 2 * Complex.I * (2 * Complex.I) = -3 by
    linear_combination (4 : ℂ) * Complex.I_sq] at hin
  norm_num at hin


/-- **(B.2)** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$,
$S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $\tilde A = S^\top AS$ and
$\tilde b = S^\top b$. For every $\tilde x \in \mathbb{C}^m$ and $x = S\tilde x$ (3.7b),
$$\tilde r = \tilde b - \tilde A\tilde x = S^\top(b - Ax) = S^\top r.$$

**Generalization.** The source states this for the iterates $\tilde x_t$ and complex-symmetric
$A$; it holds for every $\tilde x$ and every $A$. -/
theorem eq_B_2 (A : Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d)
    (y : 𝔼 m) :
    toEuclideanLin Sᵀ b - toEuclideanLin (Sᵀ * A * S) y =
      toEuclideanLin Sᵀ (b - toEuclideanLin A (toEuclideanLin S y)) := by
  rw [map_sub, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-! ### Lemmas B.1–B.3 -/

/-- **Lemma B.1** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$,
$S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^\top AS$ and
$\tilde b = S^\top b$. For every $t$,
$$\mathcal{S}_t(\tilde A, \tilde b) = S^\top\mathcal{S}_t(AM, b),$$
with the Saunders subspaces for the entrywise conjugation.

**Generalization.** The source states this for complex-symmetric $A$ and $1 \le t \le \tilde g$;
it holds for every $A$ and $t$.

**Typo.** In the proof the source writes $\mathcal{K}_{t_1}(AM\bar A\bar M, \tilde b)$ for
$\mathcal{K}_{t_1}(AM\bar A\bar M, b)$.

The proof specializes `Krylov.saundersSubspace_subpreconditioned_eq`. -/
theorem lemma_B_1 (A : Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin m) ℂ) (b : 𝔼 d)
    (t : ℕ) :
    saundersSubspace 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) t =
      (saundersSubspace 𝒞 (toEuclideanLin (A * (S * Sᴴ))) b t).map (toEuclideanLin Sᵀ) := by
  rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S, toEuclideanLin_mul A,
    toEuclideanLin_mul_conjTranspose]
  exact saundersSubspace_subpreconditioned_eq _ _ _ EuclideanSpace.isConjugation_conj t

/-- **Lemma B.2, (B.3) and (B.4)** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ with
$A^\top = A$, $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$,
$\tilde A = S^\top AS$, $\tilde b = S^\top b$, $\tilde g$ the Saunders grade of $\tilde b$ for
$\tilde A$, $\tilde v_t$ and $\tilde\beta_t$ the Saunders vectors and coefficients (B.3) of
$(\tilde A, \tilde b)$, and $z_t$, $w_t = M\bar z_t$ the vectors (B.5) of Algorithm 3.1
(complex-symmetric column). Then

* for $t \le \tilde g$,
  $$\operatorname{span}\{w_1, \dots, w_t\} = M\mathcal{S}_t(\bar A\bar M, \bar b), \qquad
  \bar PP^\top\operatorname{span}\{z_1, \dots, z_t\} = \bar PP^\top\mathcal{S}_t(AM, b),$$
  where $\bar PP^\top = \overline{SS^\dagger}$;
* for every $t$, $S^\top z_t = \tilde\beta_t\tilde v_t$ and $w_t = \tilde\beta_t S\bar{\tilde v}_t$
  (B.4);
* $w_{\tilde g + 1} = 0$ and $z_{\tilde g + 1} \in \operatorname{Null}(\bar M)$.

**Correction.** The source states $z_{\tilde g + 1} \in \operatorname{Null}(M)$. What holds is
$M\bar z_{\tilde g + 1} = w_{\tilde g + 1} = 0$, that is $\bar M z_{\tilde g + 1} = 0$. The printed
claim is false: see `LiuMilzarekRoosta.lemma_B_2_counterexample`.

**Generalization.** The source states the spans for $1 \le t \le \tilde g$; at $t = 0$ both sides
are $0$.

The vectors are `Krylov.subprecondSaunders` and `Krylov.subprecondSaunders.w` for the operators of
$A$ and $M$ and the entrywise conjugation, and $\tilde v_t$, $\tilde\beta_t$ are `Krylov.csMinres.v`
and `Krylov.csMinres.beta`. The proof specializes `Krylov.span_subprecondSaunders_eq`,
`Krylov.subprecondSaunders_eq` and `Krylov.subprecondSaunders.w_eq`; $\bar PP^\top$ is
$(S^\dagger)^\top S^\top$ (`LiuMilzarekRoosta.map_star_mul_pinv`). -/
theorem lemma_B_2 {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A) (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) :
    (∀ t, t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) →
      Submodule.span ℂ (algorithm_3_1_cs.w A (S * Sᴴ) b ''
          Set.Icc 1 t) =
        (saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
          (toEuclideanLin (S * Sᴴ)) ∧
      (Submodule.span ℂ (algorithm_3_1_cs.z A (S * Sᴴ) b ''
          Set.Icc 1 t)).map (toEuclideanLin ((S * S.pinv).map star)) =
        (saundersSubspace 𝒞 (toEuclideanLin (A * (S * Sᴴ))) b t).map
          (toEuclideanLin ((S * S.pinv).map star))) ∧
    (∀ t, toEuclideanLin Sᵀ (algorithm_3_1_cs.z A (S * Sᴴ) b t) =
        (csMinres.beta 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) t : ℂ) •
          csMinres.v 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) t ∧
      algorithm_3_1_cs.w A (S * Sᴴ) b t =
        (csMinres.beta 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) t : ℂ) •
          toEuclideanLin S
            (𝒞 (csMinres.v 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) t))) ∧
    algorithm_3_1_cs.w A (S * Sᴴ) b
        (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) + 1) = 0 ∧
    toEuclideanLin ((S * Sᴴ).map star) (algorithm_3_1_cs.z A (S * Sᴴ) b
        (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) + 1)) = 0 := by
  dsimp only [algorithm_3_1_cs, algorithm_3_1_cs.z, algorithm_3_1_cs.w, algorithm_3_1_cs.alpha,
    algorithm_3_1_cs.beta, algorithm_3_1_cs.coeffs, algorithm_3_1_cs.d, algorithm_3_1_cs.rHat,
    algorithm_3_1_cs.rCheck]
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hCF := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  have hA' := isComplexSymmetric_of_transpose hA
  have hM := toEuclideanLin_mul_conjTranspose S
  have hw : subprecondSaunders.w 𝒞 (toEuclideanLin A) (toEuclideanLin (S * Sᴴ)) b
      (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) + 1) = 0 := by
    rw [subprecondSaunders.w_eq hC hCF hA' hM, toEuclideanLin_transpose_mul_mul,
      toEuclideanLin_transpose S, csMinres.beta_saundersGrade_add_one]
    simp
  refine ⟨fun t ht => ?_, fun t => ?_, hw, ?_⟩
  · rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S] at ht
    obtain ⟨h1, h2⟩ := span_subprecondSaunders_eq hC hCF hA' hM ht
    refine ⟨by rw [map_saundersSubspace_map_star]; exact h1, ?_⟩
    rw [map_star_mul_pinv, toEuclideanLin_mul, Submodule.map_comp, Submodule.map_comp,
      toEuclideanLin_transpose S, toEuclideanLin_mul A, h2]
  · rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S]
    exact ⟨subprecondSaunders_eq hC hCF hA' hM t, subprecondSaunders.w_eq hC hCF hA' hM t⟩
  · rw [← EuclideanSpace.conj_toEuclideanLin_conj]
    have : subprecondSaunders.w 𝒞 (toEuclideanLin A) (toEuclideanLin (S * Sᴴ)) b
      (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) + 1) =
        toEuclideanLin (S * Sᴴ) (𝒞 (subprecondSaunders 𝒞 (toEuclideanLin A)
          (toEuclideanLin (S * Sᴴ)) b
          (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) + 1))) := rfl
    rw [← this, hw, map_zero]


/-- **Lemma B.3** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ with $A^\top = A$,
$S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, and let $\tilde\alpha_t$,
$\tilde\beta_t$ be the Saunders coefficients (B.3) of
$(\tilde A, \tilde b) = (S^\top AS, S^\top b)$, with Saunders grade $\tilde g$. For every $t$, the
coefficients $\alpha_t$, $\beta_t$ of (B.5) in Algorithm 3.1 (complex-symmetric column) satisfy
$$\alpha_t = \tilde\alpha_t, \quad \beta_t = \tilde\beta_t, \quad
\alpha_t = \frac{1}{\beta_t^2}\langle\bar w_t, Aw_t\rangle, \quad
\beta_t = \sqrt{\langle\bar z_t, w_t\rangle} \ge 0,$$
the last one in the form $\beta_t \ge 0$, $\beta_t^2 = \langle\bar z_t, w_t\rangle$, where
$\langle\bar z_t, w_t\rangle = \langle\bar z_t, M\bar z_t\rangle \ge 0$. Moreover
$\beta_1 = \|\tilde b\|$, and for $t \ge 1$, $\beta_t = 0$ if and only if $t > \tilde g$.

**Generalization.** The source states the formulas for $1 \le t \le \tilde g$; they hold for every
$t$, with $x/0 = 0$.

The proof specializes `Krylov.subprecondSaunders.alpha_eq` and
`Krylov.subprecondSaunders.beta_eq`; $\langle\bar z_t, w_t\rangle = \|S^*\bar z_t\|^2$. -/
theorem lemma_B_3 {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A) (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1_cs.alpha A (S * Sᴴ) b t =
        csMinres.alpha 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) t ∧
      algorithm_3_1_cs.beta A (S * Sᴴ) b t =
        csMinres.beta 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) t ∧
      algorithm_3_1_cs.alpha A (S * Sᴴ) b t =
        ⟪𝒞 (algorithm_3_1_cs.w A (S * Sᴴ) b t),
            toEuclideanLin A (algorithm_3_1_cs.w A (S * Sᴴ) b t)⟫_ℂ /
          (algorithm_3_1_cs.beta A (S * Sᴴ) b t : ℂ) ^ 2 ∧
      0 ≤ algorithm_3_1_cs.beta A (S * Sᴴ) b t ∧
      (algorithm_3_1_cs.beta A (S * Sᴴ) b t : ℂ) ^ 2 =
        ⟪𝒞 (algorithm_3_1_cs.z A (S * Sᴴ) b t),
          algorithm_3_1_cs.w A (S * Sᴴ) b t⟫_ℂ ∧
      algorithm_3_1_cs.beta A (S * Sᴴ) b 1 =
        ‖toEuclideanLin Sᵀ b‖ ∧
      (1 ≤ t → (algorithm_3_1_cs.beta A (S * Sᴴ) b t = 0 ↔
        saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) < t)) := by
  dsimp only [algorithm_3_1_cs, algorithm_3_1_cs.z, algorithm_3_1_cs.w, algorithm_3_1_cs.alpha,
    algorithm_3_1_cs.beta, algorithm_3_1_cs.coeffs, algorithm_3_1_cs.d, algorithm_3_1_cs.rHat,
    algorithm_3_1_cs.rCheck]
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hCF := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  have hA' := isComplexSymmetric_of_transpose hA
  have hM := toEuclideanLin_mul_conjTranspose S
  have hzw : ∀ k, ⟪𝒞 (subprecondSaunders 𝒞 (toEuclideanLin A) (toEuclideanLin (S * Sᴴ)) b k),
      subprecondSaunders.w 𝒞 (toEuclideanLin A) (toEuclideanLin (S * Sᴴ)) b k⟫_ℂ =
      ((‖toEuclideanLin Sᴴ (𝒞 (subprecondSaunders 𝒞 (toEuclideanLin A)
        (toEuclideanLin (S * Sᴴ)) b k))‖ ^ 2 : ℝ) : ℂ) :=
    fun k => inner_mul_conjTranspose S _
  have hbeta : ∀ k, subprecondSaunders.beta 𝒞 (toEuclideanLin A) (toEuclideanLin (S * Sᴴ)) b k =
      ‖toEuclideanLin Sᴴ (𝒞 (subprecondSaunders 𝒞 (toEuclideanLin A)
        (toEuclideanLin (S * Sᴴ)) b k))‖ := by
    intro k
    rw [subprecondSaunders.beta, hzw]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  have hbeta' := fun k => subprecondSaunders.beta_eq (b := b) hC hCF hA' hM k
  rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S]
  refine ⟨subprecondSaunders.alpha_eq hC hCF hA' hM t, hbeta' t, ?_,
    (hbeta t).symm ▸ norm_nonneg _, ?_, by rw [hbeta' 1, csMinres.beta_one], fun ht => ?_⟩
  · rw [subprecondSaunders.alpha]
    push_cast
    rfl
  · rw [hzw, hbeta]
    push_cast
    rfl
  · rw [hbeta' t, csMinres.beta_eq_zero_iff_v_eq_zero, csMinres.v_eq_zero_iff]
    omega


/-! ### The directions and iterates (B.6)–(B.7) -/

/-- If $x \in \operatorname{Range}(S^*)$, then $S^\dagger S x = x$. -/
private theorem pinv_apply_apply_of_mem_range' (S : Matrix (Fin d) (Fin m) ℂ) {x : 𝔼 m}
    (hx : x ∈ range (adjoint (toEuclideanLin S))) :
    toEuclideanLin S.pinv (toEuclideanLin S x) = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, pinv_mul_self_mul_conjTranspose]

/-- **(B.6), (B.7)** of [liu2025obtaining] and the text after them. Let
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, $S \in \mathbb{C}^{d \times m}$,
$b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^\top AS$, $\tilde b = S^\top b$, $\tilde g$ the
Saunders grade, and let $\tilde d_t$ (B.6) and $\tilde x_t$ be the directions and iterates of
complex-symmetric MINRES (Algorithm 2.1) on $(\tilde A, \tilde b)$. For every $t$, the directions
$d_t$ (B.7) and the iterates $x_t$ of Algorithm 3.1 (complex-symmetric column) satisfy
$$d_t = S\tilde d_t, \quad S^\dagger d_t = \tilde d_t, \quad x_t = S\tilde x_t, \quad
d_t, x_t \in M\mathcal{S}_t(\bar A\bar M, \bar b),$$
and for $t \le \tilde g$ the iterate $x_t$ minimizes $\|S^\top(b - Ax)\| = \|b - Ax\|_{\bar M}$ over
$M\mathcal{S}_t(\bar A\bar M, \bar b)$ (`LiuMilzarekRoosta.appendix_B_display`).

**Generalization.** The source states these for $1 \le t \le \tilde g$; all but the last hold for
every $t$.

The directions $\tilde d_t$ are `MINRES.qrDirection` for the Saunders coefficients and the vectors
$\bar{\tilde v}_t$. The proof specializes `Krylov.subprecondSaundersMinres.d_eq`,
`Krylov.subprecondSaundersMinres_eq` and `Krylov.isMinResidual_subprecondSaundersMinres`;
$S^\dagger S\tilde d_t = \tilde d_t$ because
$\bar{\tilde v}_t \in \overline{\operatorname{Range}(S^\top)} = \operatorname{Range}(S^*)$. -/
theorem eq_B_7 {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A) (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1_cs.d A (S * Sᴴ) b t =
        toEuclideanLin S (MINRES.qrDirection
          (csMinres.alpha 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b))
          (csMinres.beta 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b))
          (fun j => 𝒞 (csMinres.v 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) j)) t) ∧
      toEuclideanLin S.pinv
          (algorithm_3_1_cs.d A (S * Sᴴ) b t) =
        MINRES.qrDirection
          (csMinres.alpha 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b))
          (csMinres.beta 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b))
          (fun j => 𝒞 (csMinres.v 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) j)) t ∧
      algorithm_3_1_cs.d A (S * Sᴴ) b t ∈
        (saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
          (toEuclideanLin (S * Sᴴ)) ∧
      algorithm_3_1_cs A (S * Sᴴ) b t =
        toEuclideanLin S (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t) ∧
      algorithm_3_1_cs A (S * Sᴴ) b t ∈
        (saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
          (toEuclideanLin (S * Sᴴ)) ∧
      (t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) →
        IsMinResidual (toEuclideanLin (Sᵀ * A)) (toEuclideanLin Sᵀ b) 0
          ((saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
            (toEuclideanLin (S * Sᴴ)))
          (algorithm_3_1_cs A (S * Sᴴ) b t)) := by
  dsimp only [algorithm_3_1_cs, algorithm_3_1_cs.z, algorithm_3_1_cs.w, algorithm_3_1_cs.alpha,
    algorithm_3_1_cs.beta, algorithm_3_1_cs.coeffs, algorithm_3_1_cs.d, algorithm_3_1_cs.rHat,
    algorithm_3_1_cs.rCheck]
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hCF := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  have hA' := isComplexSymmetric_of_transpose hA
  have hM := toEuclideanLin_mul_conjTranspose S
  have hd := subprecondSaundersMinres.d_eq (b := b) hC hCF hA' hM t
  have hv : ∀ j, 𝒞 (csMinres.v 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ
      toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b) j) ∈
        range (adjoint (toEuclideanLin S)) := by
    intro j
    by_cases hβ : csMinres.beta 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ
      toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b) j = 0
    · rw [(csMinres.beta_eq_zero_iff_v_eq_zero _ _ _ j).1 hβ, map_zero]
      exact Submodule.zero_mem _
    · have h := subprecondSaunders_eq (b := b) hC hCF hA' hM j
      have hv' : csMinres.v 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ
          toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b) j =
          ((csMinres.beta 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ
            toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b) j : ℂ)⁻¹) •
            transposeWith 𝒞 𝒞 (toEuclideanLin S) (subprecondSaunders 𝒞 (toEuclideanLin A)
              (toEuclideanLin (S * Sᴴ)) b j) := by
        rw [h, smul_smul]
        convert (one_smul ℂ _).symm using 2
        exact inv_mul_cancel₀ (by exact_mod_cast hβ)
      rw [hv', map_smulₛₗ, conj_transposeWith_apply _ hCF]
      exact Submodule.smul_mem _ _ (mem_range_self _ _)
  have hmem : MINRES.qrDirection
      (csMinres.alpha 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ
        toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b))
      (csMinres.beta 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ
        toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b))
      (fun j => 𝒞 (csMinres.v 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ
        toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b) j)) t ∈
        range (adjoint (toEuclideanLin S)) := by
    have hsub :
      (fun j => 𝒞 (csMinres.v 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ
        toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b) j)) '' Set.Icc 1 t ⊆
        range (adjoint (toEuclideanLin S)) := by
      rintro _ ⟨j, -, rfl⟩
      exact hv j
    exact Submodule.span_le.2 hsub (MINRES.qrDirection_mem_span _ _ _ _)
  dsimp only [minresCS]
  rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S, map_saundersSubspace_map_star,
    toEuclideanLin_mul _ A, toEuclideanLin_transpose S]
  refine ⟨hd, by rw [hd, pinv_apply_apply_of_mem_range' S hmem],
    subprecondSaundersMinres.d_mem _ _ _ _ t, subprecondSaundersMinres_eq hC hCF hA' hM t,
    subprecondSaundersMinres_mem _ _ _ _ t, fun ht => ?_⟩
  exact isMinResidual_subprecondSaundersMinres hC hCF hA' hM ht


/-! ### Lemmas B.4 and B.5, Remark B.6 -/

/-- The recurrence (B.8a) for every $t$. -/
private theorem rHat_succ (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) :
    subprecondSaundersMinres.rHat 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 1) =
      ((subprecondSaunders.coeffs 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 1)).s : ℂ) ^ 2 •
          subprecondSaundersMinres.rHat 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t -
        (((subprecondSaunders.coeffs 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 1)).phi : ℂ) *
            starRingEnd ℂ
              (subprecondSaunders.coeffs 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 1)).c /
          (subprecondSaunders.beta 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 2) : ℂ)) •
          𝒞 (subprecondSaunders.w 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 2)) := by
  rw [subprecondSaundersMinres.rHat, MINRES.qrResidual_succ, ← subprecondSaundersMinres.rHat,
    subprecondSaunders.u, map_smulₛₗ, smul_smul, div_eq_mul_inv]
  congr 3
  simp [map_inv₀]

/-- The recurrence (B.9) for every $t$. -/
private theorem rCheck_succ (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d) (t : ℕ) :
    subprecondSaundersMinres.rCheck 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 1) =
      ((subprecondSaunders.coeffs 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 1)).s : ℂ) ^ 2 •
          subprecondSaundersMinres.rCheck 𝒞 (toEuclideanLin A) (toEuclideanLin M) b t -
        (((subprecondSaunders.coeffs 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 1)).phi : ℂ) *
            starRingEnd ℂ
              (subprecondSaunders.coeffs 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 1)).c /
          (subprecondSaunders.beta 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 2) : ℂ)) •
          subprecondSaunders 𝒞 (toEuclideanLin A) (toEuclideanLin M) b (t + 2) := by
  rw [subprecondSaundersMinres.rCheck, MINRES.qrResidual_succ, ← subprecondSaundersMinres.rCheck,
    subprecondSaunders.zNormed, smul_smul, div_eq_mul_inv]
  rfl


/-- $\bar PP^\top u = \bar PP^\top v$ as soon as $S^\top u = S^\top v$. -/
private theorem map_star_mul_pinv_apply_eq (S : Matrix (Fin d) (Fin m) ℂ) {u v : 𝔼 d}
    (h : transposeWith 𝒞 𝒞 (toEuclideanLin S) u = transposeWith 𝒞 𝒞 (toEuclideanLin S) v) :
    toEuclideanLin ((S * S.pinv).map star) u = toEuclideanLin ((S * S.pinv).map star) v := by
  rw [map_star_mul_pinv, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_transpose S, h]

/-- **Lemma B.4** of [liu2025obtaining]. Let $A \in \mathbb{C}^{d \times d}$ with $A^\top = A$,
$S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, $\tilde A = S^\top AS$,
$\tilde b = S^\top b$, $\tilde g$ the Saunders grade, $\tilde x_t$ the iterates of
complex-symmetric MINRES on $(\tilde A, \tilde b)$, and $x_t$, $w_t$, $z_t$, $\hat r_t$, $c_t$,
$s_t$, $\phi_t$, $\beta_t$ the quantities of Algorithm 3.1 (complex-symmetric column),
$r_t = b - Ax_t$. Then

* for $t \le \tilde g$, $\hat r_t = \bar S\tilde r_t$ with
  $\tilde r_t = \tilde b - \tilde A\tilde x_t$, and $\hat r_t = \bar Mr_t$;
* for every $t \ge 1$,
  $$\hat r_t = s_t^2\hat r_{t-1} - \frac{\phi_t\bar c_t}{\beta_{t+1}}\,\bar w_{t+1}; \tag{B.8a}$$
* for $1 \le t \le \tilde g$, with $\bar PP^\top = \overline{SS^\dagger}$,
  $$\bar PP^\top r_t = \bar PP^\top\Bigl(s_t^2 r_{t-1} - \frac{\phi_t\bar c_t}{\beta_{t+1}}\,
  z_{t+1}\Bigr). \tag{B.8b}$$

**Typo.** The source says that $P$ and $w_t$ are defined as in (B.4) and (3.2), respectively; the
references are swapped.

**Generalization.** (B.8a) holds for every $t$, as the definition of $\hat r_t$ in Algorithm 3.1.

The step $t \ge 1$ is written $t + 1$. The proof specializes
`Krylov.subprecondSaundersMinres.rHat_eq` and `Krylov.subprecondSaundersResidual_eq`, with
$\overline{S\,\overline{u}} = \bar Su$ (`EuclideanSpace.conj_toEuclideanLin_conj`). -/
theorem lemma_B_4 {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A) (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ) :
    (t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) →
      algorithm_3_1_cs.rHat A (S * Sᴴ) b t =
          toEuclideanLin (S.map star) (toEuclideanLin Sᵀ b -
            toEuclideanLin (Sᵀ * A * S) (minresCS (Sᵀ * A * S) (toEuclideanLin Sᵀ b) t)) ∧
        algorithm_3_1_cs.rHat A (S * Sᴴ) b t =
          toEuclideanLin ((S * Sᴴ).map star)
            (b - toEuclideanLin A (algorithm_3_1_cs A (S * Sᴴ) b t))) ∧
    algorithm_3_1_cs.rHat A (S * Sᴴ) b (t + 1) =
      ((algorithm_3_1_cs.coeffs A (S * Sᴴ) b (t + 1)).s : ℂ) ^ 2 •
          algorithm_3_1_cs.rHat A (S * Sᴴ) b t -
        (((algorithm_3_1_cs.coeffs A (S * Sᴴ) b (t + 1)).phi : ℂ) *
            starRingEnd ℂ (algorithm_3_1_cs.coeffs A (S * Sᴴ) b (t + 1)).c /
          (algorithm_3_1_cs.beta A (S * Sᴴ) b (t + 2) : ℂ)) •
          𝒞 (algorithm_3_1_cs.w A (S * Sᴴ) b (t + 2)) ∧
    (t + 1 ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) →
      toEuclideanLin ((S * S.pinv).map star)
        (b - toEuclideanLin A (algorithm_3_1_cs A (S * Sᴴ) b (t + 1))) =
        toEuclideanLin ((S * S.pinv).map star)
          (((algorithm_3_1_cs.coeffs A (S * Sᴴ) b (t + 1)).s : ℂ) ^ 2 •
              (b - toEuclideanLin A (algorithm_3_1_cs A (S * Sᴴ) b t)) -
            (((algorithm_3_1_cs.coeffs A (S * Sᴴ) b (t + 1)).phi : ℂ) *
                starRingEnd ℂ (algorithm_3_1_cs.coeffs A (S * Sᴴ) b (t + 1)).c /
              (algorithm_3_1_cs.beta A (S * Sᴴ) b (t + 2) : ℂ)) •
              algorithm_3_1_cs.z A (S * Sᴴ) b (t + 2))) := by
  dsimp only [algorithm_3_1_cs, algorithm_3_1_cs.z, algorithm_3_1_cs.w, algorithm_3_1_cs.alpha,
    algorithm_3_1_cs.beta, algorithm_3_1_cs.coeffs, algorithm_3_1_cs.d, algorithm_3_1_cs.rHat,
    algorithm_3_1_cs.rCheck]
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hCF := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  have hA' := isComplexSymmetric_of_transpose hA
  have hM := toEuclideanLin_mul_conjTranspose S
  have hg : saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) =
      saundersGrade 𝒞 (transposeWith 𝒞 𝒞 (toEuclideanLin S) ∘ₗ toEuclideanLin A ∘ₗ
        toEuclideanLin S) (transposeWith 𝒞 𝒞 (toEuclideanLin S) b) := by
    rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S]
  refine ⟨fun ht => ?_, rHat_succ _ _ _ _, fun ht => ?_⟩
  · rw [hg] at ht
    refine ⟨?_, ?_⟩
    · rw [subprecondSaundersMinres.rHat_eq hC hCF hA' hM, EuclideanSpace.conj_toEuclideanLin_conj]
      dsimp only [minresCS]
      rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S,
        sub_apply_csMinres_eq hCF (hA'.transposeWith_comp_comp hC hCF _) ht]
    · rw [(subprecondSaundersResidual_eq hC hCF hA' hM ht).1,
        EuclideanSpace.conj_toEuclideanLin_conj]
  · rw [hg] at ht
    apply map_star_mul_pinv_apply_eq
    rw [← (subprecondSaundersResidual_eq hC hCF hA' hM ht).2, rCheck_succ]
    simp only [map_sub, map_smul]
    rw [(subprecondSaundersResidual_eq hC hCF hA' hM (by omega : t ≤ _)).2, map_sub]


/-- **Lemma B.5** of [liu2025obtaining], corrected. Let $A \in \mathbb{C}^{d \times d}$ with
$A^\top = A$, $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, and $\tilde g$ the
Saunders grade of $\tilde b = S^\top b$ for $\tilde A = S^\top AS$. For every $t$,
$$x_t \in M\mathcal{S}_t(\bar A\bar M, \bar b), \qquad
\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} \subseteq \bar M\mathcal{S}_t(AM, b),$$
and if $t \le \tilde g$ and the cosines $c_i$ of Algorithm 3.1 (complex-symmetric column) are
nonzero for $1 \le i \le t - 1$, then
$\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} = \bar M\mathcal{S}_t(AM, b)$.

**Correction.** The source claims the equality for all $1 \le t \le \tilde g$. It fails when
MINRES stagnates ($c_i = 0$, so $\hat r_i = \hat r_{i-1}$): see
`LiuMilzarekRoosta.lemma_B_5_counterexample`.

The proof specializes `Krylov.subprecondSaundersMinres_mem`,
`Krylov.span_subprecondSaundersResidual_le` and `Krylov.span_subprecondSaundersResidual_eq`, with
$\bar M\mathcal{S}_t(AM, b) = \overline{M\,\overline{\mathcal{S}_t(AM, b)}}$
(`LiuMilzarekRoosta.map_star_saundersSubspace`). -/
theorem lemma_B_5 {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A) (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1_cs A (S * Sᴴ) b t ∈
      (saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
          (toEuclideanLin (S * Sᴴ)) ∧
      Submodule.span ℂ (algorithm_3_1_cs.rHat A (S * Sᴴ) b '' Set.Iio t) ≤
        (saundersSubspace 𝒞 (toEuclideanLin (A * (S * Sᴴ))) b t).map
          (toEuclideanLin ((S * Sᴴ).map star)) ∧
      (t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) →
        (∀ i, 1 ≤ i → i < t →
          (algorithm_3_1_cs.coeffs A (S * Sᴴ) b i).c ≠ 0) →
        Submodule.span ℂ (algorithm_3_1_cs.rHat A (S * Sᴴ) b '' Set.Iio t) =
          (saundersSubspace 𝒞 (toEuclideanLin (A * (S * Sᴴ))) b t).map
          (toEuclideanLin ((S * Sᴴ).map star))) := by
  dsimp only [algorithm_3_1_cs, algorithm_3_1_cs.z, algorithm_3_1_cs.w, algorithm_3_1_cs.alpha,
    algorithm_3_1_cs.beta, algorithm_3_1_cs.coeffs, algorithm_3_1_cs.d, algorithm_3_1_cs.rHat,
    algorithm_3_1_cs.rCheck]
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin d)
  have hCF := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin m)
  rw [map_star_saundersSubspace, map_saundersSubspace_map_star]
  refine ⟨subprecondSaundersMinres_mem _ _ _ _ t, span_subprecondSaundersResidual_le _ _ _ _ t,
    fun ht hc => ?_⟩
  rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S] at ht
  exact span_subprecondSaundersResidual_eq hC hCF (isComplexSymmetric_of_transpose hA)
    (toEuclideanLin_mul_conjTranspose S) ht hc

/-- **Remark B.6** of [liu2025obtaining], with (B.9). Let $A \in \mathbb{C}^{d \times d}$ with
$A^\top = A$, $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$, $M = SS^*$, and $\tilde g$ the
Saunders grade of $\tilde b = S^\top b$ for $\tilde A = S^\top AS$. The vectors $\check r_t$ of
Algorithm 3.1 (complex-symmetric column) satisfy $\check r_0 = b$ and
$$\check r_t = s_t^2\check r_{t-1} - \frac{\phi_t\bar c_t}{\beta_{t+1}}\,z_{t+1} \quad (t \ge 1),
\tag{B.9}$$
and $\bar PP^\top\check r_t = \bar PP^\top r_t$ for $t \le \tilde g$, where $r_t = b - Ax_t$ and
$\bar PP^\top = \overline{SS^\dagger}$. For every $t$,
$$z_t, \check r_{t-1} \in \mathcal{S}_t(AM, b), \qquad
w_t, d_t, x_t \in M\mathcal{S}_t(\bar A\bar M, \bar b), \qquad
\hat r_{t-1} \in \bar M\mathcal{S}_t(AM, b),$$
where the memberships of $\check r_{t-1}$ and $\hat r_{t-1}$ are written for $\check r_t$,
$\hat r_t$ and $\mathcal{S}_{t+1}$.

**Typo.** The source prints (B.9) as $\check r_t = s_t^2\check r_t p - \dots$, and the text after
it has $\check r_t p$ for $\check r_{t-1}$.

**Reading.** The source concludes that these vectors depend only on $M$, not on the factor $S$.
Here Algorithm 3.1 is a function of $A$, $M$ and $b$, so this is true by construction. The
memberships hold for every $M$; they are stated for $M = SS^*$. -/
theorem remark_B_6 {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᵀ = A) (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ) :
    algorithm_3_1_cs.rCheck A (S * Sᴴ) b 0 = b ∧
      algorithm_3_1_cs.rCheck A (S * Sᴴ) b (t + 1) =
        ((algorithm_3_1_cs.coeffs A (S * Sᴴ) b (t + 1)).s : ℂ) ^ 2 •
          algorithm_3_1_cs.rCheck A (S * Sᴴ) b t -
        (((algorithm_3_1_cs.coeffs A (S * Sᴴ) b (t + 1)).phi : ℂ) *
            starRingEnd ℂ (algorithm_3_1_cs.coeffs A (S * Sᴴ) b (t + 1)).c /
          (algorithm_3_1_cs.beta A (S * Sᴴ) b (t + 2) : ℂ)) •
          algorithm_3_1_cs.z A (S * Sᴴ) b (t + 2) ∧
      (t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) →
        toEuclideanLin ((S * S.pinv).map star) (algorithm_3_1_cs.rCheck A (S * Sᴴ) b t) =
          toEuclideanLin ((S * S.pinv).map star)
            (b - toEuclideanLin A (algorithm_3_1_cs A (S * Sᴴ) b t))) ∧
      algorithm_3_1_cs.z A (S * Sᴴ) b t ∈ saundersSubspace 𝒞 (toEuclideanLin (A * (S * Sᴴ))) b t ∧
      algorithm_3_1_cs.rCheck A (S * Sᴴ) b t ∈
        saundersSubspace 𝒞 (toEuclideanLin (A * (S * Sᴴ))) b (t + 1) ∧
      algorithm_3_1_cs.w A (S * Sᴴ) b t ∈
        (saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
          (toEuclideanLin (S * Sᴴ)) ∧
      algorithm_3_1_cs.d A (S * Sᴴ) b t ∈
        (saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
          (toEuclideanLin (S * Sᴴ)) ∧
      algorithm_3_1_cs A (S * Sᴴ) b t ∈
        (saundersSubspace 𝒞 (toEuclideanLin ((A * (S * Sᴴ)).map star)) (𝒞 b) t).map
          (toEuclideanLin (S * Sᴴ)) ∧
      algorithm_3_1_cs.rHat A (S * Sᴴ) b t ∈
        (saundersSubspace 𝒞 (toEuclideanLin (A * (S * Sᴴ))) b (t + 1)).map
          (toEuclideanLin ((S * Sᴴ).map star)) := by
  dsimp only [algorithm_3_1_cs, algorithm_3_1_cs.z, algorithm_3_1_cs.w, algorithm_3_1_cs.alpha,
    algorithm_3_1_cs.beta, algorithm_3_1_cs.coeffs, algorithm_3_1_cs.d, algorithm_3_1_cs.rHat,
    algorithm_3_1_cs.rCheck]
  refine ⟨rfl, rCheck_succ _ _ _ _, fun ht => ?_, ?_⟩
  · rw [toEuclideanLin_transpose_mul_mul, toEuclideanLin_transpose S] at ht
    exact map_star_mul_pinv_apply_eq S (subprecondSaundersResidual_eq
      EuclideanSpace.isConjugation_conj EuclideanSpace.isConjugation_conj
      (isComplexSymmetric_of_transpose hA) (toEuclideanLin_mul_conjTranspose S) ht).2
  rw [map_star_saundersSubspace, map_saundersSubspace_map_star, toEuclideanLin_mul A]
  exact ⟨subprecondSaunders_mem_saundersSubspace _ _ _ _ t,
    subprecondSaundersMinres.rCheck_mem _ _ _ _ t, subprecondSaunders.w_mem _ _ _ _ t,
    subprecondSaundersMinres.d_mem _ _ _ _ t, subprecondSaundersMinres_mem _ _ _ _ t,
    subprecondSaundersMinres.rHat_mem _ _ _ _ t⟩


/-! ### Lemma B.2 as printed -/

/-- **Lemma B.2** of [liu2025obtaining], as printed, last claim. For every
$A \in \mathbb{C}^{d \times d}$ with $A^\top = A$, every $S \in \mathbb{C}^{d \times m}$ and
$b \in \mathbb{C}^d$, with $M = SS^*$ and $\tilde g$ the Saunders grade of $\tilde b = S^\top b$
for $\tilde A = S^\top AS$, the vector $z_{\tilde g + 1}$ of (B.5) in Algorithm 3.1
(complex-symmetric column) lies in $\operatorname{Null}(M)$.

This is false: see `LiuMilzarekRoosta.lemma_B_2_counterexample`, and `LiuMilzarekRoosta.lemma_B_2`
for the corrected statement $z_{\tilde g + 1} \in \operatorname{Null}(\bar M)$. -/
def lemma_B_2_printed : Prop :=
  ∀ (d m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ), Aᵀ = A → ∀ (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d),
    toEuclideanLin (S * Sᴴ) (algorithm_3_1_cs.z A (S * Sᴴ) b
        (saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) + 1)) = 0

/-- A counterexample to `LiuMilzarekRoosta.lemma_B_2_printed`: Lemma B.2 of [liu2025obtaining] as
printed is false. Take $d = 2$, $m = 1$, $A = I_2$, $S = (1, i)^\top$ and $b = e_1$. Then
$\tilde A = S^\top S = 1 + i^2 = 0$ and $\tilde b = 1$, so $\tilde g = 1$, and
$M = \begin{bmatrix}1 & -i \\ i & 1\end{bmatrix}$. The recurrence gives $w_1 = M\bar e_1 = (1, i)$,
$\beta_1 = 1$, $\alpha_1 = \langle\bar w_1, w_1\rangle = 0$ and $z_2 = w_1 = S$. Then
$\bar Mz_2 = \bar SS^\top S = 0$, but $Mz_2 = S(S^*S) = 2S \ne 0$. -/
theorem lemma_B_2_counterexample : ¬ lemma_B_2_printed := by
  intro h
  set S : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I] with hSdef
  set e₁ : 𝔼 2 := EuclideanSpace.single 0 1
  have hM : S * Sᴴ = !![1, -Complex.I; Complex.I, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hSdef, Matrix.mul_apply]
  have hT : (Sᵀ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * S) = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [hSdef, Matrix.mul_apply]
  have hb : toEuclideanLin Sᵀ e₁ ≠ 0 := fun h0 => by
    have := congrArg (· 0) h0
    simp [hSdef, e₁, toEuclideanLin_apply] at this
  have hg : saundersGrade 𝒞 (toEuclideanLin (Sᵀ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * S))
      (toEuclideanLin Sᵀ e₁) = 1 := by
    refine le_antisymm ((saundersGrade_le_iff _ _ _).2 ?_) (saundersGrade_pos_of_ne_zero _ _ _ hb)
    rw [hT]; simp
  have key := h 2 1 1 (by simp) S e₁
  rw [hg, hM] at key
  dsimp only [algorithm_3_1_cs.z] at key
  rw [show (1 + 1 : ℕ) = 0 + 2 from rfl, subprecondSaunders_add_two] at key
  have := congrArg (· 0) key
  simp [subprecondSaunders.w, subprecondSaunders.alpha, subprecondSaunders.beta, e₁, dotProduct,
    Fin.sum_univ_two, EuclideanSpace.conj, inner] at this


/-! ### Lemma B.5 as printed -/

/-- **Lemma B.5** of [liu2025obtaining], as printed. For every $A \in \mathbb{C}^{d \times d}$ with
$A^\top = A$, every $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$ and
$1 \le t \le \tilde g$, with $M = SS^*$,
$$\operatorname{span}\{\hat r_0, \dots, \hat r_{t-1}\} = \bar M\mathcal{S}_t(AM, b).$$

This is false: see `LiuMilzarekRoosta.lemma_B_5_counterexample`, and `LiuMilzarekRoosta.lemma_B_5`
for the corrected statement. -/
def lemma_B_5_printed : Prop :=
  ∀ (d m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ), Aᵀ = A → ∀ (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ), 1 ≤ t →
    t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) →
    Submodule.span ℂ (algorithm_3_1_cs.rHat A (S * Sᴴ) b '' Set.Iio t) =
      (saundersSubspace 𝒞 (toEuclideanLin (A * (S * Sᴴ))) b t).map
        (toEuclideanLin ((S * Sᴴ).map star))

/-- A counterexample to `LiuMilzarekRoosta.lemma_B_5_printed`: Lemma B.5 of [liu2025obtaining] as
printed is false. Take the real symmetric, hence complex-symmetric,
$$A = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}, \qquad S = M = I_2, \qquad b = e_1,
\qquad t = 2.$$
Then $\tilde g = 2$, MINRES stagnates at the first step ($x_1 = 0$), so
$\hat r_0 = \hat r_1 = e_1$, while $\bar M\mathcal{S}_2(AM, b) = \mathcal{S}_2(A, e_1)$ contains
$A\bar e_1 = e_2$. This is the counterexample of `LiuMilzarekRoosta.lemma_3_5_counterexample`. -/
theorem lemma_B_5_counterexample : ¬ lemma_B_5_printed := by
  intro h
  set A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0] with hAdef
  set e₁ : 𝔼 2 := EuclideanSpace.single 0 1
  set e₂ : 𝔼 2 := EuclideanSpace.single 1 1
  have hC := EuclideanSpace.isConjugation_conj (𝕜 := ℂ) (n := Fin 2)
  have hA : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hAdef]
  have hAe : toEuclideanLin A e₁ = e₂ := by
    ext i; fin_cases i <;> simp [hAdef, e₁, e₂, toEuclideanLin_apply]
  have hce : 𝒞 e₁ = e₁ := by
    ext i; fin_cases i <;> simp [e₁, EuclideanSpace.conj]
  have he₂ : e₂ ∉ ℂ ∙ e₁ := fun h => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have := congrArg (· 1) ha
    simp [e₁, e₂] at this
  have hS : ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ * A * 1) = A := by simp
  have hb : toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ e₁ = e₁ := by simp
  have hM : ((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1ᴴ).map star = 1 := by simp [Matrix.map_one]
  have hT : ∀ x, (toEuclideanLin A ∘ₛₗ 𝒞)^[1] x = toEuclideanLin A (𝒞 x) := fun x => rfl
  have hg : 2 ≤ saundersGrade 𝒞 (toEuclideanLin A) e₁ := by
    by_contra hlt
    have := (saundersGrade_le_iff 𝒞 (toEuclideanLin A) e₁).1
      (by omega : saundersGrade 𝒞 (toEuclideanLin A) e₁ ≤ 1)
    rw [hT, hce, hAe, saundersSubspace_one] at this
    exact he₂ this
  have hA' := isComplexSymmetric_of_transpose hA
  -- The complex-symmetric MINRES iterate at step 1 is $0$.
  have hy := isSaundersMinResidualIterate_csMinres hC hA' (by omega : 1 ≤ _) (b := e₁)
  have hx₁ : csMinres 𝒞 (toEuclideanLin A) e₁ 1 = 0 := by
    have hmem := hy.mem
    rw [saundersSubspace_one] at hmem
    obtain ⟨y, hy1, hyx⟩ := hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy1
    have horth := hy.residual_mem_orthogonal
    rw [saundersSubspace_one] at horth
    have hin := (Submodule.mem_orthogonal _ _).1 horth (toEuclideanLin A (𝒞 e₁))
      (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self e₁)))
    rw [← hyx, map_smulₛₗ, hce] at hin ⊢
    rw [map_smul, hAe] at hin
    simp [e₁, e₂, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left] at hin
    simp [hin]
  -- Both residuals $\hat r_0$ and $\hat r_1$ are $e_1$.
  have hr : ∀ t < 2,
      algorithm_3_1_cs.rHat A ((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1ᴴ) e₁ t = e₁ := by
    intro t ht
    have hgt : t ≤ saundersGrade 𝒞 (toEuclideanLin (1ᵀ * A * 1)) (toEuclideanLin 1ᵀ e₁) := by
      rw [hS, hb]; omega
    rw [((lemma_B_4 hA 1 e₁ t).1 hgt).2, (eq_B_7 hA 1 e₁ t).2.2.2.1, hM]
    dsimp only [minresCS]
    rw [hS, hb]
    interval_cases t
    · simp
    · simp [hx₁]
  have key := h 2 2 A hA 1 e₁ 2 (by norm_num) (by rw [hS, hb]; exact hg)
  have hmem : e₂ ∈ (saundersSubspace 𝒞
      (toEuclideanLin (A * ((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1ᴴ))) e₁ 2).map
        (toEuclideanLin (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1ᴴ).map star)) := by
    rw [hM]
    simp only [conjTranspose_one, Matrix.mul_one, toEuclideanLin_one, Submodule.map_id]
    have := iterate_mem_saundersSubspace 𝒞 (toEuclideanLin A) e₁ (i := 1) (m := 2) (by norm_num)
    rwa [hT, hce, hAe] at this
  rw [← key] at hmem
  refine he₂ (Submodule.span_le.2 ?_ hmem)
  rintro _ ⟨t, ht, rfl⟩
  rw [hr t ht]
  exact Submodule.mem_span_singleton_self _


/-! ### Algorithm 3.1 with the printed initialization -/

/-- The vectors $\hat r_t$ of Algorithm 3.1 of [liu2025obtaining], complex-symmetric column, as
printed: the initialization $\hat r_0 = w_1$ of the Hermitian column, kept by the source, and the
update (B.8a), $\hat r_t = s_t^2\hat r_{t-1} - \phi_t\bar c_t\bar w_{t+1}/\beta_{t+1}$ for
$t \ge 1$. Let $A, M \in \mathbb{C}^{d \times d}$ and $b \in \mathbb{C}^d$.

The library's vectors `LiuMilzarekRoosta.algorithm_3_1_cs.rHat` start instead from
$\hat r_0 = \bar w_1$. With the printed initialization the membership of Remark B.6 fails:
see `LiuMilzarekRoosta.remark_B_6_counterexample`. -/
noncomputable def algorithm_3_1_cs.rHatPrinted (A M : Matrix (Fin d) (Fin d) ℂ) (b : 𝔼 d)
    (t : ℕ) : 𝔼 d :=
  MINRES.qrResidual (subprecondSaunders.alpha 𝒞 (toEuclideanLin A) (toEuclideanLin M) b)
    (subprecondSaunders.beta 𝒞 (toEuclideanLin A) (toEuclideanLin M) b)
    (subprecondSaunders.w 𝒞 (toEuclideanLin A) (toEuclideanLin M) b 1)
    (fun j => 𝒞 (subprecondSaunders.u 𝒞 (toEuclideanLin A) (toEuclideanLin M) b j)) t

/-- **Remark B.6** of [liu2025obtaining], the membership of $\hat r_{t-1}$, for Algorithm 3.1
(complex-symmetric column) as printed. For every $A \in \mathbb{C}^{d \times d}$ with
$A^\top = A$, every $S \in \mathbb{C}^{d \times m}$, $b \in \mathbb{C}^d$ and
$1 \le t \le \tilde g$, with $M = SS^*$ and $\tilde g$ the Saunders grade of $\tilde b = S^\top b$
for $\tilde A = S^\top AS$, the vector $\hat r_{t-1}$ computed with the printed initialization
$\hat r_0 = w_1$ (`LiuMilzarekRoosta.algorithm_3_1_cs.rHatPrinted`) lies in
$\bar M\mathcal{S}_t(AM, b)$.

This is false: see `LiuMilzarekRoosta.remark_B_6_counterexample`. With the initialization
$\hat r_0 = \bar w_1$ of `LiuMilzarekRoosta.algorithm_3_1_cs` the membership holds for every $t$
(`LiuMilzarekRoosta.remark_B_6`). -/
def remark_B_6_printed : Prop :=
  ∀ (d m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ), Aᵀ = A → ∀ (S : Matrix (Fin d) (Fin m) ℂ)
    (b : 𝔼 d) (t : ℕ), 1 ≤ t →
    t ≤ saundersGrade 𝒞 (toEuclideanLin (Sᵀ * A * S)) (toEuclideanLin Sᵀ b) →
    algorithm_3_1_cs.rHatPrinted A (S * Sᴴ) b (t - 1) ∈
      (saundersSubspace 𝒞 (toEuclideanLin (A * (S * Sᴴ))) b t).map
        (toEuclideanLin ((S * Sᴴ).map star))

/-- A counterexample to `LiuMilzarekRoosta.remark_B_6_printed`: with the printed initialization
$\hat r_0 = w_1$, Algorithm 3.1 (complex-symmetric column) of [liu2025obtaining] violates the
membership $\hat r_{t-1} \in \bar M\mathcal{S}_t(AM, b)$ of Remark B.6 (and the equality of
Lemma B.5) already at $t = 1$. Take $d = 2$, $m = 1$, $A = 0$, $S = (1, i)^\top$ and $b = e_1$.
Then $\tilde b = S^\top b = 1 \ne 0$, so $\tilde g \ge 1$, and
$M = \begin{bmatrix}1 & -i \\ i & 1\end{bmatrix}$. The printed $\hat r_0 = w_1 = M\bar e_1$ is
$(1, i)$, while $\bar M\mathcal{S}_1(AM, b) = \operatorname{span}\{\bar Me_1\}$ is spanned by
$(1, -i)$. -/
theorem remark_B_6_counterexample : ¬ remark_B_6_printed := by
  intro h
  set S : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I] with hSdef
  set e₁ : 𝔼 2 := EuclideanSpace.single 0 1
  have hb : toEuclideanLin Sᵀ e₁ ≠ 0 := fun h0 => by
    have := congrArg (· 0) h0
    simp [hSdef, e₁, toEuclideanLin_apply] at this
  have hg := saundersGrade_pos_of_ne_zero 𝒞
    (toEuclideanLin (Sᵀ * (0 : Matrix (Fin 2) (Fin 2) ℂ) * S)) _ hb
  have key := h 2 1 0 (by simp) S e₁ 1 le_rfl hg
  rw [saundersSubspace_one] at key
  obtain ⟨y, hy, hyx⟩ := key
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hw : algorithm_3_1_cs.rHatPrinted 0 (S * Sᴴ) e₁ (1 - 1) =
      toEuclideanLin (S * Sᴴ) (𝒞 e₁) := rfl
  have hM : S * Sᴴ = !![1, -Complex.I; Complex.I, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hSdef, Matrix.mul_apply]
  rw [hw, hM] at hyx
  have h0 := congrArg (· 0) hyx
  have h1 := congrArg (· 1) hyx
  simp only [Fin.isValue, RCLike.star_def, map_smul, toEuclideanLin_apply, PiLp.ofLp_single,
    mulVec_single, MulOpposite.op_one, one_smul, PiLp.smul_apply, col_apply, map_apply, of_apply,
    cons_val', cons_val_zero, cons_val_fin_one, map_one, smul_eq_mul, mul_one, EuclideanSpace.conj,
    coe_mk, AddHom.coe_mk, PiLp.single_apply, MonoidWithZeroHom.map_ite_one_zero, toLpLin_toLp,
    toLin'_apply, cons_mulVec, cons_dotProduct, vecHead, ↓reduceIte, vecTail, Nat.succ_eq_add_one,
    Nat.reduceAdd, Function.comp_apply, Fin.succ_zero_eq_one, one_ne_zero, mul_zero,
    dotProduct_of_isEmpty, add_zero, empty_mulVec, cons_val_one, Complex.conj_I, mul_neg, e₁]
    at h0 h1
  rw [h0] at h1
  have := congrArg Complex.im h1
  norm_num at this

end

end LiuMilzarekRoosta
