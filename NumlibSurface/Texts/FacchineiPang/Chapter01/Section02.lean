/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Box
import Numlib.Analysis.Variational.Inequality.Polyhedral
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# Facchinei and Pang, Section 1.2: Relations between problem classes

For a polyhedral constraint set $\{x \mid Ax\le b,\ Cx=d\}$, the variational inequality is
equivalent to the Karush–Kuhn–Tucker system in [facchinei2003finite]. The backbone multiplier
formula follows from the normal cone of finitely many linear constraints.

## Main definitions

* Equation (1.2.2), `FacchineiPang.Chapter01.equation_1_2_2` gives the constraint polyhedron.

## Main results

* Proposition 1.2.1, `FacchineiPang.Chapter01.proposition_1_2_1` gives the mixed complementarity
  system for the linearly constrained variational inequality.
* Equation (1.2.4), `FacchineiPang.Chapter01.equation_1_2_4` gives the coordinatewise criterion
  for the box-constrained variational inequality.
* `FacchineiPang.Chapter01.vi_iff_exists_mixedSolution` expresses that system as an instance of
  mixed complementarity.
* Equation (1.2.6), `FacchineiPang.Chapter01.equation_1_2_6` gives the affine formula for the
  augmented map in coordinates.
* Equation (1.2.8), `FacchineiPang.Chapter01.equation_1_2_8` specializes Proposition 1.2.1 to
  the affine field.
-/

namespace FacchineiPang.Chapter01

open Matrix

variable {n m p : ℕ}

/-- **Equation (1.2.2)** of [facchinei2003finite]. For $A\in\mathbb R^{m\times n}$,
$C\in\mathbb R^{p\times n}$, $b\in\mathbb R^m$ and $d\in\mathbb R^p$, the constraint
polyhedron is $K=\{x\in\mathbb R^n\mid Ax\le b,\ Cx=d\}$ with coordinatewise inequality. -/
def equation_1_2_2 (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (C : Matrix (Fin p) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, (A.toEuclideanLin x) i ≤ b i) ∧ C.toEuclideanLin x = d}

private theorem inner_toLp_row {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    inner ℝ x (WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n)) = (A.toEuclideanLin x) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial,
    Matrix.toEuclideanLin_apply]
  rfl

private theorem sum_smul_toLp_row {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (l : Fin k → ℝ) :
    (∑ i, l i • (WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))) =
      Aᵀ.toEuclideanLin (WithLp.toLp 2 l) := by
  rw [Matrix.toEuclideanLin_apply_eq_sum, Matrix.transpose_transpose]

/-- **Proposition 1.2.1** of [facchinei2003finite]. Let $F:\mathbb R^n\to\mathbb R^n$ and
let $K=\{x\mid Ax\le b,\ Cx=d\}$, where $A\in\mathbb R^{m\times n}$,
$C\in\mathbb R^{p\times n}$, $b\in\mathbb R^m$ and $d\in\mathbb R^p$. A point $x$ solves
the variational inequality on $K$ for $F$ if and only if some $\lambda\in\mathbb R^m$
and $\mu\in\mathbb R^p$ satisfy
$$0=F(x)+C^\mathsf{T}\mu+A^\mathsf{T}\lambda,\qquad 0=d-Cx,\qquad
  0\le\lambda\perp b-Ax\ge 0.$$

The matrix products use `Matrix.toEuclideanLin`, and the orthogonality in the final condition
is the Euclidean inner product. -/
theorem proposition_1_2_1 (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (C : Matrix (Fin p) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin p))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    definition_1_1_1 (equation_1_2_2 A b C d) F x ↔
      ∃ (l : EuclideanSpace ℝ (Fin m)) (μ : EuclideanSpace ℝ (Fin p)),
        0 = F x + Cᵀ.toEuclideanLin μ + Aᵀ.toEuclideanLin l ∧
        0 = d - C.toEuclideanLin x ∧
        (∀ i, 0 ≤ l i) ∧ (∀ i, 0 ≤ (b - A.toEuclideanLin x) i) ∧
        inner ℝ l (b - A.toEuclideanLin x) = 0 := by
  have hpoly : equation_1_2_2 A b C d =
      {y | (∀ i, (A.toEuclideanLin y) i ≤ b i) ∧ ∀ j, (C.toEuclideanLin y) j = d j} := by
    ext y
    exact and_congr_right fun _ =>
      ⟨fun h j => congrArg (fun v : EuclideanSpace ℝ (Fin p) => v j) h, fun h => by
        ext j
        exact h j⟩
  change IsVariationalInequalitySolution F 0 0 (equation_1_2_2 A b C d) x ↔ _
  rw [hpoly]
  have h := isVariationalInequalitySolution_zero_zero_iff_exists_polyhedral_multipliers
    (F := F) (x := x) (fun i => WithLp.toLp 2 (A i)) (fun i => b i)
    (fun j => WithLp.toLp 2 (C j)) (fun j => d j)
  simp only [inner_toLp_row, sum_smul_toLp_row] at h
  rw [h]
  have hslack (i : Fin m) : (b - A.toEuclideanLin x) i = b i - (A.toEuclideanLin x) i := rfl
  constructor
  · rintro ⟨hA, hC, l, μ, hl, hstat, hcomp⟩
    have hC' : C.toEuclideanLin x = d := by ext j; exact hC j
    have hnonneg (i : Fin m) : 0 ≤ (b - A.toEuclideanLin x) i :=
      (hslack i).symm ▸ sub_nonneg.mpr (hA i)
    refine ⟨WithLp.toLp 2 l, WithLp.toLp 2 μ, hstat, ?_, hl, hnonneg, ?_⟩
    · rw [hC', sub_self]
    · apply (Complementarity.inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg hl hnonneg).mpr
      simpa only [hslack] using hcomp
  · rintro ⟨l, μ, hstat, hC, hl, hA, hcomp⟩
    have hC' : C.toEuclideanLin x = d := (sub_eq_zero.mp hC.symm).symm
    refine ⟨fun i => sub_nonneg.mp ((hslack i) ▸ hA i), fun j => ?_,
      WithLp.ofLp l, WithLp.ofLp μ, hl, hstat, ?_⟩
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin p) => v j) hC'
    · simpa only [hslack] using
        (Complementarity.inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg hl hA).mp hcomp

/-- **Equation (1.2.4)** of [facchinei2003finite]. Let $F:\mathbb R^n\to\mathbb R^n$, let
$a_i<b_i$ be extended real bounds, and let $x$ belong to the box of Equation (1.1.7).
Then $x$ solves the variational inequality for $F$ on the box if and only if for each $i$:
$$x_i=a_i\Rightarrow F_i(x)\ge 0,\qquad
  a_i<x_i<b_i\Rightarrow F_i(x)=0,\qquad x_i=b_i\Rightarrow F_i(x)\le 0.$$
An infinite endpoint cannot equal the real coordinate $x_i$. -/
theorem equation_1_2_4 {a b : Fin n → EReal} (hab : ∀ i, a i < b i)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ equation_1_1_7 a b) :
    definition_1_1_1 (equation_1_1_7 a b) F x ↔
      ∀ i, ((x i : EReal) = a i → 0 ≤ F x i) ∧
        (a i < (x i : EReal) → (x i : EReal) < b i → F x i = 0) ∧
        ((x i : EReal) = b i → F x i ≤ 0) := by
  have h := isVariationalInequalitySolution_zero_zero_iff_box (F := F) (x := x) hab
  exact ⟨fun hv => (h.mp hv).2, fun hs => h.mpr ⟨hx, hs⟩⟩

/-- **Equation (1.2.5)** of [facchinei2003finite]. Let $F$ act on the primal space
$\mathbb R^n$, with constraint data $A,b,C,d$ as in Equation (1.2.2). The augmented map
$\widetilde F$ sends a primal vector $x$ and multipliers $\mu\in\mathbb R^p$ and
$\lambda\in\mathbb R^m$ to
$$\big((F(x)+C^\mathsf{T}\mu+A^\mathsf{T}\lambda,\ d-Cx),\ b-Ax\big).$$
The first pair forms the free block of the mixed complementarity problem. -/
noncomputable def equation_1_2_5 (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (C : Matrix (Fin p) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin p))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × EuclideanSpace ℝ (Fin m) :=
  ((F v.1.1 + Cᵀ.toEuclideanLin v.1.2 + Aᵀ.toEuclideanLin v.2, d - C.toEuclideanLin v.1.1),
    b - A.toEuclideanLin v.1.1)

/-- **Section 1.2** of [facchinei2003finite]. Let $F$ act on the primal space $\mathbb R^n$ and
let $K=\{x\mid Ax\le b,\ Cx=d\}$. Then $x$ solves the variational inequality on $K$ for $F$ if
and only if there are multipliers $\lambda$ and $\mu$ for which $((x,\mu),\lambda)$ solves the
mixed complementarity problem with augmented map $\widetilde F$ from Equation (1.2.5). -/
theorem vi_iff_exists_mixedSolution (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (C : Matrix (Fin p) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin p))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    definition_1_1_1 (equation_1_2_2 A b C d) F x ↔
      ∃ (l : EuclideanSpace ℝ (Fin m)) (μ : EuclideanSpace ℝ (Fin p)),
        Complementarity.IsMixedSolution (fun v => (equation_1_2_5 A b C d F v).1)
          (fun v => (equation_1_2_5 A b C d F v).2) ((x, μ), l) := by
  rw [proposition_1_2_1]
  refine exists_congr fun l => exists_congr fun μ => ?_
  rw [Complementarity.isMixedSolution_iff]
  constructor
  · rintro ⟨hstat, hC, hl, hA, hcomp⟩
    have hprod := (Complementarity.inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg hl hA).mp hcomp
    exact ⟨Prod.ext hstat.symm hC.symm, fun i => ⟨hl i, hA i, hprod i⟩⟩
  · rintro ⟨hEq, h⟩
    have hl (i : Fin m) : 0 ≤ l i := (h i).1
    have hA (i : Fin m) : 0 ≤ (b - A.toEuclideanLin x) i := (h i).2.1
    have hcomp := (Complementarity.inner_eq_zero_iff_forall_mul_eq_zero_of_nonneg hl hA).mpr
      (fun i => (h i).2.2)
    exact ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm, hl, hA, hcomp⟩

/-- **Equation (1.2.9)** of [facchinei2003finite]. The free-variable block of the affine
KKT system, on the indices of $x$ and $\mu$, is
$$\begin{bmatrix} M&C^\mathsf{T}\\-C&0\end{bmatrix}.$$ -/
def equation_1_2_9 (M : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ :=
  Matrix.fromBlocks M Cᵀ (-C) 0

/-- **Equation (1.2.7)** of [facchinei2003finite]. For a linearly constrained variational
inequality with affine field $F(x)=q+Mx$, the matrix of the augmented map on $(x,\mu,\lambda)$ is
$$Q=\begin{bmatrix}M&C^\mathsf{T}&A^\mathsf{T}\\-C&0&0\\-A&0&0\end{bmatrix}.$$ -/
def equation_1_2_7 (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix ((Fin n ⊕ Fin p) ⊕ Fin m) ((Fin n ⊕ Fin p) ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (equation_1_2_9 M C) (Matrix.fromRows Aᵀ 0) (Matrix.fromCols (-A) 0) 0

/-- **Equation (1.2.6)** of [facchinei2003finite]. If the field of the polyhedral VI is
$F(x)=q+Mx$, then its augmented map of Equation (1.2.5) is
$$\widetilde F(x,\mu,\lambda)=(q,d,b)+Q(x,\mu,\lambda),$$
where $Q$ is the augmented matrix of Equation (1.2.7).

The matrix and the coordinate vectors use the three blocks on
`((Fin n ⊕ Fin p) ⊕ Fin m)`. -/
theorem equation_1_2_6 (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (C : Matrix (Fin p) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin p))
    (M : Matrix (Fin n) (Fin n) ℝ) (q x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (l : EuclideanSpace ℝ (Fin m)) :
    let z := equation_1_2_5 A b C d (equation_1_1_6 q M) ((x, μ), l)
    Sum.elim (Sum.elim (WithLp.ofLp z.1.1) (WithLp.ofLp z.1.2)) (WithLp.ofLp z.2) =
      Sum.elim (Sum.elim (WithLp.ofLp q) (WithLp.ofLp d)) (WithLp.ofLp b) +
        equation_1_2_7 A C M *ᵥ
          Sum.elim (Sum.elim (WithLp.ofLp x) (WithLp.ofLp μ)) (WithLp.ofLp l) := by
  dsimp only [equation_1_2_5, equation_1_1_6]
  rw [equation_1_2_7, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, equation_1_2_9,
    Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim,
    Matrix.zero_mulVec, Matrix.neg_mulVec, add_zero]
  funext i
  rcases i with (i | i) | i
  · simp only [Sum.elim_inl, Pi.add_apply, WithLp.ofLp_add, Matrix.ofLp_toEuclideanLin]
    ring
  · simp only [Sum.elim_inr, Sum.elim_inl, sub_eq_add_neg, WithLp.ofLp_add, WithLp.ofLp_neg,
      Matrix.ofLp_toEuclideanLin, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, add_zero]
  · simp only [Sum.elim_inr, sub_eq_add_neg, WithLp.ofLp_add, WithLp.ofLp_neg,
      Matrix.ofLp_toEuclideanLin, Pi.add_apply, Pi.neg_apply]

/-- **Equation (1.2.8)** of [facchinei2003finite]. For the polyhedron $K=\{x\mid Ax\le b,\ Cx=d\}$
and the affine map $F(x)=q+Mx$, a point $x$ solves the variational inequality if and only if
there are vectors $\lambda$ and $\mu$ satisfying
$$0=q+Mx+C^\mathsf{T}\mu+A^\mathsf{T}\lambda,\qquad
  0=d-Cx,\qquad 0\le\lambda\perp b-Ax\ge 0.$$ -/
theorem equation_1_2_8 (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (C : Matrix (Fin p) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin p))
    (M : Matrix (Fin n) (Fin n) ℝ) (q x : EuclideanSpace ℝ (Fin n)) :
    definition_1_1_1 (equation_1_2_2 A b C d) (equation_1_1_6 q M) x ↔
      ∃ (l : EuclideanSpace ℝ (Fin m)) (μ : EuclideanSpace ℝ (Fin p)),
        0 = q + M.toEuclideanLin x + Cᵀ.toEuclideanLin μ + Aᵀ.toEuclideanLin l ∧
        0 = d - C.toEuclideanLin x ∧
        (∀ i, 0 ≤ l i) ∧ (∀ i, 0 ≤ (b - A.toEuclideanLin x) i) ∧
        inner ℝ l (b - A.toEuclideanLin x) = 0 :=
  proposition_1_2_1 A b C d (equation_1_1_6 q M) x

/-- **Section 1.2** of [facchinei2003finite]. For the linear complementarity problem obtained by
eliminating the free variables of the affine KKT system, the constant vector is
$$\mathbf q=b+\begin{bmatrix}A&0\end{bmatrix}
\begin{bmatrix}M&C^\mathsf{T}\\-C&0\end{bmatrix}^{-1}\begin{bmatrix}q\\d\end{bmatrix}.$$
The inverse is `Matrix.nonsingInv`, so the correction term is zero for a singular free block. -/
noncomputable def reducedLCPConstant (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) : Fin m → ℝ :=
  b + Matrix.fromCols A 0 *ᵥ ((equation_1_2_9 M C)⁻¹ *ᵥ Sum.elim q d)

/-- **Section 1.2** of [facchinei2003finite]. Eliminating the free block of the affine KKT system
gives the linear complementarity matrix
$$\mathbf M=\begin{bmatrix}A&0\end{bmatrix}
\begin{bmatrix}M&C^\mathsf{T}\\-C&0\end{bmatrix}^{-1}
\begin{bmatrix}A^\mathsf{T}\\0\end{bmatrix}.$$
The inverse is `Matrix.nonsingInv`, so this is the zero matrix for a singular free block. -/
noncomputable def reducedLCPMatrix (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.fromCols A 0 * (equation_1_2_9 M C)⁻¹ * Matrix.fromRows Aᵀ 0

end FacchineiPang.Chapter01
