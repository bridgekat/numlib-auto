/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Coercive
import Numlib.Analysis.InnerProductSpace.Energy
import Numlib.NumericalLinearAlgebra.Krylov.Subspace

/-!
# Liu and Roosta, Section 1: Introduction

This module formalizes the definitions of Section 1 of [liu2022minres] and the claim about CG of
Remark 1.4. For a real symmetric $A \in \mathbb{R}^{d \times d}$, a nonpositive curvature (NPC)
direction is a vector $v \ne 0$ with $\langle v, Av\rangle \le 0$ (Definition 1.2). The grade $g$
of $b \ne 0$ with respect to $A$ is the positive integer with
$\dim \mathcal{K}_k(A, b) = \min\{k, g\}$ (Definition 1.3); the library uses the backbone grade
`Krylov.grade` and proves this characterization from `Krylov.finrank_subspace` in
`Numlib.NumericalLinearAlgebra.Krylov.Subspace`. Remark 1.4 observes that for $A \succ 0$ the
minimizer $x_k$ of $m(x) = \frac12\langle x, Ax\rangle - \langle b, x\rangle$ over
$\mathcal{K}_k(A, b)$, the CG iterate, satisfies
$\langle b, x_k\rangle \ge \frac12\langle x_k, Ax_k\rangle > 0$, since $0 \in \mathcal{K}_k(A, b)$.
The quadratic $m$ is the backbone `energyFunctional` of
`Numlib.Analysis.InnerProductSpace.Energy`.

## Main definitions

* Definition 1.2, `LiuRoostaMINRES.IsNPCDirection`: $v \ne 0$ and $\langle v, Av\rangle \le 0$.

## Main results

* Definition 1.3, `LiuRoostaMINRES.definition_1_3`: for $b \ne 0$ the grade $g$ is positive, and it
  is the unique $n$ with $\dim \mathcal{K}_k(A, b) = \min\{k, n\}$ for all $k$.
* Remark 1.4, `LiuRoostaMINRES.remark_1_4`: for $A \succ 0$, $b \ne 0$ and $k \ge 1$, the
  minimizer $x_k$ of $m$ over $\mathcal{K}_k(A, b)$ satisfies
  $\langle b, x_k\rangle \ge \frac12\langle x_k, Ax_k\rangle > 0$.

## Conventions

* $\langle u, v\rangle$ is the real inner product `⟪u, v⟫` on `EuclideanSpace ℝ (Fin d)`, and
  $Av$ is `Matrix.toEuclideanLin A v`.

## Not formalized

* **Properties (I)–(V).** They are informal previews of Theorems 3.3, 3.5, 3.8 and 3.11, which
  are formalized in `NumlibSurface.Papers.LiuRoostaMINRES.Section03`.
* **Remark 1.1.** It makes no mathematical claim; the library fixes $x_0 = 0$.
* **Remark 1.4, first and third bullets.** They refer to Properties (I), (IV) and (V), informal
  previews of Theorems 3.3, 3.8 and 3.11.
-/

open scoped RealInnerProductSpace

namespace LiuRoostaMINRES

variable {d : ℕ}

/-- **Definition 1.2** of [liu2022minres] (NPC direction). Let $A \in \mathbb{R}^{d \times d}$. A
vector $v \in \mathbb{R}^d$ is a **nonpositive curvature direction** of $A$ if $v \ne 0$ and
$$\langle v, Av\rangle \le 0.$$

The product $Av$ is `Matrix.toEuclideanLin A v`. The definition does not ask $A$ to be
symmetric. -/
def IsNPCDirection (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  v ≠ 0 ∧ ⟪v, Matrix.toEuclideanLin A v⟫ ≤ 0

/-- A vector $v$ is an NPC direction of $A$ (Definition 1.2 of [liu2022minres]) if and only if
$v \ne 0$ and $\langle v, Av\rangle \le 0$. -/
theorem isNPCDirection_iff {A : Matrix (Fin d) (Fin d) ℝ} {v : EuclideanSpace ℝ (Fin d)} :
    IsNPCDirection A v ↔ v ≠ 0 ∧ ⟪v, Matrix.toEuclideanLin A v⟫ ≤ 0 :=
  Iff.rfl

/-- **Definition 1.3** of [liu2022minres] (grade). Let $A \in \mathbb{R}^{d \times d}$ and
$b \in \mathbb{R}^d$ with $b \ne 0$, and let $g$ be the grade of $b$ with respect to $A$. Then
$g$ is a positive integer, and for every $n \in \mathbb{N}$,
$$\dim \mathcal{K}_k(A, b) = \min\{k, n\} \text{ for all } k \in \mathbb{N}
  \quad\Longleftrightarrow\quad n = g.$$
In particular $\dim \mathcal{K}_k(A, b) = k$ for $k \le g$ and $= g$ for $k > g$.

The source defines $g$ by this property. The library does not define the grade again: $g$ is the
backbone grade `Krylov.grade (Matrix.toEuclideanLin A) b`, the dimension of the full Krylov space,
and $\mathcal{K}_k(A, b)$ is `Krylov.subspace (Matrix.toEuclideanLin A) b k`. The proof
specializes `Krylov.finrank_subspace` and `Krylov.grade_pos_of_ne_zero`. -/
theorem definition_1_3 (A : Matrix (Fin d) (Fin d) ℝ) {b : EuclideanSpace ℝ (Fin d)}
    (hb : b ≠ 0) :
    0 < Krylov.grade (Matrix.toEuclideanLin A) b ∧
      ∀ n : ℕ, (∀ k : ℕ, Module.finrank ℝ (Krylov.subspace (Matrix.toEuclideanLin A) b k) =
        min k n) ↔ n = Krylov.grade (Matrix.toEuclideanLin A) b := by
  refine ⟨Krylov.grade_pos_of_ne_zero _ _ hb, fun n => ⟨fun h => ?_, fun h k => ?_⟩⟩
  · have h1 := h (max n (Krylov.grade (Matrix.toEuclideanLin A) b))
    rw [Krylov.finrank_subspace] at h1
    omega
  · rw [h, Krylov.finrank_subspace]

/-- **Remark 1.4** of [liu2022minres], the CG claim. Let $A \in \mathbb{R}^{d \times d}$ be
symmetric positive definite, let $b \in \mathbb{R}^d$ with $b \ne 0$, let $k \ge 1$, and let $x_k$
minimize
$$m(x) = \tfrac12\langle x, Ax\rangle - \langle b, x\rangle$$
over $\mathcal{K}_k(A, b)$. Then
$$\langle b, x_k\rangle \ge \tfrac12\langle x_k, Ax_k\rangle > 0.$$

$A \succ 0$ is `Matrix.PosDef A`, and $m$ is `energyFunctional (Matrix.toEuclideanLin A) b`. The
minimization is `IsMinOn` over `Krylov.subspace (Matrix.toEuclideanLin A) b k`; membership
$x_k \in \mathcal{K}_k(A, b)$ is not needed. The first inequality is $m(x_k) \le m(0) = 0$. For the
second, $x_k \ne 0$: otherwise $m(tb) \ge 0$ for all $t$, which fails for small $t > 0$. -/
theorem remark_1_4 {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {b : EuclideanSpace ℝ (Fin d)}
    (hb : b ≠ 0) {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsMinOn (energyFunctional (Matrix.toEuclideanLin A) b)
      (Krylov.subspace (Matrix.toEuclideanLin A) b k) x) :
    ⟪x, Matrix.toEuclideanLin A x⟫ / 2 ≤ ⟪b, x⟫ ∧ 0 < ⟪x, Matrix.toEuclideanLin A x⟫ / 2 := by
  set T := Matrix.toEuclideanLin A
  have hc := ((Matrix.posDef_iff_isSymmetricCoercive A).1 hA).isCoercive
  have hm : ∀ y ∈ Krylov.subspace T b k, ⟪T x, x⟫ / 2 - ⟪b, x⟫ ≤ ⟪T y, y⟫ / 2 - ⟪b, y⟫ :=
    fun y hy => by simpa [energyFunctional] using hx hy
  have h0 := hm 0 (Submodule.zero_mem _)
  simp only [map_zero, inner_zero_right, zero_div, sub_zero] at h0
  rw [real_inner_comm] at h0
  refine ⟨by linarith, half_pos ?_⟩
  rw [real_inner_comm]
  refine LinearMap.IsCoercive.inner_self_pos hc fun hx0 => ?_
  have hpos : 0 < ⟪T b, b⟫ := LinearMap.IsCoercive.inner_self_pos hc hb
  have hnb : 0 < ⟪b, b⟫ := real_inner_self_pos.2 hb
  set t := ⟪b, b⟫ / ⟪T b, b⟫
  have ht := hm (t • b) (Submodule.smul_mem _ _ (Krylov.self_mem_subspace _ _ hk))
  simp only [hx0, map_zero, inner_zero_right, zero_div, sub_zero, map_smul,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real] at ht
  have htT : t * ⟪T b, b⟫ = ⟪b, b⟫ := div_mul_cancel₀ _ hpos.ne'
  have htp : 0 < t := div_pos hnb hpos
  rw [htT] at ht
  nlinarith

end LiuRoostaMINRES
