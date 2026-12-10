/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.VectorField.Gradient
import Numlib.Analysis.InnerProductSpace.Monotonicity
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Counterexamples to field uniqueness and the cocoercive residual bound

In Proposition 2.3.14 of [facchinei2003finite], a cocoercivity constant can exceed one. On the
whole space the natural residual equals the defining field, so multiplication of its norm by
the inverse of such a constant can make the proposed right-hand side too small.
-/

namespace FacchineiPang.Chapter02

open Set

/-- **Proposition 2.3.14** of [facchinei2003finite] fails for $F(x)=x/2$ on $\mathbb R$.
The cocoercivity inequality holds with $c=2$. The unique solution is zero, and at $x=1$
the two sides of the proposed inequality are $1/2$ and $1/4$. -/
theorem proposition_2_3_14_counterexample :
    let F (x : ℝ) := x / 2
    IsCocoerciveOnWith F univ 2 ∧
      {x | IsVariationalInequalitySolution F 0 0 univ x} = {0} ∧
      ¬ ‖F 1 - F 0‖ ≤ (2 : ℝ)⁻¹ * ‖variationalInequalityNaturalMap univ F 1‖ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x _ y _
    change 2 * ‖x / 2 - y / 2‖ ^ 2 ≤ inner ℝ (x / 2 - y / 2) (x - y)
    rw [show x / 2 - y / 2 = (1 / 2 : ℝ) • (x - y) by
      change x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y)
      ring,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul]
    norm_num [mul_pow]
    ring_nf
    exact le_rfl
  · ext x
    simp only [mem_ofPred_eq, isVariationalInequalitySolution_zero_zero_univ_iff,
      mem_singleton_iff, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
  · rw [variationalInequalityNaturalMap, bestApprox_eq_self_of_mem (convex_univ (𝕜 := ℝ))
      (mem_univ _)]
    norm_num [Real.norm_eq_abs]

/-- **Corollary 2.3.7** of [facchinei2003finite] requires an additional hypothesis on
monotonicity. Coordinate swap on the horizontal axis is monotone on the axis and has a
symmetric Jacobian. Every point of the axis solves the variational inequality, and the
field values on the axis vary. -/
theorem corollary_2_3_7_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (K : Set E) (F : E → E), IsClosed K ∧ Convex ℝ K ∧ ContDiff ℝ 1 F ∧
      (∀ x ∈ K, (fderiv ℝ F x : E →ₗ[ℝ] E).IsSymmetric) ∧ IsMonotoneOperatorOn F K ∧
      ¬ (F '' {x | IsVariationalInequalitySolution F 0 0 K x}).Subsingleton := by
  let E := EuclideanSpace ℝ (Fin 2)
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let F : E →L[ℝ] E := A.toEuclideanLin.toContinuousLinearMap
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj 1
  let K : Set E := (L.ker : Set E)
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hf (x : E) : F x 0 = x 1 ∧ F x 1 = x 0 := by
    change (A.toEuclideanLin x) 0 = x 1 ∧ (A.toEuclideanLin x) 1 = x 0
    simp [A, Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two]
  have hcoord {x : E} (hx : x ∈ K) : x 1 = 0 := hx
  have hpair {x y : E} (hx : x ∈ K) (hy : y ∈ K) : inner ℝ (F x) (y - x) = 0 := by
    rw [EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_two]
    simp only [(hf x).1, hcoord hx, zero_mul, zero_add]
    change F x 1 * (y 1 - x 1) = 0
    rw [hcoord hy, hcoord hx, sub_self, mul_zero]
  have hsolve {x : E} (hx : x ∈ K) : IsVariationalInequalitySolution (F : E → E) 0 0 K x :=
    isVariationalInequalitySolution_zero_zero_iff.2
      ⟨hx, fun y hy => le_of_eq (hpair hx hy).symm⟩
  refine ⟨K, F, L.isClosed_ker, L.ker.convex, F.contDiff, ?_, ?_, ?_⟩
  · intro x _
    rw [F.fderiv]
    exact hsym.isSymmetric_toEuclideanLin
  · apply isMonotoneOperatorOn_iff.2
    intro x hx y hy
    have hxx := hpair hx hy
    rw [show y - x = -(x - y) by abel, inner_neg_right, neg_eq_zero] at hxx
    rw [inner_sub_left, hxx, hpair hy hx, sub_zero]
  · intro huniq
    let e : E := EuclideanSpace.single 0 1
    have he : e ∈ K := by change e 1 = 0; simp [e]
    have h₀ : (0 : E) ∈ K := L.ker.zero_mem
    have hEq := huniq ⟨e, hsolve he, rfl⟩ ⟨0, hsolve h₀, rfl⟩
    have h1 := congrArg (fun z : E => z 1) hEq
    rw [(hf e).2, (hf 0).2] at h1
    simp [e] at h1


end FacchineiPang.Chapter02
