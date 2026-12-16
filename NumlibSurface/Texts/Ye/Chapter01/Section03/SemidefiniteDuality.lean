/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Numlib.Analysis.Convex.Cone.StrictInterior
import Numlib.Analysis.Matrix.PositiveCone
import NumlibSurface.Texts.Ye.Chapter01.Section03

/-!
# Ye, Section 1.3.8: Strict feasibility for semidefinite programming

Test the right hand side of the primal equations against the nonzero negative
semidefinite combinations of the constraint matrices. Strict negativity of
these pairings characterizes strict primal feasibility under the source's
independence assumption.
This is §1.3.8 of [ye1997interior].
-/

open Matrix Set
open scoped RealInnerProductSpace

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem trace_constraint_combination (P : SemidefiniteProgram m n)
    (y : m → ℝ) (X : Matrix n n ℝ) :
    trace ((∑ i, y i • P.A i) * X) = ∑ i, y i * trace (P.A i * X) := by
  simp only [Matrix.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul]

omit [Fintype m] in
private theorem trace_constraint_eq_matrixInner (P : SemidefiniteProgram m n)
    (i : m) (X : Matrix n n ℝ) :
    trace (P.A i * X) = matrixInner (P.A i) X := by
  rw [matrixInner, (P.symm_A i).eq]

private theorem strict_inequality_of_primalInterior {P : SemidefiniteProgram m n}
    {X : Matrix n n ℝ} (hX : X ∈ P.primalInterior) (y : m → ℝ)
    (hy : (-(∑ i, y i • P.A i)).PosSemidef) (hy₀ : (∑ i, y i • P.A i) ≠ 0) :
    P.b ⬝ᵥ y < 0 := by
  rcases hX with ⟨hpos, heq⟩
  have hsum : trace ((∑ i, y i • P.A i) * X) = P.b ⬝ᵥ y := by
    simp only [trace_constraint_combination, trace_constraint_eq_matrixInner, heq, dotProduct,
      mul_comm]
  have ht := hy.trace_mul_pos_of_posDef (neg_ne_zero.mpr hy₀) hpos
  rw [Matrix.neg_mul, trace_neg, hsum] at ht
  exact neg_pos.mp ht

private def traceConstraints (P : SemidefiniteProgram m n) :
    Matrix n n ℝ →ₗ[ℝ] EuclideanSpace ℝ m :=
  (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun i ↦ (traceLinearMap n ℝ ℝ).comp (mulLeftLinearMap n ℝ (P.A i)))

omit [Fintype m] in
private theorem traceConstraints_apply (P : SemidefiniteProgram m n) (X : Matrix n n ℝ) (i : m) :
    traceConstraints P X i = trace (P.A i * X) :=
  rfl

private theorem inner_traceConstraints (P : SemidefiniteProgram m n)
    (X : Matrix n n ℝ) (v : EuclideanSpace ℝ m) :
    ⟪traceConstraints P X, v⟫ = trace ((∑ i, v i • P.A i) * X) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, trace_constraint_combination,
    dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (v i * ·) (traceConstraints_apply P X i)

/-- **Theorem 1.17** of [ye1997interior]. Under independence of the constraint
matrices, a positive definite primal solution exists exactly when every nonzero
negative semidefinite constraint combination has strictly negative value on the
right hand side. -/
theorem sdp_farkas_theorem_1_17 (P : SemidefiniteProgram m n)
    (hA : ∀ y : m → ℝ, (∑ i, y i • P.A i) = 0 → y = 0) :
    P.primalInterior.Nonempty ↔
      ∀ y : m → ℝ, (-(∑ i, y i • P.A i)).PosSemidef →
        (∑ i, y i • P.A i) ≠ 0 → P.b ⬝ᵥ y < 0 := by
  constructor
  · rintro ⟨X, hX⟩ y hy hy₀
    exact strict_inequality_of_primalInterior hX y hy hy₀
  intro hstrict
  classical
  let T := traceConstraints P
  let b : EuclideanSpace ℝ m := WithLp.toLp 2 P.b
  let C := (posSemidefCone n).map T
  have hb : b ∈ interior (C : Set (EuclideanSpace ℝ m)) := by
    apply C.mem_interior_of_forall_inner_neg
    intro v hv hneg
    let B : Matrix n n ℝ := ∑ i, v i • P.A i
    have hBsym : B.IsSymm := by
      change Bᵀ = B
      simp only [B, transpose_sum, transpose_smul, (P.symm_A _).eq]
    have hBherm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hBsym
    have hB : (-B).PosSemidef := by
      apply hBherm.neg.posSemidef_iff_trace_mul_nonneg.mpr
      intro S hS
      have hTS : T S ∈ C := PointedCone.mem_map.mpr ⟨S, hS, rfl⟩
      have h := hneg (T S) hTS
      change ⟪traceConstraints P S, v⟫ ≤ 0 at h
      rw [inner_traceConstraints] at h
      rw [Matrix.neg_mul, trace_neg]
      exact neg_nonneg.mpr h
    have hB₀ : B ≠ 0 := by
      intro he
      apply hv
      apply WithLp.ofLp_injective 2
      exact hA (WithLp.ofLp v) he
    have h := hstrict (WithLp.ofLp v) hB hB₀
    simpa only [b, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial,
      dotProduct_comm] using h
  have hconv : Convex ℝ (C : Set (EuclideanSpace ℝ m)) :=
    (C : ConvexCone ℝ (EuclideanSpace ℝ m)).convex
  obtain ⟨t, ht, hmem⟩ := (Convex.mem_interior_iff_absorbs hconv).mp hb (-T 1)
  obtain ⟨W, hW, heW⟩ := PointedCone.mem_map.mp hmem
  have hX : T (t • 1 + W) = b := by
    rw [map_add, map_smul, heW, smul_neg]
    abel
  refine ⟨t • 1 + W, (PosDef.one.smul ht).add_posSemidef hW, fun i ↦ ?_⟩
  rw [← trace_constraint_eq_matrixInner, ← traceConstraints_apply P]
  exact congrArg (fun z : EuclideanSpace ℝ m ↦ z i) hX

end Ye
