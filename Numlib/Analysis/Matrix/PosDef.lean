/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order

/-!
# Trace duality of positive semidefinite matrices

The trace pairing is nonnegative on pairs of positive semidefinite matrices. On Hermitian
matrices, testing against all positive semidefinite matrices characterizes positive
semidefiniteness. Two positive semidefinite matrices are trace-orthogonal exactly when
their product is zero and exactly when their symmetrized product is zero.

## Main results

* `Matrix.IsHermitian.posSemidef_iff_trace_mul_nonneg` gives self-duality under the trace pairing.
* `Matrix.PosSemidef.trace_mul_eq_zero_iff` and
  `Matrix.PosSemidef.mul_eq_zero_iff_mul_add_mul_eq_zero` characterize trace orthogonality.

## Implementation notes

* A positive semidefinite matrix admits a Gram factorization. Cyclicity of the trace identifies
  the product trace of two Gram matrices with the trace of a single Gram matrix.
-/

namespace Matrix

open scoped ComplexOrder MatrixOrder

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {A B : Matrix n n 𝕜}

private theorem trace_mul_gram_right (A Y : Matrix n n 𝕜) :
    trace (A * (Yᴴ * Y)) = trace (Y * A * Yᴴ) := by
  rw [← Matrix.mul_assoc, trace_mul_cycle]

/-- The trace of the product of two positive semidefinite matrices over $\mathbb R$ or
$\mathbb C$ is nonnegative. In the complex case the trace is real. -/
theorem PosSemidef.trace_mul_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ trace (A * B) := by
  classical
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hY, star_eq_conjTranspose, trace_mul_gram_right]
  exact (hA.mul_mul_conjTranspose_same Y).trace_nonneg

/-- A Hermitian matrix over $\mathbb R$ or $\mathbb C$ is positive semidefinite if and only if
its trace pairing $\operatorname{tr}(AB)$ with every positive semidefinite matrix $B$ is
nonnegative. Testing the pairing at $B=xx^*$ recovers the quadratic form of $A$. -/
theorem IsHermitian.posSemidef_iff_trace_mul_nonneg (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ B : Matrix n n 𝕜, B.PosSemidef → 0 ≤ trace (A * B) := by
  refine ⟨fun h B hB ↦ h.trace_mul_nonneg hB, fun h ↦ .of_dotProduct_mulVec_nonneg hA ?_⟩
  intro x
  have hx := h (vecMulVec x (star x)) (posSemidef_vecMulVec_self_star x)
  rwa [mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hx

/-- If $A$ and $B$ are positive semidefinite matrices over $\mathbb R$ or $\mathbb C$, then
$\operatorname{tr}(AB)=0$ if and only if $AB=0$. -/
theorem PosSemidef.trace_mul_eq_zero_iff (hA : A.PosSemidef) (hB : B.PosSemidef) :
    trace (A * B) = 0 ↔ A * B = 0 := by
  refine ⟨fun ht ↦ ?_, fun h ↦ by rw [h, trace_zero]⟩
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  simp only [star_eq_conjTranspose] at hX hY
  have hGram : trace (A * B) = trace ((X * Yᴴ)ᴴ * (X * Yᴴ)) := by
    rw [hX, hY, trace_mul_gram_right]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hXY := trace_conjTranspose_mul_self_eq_zero_iff.mp (hGram.symm.trans ht)
  calc
    A * B = Xᴴ * (X * Yᴴ) * Y := by
      rw [hX, hY]
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hXY, Matrix.mul_zero, Matrix.zero_mul]

/-- If $A$ and $B$ are positive semidefinite matrices over $\mathbb R$ or $\mathbb C$, then
$AB=0$ if and only if $AB+BA=0$. -/
theorem PosSemidef.mul_eq_zero_iff_mul_add_mul_eq_zero (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A * B = 0 ↔ A * B + B * A = 0 := by
  constructor
  · intro h
    have hBA : B * A = 0 := by
      simpa only [conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq, conjTranspose_zero]
        using congrArg (fun C : Matrix n n 𝕜 ↦ Cᴴ) h
    rw [h, hBA, add_zero]
  · intro h
    apply (hA.trace_mul_eq_zero_iff hB).mp
    have ht := congrArg trace h
    rwa [trace_add, trace_zero, trace_mul_comm B A, add_self_eq_zero] at ht

end Matrix
