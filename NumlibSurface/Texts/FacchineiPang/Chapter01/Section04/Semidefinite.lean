/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.PosDef

/-!
# Complementarity of symmetric positive semidefinite matrices

Section 1.4.11 of [facchinei2003finite] uses the Frobenius product to formulate
complementarity on the cone of symmetric positive semidefinite matrices. Fejér's theorem
states that this cone is self-dual in the symmetric matrices. Orthogonality on the cone
also has two equivalent formulations as matrix equations.

## Main results

* `FacchineiPang.Chapter01.proposition_1_4_9` states Fejér`s theorem.
* `FacchineiPang.Chapter01.equation_1_4_60` gives the matrix equations for orthogonality.
* `FacchineiPang.Chapter01.equation_1_4_61` defines semidefinite complementarity.
-/

namespace FacchineiPang.Chapter01

open Matrix

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

/-- **Section 1.4.11** of [facchinei2003finite]. The **Frobenius product** of two real
matrices is the dot product of their vectorizations. -/
noncomputable def frobeniusProduct (A B : M) : ℝ :=
  A.vec ⬝ᵥ B.vec

/-- The Frobenius product equals $\operatorname{tr}(AB^\mathsf{T})$. -/
theorem frobeniusProduct_eq_trace_transpose (A B : M) :
    frobeniusProduct A B = trace (A * Bᵀ) := by
  rw [frobeniusProduct, dotProduct_comm, vec_dotProduct_vec, trace_mul_comm]

/-- **Proposition 1.4.9** of [facchinei2003finite] (Fejér's theorem). A symmetric real matrix
$A$ is positive semidefinite if and only if its Frobenius product with every positive
semidefinite real matrix is nonnegative. -/
theorem proposition_1_4_9 (A : M) (hA : A.IsSymm) :
    (∀ B : M, B.PosSemidef → 0 ≤ frobeniusProduct A B) ↔ A.PosSemidef := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  simpa only [frobeniusProduct, vec_dotProduct_vec, hA.eq] using
    hAh.posSemidef_iff_trace_mul_nonneg.symm

/-- **Proposition 1.4.9**, Equation (1.4.60) of [facchinei2003finite]. For symmetric positive
semidefinite real matrices $A,B$, the conditions $A\bullet B=0$, $AB=0$, and $AB+BA=0$ are
equivalent. -/
theorem equation_1_4_60 (A B : M) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (frobeniusProduct A B = 0 ↔ A * B = 0) ∧
      (A * B = 0 ↔ A * B + B * A = 0) := by
  rw [frobeniusProduct_eq_trace_transpose, hB.isHermitian.isSymm.eq]
  exact ⟨hA.trace_mul_eq_zero_iff hB, hA.mul_eq_zero_iff_mul_add_mul_eq_zero hB⟩

/-- **Equation (1.4.61)** of [facchinei2003finite]. A solution of **semidefinite complementarity**
for $F$ is a positive semidefinite matrix $A$ with positive semidefinite image $F(A)$ and
$A\bullet F(A)=0$. -/
def equation_1_4_61 (F : M → M) (A : M) : Prop :=
  A.PosSemidef ∧ (F A).PosSemidef ∧ frobeniusProduct A (F A) = 0

/-- **Section 1.4.11** of [facchinei2003finite]. The orthogonality condition in semidefinite
complementarity can be written as $AF(A)=0$. -/
theorem semidefiniteComplementarity_iff_mul_eq_zero (F : M → M) (A : M) :
    equation_1_4_61 F A ↔ A.PosSemidef ∧ (F A).PosSemidef ∧ A * F A = 0 := by
  exact and_congr_right fun hA ↦
    and_congr_right fun hF ↦ (equation_1_4_60 A (F A) hA hF).1

end FacchineiPang.Chapter01
