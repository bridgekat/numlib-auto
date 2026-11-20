/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.InversePolynomial
import NumlibSurface.ElmanSilvesterWathen.Chapter02.Section01

/-!
# Exact Poisson Krylov correction

The inverse polynomial gives the exact residual correction in §2.1 of
[elman2014finite].
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix Polynomial

variable {n : ℕ}

local notation "Vec" => EuclideanSpace ℝ (Fin n)

/-- **Equations (2.1)–(2.2)** of [elman2014finite]. Cayley–Hamilton expresses
the exact residual correction as a polynomial of degree less than the matrix size. -/
theorem poissonKrylov_exactCorrection {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) {u f : Vec} (hu : toEuclideanLin A u = f) (u₀ : Vec) :
    ∃ q : ℝ[X], q.degree < n ∧ aeval (toEuclideanLin A) q (f - toEuclideanLin A u₀) = u - u₀ := by
  let q := C (-(A.charpoly.coeff 0)⁻¹) * A.charpoly.divX
  have hdeg : q.degree < Fintype.card (Fin n) := degree_charpolyDivX_inv_lt A hA
  refine ⟨q, by simpa only [Fintype.card_fin] using hdeg, ?_⟩
  have hq : aeval A q = A⁻¹ := aeval_charpolyDivX_inv A hA
  rw [← toEuclideanLin_aeval, hq, ← hu, ← map_sub,
    ← toEuclideanLin_mul_apply, nonsing_inv_mul A hA, toEuclideanLin_one_apply]

/-- **Equation (2.3)** of [elman2014finite]. The exact correction belongs to
the Krylov space of the initial residual at the matrix size. -/
theorem poissonKrylov_sub_mem_at_dimension {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) {u f : Vec} (hu : toEuclideanLin A u = f) (u₀ : Vec) :
    u - u₀ ∈ poissonKrylovSubspace A (f - toEuclideanLin A u₀) n :=
  (poissonKrylov_polynomial A _ _ n).mpr (poissonKrylov_exactCorrection hA hu u₀)

end ElmanSilvesterWathen.Chapter02
