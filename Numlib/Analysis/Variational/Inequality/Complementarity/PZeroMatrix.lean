/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Product.PFunctions
import Numlib.LinearAlgebra.Matrix.PrincipalMinors

/-!
# P₀ matrices as linear P₀ fields
-/

open Set

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar-block P₀ function property for a linear map is equivalent to
nonnegativity of all principal minors of its matrix. -/
theorem hasNonnegPrincipalMinors_iff_isPZeroOn (M : Matrix ι ι ℝ) :
    M.HasNonnegPrincipalMinors ↔ ProductVI.IsPZeroOn M.toEuclideanLin univ := by
  rw [hasNonnegPrincipalMinors_iff_mulVec_sign]
  constructor
  · intro h x _ y _ hxy
    have hv : (x - y).ofLp ≠ 0 := by
      intro he
      exact hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 he))
    obtain ⟨i, hi, hp⟩ := h (x - y).ofLp hv
    have hp' : 0 ≤ inner ℝ (M.toEuclideanLin (x - y) i) ((x - y) i) := hp
    refine ⟨i, sub_ne_zero.mp hi, ?_⟩
    simpa only [ProductVI.blockPairing, map_sub, PiLp.sub_apply] using hp'
  · intro h x hx
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hy : y ≠ 0 := fun he => hx (congrArg WithLp.ofLp he)
    obtain ⟨i, hi, hp⟩ := h (mem_univ y) (mem_univ 0) hy
    refine ⟨i, hi, ?_⟩
    simp only [ProductVI.blockPairing, map_zero, PiLp.zero_apply, sub_zero, Real.inner_apply] at hp
    change 0 ≤ (M *ᵥ x) i * x i at hp
    rwa [mul_comm] at hp

end Matrix
