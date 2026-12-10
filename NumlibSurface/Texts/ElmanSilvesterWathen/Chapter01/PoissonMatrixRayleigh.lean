/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06

/-!
# Elman, Silvester and Wathen, Chapter 1: Rayleigh bounds for the Poisson spectral condition number

This module accompanies Chapter 1 of [elman2014finite]. Positive definite Rayleigh bounds control
the spectral condition number.
-/

namespace ElmanSilvesterWathen.Chapter01

open Matrix
open scoped Matrix

/-- Positive definite Rayleigh bounds control the spectral condition number. -/
theorem poissonMatrixConditionNumber_le_of_rayleigh {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] {A : Matrix N N ℝ} (hA : A.PosDef) {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u)
    (h : ∀ a : N → ℝ, l * (a ⬝ᵥ a) ≤ a ⬝ᵥ (A *ᵥ a) ∧ a ⬝ᵥ (A *ᵥ a) ≤ u * (a ⬝ᵥ a)) :
    poissonMatrixConditionNumber A ≤ u / l := by
  have he (i : N) : l ≤ hA.1.eigenvalues i ∧ hA.1.eigenvalues i ≤ u := by
    let a := (hA.1.eigenvectorBasis i).ofLp
    have ha : A *ᵥ a = hA.1.eigenvalues i • a := hA.1.mulVec_eigenvectorBasis i
    have hn : a ⬝ᵥ a = 1 := by
      have hn := hA.1.eigenvectorBasis.inner_eq_ite i i
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ite_eq_left trivial, a]
        using hn
    simpa only [ha, dotProduct_smul, smul_eq_mul, hn, mul_one] using h a
  rw [poissonMatrixConditionNumber_eq_eigenvalues hA]
  have hlo : l ≤ ⨅ i, hA.1.eigenvalues i := le_ciInf fun i => (he i).1
  exact (div_le_div_of_nonneg_right (ciSup_le fun i => (he i).2) (hl.trans_le hlo).le).trans
    (div_le_div_of_nonneg_left hu hl hlo)

end ElmanSilvesterWathen.Chapter01
