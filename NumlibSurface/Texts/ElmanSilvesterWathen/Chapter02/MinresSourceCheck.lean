/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter02.Section04

/-!
# Elman, Silvester and Wathen, Chapter 2: The spectral interval estimate for the MINRES driver

This module accompanies Chapter 2 of [elman2014finite]. The actual driver satisfies the minimax
interval bound in the undivided form, with the absolute value of its residual parameter equal to the
true residual norm.
-/

namespace ElmanSilvesterWathen.Chapter02

open Matrix

/-- **Algorithm 2.4 and Equation (2.41)** of [elman2014finite]. The actual
driver satisfies the minimax interval bound in the undivided form, with the
absolute value of its residual parameter equal to the true residual norm. -/
theorem algorithm_2_4_intervalBound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : (Matrix.toEuclideanLin A).IsSymmetric) {a b : ℝ}
    (hspec : ∀ t : ℝ, Module.End.HasEigenvalue (Matrix.toEuclideanLin A) t → t ∈ Set.Icc a b)
    (f x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let S := algorithm_2_4 A f x₀ k
    ‖f - Matrix.toEuclideanLin A S.x‖ = |S.eta| ∧
      |S.eta| ≤ ‖f - Matrix.toEuclideanLin A x₀‖ *
        (⨅ p : poissonIterationPolynomials k, sSup ((fun t => |p.1.eval t|) '' Set.Icc a b)) := by
  obtain ⟨hmin, hres⟩ := algorithm_2_4_isMinResidual A f x₀ hA k
  exact ⟨hres, hres ▸ minres_poisson_intervalBound_undivided hA hspec hmin⟩

end ElmanSilvesterWathen.Chapter02
