/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Krylov.Iterate
import Numlib.Analysis.Matrix.OperatorNorm
import Numlib.LinearAlgebra.Matrix.Spectrum.Aeval
import Numlib.LinearAlgebra.Matrix.WeightedAdjoint

/-!
# The block-diagonal GMRES convergence bound

A block-diagonal similarity bounds the relative GMRES residual by the
spectral condition number of the similarity times the block minimax
polynomial value. The blocks may have different sizes.
-/

open scoped Matrix.Norms.L2Operator
open Matrix Polynomial

namespace Krylov

section Blocks

variable {𝕜 : Type*} [RCLike 𝕜]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Suppose $A=Y\operatorname{diag}(J_i)Y^{-1}$ with nonsingular $Y$. For a
nonzero initial residual $r_0$, the relative GMRES residual at step $n$
is bounded by the spectral condition number of $Y$ times the infimum of
$\max_i\|p(J_i)\|_2$ over $\deg p\le n$ and $p(0)=1$. -/
theorem IsMinResidualIterate.norm_residual_le_iInf_conj_blockDiagonal
    {J : ∀ i, Matrix (m i) (m i) 𝕜} {A Y : Matrix (Σ i, m i) (Σ i, m i) 𝕜}
    (hY : IsUnit Y) (hA : A = Y * blockDiagonal' J * Y⁻¹)
    {b x₀ x : EuclideanSpace 𝕜 (Σ i, m i)} {n : ℕ}
    (hr : b - toEuclideanLin A x₀ ≠ 0)
    (hx : IsMinResidualIterate (toEuclideanLin A) b x₀ n x) :
    ‖b - toEuclideanLin A x‖ / ‖b - toEuclideanLin A x₀‖ ≤
      ‖Y‖ * ‖Y⁻¹‖ *
        (⨅ p : {p : 𝕜[X] // p.degree ≤ n ∧ p.eval 0 = 1}, ⨆ i, ‖aeval (J i) p.1‖) := by
  have : Nonempty {p : 𝕜[X] // p.degree ≤ (n : WithBot ℕ) ∧ p.eval 0 = 1} :=
    ⟨⟨1, by simp, by simp⟩⟩
  rw [Real.mul_iInf_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine le_ciInf fun p => ?_
  let e := (similarityAlgEquiv Y hY).symm
  have hconj : A = e (blockDiagonal' J) := by
    rw [show e (blockDiagonal' J) = Y * blockDiagonal' J * Y⁻¹ from
      similarityAlgEquiv_symm_apply Y hY _]
    exact hA
  have hpol : aeval A p.1 = Y * blockDiagonal' (fun i => aeval (J i) p.1) * Y⁻¹ := by
    rw [hconj, aeval_algHom_apply e (blockDiagonal' J) p.1, aeval_blockDiagonal']
    exact similarityAlgEquiv_symm_apply Y hY _
  have hB : ‖aeval A p.1‖ ≤ ‖Y‖ * ‖Y⁻¹‖ * (⨆ i, ‖aeval (J i) p.1‖) := by
    rw [hpol, ← Matrix.l2_opNorm_blockDiagonal']
    calc
      _ ≤ ‖Y * blockDiagonal' (fun i => aeval (J i) p.1)‖ * ‖Y⁻¹‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Y‖ * ‖blockDiagonal' (fun i => aeval (J i) p.1)‖) * ‖Y⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = _ := by ac_rfl
  let r := b - toEuclideanLin A x₀
  have hres := hx.norm_residual_le_norm_aeval p.1 p.2.1 p.2.2
  rw [← Matrix.toEuclideanLin_aeval, Matrix.toEuclideanLin_apply] at hres
  have hh := Matrix.l2_opNorm_mulVec (aeval A p.1) r
  exact (div_le_iff₀ (norm_pos_iff.mpr hr)).2
    (hres.trans (hh.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))))

end Blocks

section Diagonal
variable {𝕜 : Type*} [RCLike 𝕜]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The minimum residual norm is attained by a normalized residual polynomial.
The degree is bounded by the number of Krylov steps. -/
theorem minResidual_residualPolynomial {A : Matrix ι ι 𝕜}
    {b x₀ x : EuclideanSpace 𝕜 ι} {k : ℕ}
    (hx : IsMinResidualIterate A.toEuclideanLin b x₀ k x) :
    let r₀ := b - A.toEuclideanLin x₀
    ∃ p : 𝕜[X], p.degree ≤ k ∧ p.eval 0 = 1 ∧
      b - A.toEuclideanLin x = aeval A.toEuclideanLin p r₀ ∧
      ∀ q : 𝕜[X], q.degree ≤ k → q.eval 0 = 1 →
        ‖aeval A.toEuclideanLin p r₀‖ ≤ ‖aeval A.toEuclideanLin q r₀‖ := by
  obtain ⟨p, hp, hp0, hres⟩ := exists_residual_poly hx.mem
  refine ⟨p, hp, hp0, hres, fun q hq hq0 => ?_⟩
  rw [← hres]
  exact hx.norm_residual_le_norm_aeval q hq hq0

/-- For a diagonalizable matrix with a nonzero starting residual, the relative
GMRES residual is bounded by the condition number of the eigenvector matrix
times the polynomial minimax value on the eigenvalues. -/
theorem minResidual_norm_le_of_diagonalizable {A X : Matrix ι ι 𝕜} {d : ι → 𝕜}
    (hX : IsUnit X) (hA : A = X * diagonal d * X⁻¹) {b x₀ x : EuclideanSpace 𝕜 ι} {k : ℕ}
    (hr : b - A.toEuclideanLin x₀ ≠ 0) (hx : IsMinResidualIterate A.toEuclideanLin b x₀ k x) :
    ‖b - A.toEuclideanLin x‖ / ‖b - A.toEuclideanLin x₀‖ ≤
      ‖X‖ * ‖X⁻¹‖ *
        (⨅ p : {p : 𝕜[X] // p.degree ≤ k ∧ p.eval 0 = 1}, ‖fun i => p.1.eval (d i)‖) := by
  have : Nonempty {p : 𝕜[X] // p.degree ≤ (k : WithBot ℕ) ∧ p.eval 0 = 1} :=
    ⟨⟨1, by simp, by simp⟩⟩
  rw [Real.mul_iInf_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine le_ciInf fun p => ?_
  let D := diagonal d
  let e := (similarityAlgEquiv X hX).symm
  have hconj : A = e D := hA.trans (similarityAlgEquiv_symm_apply X hX D).symm
  have hdiag : aeval D p.1 = diagonal (fun i => p.1.eval (d i)) := by
    change aeval (diagonal d) p.1 = _
    rw [← diagonalAlgHom_apply 𝕜, aeval_algHom_apply, aeval_pi_apply]
    simp [aeval_def]
  let Dp : Matrix ι ι 𝕜 := diagonal (fun i => p.1.eval (d i))
  have hpol : aeval A p.1 = X * Dp * X⁻¹ := by
    rw [hconj, aeval_algHom_apply e D p.1, hdiag]
    exact similarityAlgEquiv_symm_apply X hX Dp
  have hnorm : ‖aeval A p.1‖ ≤ ‖X‖ * ‖X⁻¹‖ * ‖fun i => p.1.eval (d i)‖ := by
    rw [hpol, ← l2_opNorm_diagonal (n := ι)]
    calc
      ‖X * Dp * X⁻¹‖ ≤ ‖X * Dp‖ * ‖X⁻¹‖ := l2_opNorm_mul (X * Dp) X⁻¹
      _ ≤ (‖X‖ * ‖Dp‖) * ‖X⁻¹‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul X Dp) (norm_nonneg X⁻¹)
      _ = ‖X‖ * ‖X⁻¹‖ * ‖Dp‖ := by ring
  let r : EuclideanSpace 𝕜 ι := b - A.toEuclideanLin x₀
  have hres := hx.norm_residual_le_norm_aeval p.1 p.2.1 p.2.2
  rw [← toEuclideanLin_aeval, toEuclideanLin_apply] at hres
  have hmul := l2_opNorm_mulVec (aeval A p.1) r
  exact (div_le_iff₀ (norm_pos_iff.mpr hr)).2
    (hres.trans (hmul.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg r))))

end Diagonal

end Krylov
