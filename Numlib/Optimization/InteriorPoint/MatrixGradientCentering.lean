import Numlib.Optimization.InteriorPoint.GradientCentering
import Numlib.Analysis.Matrix.OperatorNorm
import Mathlib.Analysis.Matrix.PosDef

/-!
# Centering symmetric matrices from a small potential gradient

Diagonalization transfers the positive-product estimate to the eigenvalues of a scaled
symmetric matrix. The Frobenius norm is unchanged by unitary conjugation.
-/

open Matrix Unitary
open scoped Matrix Matrix.Norms.Frobenius

namespace InteriorPoint

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem frobenius_norm_conjugate_diagonal (U : unitary (Matrix n n ℝ)) (v : n → ℝ) :
    ‖conjStarAlgAut ℝ _ U (diagonal v)‖ = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by
  rw [conjStarAlgAut_apply, Matrix.frobenius_norm_unitary_mul_mul_unitary U.property _
    (Unitary.star_mem U.property), Matrix.frobenius_norm_diagonal]

/-- Let $W$ be a real symmetric $n\times n$ matrix with $n>0$ and mean eigenvalue
$\mu=\operatorname{tr}(W)/n$. If $\mu_0>0$ and the Frobenius norm of the scaled gradient
$(n+\sqrt n)W/(n\mu_0)-I$ is below both $\eta\sqrt{n/(n+\eta^2)}$ and $1-\eta$, then
$W$ is positive definite, $\|W-\mu I\|_F<\eta\mu$, and
$\mu<(1-\eta/(2\sqrt n))\mu_0$. -/
theorem centered_matrix_of_small_scaledGradient [Nonempty n]
    {W : Matrix n n ℝ} (hW : W.IsHermitian) {μ₀ η : ℝ} (hμ₀ : 0 < μ₀)
    (hsmall : ‖(((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) /
      ((Fintype.card n : ℝ) * μ₀)) • W - 1‖ <
        min (η * Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card n + η ^ 2))) (1 - η)) :
    let μ := W.trace / (Fintype.card n : ℝ)
    W.PosDef ∧ ‖W - μ • 1‖ < η * μ ∧
      μ < (1 - η / (2 * Real.sqrt (Fintype.card n : ℝ))) * μ₀ := by
  let v := hW.eigenvalues
  let U := hW.eigenvectorUnitary
  let e := conjStarAlgAut ℝ _ U
  have hdiag : W = e (diagonal v) := by
    simpa only [e, U, v, RCLike.ofReal_real_eq_id, Function.id_comp] using hW.spectral_theorem
  have htrace : W.trace = ∑ i, v i := hW.trace_eq_sum_eigenvalues
  have hshift (a b : ℝ) :
      ‖a • W - b • 1‖ = ‖(WithLp.toLp 2 (fun i => a * v i - b) : EuclideanSpace ℝ n)‖ := by
    have hdiag' : diagonal (fun i => a * v i - b) = a • diagonal v - b • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.sub_apply, Matrix.smul_apply, hij]
    rw [← frobenius_norm_conjugate_diagonal U (fun i => a * v i - b), hdiag',
      map_sub, map_smul, map_smul, map_one, ← hdiag]
  have h₁ := hshift (((Fintype.card n : ℝ) + Real.sqrt (Fintype.card n : ℝ)) /
      ((Fintype.card n : ℝ) * μ₀)) 1
  rw [one_smul] at h₁
  have hᵥ : ‖(WithLp.toLp 2 (fun i =>
      ((Fintype.card n + Real.sqrt (Fintype.card n : ℝ)) /
        ((Fintype.card n : ℝ) * μ₀)) * v i - 1) : EuclideanSpace ℝ n)‖ < _ := h₁ ▸ hsmall
  have h := centered_of_small_scaledGradient v hμ₀ (by
    simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using hᵥ)
  have hcenter := hshift 1 (W.trace / (Fintype.card n : ℝ))
  rw [one_smul] at hcenter
  dsimp only
  rw [hcenter, htrace]
  simp only [one_mul]
  refine ⟨hW.posDef_iff_eigenvalues_pos.mpr h.1, ?_, h.2.2⟩
  simpa only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h.2.1

end InteriorPoint
