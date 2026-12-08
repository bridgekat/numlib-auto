import Mathlib.Analysis.Matrix.Spectrum
import Numlib.Analysis.SpecialFunctions.Log.Bounds

/-!
# Logarithmic determinant near the identity

For a real symmetric matrix with spectral norm smaller than one, the logarithm of the
determinant of its sum with the identity is well defined and bounded by the trace with
a quadratic Frobenius norm remainder.
-/

open Unitary

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of $I+A$ for real symmetric $A$ is $\prod_i (1+\lambda_i(A))$. -/
theorem IsHermitian.det_one_add_eq_prod_one_add_eigenvalues
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (1 + A).det = ∏ i, (1 + hA.eigenvalues i) := by
  let e := conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  have hdiag : A = e (diagonal hA.eigenvalues) := by
    simpa only [e, RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  have hadd : 1 + A = e (diagonal (fun i => 1 + hA.eigenvalues i)) := by
    rw [← diagonal_one, ← diagonal_add, map_add, diagonal_one, map_one]
    exact congrArg (1 + ·) hdiag
  rw [hadd, conjStarAlgAut_apply, det_mul, det_mul, ← mul_rotate, ← det_mul]
  simp only [Unitary.coe_star_mul_self, det_one, one_mul, det_diagonal]

/-- Let $A$ be real symmetric with eigenvalues $\lambda_i$, and suppose the spectral
norm $r=\max_i|\lambda_i|$ is strictly less than one. Then
$$\operatorname{tr}(A) - \frac{\sum_i\lambda_i^2}{2(1-r)}
    \le \log\det(I+A) \le \operatorname{tr}(A).$$
The spectral norm is represented by the sup norm of the eigenvalue vector. -/
theorem log_det_one_add_bounds {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hr : ‖hA.eigenvalues‖ < 1) :
    A.trace - (∑ i, hA.eigenvalues i ^ 2) / (2 * (1 - ‖hA.eigenvalues‖)) ≤
      Real.log (1 + A).det ∧ Real.log (1 + A).det ≤ A.trace := by
  have hpos (i : ι) : 0 < 1 + hA.eigenvalues i := by
    have hi := norm_le_pi_norm hA.eigenvalues i
    rw [Real.norm_eq_abs] at hi
    linarith [(abs_le.mp hi).1]
  rw [hA.trace_eq_sum_eigenvalues, hA.det_one_add_eq_prod_one_add_eigenvalues,
    Real.log_prod (fun i _ => (hpos i).ne')]
  exact Real.sum_log_one_add_bounds hA.eigenvalues hr

end Matrix
