import Numlib.Analysis.Matrix.Function.LogDet
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Logarithmic determinant under a scaled perturbation

A spectral bound on the symmetric perturbation in square-root coordinates preserves
positive definiteness and gives a quadratic lower bound on the log-determinant increment.
-/

open Unitary
open scoped Matrix MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian matrix with spectral norm strictly below one gives a positive
definite perturbation of the identity. -/
theorem IsHermitian.posDef_one_add_of_norm_eigenvalues_lt_one
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hr : ‖hA.eigenvalues‖ < 1) :
    (1 + A).PosDef := by
  let e := conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  have hdiag : A = e (diagonal hA.eigenvalues) := by
    simpa only [e, RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  have hadd : 1 + A = e (diagonal (fun i => 1 + hA.eigenvalues i)) := by
    rw [← diagonal_one, ← diagonal_add, map_add, diagonal_one, map_one]
    exact congrArg (1 + ·) hdiag
  rw [hadd, conjStarAlgAut_apply, Matrix.IsUnit.posDef_star_right_conjugate_iff isUnit_coe]
  apply posDef_diagonal_iff.mpr
  intro i
  have hi := norm_le_pi_norm hA.eigenvalues i
  rw [Real.norm_eq_abs] at hi
  linarith [(abs_le.mp hi).1]

/-- The scaled perturbation $(R^{-1})(X-X_0)(R^{-1})$ of symmetric matrices
is symmetric when $R$ is symmetric. -/
theorem IsHermitian.scaledPerturbation {R X X₀ : Matrix n n ℝ}
    (hR : R.IsHermitian) (hX : X.IsHermitian) (hX₀ : X₀.IsHermitian) :
    (R⁻¹ * (X - X₀) * R⁻¹).IsHermitian := by
  change (R⁻¹ * (X - X₀) * R⁻¹)ᴴ = R⁻¹ * (X - X₀) * R⁻¹
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_sub,
    hX.eq, hX₀.eq, hR.inv.eq, Matrix.mul_assoc]

/-- Let $X_0$ be positive definite, $X$ symmetric, and $R$ a symmetric square
root of $X_0$. If $D=R^{-1}(X-X_0)R^{-1}$ has spectral norm $r<1$, then $X$
is positive definite and
$$\log\det X-\log\det X_0\geq
  \operatorname{tr}(X_0^{-1}(X-X_0))-\frac{\sum_i\lambda_i(D)^2}{2(1-r)}.$$ -/
theorem log_det_scaledPerturbation_lower {R X X₀ : Matrix n n ℝ}
    (hX₀ : X₀.PosDef) (hR : R.IsHermitian) (hR₂ : R * R = X₀) (hX : X.IsHermitian)
    (hr : ‖(hR.scaledPerturbation hX hX₀.isHermitian).eigenvalues‖ < 1) :
    X.PosDef ∧
      (X₀⁻¹ * (X - X₀)).trace -
        (∑ i, (hR.scaledPerturbation hX hX₀.isHermitian).eigenvalues i ^ 2) /
          (2 * (1 - ‖(hR.scaledPerturbation hX hX₀.isHermitian).eigenvalues‖)) ≤
      Real.log X.det - Real.log X₀.det := by
  let E := R⁻¹ * (X - X₀) * R⁻¹
  have hE : E.IsHermitian := hR.scaledPerturbation hX hX₀.isHermitian
  have hRunit : IsUnit R := isUnit_of_mul_isUnit_left (hR₂.symm ▸ hX₀.isUnit)
  have hRₗ : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hRunit)
  have hRᵣ : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hRunit)
  have hprod : R * (1 + E) * R = X := by
    calc
      R * (1 + E) * R = X₀ + R * E * R := by rw [Matrix.mul_add, Matrix.add_mul, mul_one, hR₂]
      _ = X₀ + (X - X₀) := by
        have hcancel : R * (R⁻¹ * (X - X₀) * R⁻¹) * R = X - X₀ := by
          rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R R⁻¹, hRₗ, Matrix.one_mul,
            Matrix.mul_assoc, hRᵣ, Matrix.mul_one]
        rw [hcancel]
      _ = X := by abel
  have hpos : (1 + E).PosDef := hE.posDef_one_add_of_norm_eigenvalues_lt_one hr
  have hposX : X.PosDef := by
    rw [← hprod]
    have hh := (Matrix.IsUnit.posDef_star_right_conjugate_iff hRunit).mpr hpos
    rwa [star_eq_conjTranspose, hR.eq] at hh
  have hdet : X.det = (1 + E).det * X₀.det := by
    rw [← hprod, det_mul, det_mul, ← hR₂, det_mul]
    ring
  have htrace : E.trace = (X₀⁻¹ * (X - X₀)).trace := by
    unfold E
    rw [trace_mul_cycle, ← Matrix.mul_inv_rev, hR₂]
  have hlog : Real.log X.det - Real.log X₀.det = Real.log (1 + E).det := by
    rw [hdet, Real.log_mul hpos.det_pos.ne' hX₀.det_pos.ne', add_sub_cancel_right]
  refine ⟨hposX, ?_⟩
  rw [← htrace, hlog]
  exact (log_det_one_add_bounds hE hr).1

end Matrix
