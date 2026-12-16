/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order
import Numlib.Analysis.Matrix.PositiveCone
import NumlibSurface.Texts.Ye.Chapter02.Section04

/-!
# Ye, Section 2.4: Semidefinite potential and the complementarity gap

Section 2.4.5 and Exercise 2.10 of [ye1997interior] estimate the semidefinite
potential by the trace and determinant of the positive definite congruence
$X^{1/2} S X^{1/2}$.
-/

open Matrix
open scoped Matrix MatrixOrder

namespace Ye

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Exercise 2.10** of [ye1997interior]. The semidefinite potential minus
its weighted log-gap term is at least $n\log n$. -/
theorem pspPrimalDualPotential_ge {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) (ρ : ℝ) :
    (Fintype.card n : ℝ) * Real.log (Fintype.card n) +
      ρ * Real.log (X * S).trace ≤ pspPrimalDualPotential ρ X S := by
  let R := CFC.sqrt X
  let Y := R * S * R
  have hR₂ : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hR : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hRu : IsUnit R := isUnit_mul_self_iff.mp (hR₂.symm ▸ hX.isUnit)
  have hY : Y.PosDef := by
    have hc := hS.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hRu)
    simpa only [Y, hR.eq] using hc
  have htr : Y.trace = (X * S).trace := by
    change (R * S * R).trace = _
    rw [trace_mul_cycle, hR₂]
  have hdet : Y.det = X.det * S.det := by
    change (R * S * R).det = _
    rw [← hR₂, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    ring
  let eigen := hY.isHermitian.eigenvalues
  have heigen (i : n) : 0 < eigen i := hY.eigenvalues_pos i
  have hts : Y.trace = ∑ i, eigen i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hY.isHermitian.trace_eq_sum_eigenvalues
  have hdetp : Y.det = ∏ i, eigen i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hY.isHermitian.det_eq_prod_eigenvalues
  have ha := (analyticPrimalDualPotential_min heigen (s := (1 : n → ℝ)) (fun _ ↦ zero_lt_one)).1
  simp only [analyticPrimalDualPotential, dualAnalyticPotential, dotProduct, Pi.one_apply,
    mul_one] at ha
  rw [← hts, ← Real.log_prod (fun i _ ↦ (heigen i).ne'), ← hdetp, htr, hdet] at ha
  unfold pspPrimalDualPotential
  linarith only [ha]

/-- **Section 2.4.5** of [ye1997interior]. At positive definite primal and
slack matrices and positive weight, the potential bounds the duality gap. -/
theorem gap_le_exp_pspPrimalDualPotential {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) {ρ : ℝ} (hρ : 0 < ρ) :
    (X * S).trace ≤ Real.exp ((pspPrimalDualPotential ρ X S -
      Fintype.card n * Real.log (Fintype.card n)) / ρ) := by
  have ht : 0 < (X * S).trace :=
    hX.posSemidef.trace_mul_pos_of_posDef hX.isUnit.ne_zero hS
  rw [← Real.exp_log ht, Real.exp_le_exp, le_div_iff₀ hρ]
  linarith only [pspPrimalDualPotential_ge hX hS ρ]

end Ye
