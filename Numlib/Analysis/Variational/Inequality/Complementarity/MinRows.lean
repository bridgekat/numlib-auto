/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Complementarity.MinSelection

/-!
# Matrix row representatives for componentwise minima

The coordinate condition on the action of a mixed Jacobian is equivalent
to equality of the corresponding rows of its ordinary matrices.
-/

open Set Matrix

namespace Complementarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "matrixAction" => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)

private theorem row_eq_iff_apply_eq {A B : Matrix ι ι ℝ} {i : ι} :
    A i = B i ↔ ∀ d : E, matrixAction A d i = matrixAction B d i := by
  constructor
  · intro h d
    change (A *ᵥ WithLp.ofLp d) i = (B *ᵥ WithLp.ofLp d) i
    exact congrArg (fun row : ι → ℝ ↦ row ⬝ᵥ WithLp.ofLp d) h
  · intro h
    funext j
    have hh := h (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
    change (A *ᵥ Pi.single j (1 : ℝ)) i = (B *ᵥ Pi.single j (1 : ℝ)) i at hh
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hh

/-- The active row condition for a continuous linear map has the stated matrix row form. -/
theorem isActiveMinRowRepresentative_toEuclideanCLM_iff
    {F G : E → E} {JF JG : E → E →L[ℝ] E} {x : E} {A : Matrix ι ι ℝ} :
    IsActiveMinRowRepresentative F G JF JG x (matrixAction A) ↔
      ∀ i, (F x i ≤ G x i ∧ A i = (matrixAction).symm (JF x) i) ∨
        (G x i ≤ F x i ∧ A i = (matrixAction).symm (JG x) i) := by
  unfold IsActiveMinRowRepresentative
  refine forall_congr' fun i ↦ or_congr (and_congr_right fun _ ↦ ?_)
    (and_congr_right fun _ ↦ ?_)
  · simpa only [StarAlgEquiv.apply_symm_apply] using
      (row_eq_iff_apply_eq (A := A) (B := (matrixAction).symm (JF x)) (i := i)).symm
  · simpa only [StarAlgEquiv.apply_symm_apply] using
      (row_eq_iff_apply_eq (A := A) (B := (matrixAction).symm (JG x)) (i := i)).symm

end Complementarity
