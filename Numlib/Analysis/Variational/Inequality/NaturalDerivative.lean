/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.Variational.Inequality.Projection

/-!
# Bouligand derivative of the natural map
-/

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {F P : E → E} {a : E}

/-- The direction entering the projector is the direction of the identity minus the field. -/
theorem HasBouligandDerivativeAt.variationalInequalityNaturalMap
    (hP : HasBouligandDerivativeAt (bestApprox K) P (a - F a))
    (hF : ContDiffAt ℝ 1 F a) :
    HasBouligandDerivativeAt (_root_.variationalInequalityNaturalMap K F)
      (fun d => d - P (d - fderiv ℝ F a d)) a := by
  have hid := (hasStrictFDerivAt_id a).hasStrongBouligandDerivativeAt.1
  have hstep :=
    hid.sub (hF.hasStrictFDerivAt_fderiv one_ne_zero).hasStrongBouligandDerivativeAt.1
  exact hid.sub (hP.comp (f := fun x => x - F x) (x := a) hstep)
