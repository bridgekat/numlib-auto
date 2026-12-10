/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Box.QiModels

/-!
# Nonsingularity of the Qi box Newton scheme

Source: [facchinei2003finite], Volume II, printed pages 875–876 (PDF pages 286–287).
-/

open BoxVI Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Theorem 9.4.7. The principal Schur assumptions give nonsingularity of
each Qi residual model built from limiting scalar derivatives. -/
theorem theorem_9_4_7 {l u : E} (hlu : ∀ i, l i < u i) {F : E → E} {x : E}
    (hM : let α := Finset.univ.filter (fun i ↦
            (x i = l i ∧ 0 < F x i) ∨ (x i = u i ∧ F x i < 0))
          let β := Finset.univ.filter (fun i ↦ (x i = l i ∨ x i = u i) ∧ F x i = 0)
          let γ := Finset.univ.filter (fun i ↦ l i < x i ∧ x i < u i ∧ F x i = 0)
          (Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap).HasComplementarityBlockRegularity
            α β γ) :
    ∀ A, IsQiBoxResidualModel (fun i ↦ limitingJacobianWithin (qiResidual (l i) (u i)) univ)
      F x A → IsUnit A :=
  fun _ h ↦ isUnit_qiBoxResidualModel_of_blockRegularity hlu
    (fun _ _ ↦ limitingJacobianWithin_subset_clarkeJacobianWithin) h hM

end FacchineiPang.Chapter09
