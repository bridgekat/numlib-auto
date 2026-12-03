/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Box.QiMerit

/-!
# The Qi residual and merit function in §9.4

Source: [facchinei2003finite], Volume II, printed pages 872 and 875 (PDF pages 283 and 286).
-/

open Bornology BoxVI Filter Set

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "K[" a "," b "]" => euclideanBox (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal))

/-- Proposition 9.4.5. The scalar Qi residual is strongly semismooth and
represents the interval VI. Its vector analogue is semismooth and becomes
strongly semismooth when the field Jacobian is locally Lipschitz. -/
theorem proposition_9_4_5 :
    (∀ a b : ℝ, a < b → ∀ r s : ℝ,
      IsStronglySemismoothAt (qiResidual a b) (r, s) ∧
        (qiResidual a b (r, s) = 0 ↔ r ∈ Icc a b ∧ ∀ z ∈ Icc a b, 0 ≤ s * (z - r))) ∧
    ∀ (a b : E) (F : E → E), ContDiff ℝ 1 F →
      (∀ x, IsSemismoothAt (qiBoxResidual a b F) x) ∧
      (LocallyLipschitz (fderiv ℝ F) → ∀ x, IsStronglySemismoothAt (qiBoxResidual a b F) x) :=
  ⟨fun a b hab r s ↦ ⟨isStronglySemismoothAt_qiResidual a b (r, s), qiResidual_eq_zero_iff hab.le⟩,
    fun a b _ hF ↦ ⟨isSemismoothAt_qiBoxResidual a b hF,
      isStronglySemismoothAt_qiBoxResidual a b hF⟩⟩

/-- Proposition 9.4.6. Qi merit is coercive and its global minimizers
coincide with the solutions of the box variational inequality. -/
theorem proposition_9_4_6 {a b : E} (hab : ∀ i, a i ≤ b i) {F : E → E} (hF : Continuous F) :
    Tendsto (qiBoxMerit a b F) (cobounded E) atTop ∧
      (∃ x, IsMinOn (qiBoxMerit a b F) univ x) ∧
      ∀ x, IsMinOn (qiBoxMerit a b F) univ x ↔ IsVariationalInequalitySolution F 0 0 (K[a,b]) x :=
  ⟨qiBoxMerit_tendsto_cobounded hab F, qiBoxMerit_minimizers_eq_solutions hab hF⟩

end FacchineiPang.Chapter09
