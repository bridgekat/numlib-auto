/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.MixedBlockModels

/-!
# Principal-block regularity of mixed Fischer–Burmeister models

Source: [facchinei2003finite], Volume II, printed pages 867–868 (PDF pages 278–279).
-/

open Complementarity Numlib.Optimization Set

namespace FacchineiPang.Chapter09

variable {m n : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin m ⊕ Fin n)
local notation "U" => EuclideanSpace ℝ (Fin m)
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

open Classical in
/-- Proposition 9.4.2 with the scalar rows drawn from the Clarke Jacobian.
The free indices belong to every principal block considered in the hypotheses. -/
theorem proposition_9_4_2 {G : X → U} {H : X → V} {x : X} {T : Pair → Set Row}
    (hT : ∀ p, T p ⊆ clarkeJacobianWithin (fun z : Pair ↦ fischerBurmeister z.1 z.2) univ p)
    (hM : let α := Finset.univ.filter (Sum.elim (fun _ : Fin m ↦ False)
            (fun i ↦ x (Sum.inr i) = 0 ∧ 0 < H x i))
          let β := Finset.univ.filter (Sum.elim (fun _ : Fin m ↦ False)
            (fun i ↦ x (Sum.inr i) = 0 ∧ H x i = 0))
          let γ := Finset.univ.filter (Sum.elim (fun _ : Fin m ↦ True)
            (fun i ↦ 0 < x (Sum.inr i) ∧ H x i = 0))
          (mixedFieldJacobian G H x).HasComplementarityBlockRegularity α β γ) :
    ∀ A ∈ mixedResidualNewtonModels T G H x, IsUnit A :=
  fun _ hA ↦ isUnit_mixedResidualNewtonModel_of_blockRegularity hA hT hM

end FacchineiPang.Chapter09
