/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.ChenChenKanzowSigns
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section03.BlockModels

/-!
# The Chen–Chen–Kanzow case of Theorems 9.3.4–9.3.5

Source: [facchinei2003finite], Volume II, §9.3, printed pages 861–862.
-/

open Complementarity InnerProductSpace Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Pair" => ℝ × ℝ

/-- Theorem 9.3.4 for the Chen–Chen–Kanzow family.
The scalar sign proof applies to all Clarke derivatives. -/
theorem theorem_9_3_4_chenChenKanzow {q : ℝ} (hq : 0 ≤ q)
    {F : E → E} {x : E}
    (hM : let α := Finset.univ.filter (fun i ↦ x i = 0 ∧ 0 < F x i)
          let β := Finset.univ.filter (fun i ↦ x i = 0 ∧ F x i = 0)
          let γ := Finset.univ.filter (fun i ↦ 0 < x i ∧ F x i = 0)
          (Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap).HasComplementarityBlockRegularity
            α β γ) :
    ∀ H ∈ residualNewtonModels
      (limitingJacobianWithin (fun p : Pair ↦ chenChenKanzow q p.1 p.2) univ) F x, IsUnit H :=
  theorem_9_3_4_of_rowSigns
    (fun _ _ hJ ↦ hasResidualRowSigns_chenChenKanzow hq
      (limitingJacobianWithin_subset_clarkeJacobianWithin hJ)) hM

/-- Theorem 9.3.5 for the Chen–Chen–Kanzow family. -/
theorem theorem_9_3_5_chenChenKanzow {q : ℝ} (hq : 0 ≤ q)
    {F : E → E} {x : E} (hF : ContDiff ℝ 1 F)
    (hS : gradient (euclideanResidualMerit (fun p : Pair ↦ chenChenKanzow q p.1 p.2) F) x = 0) :
    IsNonlinearSolution F x ↔ IsFischerBurmeisterRegular F x := by
  apply theorem_9_3_5_of_rowSigns hF ?_ ?_ ?_ ?_ ?_ hS
  · intro p
    obtain ⟨D, hD⟩ := (isStronglySemismoothAt_chenChenKanzow q p).1.self_of_nhds
    exact hD.1
  · exact fun _ _ ↦ chenChenKanzow_eq_zero_iff hq
  · exact fun _ hp ↦ contDiffAt_chenChenKanzow_of_ne_zero hq hp
  · exact fun _ ↦ chenChenKanzow_neg_iff hq
  · exact fun p J hp hJ ↦ strict_rowSigns_chenChenKanzow hq (p := p) (J := J) hp hJ

end FacchineiPang.Chapter09
