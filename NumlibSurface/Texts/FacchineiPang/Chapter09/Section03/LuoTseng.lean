/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.LuoTsengSigns
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section03.BlockModels

/-!
# The Luo–Tseng case of Theorems 9.3.4–9.3.5

Source: [facchinei2003finite], Volume II, §9.3, printed pages 861–862.
-/

open Complementarity InnerProductSpace Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Pair" => ℝ × ℝ

/-- Theorem 9.3.4 for the Luo–Tseng family of order greater than one.
The scalar sign proof applies to all Clarke derivatives. -/
theorem theorem_9_3_4_luoTseng {q : ℝ} (hq : 1 < q)
    {F : E → E} {x : E}
    (hM : let α := Finset.univ.filter (fun i ↦ x i = 0 ∧ 0 < F x i)
          let β := Finset.univ.filter (fun i ↦ x i = 0 ∧ F x i = 0)
          let γ := Finset.univ.filter (fun i ↦ 0 < x i ∧ F x i = 0)
          (Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap).HasComplementarityBlockRegularity
            α β γ) :
    ∀ H ∈ residualNewtonModels
      (limitingJacobianWithin (fun p : Pair ↦ luoTseng q p.1 p.2) univ) F x, IsUnit H :=
  theorem_9_3_4_of_rowSigns
    (fun _ _ hJ ↦ hasResidualRowSigns_luoTseng hq
      (limitingJacobianWithin_subset_clarkeJacobianWithin hJ)) hM

/-- Theorem 9.3.5 for the Luo–Tseng family of order greater than one. -/
theorem theorem_9_3_5_luoTseng {q : ℝ} (hq : 1 < q)
    {F : E → E} {x : E} (hF : ContDiff ℝ 1 F)
    (hS : gradient (euclideanResidualMerit (fun p : Pair ↦ luoTseng q p.1 p.2) F) x = 0) :
    IsNonlinearSolution F x ↔ IsFischerBurmeisterRegular F x := by
  apply theorem_9_3_5_of_rowSigns hF ?_ ?_ ?_ ?_ ?_ hS
  · exact locallyLipschitz_luoTseng hq
  · exact fun _ _ ↦ luoTseng_eq_zero_iff hq
  · intro p hp
    exact contDiffAt_luoTseng hq (fun h ↦ hp (by
      subst p
      exact (luoTseng_eq_zero_iff hq).mpr ⟨le_rfl, le_rfl, zero_mul _⟩))
  · exact fun _ ↦ (luoTseng_neg_iff hq).trans fischerBurmeister_neg_iff.symm
  · exact fun p J hp hJ ↦ strict_rowSigns_luoTseng hq (p := p) (J := J) hp hJ

end FacchineiPang.Chapter09
