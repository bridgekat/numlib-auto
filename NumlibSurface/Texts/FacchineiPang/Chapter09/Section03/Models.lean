/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Approximation
import Numlib.Analysis.Calculus.FDeriv.LimitingJacobian.ClarkeChain
import Numlib.Analysis.Calculus.FDeriv.Smoothing.Basic

/-!
# Rowwise complementarity Newton models

Source: [facchinei2003finite], Volume II, §9.3.
-/

open Complementarity Filter Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- Proposition 9.3.1. The rowwise scheme has ordinary and strong Newton
approximation properties and the Clarke inclusions. In part (b) scalar
strong semismoothness is evaluated at every pair $(x_i,F_i(x))$. -/
theorem proposition_9_3_1 {F : E → E} {ψ : Pair → ℝ} {T : Pair → Set Row}
    (hF : ContDiff ℝ 1 F) (hψ : IsComplementarityFunction ψ ∧ ∀ p, IsSemismoothAt ψ p)
    (hT : ∀ q, Newton.IsLinearApproximationAt ψ T q)
    (hsub : ∀ q, T q ⊆ clarkeJacobianWithin ψ univ q) :
    (∀ x, Newton.IsLinearApproximationAt (euclideanResidual ψ F) (residualNewtonModels T F) x) ∧
    (∀ x, (∀ i, IsStronglySemismoothAt ψ (residualCoordinate F i x)) →
      ∀ (U : Set E), U ∈ 𝓝 x → ∀ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ F) U →
      Newton.StrongApproximationAt (euclideanResidual ψ F)
        (fun y ↦ (fun A : E →L[ℝ] E ↦ (A : E → E)) '' residualNewtonModels T F y) x) ∧
    (T = clarkeJacobianWithin ψ univ → ∀ x,
      clarkeJacobianWithin (euclideanResidual ψ F) univ x ⊆
        componentwiseClarkeJacobianWithin (euclideanResidual ψ F) univ x ∧
      componentwiseClarkeJacobianWithin (euclideanResidual ψ F) univ x ⊆
        residualNewtonModels T F x) := by
  refine ⟨fun _ ↦ isLinearApproximationAt_residualNewtonModels hF hT,
    fun _ hx _ hU _ hJ ↦ strongApproximationAt_residualNewtonModels hF hT hsub hU hJ hx,
    fun hEq x ↦ ⟨clarkeJacobianWithin_subset_componentwiseClarkeJacobianWithin, ?_⟩⟩
  intro A hA
  subst T
  have hLip : LocallyLipschitz ψ := fun p ↦ (hT p).locallyLipschitz
  have hRow (i : Fin n) :
      (EuclideanSpace.proj i).comp A ∈
        (fun J : Row ↦ J.comp (fderiv ℝ (residualCoordinate F i) x)) ''
          clarkeJacobianWithin ψ univ (residualCoordinate F i x) := by
    have hcont : ContDiff ℝ 1 (residualCoordinate F i) := by
      let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
      exact P.contDiff.prodMk (P.contDiff.comp hF)
    exact clarkeJacobianWithin_comp_subset_of_bouligandDifferentiable hcont hLip
      (fun p ↦ (hψ.2 p).1.self_of_nhds) (hA i)
  choose J hJ hRows using hRow
  refine ⟨J, hJ, fun i v ↦ ?_⟩
  have hd := (hasFDerivAt_residualCoordinate (hF.differentiable one_ne_zero x) i).fderiv
  rw [← hd]
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (hRows i).symm

end FacchineiPang.Chapter09
