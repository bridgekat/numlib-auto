/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section04.Regularity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Stationary mixed complementarity with singular free Jacobian

Source: [facchinei2003finite], Volume II, printed page 869 (PDF page 280).
-/

open Complementarity Filter InnerProductSpace Numlib.Optimization Set Topology

namespace FacchineiPang.Chapter09

local notation "X" => EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
local notation "U" => EuclideanSpace ℝ (Fin 1)

/-- Theorem 9.4.4 as printed fails at a stationary solution whose free
Jacobian block is singular. Hence this solution fails the necessary
condition in Definition 9.4.3. -/
theorem theorem_9_4_4_counterexample :
    ∃ (G H : X → U) (x : X),
      ContDiff ℝ 1 G ∧ ContDiff ℝ 1 H ∧
      IsMixedSolution (G ∘ (EuclideanSpace.sumEquivProd : X ≃L[ℝ] U × U).symm)
        (H ∘ (EuclideanSpace.sumEquivProd : X ≃L[ℝ] U × U).symm)
        ((EuclideanSpace.sumEquivProd : X ≃L[ℝ] U × U) x) ∧
      gradient (mixedFischerBurmeisterMerit G H) x = 0 ∧
      ¬ definition_9_4_3 G H x := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, 0, contDiff_const, contDiff_const, ?_, ?_, ?_⟩
  · apply isMixedSolution_iff.mpr
    simp
  · have hz : mixedFischerBurmeisterMerit (fun _ : X ↦ (0 : U)) (fun _ ↦ 0) 0 = 0 := by
      have he : mixedFischerBurmeisterResidual (fun _ : X ↦ (0 : U)) (fun _ ↦ 0) 0 = 0 := by
        ext i
        cases i <;> simp [mixedFischerBurmeisterResidual, fischerBurmeister]
      simp [mixedFischerBurmeisterMerit, he]
    have hm : IsMinOn (mixedFischerBurmeisterMerit (fun _ : X ↦ (0 : U)) (fun _ ↦ 0)) univ 0 := by
      intro y _
      rw [hz]
      change 0 ≤ ‖mixedFischerBurmeisterResidual (fun _ : X ↦ (0 : U)) (fun _ ↦ 0) y‖ ^ 2 / 2
      positivity
    have hd := hm.isLocalMin (by simp : (univ : Set X) ∈ 𝓝 0)
    rw [gradient, hd.fderiv_eq_zero, map_zero]
  · intro h
    exact (not_isUnit_zero : ¬ IsUnit (0 : U →L[ℝ] U))
      (by simpa [mixedFreeFDeriv] using h.1)

end FacchineiPang.Chapter09
