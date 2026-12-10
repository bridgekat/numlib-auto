/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.MixedStationarity
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section04.Regularity

/-!
# Stationary mixed Fischer–Burmeister regularity in §9.4

Source: [facchinei2003finite], Volume II, printed page 869 (PDF page 280).
-/

open Complementarity InnerProductSpace

namespace FacchineiPang.Chapter09

variable {m n : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin m ⊕ Fin n)
local notation "U" => EuclideanSpace ℝ (Fin m)
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "split" => (EuclideanSpace.sumEquivProd : X ≃L[ℝ] U × V)

/-- The regularity-to-solution implication of Theorem 9.4.4. -/
theorem theorem_9_4_4_of_regular_of_stationary {G : X → U} {H : X → V} {x : X}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hS : gradient (mixedFischerBurmeisterMerit G H) x = 0)
    (hR : definition_9_4_3 G H x) :
    IsMixedSolution (G ∘ (split).symm) (H ∘ (split).symm) (split x) :=
  hR.isMixedSolution_of_stationary (hG.differentiable one_ne_zero x)
    (hH.differentiable one_ne_zero x) hS

/-- Theorem 9.4.4 with a nonsingular free block at the stationary point. -/
theorem theorem_9_4_4_of_isUnit {G : X → U} {H : X → V} {x : X}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hS : gradient (mixedFischerBurmeisterMerit G H) x = 0)
    (hInv : IsUnit (mixedFreeFDeriv G x)) :
    IsMixedSolution (G ∘ (split).symm) (H ∘ (split).symm) (split x) ↔
      definition_9_4_3 G H x :=
  ⟨fun h ↦ theorem_9_4_4_of_solution_of_isUnit h hInv,
    theorem_9_4_4_of_regular_of_stationary hG hH hS⟩

end FacchineiPang.Chapter09
