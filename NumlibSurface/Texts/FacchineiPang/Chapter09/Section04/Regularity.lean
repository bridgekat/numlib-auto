/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.MixedRegularity

/-!
# Mixed Fischer–Burmeister regularity in §9.4

Source: [facchinei2003finite], Volume II, printed pages 868–869 (PDF pages 279–280).
-/

open Complementarity

namespace FacchineiPang.Chapter09

variable {m n : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin m ⊕ Fin n)
local notation "U" => EuclideanSpace ℝ (Fin m)
local notation "V" => EuclideanSpace ℝ (Fin n)

local notation "split" => (EuclideanSpace.sumEquivProd : X ≃L[ℝ] U × V)

/-- Definition 9.4.3. Mixed FB regularity tests the constrained Schur
complement at a point with a nonsingular free block. -/
def definition_9_4_3 (G : X → U) (H : X → V) (x : X) : Prop :=
  IsMixedFischerBurmeisterRegular G H x

/-- The solution-to-regularity implication of Theorem 9.4.4 holds when
the free block is nonsingular. -/
theorem theorem_9_4_4_of_solution_of_isUnit {G : X → U} {H : X → V} {x : X}
    (h : IsMixedSolution (G ∘ (split).symm) (H ∘ (split).symm) (split x))
    (hInv : IsUnit (mixedFreeFDeriv G x)) : definition_9_4_3 G H x :=
  IsMixedFischerBurmeisterRegular.of_isMixedSolution_of_isUnit h hInv

end FacchineiPang.Chapter09
