/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Mixed

/-!
# Fischer–Burmeister regularity for mixed complementarity
-/

open Numlib.Optimization

namespace Complementarity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "U" => EuclideanSpace ℝ ι
local notation "V" => EuclideanSpace ℝ κ

local notation "split" => (EuclideanSpace.sumEquivProd : X ≃L[ℝ] U × V)

private noncomputable def freeInclusion : U →L[ℝ] X :=
  (split).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ U V)

private noncomputable def constrainedInclusion : V →L[ℝ] X :=
  (split).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ U V)

/-- The free partial derivative of the free field. -/
noncomputable def mixedFreeFDeriv (G : X → U) (x : X) : U →L[ℝ] U :=
  (fderiv ℝ G x).comp (freeInclusion (ι := ι) (κ := κ))

/-- The derivative of the constrained field after eliminating the free block.
The regularity condition only uses this map at invertible free blocks. -/
noncomputable def mixedDerivativeSchur (G : X → U) (H : X → V) (x : X) : V →L[ℝ] V :=
  let A₁₂ := (fderiv ℝ G x).comp (constrainedInclusion (ι := ι) (κ := κ))
  let A₂₁ := (fderiv ℝ H x).comp (freeInclusion (ι := ι) (κ := κ))
  let A₂₂ := (fderiv ℝ H x).comp (constrainedInclusion (ι := ι) (κ := κ))
  A₂₂ - A₂₁.comp ((Ring.inverse (mixedFreeFDeriv G x)).comp A₁₂)

/-- Mixed FB regularity requires a nonsingular free derivative and the
signed support test for the remaining Schur complement. -/
def IsMixedFischerBurmeisterRegular (G : X → U) (H : X → V) (x : X) : Prop :=
  let R (i : κ) := fischerBurmeister (x (Sum.inr i)) (H x i)
  IsUnit (mixedFreeFDeriv G x) ∧
    ∀ z : V, z ≠ 0 →
      (∀ i, R i = 0 → z i = 0) →
      (∀ i, R i < 0 → 0 < z i) →
      (∀ i, 0 < R i → z i < 0) →
      ∃ y : V, y ≠ 0 ∧
        (∀ i, R i = 0 → y i = 0) ∧
        (∀ i, R i < 0 → 0 ≤ y i) ∧
        (∀ i, 0 < R i → y i ≤ 0) ∧
        0 ≤ ∑ i, z i * mixedDerivativeSchur G H x y i

/-- A mixed solution with an invertible free block is FB regular. -/
theorem IsMixedFischerBurmeisterRegular.of_isMixedSolution_of_isUnit
    {G : X → U} {H : X → V} {x : X}
    (h : IsMixedSolution (G ∘ (split).symm) (H ∘ (split).symm) (split x))
    (hInv : IsUnit (mixedFreeFDeriv G x)) :
    IsMixedFischerBurmeisterRegular G H x := by
  refine ⟨hInv, fun z hz hzC _ _ ↦ (hz ?_).elim⟩
  ext i
  have hi := (isMixedSolution_iff.mp h).2 i
  have he : (split x).2 i = x (Sum.inr i) := rfl
  have hi' : 0 ≤ x (Sum.inr i) ∧ 0 ≤ H x i ∧ x (Sum.inr i) * H x i = 0 := by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, he] using hi
  exact hzC i (fischerBurmeister_eq_zero_iff.mpr hi')

end Complementarity
