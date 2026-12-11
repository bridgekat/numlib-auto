/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.MixedNewton

/-!
# Mixed Fischer–Burmeister residuals in §9.4

Source: [facchinei2003finite], Volume II, printed page 867 (PDF page 278).
-/

open Complementarity InnerProductSpace Numlib.Optimization Set
open scoped NNReal

namespace FacchineiPang.Chapter09

variable {m n : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin m ⊕ Fin n)
local notation "U" => EuclideanSpace ℝ (Fin m)
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- Proposition 9.4.1(a). The mixed residual is semismooth and its squared
merit is continuously differentiable. Lipschitz derivatives strengthen
the residual's semismoothness to strong semismoothness. -/
theorem proposition_9_4_1_a {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) :
    (∀ x, IsSemismoothAt (mixedFischerBurmeisterResidual G H) x) ∧
    ContDiff ℝ 1 (mixedFischerBurmeisterMerit G H) ∧
    ∀ K₁ K₂ : ℝ≥0, LipschitzWith K₁ (fderiv ℝ G) → LipschitzWith K₂ (fderiv ℝ H) →
      ∀ x, IsStronglySemismoothAt (mixedFischerBurmeisterResidual G H) x :=
  ⟨isSemismoothAt_mixedFischerBurmeisterResidual hG hH,
    contDiff_mixedFischerBurmeisterMerit hG hH, fun _ _ ↦
      isStronglySemismoothAt_mixedFischerBurmeisterResidual hG hH⟩

/-- The gradient identity of Proposition 9.4.1(b). -/
theorem proposition_9_4_1_b_gradient {G : X → U} {H : X → V} {T : Pair → Set Row}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hT : ∀ p, T p ⊆ clarkeJacobianWithin (fun z : Pair ↦ fischerBurmeister z.1 z.2) univ p) :
    ∀ x A, A ∈ mixedResidualNewtonModels T G H x →
      gradient (mixedFischerBurmeisterMerit G H) x =
        A.adjoint (mixedFischerBurmeisterResidual G H x) :=
  fun x _ hA ↦ gradient_mixedFischerBurmeisterMerit_eq_adjoint
    (hG.differentiable one_ne_zero x) (hH.differentiable one_ne_zero x) hT hA

/-- The Newton approximation assertion of Proposition 9.4.1(b). -/
theorem proposition_9_4_1_b_newton {G : X → U} {H : X → V} {T : Pair → Set Row}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hT : ∀ p, Newton.IsLinearApproximationAt (fun z : Pair ↦ fischerBurmeister z.1 z.2) T p) :
    ∀ x, Newton.IsLinearApproximationAt (mixedFischerBurmeisterResidual G H)
      (mixedResidualNewtonModels T G H) x :=
  fun _ ↦ isLinearApproximationAt_mixedResidualNewtonModels hG hH hT

/-- Proposition 9.4.1 of [facchinei2003finite], with the free and constrained
coordinates indexed by the two summands. -/
theorem proposition_9_4_1 {G : X → U} {H : X → V}
    (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) :
    (∀ x, IsSemismoothAt (mixedFischerBurmeisterResidual G H) x) ∧
    ContDiff ℝ 1 (mixedFischerBurmeisterMerit G H) ∧
    (∀ K₁ K₂ : ℝ≥0, LipschitzWith K₁ (fderiv ℝ G) → LipschitzWith K₂ (fderiv ℝ H) →
      ∀ x, IsStronglySemismoothAt (mixedFischerBurmeisterResidual G H) x) ∧
    ∀ T : Pair → Set Row,
      (∀ p, Newton.IsLinearApproximationAt (fun z : Pair ↦ fischerBurmeister z.1 z.2) T p) →
      (∀ x, Newton.IsLinearApproximationAt (mixedFischerBurmeisterResidual G H)
        (mixedResidualNewtonModels T G H) x) ∧
      ((∀ p, T p ⊆ clarkeJacobianWithin (fun z : Pair ↦ fischerBurmeister z.1 z.2) univ p) →
        ∀ x A, A ∈ mixedResidualNewtonModels T G H x →
          gradient (mixedFischerBurmeisterMerit G H) x =
            A.adjoint (mixedFischerBurmeisterResidual G H x)) := by
  obtain ⟨h₁, h₂, h₃⟩ := proposition_9_4_1_a hG hH
  exact ⟨h₁, h₂, h₃, fun _ hT ↦
    ⟨proposition_9_4_1_b_newton hG hH hT, proposition_9_4_1_b_gradient hG hH⟩⟩

end FacchineiPang.Chapter09
