/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.Mixed
import Numlib.Nonlinear.Newton.LinearApproximationCalculus

/-!
# Linear Newton approximation of mixed Fischer–Burmeister residuals
-/

open Newton Numlib.Optimization Set

namespace Complementarity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "U" => EuclideanSpace ℝ ι
local notation "V" => EuclideanSpace ℝ κ
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- The mixed model built from a linear Newton approximation of the scalar
Fischer–Burmeister function gives a linear Newton approximation scheme. -/
theorem isLinearApproximationAt_mixedResidualNewtonModels {G : X → U} {H : X → V}
    {T : Pair → Set Row} {x : X} (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H)
    (hT : ∀ p, IsLinearApproximationAt (fun z : Pair ↦ fischerBurmeister z.1 z.2) T p) :
    IsLinearApproximationAt (mixedFischerBurmeisterResidual G H)
      (mixedResidualNewtonModels T G H) x := by
  let u : ι ⊕ κ → X → ℝ := Sum.elim (fun i y ↦ G y i)
    (fun i y ↦ fischerBurmeister (y (Sum.inr i)) (H y i))
  let S : ι ⊕ κ → X → Set (X →L[ℝ] ℝ) := Sum.elim
    (fun i y ↦ {fderiv ℝ (fun z ↦ G z i) y})
    (fun i y ↦ (fun J : Row ↦ J.comp (fderiv ℝ (mixedResidualCoordinate H i) y)) ''
      T (mixedResidualCoordinate H i y))
  have hU (i : ι ⊕ κ) : IsLinearApproximationAt (u i) (S i) x := by
    cases i with
    | inl i =>
      let P : U →L[ℝ] ℝ := EuclideanSpace.proj i
      exact isLinearApproximationAt_singleton_fderiv (P.contDiff.comp hG)
    | inr i =>
      have hi : ContDiff ℝ 1 (mixedResidualCoordinate H i) :=
        (EuclideanSpace.proj (Sum.inr i)).contDiff.prodMk ((EuclideanSpace.proj i).contDiff.comp hH)
      exact IsLinearApproximationAt.comp_contDiff hT hi
  have hg (i : ι) (y : X) :
      fderiv ℝ (fun z ↦ G z i) y = (EuclideanSpace.proj i).comp (fderiv ℝ G y) := by
    let P : U →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (P.hasFDerivAt.comp y (hG.differentiable one_ne_zero y).hasFDerivAt).fderiv
  have hh (i : κ) (y : X) :
      fderiv ℝ (mixedResidualCoordinate H i) y =
        (EuclideanSpace.proj (Sum.inr i)).prod ((EuclideanSpace.proj i).comp (fderiv ℝ H y)) :=
    (hasFDerivAt_mixedResidualCoordinate (hH.differentiable one_ne_zero y) i).fderiv
  have hS (y : X) : mixedResidualNewtonModels T G H y =
      assembleLinearRows '' Set.pi univ (fun i ↦ S i y) := by
    ext A
    constructor
    · rintro ⟨J, hJ, h₁, h₂⟩
      let B : ι ⊕ κ → X →L[ℝ] ℝ := Sum.elim (fun i ↦ fderiv ℝ (fun z ↦ G z i) y)
        (fun i ↦ (J i).comp (fderiv ℝ (mixedResidualCoordinate H i) y))
      refine ⟨B, fun i _ ↦ ?_, ?_⟩
      · cases i with
        | inl i => exact mem_singleton _
        | inr i => exact mem_image_of_mem _ (hJ i)
      · apply ContinuousLinearMap.ext
        intro w
        ext i
        cases i with
        | inl i =>
          rw [assembleLinearRows_apply, h₁]
          exact congrArg (fun L : X →L[ℝ] ℝ ↦ L w) (hg i y)
        | inr i =>
          rw [assembleLinearRows_apply, h₂]
          exact congrArg (J i) (congrArg (fun L : X →L[ℝ] Pair ↦ L w) (hh i y))
    · rintro ⟨B, hB, rfl⟩
      have hRight (i : κ) : ∃ J ∈ T (mixedResidualCoordinate H i y),
          J.comp (fderiv ℝ (mixedResidualCoordinate H i) y) = B (Sum.inr i) :=
        hB (Sum.inr i) (mem_univ _)
      choose J hJ hJb using hRight
      refine ⟨J, hJ, ?_, ?_⟩
      · intro i w
        have h : B (Sum.inl i) ∈ {fderiv ℝ (fun z ↦ G z i) y} := hB (Sum.inl i) (mem_univ _)
        rw [assembleLinearRows_apply, mem_singleton_iff.mp h, hg]
        rfl
      · intro i w
        rw [assembleLinearRows_apply, ← hJb i, hh]
        rfl
  have hFun : mixedFischerBurmeisterResidual G H = fun y ↦ WithLp.toLp 2 (fun i ↦ u i y) := by
    funext y
    ext i
    cases i <;> rfl
  rw [hFun, show mixedResidualNewtonModels T G H =
    fun y ↦ assembleLinearRows '' Set.pi univ (fun i ↦ S i y) from funext hS]
  exact isLinearApproximationAt_assembleLinearRows (u := u) hU

end Complementarity
