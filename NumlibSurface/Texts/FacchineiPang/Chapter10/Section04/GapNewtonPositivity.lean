/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.GradientNewtonPositivity

/-!
# Spectral sufficient conditions for positive definite models
-/

open Constrained Set

namespace FacchineiPang.Chapter10

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 10.4.6(a)** of [facchinei2003finite]. A lower bound on the
quadratic form of JF + JFᵀ strictly above the weight gives positive definite
regularized gradient models. The bound is the Rayleigh form of (10.4.9). -/
theorem proposition_10_4_6_a {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (x : E) {a μ : ℝ} (ha : 0 < a) (hμ : a < μ)
    (hD : let D := fderiv ℝ F x; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ)
    {M : E →L[ℝ] E} (hM : M ∈ DGap.regularizedGradientNewtonModels hg hcv F a x) :
    (M : E →ₗ[ℝ] E).IsSymmetricCoercive := by
  obtain ⟨A, hA, rfl⟩ := hM
  exact DGap.regularizedGradientNewtonModel_isSymmetricCoercive ha
    (projectionNewtonOperators_properties hg hcv _ hA).1 hμ hD

/-- **Proposition 10.4.6(b)** of [facchinei2003finite]. The Rayleigh form of
(10.4.10) yields a positive definite difference of the regularized gradient
models for the two weights. -/
theorem proposition_10_4_6_b {g : Fin m → E → ℝ} {F : E → E}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (hcv : ∀ j, ConvexOn ℝ univ (g j))
    (x : E) {a b μ : ℝ} (ha : 0 < a) (hab : a < b)
    (hμ : a + b⁻¹ * ‖fderiv ℝ F x‖ ^ 2 < μ)
    (hD : let D := fderiv ℝ F x; ((D + D.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E).IsCoerciveWith μ)
    {M : E →L[ℝ] E} (hM : M ∈ DGap.gradientNewtonModels hg hcv F a b x) :
    (M : E →ₗ[ℝ] E).IsSymmetricCoercive := by
  obtain ⟨M₁, ⟨A, hA, rfl⟩, M₂, ⟨B, hB, rfl⟩, rfl⟩ := hM
  have hAp := (projectionNewtonOperators_properties hg hcv _ hA).1
  have hBp := projectionNewtonOperators_properties hg hcv _ hB
  exact DGap.sub_regularizedGradientNewtonModel_isSymmetricCoercive ha hab
    hAp hBp.1 hBp.2.1 hμ hD

end FacchineiPang.Chapter10
