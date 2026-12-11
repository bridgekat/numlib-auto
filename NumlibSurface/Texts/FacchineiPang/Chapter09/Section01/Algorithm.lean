/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.LineSearch
import NumlibSurface.Texts.FacchineiPang.Chapter09.Section01.Regularity

/-!
# Fischer–Burmeister line search

Source: [facchinei2003finite], Volume II, §9.1.
-/

open Bornology Complementarity Filter LineSearch Set Topology

namespace FacchineiPang.Chapter09

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "θ" => fischerBurmeisterMerit

/-- Algorithm 9.1.10. An infinite execution of the FB line-search algorithm
records the chosen linear model, direction, and first accepted dyadic index. -/
abbrev algorithm_9_1_10 (F : E → E) (T : E → Set (E →L[ℝ] E)) (ρ p γ : ℝ)
    (x d : ℕ → E) (H : ℕ → E →L[ℝ] E) (i : ℕ → ℕ) : Prop :=
  FischerBurmeisterLineSearchRun F T ρ p γ x d H i

/-- Algorithm 9.1.10 stops at a stationary point. At any other point its
nonempty model family permits a direction and a unique first accepted index. -/
theorem algorithm_9_1_10_step {F : E → E} {T : E → Set (E →L[ℝ] E)}
    {ρ p γ : ℝ} {y : E} (hF : ContDiffAt ℝ 1 F y) (hρ : 0 < ρ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hT : (T y).Nonempty) :
    gradient (θ F) y = 0 ∨
      ∃ A ∈ T y, ∃ v, IsFischerBurmeisterSearchDirection F ρ p A y v ∧
        ∃! j, IsDiniArmijoIndex (θ F) γ (-fderiv ℝ (θ F) y v) y v j := by
  by_cases hy : gradient (θ F) y = 0
  · exact Or.inl hy
  · obtain ⟨A, hA⟩ := hT
    exact Or.inr ⟨A, hA, exists_fischerBurmeisterLineSearchStep hF hρ hγ.2 hy⟩

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {T : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
  {ρ p γ : ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {i : ℕ → ℕ}

/-- Theorem 9.1.11. Every accumulation point is stationary. Along a
subsequence with bounded field Jacobians, uniform continuity near its
centers, and the stated diagonal model choices, the merit gradients
converge to zero along that subsequence. -/
theorem theorem_9_1_11 (hF : ContDiff ℝ 1 F)
    (hT : ∀ a, Newton.IsLinearApproximationAt (fischerBurmeisterResidual F) T a)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : algorithm_9_1_10 F T ρ p γ x d H i) :
    (∀ a (κ : ℕ → ℕ), StrictMono κ → Tendsto (x ∘ κ) atTop (𝓝 a) →
      gradient (θ F) a = 0) ∧
    (∀ κ : ℕ → ℕ, StrictMono κ →
      UniformlyContinuousNearSet (fderiv ℝ F) (range (x ∘ κ)) →
      IsBounded (fderiv ℝ F '' range (x ∘ κ)) →
      (∀ k, IsFischerBurmeisterDiagonalModel F (x (κ k)) (H (κ k))) →
      Tendsto (fun k ↦ gradient (θ F) (x (κ k))) atTop (𝓝 0)) :=
  ⟨fun a _ hκ hx ↦ h.gradient_eq_zero_of_tendsto_subsequence hF hρ hp hγ (hT a) hκ hx,
    fun _ hκ hU hJ hH ↦ h.tendsto_gradient_of_uniformlyContinuous_fderiv hF hρ hp hγ hκ hU hJ hH⟩

/-- Corollary 9.1.16. Signed S₀ Jacobians at singular stationary points
ensure that every stationary point and every accumulation point of the
FB line-search run solves the NCP. -/
theorem corollary_9_1_16 (hF : ContDiff ℝ 1 F)
    (hS : ∀ y : E, gradient (θ F) y = 0 →
      (∀ A ∈ clarkeJacobianWithin (fischerBurmeisterResidual F) univ y, ¬ IsUnit A) →
      definition_9_1_15 F y)
    (hT : ∀ a, Newton.IsLinearApproximationAt (fischerBurmeisterResidual F) T a)
    (hρ : 0 < ρ) (hp : 1 < p) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (h : algorithm_9_1_10 F T ρ p γ x d H i) :
    (∀ y : E, gradient (θ F) y = 0 → Chapter01.definition_1_1_5 F y) ∧
    (∀ a (κ : ℕ → ℕ), StrictMono κ → Tendsto (x ∘ κ) atTop (𝓝 a) →
      Chapter01.definition_1_1_5 F a) :=
  ⟨fun _ hy ↦ corollary_9_1_16_stationary hF hS hy,
    fun a κ hκ hx ↦ corollary_9_1_16_stationary hF hS
      ((theorem_9_1_11 hF hT hρ hp hγ h).1 a κ hκ hx)⟩

end FacchineiPang.Chapter09
