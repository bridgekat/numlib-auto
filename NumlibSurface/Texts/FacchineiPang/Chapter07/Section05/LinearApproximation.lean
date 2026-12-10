/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Nonlinear.Newton.LinearApproximation
import Numlib.Nonlinear.Newton.LinearInverseBounds
import Numlib.Nonlinear.Newton.LinearModels

/-!
# Section 7.5. Linear Newton approximation schemes and trajectories
-/

open Filter Metric Newton Set Topology

namespace FacchineiPang.Chapter07

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Lemma 7.5.2** of [facchinei2003finite]. At a compact fiber of
nonsingular models, upper hemicontinuity gives uniform operator and inverse
bounds on all nearby models. -/
theorem lemma_7_5_2 {U : Set E} {J : E → Set (E →L[ℝ] E)} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hc : IsCompact (J a))
    (hJ : UpperHemicontinuousAt J a) (hinj : ∀ H ∈ J a, Function.Injective H) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ball a δ ⊆ U ∧
      ∀ x ∈ ball a δ, ∀ H ∈ J x, ∃ e : E ≃L[ℝ] E,
        (e : E →L[ℝ] E) = H ∧ max ‖H‖ ‖(e.symm : E →L[ℝ] E)‖ ≤ C := by
  obtain ⟨C, hC, he⟩ := exists_eventually_uniformly_invertible_linearModels hc hJ hinj
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp (he.and (hU.mem_nhds ha))
  refine ⟨C, hC, δ, hδ, fun x hx => (hb x hx).2, fun x hx H hH => ?_⟩
  obtain ⟨e, heq, hnorm, hinv⟩ := (hb x hx).1 H hH
  exact ⟨e, heq, max_le hnorm hinv⟩

/-- **Definition 7.5.13** of [facchinei2003finite], with linear maps
represented by continuous linear operators. -/
abbrev definition_7_5_13 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : X → Y)
    (T : X → Set (X →L[ℝ] Y)) (a : X) :=
  IsLinearApproximationAt G T a

/-- The strong variant of Definition 7.5.13. -/
abbrev definition_7_5_13_strong {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : X → Y)
    (T : X → Set (X →L[ℝ] Y)) (a : X) :=
  IsLinearApproximationAt G T a ∧
    StrongApproximationAt G (fun x => (fun H : X →L[ℝ] Y => (H : X → Y)) '' T x) a

/-- Algorithm 7.5.14, extending a finite successful run by its final point. -/
abbrev algorithm_7_5_14 (G : E → E) (T : E → Set (E →L[ℝ] E)) (x₀ : E) (x : ℕ → E) :=
  IsLinearModelTrajectory G T x₀ x

/-- **Theorem 7.5.15** of [facchinei2003finite]. All nearby linear Newton runs
exist and converge Q-superlinearly when every base-point model is invertible.
A strong model gives Q-quadratic convergence. -/
theorem theorem_7_5_15 {U : Set E} {G : E → E} {T : E → Set (E →L[ℝ] E)} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hroot : G a = 0) (hT : definition_7_5_13 G T a)
    (hreg : ∀ H ∈ T a, Function.Injective H) :
    ∃ δ > (0 : ℝ), ball a δ ⊆ U ∧
      ∀ x₀ ∈ ball a δ, (∃ x, algorithm_7_5_14 G T x₀ x) ∧
        ∀ x, algorithm_7_5_14 G T x₀ x → (∀ k, x k ∈ ball a δ) ∧
          ConvergesSuperlinearly x a ∧
          (definition_7_5_13_strong G T a → ConvergesWithOrder x a 2) := by
  obtain ⟨C, hC, hreg'⟩ :=
    exists_eventually_uniformly_invertible_linearModels (hT.compact a) hT.upperHemicontinuousAt hreg
  have hinv : ∀ᶠ x in 𝓝 a, ∀ A ∈ T x, ∃ e : E ≃L[ℝ] E,
      (e : E →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C := hreg'.mono fun x hx A hA => by
    obtain ⟨e, he, _, hinv⟩ := hx A hA
    exact ⟨e, he, hinv⟩
  obtain ⟨δ, hδ, hb, hrun, _⟩ :=
    exists_linearModelTrajectory_and_convergence hroot hT.approximation (hU.mem_nhds ha) hC hinv
  refine ⟨δ, hδ, hb, fun x₀ hx₀ => ⟨(hrun x₀ hx₀).1, fun x hx => ?_⟩⟩
  obtain ⟨hb', hr, hs⟩ := (hrun x₀ hx₀).2 x hx
  exact ⟨hb', hr, fun hS => hs hS.2⟩

end FacchineiPang.Chapter07
