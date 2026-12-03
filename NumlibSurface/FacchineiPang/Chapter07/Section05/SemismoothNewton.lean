/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.SemismoothModels
import NumlibSurface.FacchineiPang.Chapter07.Section05.LinearApproximation

/-!
# Section 7.5. Semismooth Newton steps
-/

open Filter Metric Newton Set Topology

namespace FacchineiPang.Chapter07

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 7.5.16** of [facchinei2003finite]. Near the point of
semismoothness, the Bouligand subdifferential is a linear Newton
approximation and is strong if the function is strongly semismooth. -/
theorem proposition_7_5_16 {U : Set E} {G : E → F} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a) :
    ∃ V ∈ 𝓝 a, V ⊆ U ∧ ∃ T : E → Set (E →L[ℝ] F),
      (∀ x ∈ V, T x = limitingJacobianWithin G U x) ∧ definition_7_5_13 G T a ∧
        (IsStronglySemismoothAt G a → definition_7_5_13_strong G T a) := by
  classical
  obtain ⟨K, W, hW, hK⟩ := hG.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (hU.mem_nhds ha))
  have hV := hball.trans inter_subset_right
  have hs := isLinearApproximationAt_localizedJacobian hU isOpen_ball hV
    (mem_ball_self hr) (hK.mono (hball.trans inter_subset_left)) hG false
  refine ⟨ball a r, ball_mem_nhds a hr, hV, localizedJacobian G U (ball a r) false,
    fun x hx => by simp [localizedJacobian, hx], hs.1, fun h => ⟨hs.1, hs.2 h⟩⟩

/-- Algorithm 7.5.1 with terminal zeros continued by the same point. -/
abbrev algorithm_7_5_1 (G : E → E) (U : Set E) (x₀ : E) (x : ℕ → E) :=
  IsLinearModelTrajectory G (clarkeJacobianWithin G U) x₀ x

/-- **Theorem 7.5.3** of [facchinei2003finite]. Nonsingularity of the Clarke
Jacobians at a semismooth zero guarantees local Newton convergence and the
superlinear or quadratic rate for the corresponding remainder order. -/
theorem theorem_7_5_3 {U : Set E} {G : E → E} {a : E}
    (hU : IsOpen U) (ha : a ∈ U) (hG : IsSemismoothAt G a) (hroot : G a = 0)
    (hreg : ∀ A ∈ clarkeJacobianWithin G U a, Function.Injective A) :
    ∃ δ > (0 : ℝ), ball a δ ⊆ U ∧
      ∀ x₀ ∈ ball a δ, (∃ x, algorithm_7_5_1 G U x₀ x) ∧
        ∀ x, algorithm_7_5_1 G U x₀ x → (∀ k, x k ∈ ball a δ) ∧
          ConvergesSuperlinearly x a ∧
          (IsStronglySemismoothAt G a → ConvergesWithOrder x a 2) := by
  classical
  obtain ⟨K, W, hW, hK⟩ := hG.1.self_of_nhds.hasBouligandDerivativeAt.1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (hU.mem_nhds ha))
  have hV := hball.trans inter_subset_right
  let J := clarkeJacobianWithin G U
  let T := localizedJacobian G U (ball a r) true
  let M (S : E → Set (E →L[ℝ] E)) (x : E) := (fun H : E →L[ℝ] E => (H : E → E)) '' S x
  have hT : IsLinearApproximationAt G T a ∧
      (IsStronglySemismoothAt G a → StrongApproximationAt G (M T) a) :=
    isLinearApproximationAt_localizedJacobian hU isOpen_ball hV
      (mem_ball_self hr) (hK.mono (hball.trans inter_subset_left)) hG true
  have heq (x : E) (hx : x ∈ ball a r) : T x = J x := by
    simp [T, J, localizedJacobian, hx]
  have hmodel : ApproximationAt G (M J) a := by
    obtain ⟨μ, hμ, hμ0, hμpos, hbound⟩ := hT.1.approximation
    refine ⟨μ, hμ, hμ0, hμpos, ?_⟩
    filter_upwards [hbound, ball_mem_nhds a hr] with x hx hxB
    simpa only [M, heq x hxB] using hx
  have hstrong (h : IsStronglySemismoothAt G a) : StrongApproximationAt G (M J) a := by
    obtain ⟨C, hC, hbound⟩ := hT.2 h
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound, ball_mem_nhds a hr] with x hx hxB
    simpa only [M, heq x hxB] using hx
  obtain ⟨C, hC, hreg'⟩ := exists_eventually_uniformly_invertible_linearModels
    (hT.1.compact a) hT.1.upperHemicontinuousAt
    (by rw [heq a (mem_ball_self hr)]; exact hreg)
  have hinv : ∀ᶠ x in 𝓝 a, ∀ A ∈ J x, ∃ e : E ≃L[ℝ] E,
      (e : E →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ C := by
    filter_upwards [hreg', ball_mem_nhds a hr] with x hx hxB
    intro A hA
    obtain ⟨e, he, _, hi⟩ := hx A ((heq x hxB).symm ▸ hA)
    exact ⟨e, he, hi⟩
  obtain ⟨δ, hδ, hb, hrun, _⟩ :=
    exists_linearModelTrajectory_and_convergence hroot hmodel (hU.mem_nhds ha) hC hinv
  refine ⟨δ, hδ, hb, fun x₀ hx₀ => ⟨(hrun x₀ hx₀).1, fun x hx => ?_⟩⟩
  obtain ⟨hb', hrate, hquad⟩ := (hrun x₀ hx₀).2 x hx
  exact ⟨hb', hrate, fun hS => hquad (hstrong hS)⟩

end FacchineiPang.Chapter07
