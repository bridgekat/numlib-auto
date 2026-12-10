/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.PiecewiseSmooth
import NumlibSurface.Texts.FacchineiPang.Chapter04.Section05.PiecewiseSmooth

/-!
# Piecewise smooth Newton iteration

For the method in §7.2.1 of [facchinei2003finite], every active piece near the
base point is active at the base point and supplies an invertible Jacobian.
-/

open Set Filter Metric Topology
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {n k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Algorithm 7.2.14** of [facchinei2003finite]. At every iterate the Newton step
solves the linear equation for any chosen active Jacobian. A finite trajectory is
continued by the constant root when it terminates. -/
abbrev algorithm_7_2_14 (G : E → E) (P : Fin k → E → E) :=
  Newton.IsLinearModelTrajectory G (Newton.activeJacobians G P (fun i ↦ fderiv ℝ (P i)))

/-- **Theorem 7.2.15** of [facchinei2003finite]. Every admissible trajectory near the
root converges superlinearly, with quadratic convergence for locally Lipschitz
active Jacobians. The trajectory is unique for prescribed active piece choices. -/
theorem theorem_7_2_15 {G : E → E} {P : Fin k → E → E} {Ω : Set E} {a : E}
    (hΩ : IsOpen Ω) (haΩ : a ∈ Ω) (hG : IsPiecewiseC1WithOn G P Ω) (ha : G a = 0)
    (hreg : ∀ i ∈ activePieces G P a, IsUnit (fderiv ℝ (P i) a)) :
    ∃ δ > 0, ball a δ ⊆ Ω ∧
      (∀ x₀ ∈ ball a δ, (∃ x, algorithm_7_2_14 G P x₀ x) ∧
        (∀ x, algorithm_7_2_14 G P x₀ x → (∀ j, x j ∈ ball a δ) ∧
          ConvergesSuperlinearly x a ∧
          ((∀ i ∈ activePieces G P a, ∃ U ∈ 𝓝 a, ∃ L : ℝ≥0,
            LipschitzOnWith L (fderiv ℝ (P i)) U) → ConvergesWithOrder x a 2))) ∧
      (∀ s : ℕ → E → Fin k, (∀ j x, x ∈ ball a δ → s j x ∈ activePieces G P x) →
        ∀ x₀ ∈ ball a δ, ∃! x,
          Newton.IsLinearModelTrajectoryFor G (fun j x ↦ fderiv ℝ (P (s j x)) x) x₀ x) := by
  let J (i : Fin k) := fderiv ℝ (P i)
  have hp (i : Fin k) : ContinuousOn (P i) Ω := (hG.2 i).continuousOn
  have hJ (i : Fin k) : ContinuousOn (J i) Ω :=
    (hG.2 i).continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  have hderiv (i : Fin k) (x : E) (hx : x ∈ Ω) : HasFDerivAt (P i) (J i x) x :=
    ((hG.2 i x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num) |>.hasFDerivAt
  have happ := Newton.approximationAt_activeJacobians hG.1 hΩ haΩ hJ hderiv
  obtain ⟨K, hK, hinv⟩ :=
    Newton.eventually_uniformly_invertible_activeJacobians hG.1 hΩ haΩ hp hJ hreg
  obtain ⟨δ, hδ, hδΩ, hconv, huniq⟩ :=
    Newton.exists_linearModelTrajectory_and_convergence ha happ (hΩ.mem_nhds haΩ) hK hinv
  refine ⟨δ, hδ, hδΩ, fun x₀ hx₀ ↦ ?_, fun s hs x₀ hx₀ ↦ ?_⟩
  · obtain ⟨hex, hrate⟩ := hconv x₀ hx₀
    refine ⟨hex, fun x hx ↦ ?_⟩
    obtain ⟨hball, hs, hq⟩ := hrate x hx
    exact ⟨hball, hs, fun hLip ↦
      hq (Newton.strongApproximationAt_activeJacobians hG.1 hΩ haΩ hderiv hLip)⟩
  · exact huniq (fun j x ↦ J (s j x) x) (fun j x hx ↦ mem_image_of_mem _ (hs j x hx)) x₀ hx₀

end FacchineiPang.Chapter07
