/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.Copositive
import Numlib.Optimization.Constrained.ParametricDisplacement

/-!
# Linear displacement under strict copositivity of the Lagrangian Jacobians
-/

open Bornology Constrained ContinuousLinearMap ConvexAnalysis Filter InnerProductSpace
  Metric Set Topology
open scoped RealInnerProductSpace

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

/-- The local estimate (5.4.10) in **Theorem 5.4.4** of [facchinei2003finite].
Only fixed-slice differentiability of the VI field is needed. Its parameter
variation is absorbed into an additional shift in the directional AVI. -/
theorem theorem_5_4_4_local_bound_of_strict_copositivity
    {g : Fin k → E × P → ℝ} {F : E × P → E} {x : E} {p₀ : P} {δ L : ℝ}
    (hF : DifferentiableAt ℝ (fun y : E => F (y, p₀)) x)
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (x, p₀))
    (hδ : 0 < δ) (hL : 0 ≤ L)
    (hPar : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ parametricInequalityFeasible g p ∩ ball x δ,
      ‖F (y, p) - F (y, p₀)‖ ≤ L * ‖p - p₀‖)
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      (parametricInequalityFeasible g p₀) x)
    (hM : IsMFCQPoint (fun (_ : Fin 0) (_ : E) => 0) (fun i y => g i (y, p₀)) x)
    (hCop : ∀ ell ∈ inequalityMultiplierSet {i | g i (x, p₀) = 0}
        (fun i => partialGradient (g i) (x, p₀)) (F (x, p₀)),
      (fderiv ℝ (fun y => F (y, p₀) + ∑ i, ell i • partialGradient (g i) (y, p₀)) x
        ).toLinearMap.IsStrictlyCopositiveOn
          (criticalConeAt (parametricInequalityFeasible g p₀) x (-F (x, p₀)))) :
    ∃ c > (0 : ℝ), ∃ N ∈ 𝓝 x, ∀ᶠ p in 𝓝 p₀,
      ∀ y ∈ N, IsVariationalInequalitySolution (fun w => F (w, p)) 0 0
        (parametricInequalityFeasible g p) y → ‖y - x‖ ≤ c * ‖p - p₀‖ := by
  refine exists_local_displacement_bound_of_zero_homogeneous_avi hF hg hδ hL hPar hx hM ?_
  intro ell hell w hw
  by_contra hwn
  obtain ⟨hwC, hwVI⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hw
  have hz : (0 : E) ∈ criticalConeAt (parametricInequalityFeasible g p₀) x (-F (x, p₀)) := by
    refine ⟨?_, by simp⟩
    change (0 : E) ∈ posTangentConeAt (inequalityFeasible (fun i y => g i (y, p₀))) x
    have hg₀ (i : Fin k) : DifferentiableAt ℝ (fun y : E => g i (y, p₀)) x :=
      (hg i).differentiableAt (by decide) |>.comp x
        (differentiableAt_id.prodMk (differentiableAt_const p₀))
    rw [posTangentConeAt_inequalityFeasible_eq_of_isMFCQPoint hg₀ hM]
    intro i _
    simp
  have hh := hwVI 0 hz
  simp only [zero_sub, inner_neg_right, neg_nonneg] at hh
  exact (not_lt_of_ge hh) (hCop ell hell w hwC hwn)

end FacchineiPang.Chapter05
