/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Optimization.Constrained.ParametricMultiplierStability

/-!
# Sensitivity of the inequality multipliers
-/

open Constrained Filter InnerProductSpace Set Topology

namespace FacchineiPang.Chapter05

variable {n m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 5.4.3** of [facchinei2003finite]. Under the
inequality-only MFCQ, the nearby multiplier sets are nonempty and have
a uniform one-sided bound in terms of the field change and changes to
the gradients of constraints active at the reference point. -/
theorem proposition_5_4_3 {g : Fin k → E × P → ℝ} {F : E × P → E} {x : E} {p₀ : P}
    (hx : IsVariationalInequalitySolution (fun y => F (y, p₀)) 0 0
      {y | ∀ i, g i (y, p₀) ≤ 0} x)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) (x, p₀)) (hF : ContinuousAt F (x, p₀))
    (hm : IsMFCQPoint (fun i : Fin 0 => Fin.elim0 i) (fun i y => g i (y, p₀)) x) :
    let I (q : E × P) := {i | g i q = 0}
    let A (q : E × P) := fun i => partialGradient (g i) q
    let S (q : E × P) := inequalityMultiplierSet (I q) (A q) (F q)
    let R (q : E × P) := ‖F q - F (x, p₀)‖ +
      ∑ i with g i (x, p₀) = 0, ‖A q i - A (x, p₀) i‖
    ∃ c > (0 : ℝ), ∃ N ∈ 𝓝 x, ∃ W ∈ 𝓝 p₀, ∀ y ∈ N, ∀ p ∈ W,
      IsVariationalInequalitySolution (fun z => F (z, p)) 0 0 {z | ∀ i, g i (z, p) ≤ 0} y →
      (S (y, p)).Nonempty ∧ ∀ ell ∈ S (y, p), ∃ μ ∈ S (x, p₀), ‖ell - μ‖ ≤ c * R (y, p) := by
  obtain ⟨_, _, v, _, hv⟩ := isMFCQPoint_iff_direction.mp hm
  have hd : ∃ v : E, ∀ i, g i (x, p₀) = 0 →
      inner ℝ (partialGradient (g i) (x, p₀)) v < 0 := by
    refine ⟨v, fun i hi => ?_⟩
    simpa only [partialGradient, inner_gradient_left] using hv i hi
  obtain ⟨c, hc, hnear⟩ := eventually_parametric_viInequalityMultipliers_close hx hg hF hd
  obtain ⟨N, hN, W, hW, hNW⟩ := mem_nhds_prod_iff.mp hnear
  exact ⟨c, hc, N, hN, W, hW, fun y hy p hp => hNW (show (y, p) ∈ N ×ˢ W from ⟨hy, hp⟩)⟩

end FacchineiPang.Chapter05
