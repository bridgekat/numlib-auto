/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.LevelPathConvergence

/-!
# Path Newton convergence on the initial residual sublevel
-/

open Bornology Filter Newton Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter08

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E} {A : E → Set (E → E)} {x₀ : E} {ρ γ r : ℝ} {K : ℝ≥0}

omit [FiniteDimensional ℝ E] in
/-- **Algorithm 8.1.9** of [facchinei2003finite]. The search tests the dyadic
fractions of the maximal continuous model lift cutoff in decreasing order.
A terminating zero is repeated to represent the run as a sequence. -/
abbrev algorithm_8_1_9 (G : E → E) (A : E → Set (E → E)) (γ : ℝ) (u : ℕ → E) : Prop :=
  IsLevelPathRun G A γ u

/-- **Theorem 8.1.11** of [facchinei2003finite] with a common forward
model remainder and the local convergence conclusion. The maximal lift is
continuous and is controlled by the common inverse bound on its initial
chart. A common small
forward remainder supplies finite Armijo acceptance and part (a).
For part (b), boundedness gives convergence to a zero. Pointwise Newton
approximation gives the superlinear rate and a common quadratic model
error gives the quadratic rate. The uniqueness clause for the zero
requires an additional hypothesis, since the initial sublevel can have
multiple components. -/
theorem theorem_8_1_11_of_common_forward_remainder
    (hG : Continuous G) (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r ≤ ρ) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hA : ∀ a, ‖G a‖ ≤ ‖G x₀‖ → ApproximationAt G A a)
    (h : DampedChartRemainderOn G A {y | ‖G y‖ ≤ ‖G x₀‖} ρ K γ r) :
    (∃ u, u 0 = x₀ ∧ algorithm_8_1_9 G A γ u) ∧
      ∀ u, u 0 = x₀ → algorithm_8_1_9 G A γ u →
        Tendsto (fun k ↦ ‖G (u k)‖) atTop (𝓝 0) ∧
        (IsBounded {y | ‖G y‖ ≤ ‖G x₀‖} →
          ∃ a, G a = 0 ∧ ConvergesSuperlinearly u a ∧
            (UniformNonsingularStrongApproximationOn G A {y | ‖G y‖ ≤ ‖G x₀‖} →
              ConvergesWithOrder u a 2) ∧
            ((∀ a b, G a = 0 → G b = 0 → a = b) → ∀ y, G y = 0 → y = a)) := by
  refine ⟨exists_levelPathRun hρ hr hrρ hγ h, fun u hu₀ hu ↦ ?_⟩
  subst x₀
  have hres := hu.residual_tendsto_zero hρ hr hrρ hγ h
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mp hres, fun hb ↦ ?_⟩
  obtain ⟨a, ha, hrate, hstrong⟩ := hu.converges_to_zero hG hρ hr hrρ hγ h hA hb
  exact ⟨a, ha, hrate, hstrong, fun hu y hy ↦ hu y a hy ha⟩

end FacchineiPang.Chapter08
