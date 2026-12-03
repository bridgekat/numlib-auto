/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.NormalizedValue
import Numlib.Topology.Order.SummableDescent

/-!
# Normalized D-gap limits and summable descent for bounded feasible sets
-/

open Filter Set Topology

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Lemma 10.4.20** of [facchinei2003finite].
The normalized D-gap has a two-variable limit, which bounds the possible
increase after updating both weights. -/
theorem lemma_10_4_20 {K : Set E} (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (F : E → E) (x : E) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hab : a₀ < b₀) :
    let θ := DGap.value K LinearMap.id F
    let l : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ atTop
    let d := ‖x - bestApprox K x‖ ^ 2 / 2
    Tendsto (fun p : ℝ × ℝ => θ p.1 p.2 x / (p.2 - p.1)) l (𝓝 d) ∧
      d ≤ θ a₀ b₀ x / (b₀ - a₀) ∧
      ∀ η > 0, ∃ a b, 0 < a ∧ a ≤ a₀ / 2 ∧ 2 * b₀ ≤ b ∧
        θ a b x / (b - a) ≤ θ a₀ b₀ x / (b₀ - a₀) + η := by
  dsimp only
  refine ⟨?_, ?_, fun η hη =>
    DGap.exists_small_large_weights_normalized_value_le
      hne hcomp.isClosed hconv hcomp.isBounded ha₀ hab hη⟩
  · have hfst : Tendsto (fun p : ℝ × ℝ => p.1) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝[>] (0 : ℝ)) :=
      tendsto_fst
    have hsnd : Tendsto (fun p : ℝ × ℝ => p.2) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) atTop :=
      tendsto_snd
    exact DGap.tendsto_normalized_value_small_large_weights hne hcomp.isClosed hconv
      hcomp.isBounded (hfst.mono_right nhdsWithin_le_nhds) hsnd
      (hfst.eventually self_mem_nhdsWithin)
  · have hl := (DGap.value_residualNorm_bounds hne hcomp.isClosed hconv ha₀ hab F x).2.2
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    convert hl using 1
    ring

/-- **Lemma 10.4.21** of [facchinei2003finite].
A nonnegative sequence converges if its increments are bounded above by
a summable sequence. -/
theorem lemma_10_4_21 {δ η : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    (hstep : ∀ k, δ (k + 1) ≤ δ k + η k) (hη : Summable η) :
    ∃ d, Tendsto δ atTop (𝓝 d) :=
  exists_tendsto_of_nonneg_of_le_add_summable hδ hstep hη

end FacchineiPang.Chapter10
