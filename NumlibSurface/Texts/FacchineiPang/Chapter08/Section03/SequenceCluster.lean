/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.MetricSpace.SequenceCluster
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 8.3. Sequential convergence and isolated accumulation points
-/

open Bornology Filter Metric Set Topology

namespace FacchineiPang.Chapter08

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Ostrowski's condition **(8.3.18)** of [facchinei2003finite]. -/
def equation_8_3_18 (x : ℕ → E) : Prop :=
  Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)

/-- **Theorem 8.3.9** of [facchinei2003finite]. The accumulation points
of a bounded sequence satisfying Ostrowski's condition form a nonempty,
closed, connected set. -/
theorem theorem_8_3_9 {x : ℕ → E} (hb : IsBounded (range x))
    (h : equation_8_3_18 x) :
    IsClosed {a | MapClusterPt a atTop x} ∧ IsConnected {a | MapClusterPt a atTop x} :=
  isConnected_setOf_mapClusterPt_of_step_tendsto_zero hb
    (by simpa only [dist_eq_norm, equation_8_3_18] using h)

/-- **Proposition 8.3.10** of [facchinei2003finite]. At an isolated
accumulation point, Ostrowski's condition, its restriction to subsequences
converging to that point, and convergence of the full sequence are equivalent. -/
theorem proposition_8_3_10 {x : ℕ → E} {a : E} (ha : MapClusterPt a atTop x)
    (hIso : ∃ R > 0, ∀ z, dist z a < R → MapClusterPt z atTop x → z = a) :
    (equation_8_3_18 x ↔ ∀ κ : ℕ → ℕ, StrictMono κ → Tendsto (x ∘ κ) atTop (𝓝 a) →
      Tendsto (fun k ↦ ‖x (κ k + 1) - x (κ k)‖) atTop (𝓝 0)) ∧
      (equation_8_3_18 x ↔ Tendsto x atTop (𝓝 a)) := by
  have hab (h : equation_8_3_18 x) (κ : ℕ → ℕ) (hκ : StrictMono κ)
      (_ : Tendsto (x ∘ κ) atTop (𝓝 a)) :
      Tendsto (fun k ↦ ‖x (κ k + 1) - x (κ k)‖) atTop (𝓝 0) := by
    unfold equation_8_3_18 at h
    exact h.comp hκ.tendsto_atTop
  have hbc (h : ∀ κ : ℕ → ℕ, StrictMono κ → Tendsto (x ∘ κ) atTop (𝓝 a) →
      Tendsto (fun k ↦ ‖x (κ k + 1) - x (κ k)‖) atTop (𝓝 0)) :
      Tendsto x atTop (𝓝 a) :=
    tendsto_of_isolated_mapClusterPt_of_subseq_steps ha hIso
      (fun κ hκ hlim ↦ by simpa only [dist_eq_norm] using h κ hκ hlim)
  have hca (h : Tendsto x atTop (𝓝 a)) : equation_8_3_18 x := by
    unfold equation_8_3_18
    simpa only [Function.comp_apply, dist_eq_norm, sub_self, norm_zero] using
      (h.comp (tendsto_add_atTop_nat 1)).dist h
  exact ⟨⟨hab, fun h ↦ hca (hbc h)⟩, ⟨fun h ↦ hbc (hab h), hca⟩⟩

end FacchineiPang.Chapter08
