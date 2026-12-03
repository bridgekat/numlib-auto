/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Optimization.Optimality.ExactPenalty

/-!
# Exact penalization

Theorem 6.8.1 of [facchinei2003finite] identifies constrained minimizers
with minimizers of a sufficiently large penalty over a larger set.
-/

open Metric Set
open scoped NNReal

namespace FacchineiPang.Chapter06

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 6.8.1** of [facchinei2003finite]. A residual error bound
gives agreement of constrained and penalized minimizers for every
sufficiently large penalty parameter. -/
theorem theorem_6_8_1 {W X : Set E} {θ ψ : E → ℝ} {L : ℝ≥0}
    (hW : IsClosed W) (hX : IsClosed X) (hθ : LipschitzOnWith L θ X)
    (_hψ : ∀ x ∈ X, 0 ≤ ψ x) (hzero : ∀ x ∈ W ∩ X, ψ x = 0)
    {c : ℝ} (hc : 0 < c) (hb : ∀ x ∈ X, infDist x (W ∩ X) ≤ c * ψ x)
    (hne : {x ∈ W ∩ X | IsMinOn θ (W ∩ X) x}.Nonempty) :
    ∃ η₀ > (0 : ℝ), ∀ η ≥ η₀,
      {x ∈ W ∩ X | IsMinOn θ (W ∩ X) x} =
        {x ∈ X | IsMinOn (fun y ↦ θ y + η * ψ y) X x} := by
  let η₀ := c * (L : ℝ) + 1
  have hη₀ : c * (L : ℝ) < η₀ := lt_add_of_pos_right _ zero_lt_one
  refine ⟨η₀, (mul_nonneg hc.le L.coe_nonneg).trans_lt hη₀, fun η hη ↦ ?_⟩
  exact setOf_isMinOn_add_exactPenalty_eq (hW.inter hX) (hne.imp fun _ hx ↦ hx.1)
    inter_subset_right hθ hzero hc hb (hη₀.trans_le hη)

end FacchineiPang.Chapter06
