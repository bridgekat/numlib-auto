/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Sobolev.AxisBoxExtension
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Interior velocity nodes of a four-brick plate with one attached unit brick -/

namespace ElmanSilvesterWathen.Chapter03

open EuclideanSpace Set TopologicalSpace

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The four-brick plate and one attached unit brick form this open domain.
The second box also contains the common open face. -/
def stokesBrickPlateAppendDomain : Opens V :=
  axisBox (fun _ => 0) ![1, 2, 2] ⊔ axisBox (fun _ => 0) ![2, 1, 1]

/-- The three physical quadratic nodes of a unit interval. -/
def stokesUnitIntervalQ2Node : Fin 3 → ℝ := ![0, 1 / 2, 1]

/-- The global physical position of a quadratic node of the attached brick. -/
def stokesBrickAppendNode (a : Fin 3 → Fin 3) : V :=
  WithLp.toLp 2 (fun i => (if i = 0 then 1 else 0) + stokesUnitIntervalQ2Node (a i))

private theorem unitIntervalQ2Node_nonneg (a : Fin 3) : 0 ≤ stokesUnitIntervalQ2Node a := by
  fin_cases a <;> norm_num [stokesUnitIntervalQ2Node]

private theorem unitIntervalQ2Node_lt_one (a : Fin 3) :
    stokesUnitIntervalQ2Node a < 1 ↔ a ≠ 2 := by
  fin_cases a <;> norm_num [stokesUnitIntervalQ2Node]

private theorem unitIntervalQ2Node_strictInterior (a : Fin 3) :
    0 < stokesUnitIntervalQ2Node a ∧ stokesUnitIntervalQ2Node a < 1 ↔ a = 1 := by
  fin_cases a <;> norm_num [stokesUnitIntervalQ2Node]

/-- The attached brick has only two nodes interior to the full patch.
Both tangential coordinates are midpoints. The thin coordinate is either
on the attaching face or at the midpoint of the added cell. -/
theorem stokesBrickAppendNode_mem_domain_iff (a : Fin 3 → Fin 3) :
    stokesBrickAppendNode a ∈ (stokesBrickPlateAppendDomain : Set V) ↔
      a 0 ≠ 2 ∧ a 1 = 1 ∧ a 2 = 1 := by
  change stokesBrickAppendNode a ∈
    ((axisBox (fun _ => 0) (![1, 2, 2] : Fin 3 → ℝ) : Set V) ∪
      (axisBox (fun _ => 0) (![2, 1, 1] : Fin 3 → ℝ) : Set V)) ↔ _
  rw [mem_union]
  change ((stokesBrickAppendNode a ∈ axisBox (fun _ => 0) ![1, 2, 2]) ∨
    (stokesBrickAppendNode a ∈ axisBox (fun _ => 0) ![2, 1, 1])) ↔ _
  rw [mem_axisBox, mem_axisBox]
  have h₀ : stokesBrickAppendNode a 0 = 1 + stokesUnitIntervalQ2Node (a 0) := by
    simp [stokesBrickAppendNode]
  have h₁ : stokesBrickAppendNode a 1 = stokesUnitIntervalQ2Node (a 1) := by
    norm_num [stokesBrickAppendNode]
  have h₂ : stokesBrickAppendNode a 2 = stokesUnitIntervalQ2Node (a 2) := by
    norm_num [stokesBrickAppendNode]
  have hn : ¬ ∀ i, 0 < stokesBrickAppendNode a i ∧
      stokesBrickAppendNode a i < (![1, 2, 2] : Fin 3 → ℝ) i := by
    intro h
    have hz := (h 0).2
    change stokesBrickAppendNode a 0 < 1 at hz
    rw [h₀] at hz
    linarith only [hz, unitIntervalQ2Node_nonneg (a 0)]
  rw [or_iff_right hn]
  constructor
  · intro h
    refine ⟨(unitIntervalQ2Node_lt_one (a 0)).1 ?_, ?_, ?_⟩
    · have hz := (h 0).2
      change stokesBrickAppendNode a 0 < 2 at hz
      rw [h₀] at hz
      linarith only [hz]
    · apply (unitIntervalQ2Node_strictInterior (a 1)).1
      have hz := h 1
      change 0 < stokesBrickAppendNode a 1 ∧ stokesBrickAppendNode a 1 < 1 at hz
      simpa only [h₁] using hz
    · apply (unitIntervalQ2Node_strictInterior (a 2)).1
      have hz := h 2
      change 0 < stokesBrickAppendNode a 2 ∧ stokesBrickAppendNode a 2 < 1 at hz
      simpa only [h₂] using hz
  · rintro ⟨ha, hb, hc⟩ i
    fin_cases i
    · change 0 < stokesBrickAppendNode a 0 ∧ stokesBrickAppendNode a 0 < 2
      rw [h₀]
      have hz := (unitIntervalQ2Node_lt_one (a 0)).2 ha
      exact ⟨by linarith only [unitIntervalQ2Node_nonneg (a 0)], by linarith only [hz]⟩
    · change 0 < stokesBrickAppendNode a 1 ∧ stokesBrickAppendNode a 1 < 1
      rw [h₁]
      exact (unitIntervalQ2Node_strictInterior (a 1)).2 hb
    · change 0 < stokesBrickAppendNode a 2 ∧ stokesBrickAppendNode a 2 < 1
      rw [h₂]
      exact (unitIntervalQ2Node_strictInterior (a 2)).2 hc

end
end ElmanSilvesterWathen.Chapter03
