/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Currying and transposing finite product measures
-/

open Set

namespace MeasureTheory

/-- Currying a finite product indexed by pairs gives the iterated product of its factors. -/
theorem measurePreserving_curry {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : ι → κ → Measure α) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α)
      (Measure.pi fun p : ι × κ ↦ μ p.1 p.2)
      (Measure.pi fun i ↦ Measure.pi (μ i)) := by
  let e := MeasurableEquiv.curry ι κ α
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [e.symm.map_apply]
  have he : e.symm ⁻¹' pi univ s = pi univ (fun i ↦ pi univ (fun j ↦ s (i, j))) := by
    ext f
    simp [e, MeasurableEquiv.coe_curry_symm, Function.uncurry]
  rw [he, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

/-- Transposition exchanges the two index sets of an iterated finite product measure. -/
theorem measurePreserving_piTranspose {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : ι → κ → Measure α) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (fun (x : ι → κ → α) j i ↦ x i j)
      (Measure.pi fun i ↦ Measure.pi (μ i))
      (Measure.pi fun j ↦ Measure.pi (fun i ↦ μ i j)) := by
  have h := (measurePreserving_curry (fun j i ↦ μ i j)).comp
    ((measurePreserving_piCongrLeft (fun p : κ × ι ↦ μ p.2 p.1) (Equiv.prodComm ι κ)).comp
      (measurePreserving_curry μ).symm)
  convert h using 1
  rfl

end MeasureTheory
