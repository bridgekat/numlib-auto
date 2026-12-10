/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.DouglasRachford

/-!
# A Douglas–Rachford stopping state need not be an auxiliary zero
-/

open ConvexAnalysis Set
open scoped InnerProductSpace

namespace FacchineiPang.Chapter12

/-- With the zero operator and the normal cone of the singleton zero,
the second resolvent gives a sum zero immediately at the state one.
That state does not solve the auxiliary inclusion. -/
theorem theorem_12_4_3_stopping_counterexample :
    ∃ (A B : SetRel ℝ ℝ) (hB : IsMaximalMonotoneRel (innerₗ ℝ) B),
      IsMaximalMonotoneRel (innerₗ ℝ) A ∧
      (hB.resolvent zero_lt_one 1, 0) ∈ pointwiseSumRel A B ∧
      (1, 0) ∉ douglasRachfordRel A B 1 := by
  let A : SetRel ℝ ℝ := {p | p.2 = 0}
  let B : SetRel ℝ ℝ := {p | p.1 = 0}
  have hAmon : IsMonotoneRel (innerₗ ℝ) A := by
    intro p hp q hq
    change p.2 = 0 at hp
    change q.2 = 0 at hq
    simp [hp, hq]
  have hBmon : IsMonotoneRel (innerₗ ℝ) B := by
    intro p hp q hq
    change p.1 = 0 at hp
    change q.1 = 0 at hq
    simp [hp, hq]
  have hA := hAmon.isMaximalMonotoneRel_of_surjOn (c := 1) zero_lt_one
    (fun x _ ↦ ⟨(x, 0), rfl, by simp⟩)
  have hB := hBmon.isMaximalMonotoneRel_of_surjOn (c := 1) zero_lt_one
    (fun x _ ↦ ⟨(0, x), rfl, by simp⟩)
  have he : hB.resolvent zero_lt_one 1 = 0 :=
    (hB.mem_resolventRel_iff zero_lt_one 1 0).mp ⟨1, rfl, by simp⟩
  refine ⟨A, B, hB, hA, ?_, ?_⟩
  · rw [he]
    exact (zero_mem_pointwiseSumRel_iff (0 : ℝ)).mpr ⟨0, by simp [A], rfl⟩
  · intro h
    obtain ⟨u, b, hu, hb, hx⟩ := (zero_mem_douglasRachfordRel_iff zero_lt_one 1).mp h
    change u = 0 at hu
    change -b = 0 at hb
    have hb₀ := neg_eq_zero.mp hb
    norm_num [hu, hb₀] at hx

end FacchineiPang.Chapter12
