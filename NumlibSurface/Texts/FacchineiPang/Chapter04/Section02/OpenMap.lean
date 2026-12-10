/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Numlib.Topology.Semicontinuity.SequentialLift

/-!
# Open maps and inverse sequential lifts

Section 4.2 of [facchinei2003finite] characterizes open maps by the lift of any
convergent sequence to a sequence converging to a specified point of a fiber.
The lower hemicontinuity condition uses eventual membership in the fibers.
-/

open Set Filter
open scoped Topology

namespace FacchineiPang.Chapter04

variable {n m : ℕ}

local notation "Rⁿ" => EuclideanSpace ℝ (Fin n)
local notation "Rᵐ" => EuclideanSpace ℝ (Fin m)
local notation "R¹" => EuclideanSpace ℝ (Fin 1)

/-- **Lemma 4.2.14** of [facchinei2003finite]. Openness on the domain (a) is equivalent to
lifting convergent sequences eventually at every graph point (b) and to lower hemicontinuity
of the inverse correspondence (c). Lower hemicontinuity in (c) is equivalent to eventual
fiber membership of the lift. An all-index lift would require the input sequence to lie in
the range at every index. -/
theorem lemma_4_2_14 (D : Set Rⁿ) (_hD : IsOpen D) (f : D → Rᵐ) :
    (IsOpenMap f ↔ ∀ x (y : ℕ → Rᵐ), Tendsto y atTop (𝓝 (f x)) →
      ∃ u : ℕ → D, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ k in atTop, f (u k) = y k) ∧
    (IsOpenMap f ↔ LowerHemicontinuous (fun y => f ⁻¹' {y})) :=
  ⟨isOpenMap_iff_exists_eventual_seq_lift, isOpenMap_iff_lowerHemicontinuous⟩

/-- The open inclusion of the positive half-line in one-dimensional Euclidean space
refutes the printed all-index lifting requirement preceding Lemma 4.2.14. A sequence
starting at zero and then constant at a positive vector converges to a point of the
image but has no lift at its first index. -/
theorem lemma_4_2_14_all_index_counterexample :
    let D : Set R¹ := {x | 0 < x 0}
    let f : D → R¹ := Subtype.val
    IsOpen D ∧ IsOpenMap f ∧
    ¬ (∀ x (y : ℕ → R¹), Tendsto y atTop (𝓝 (f x)) →
      ∃ u : ℕ → D, Tendsto u atTop (𝓝 x) ∧ ∀ k, f (u k) = y k) := by
  dsimp only
  have hc : Continuous (fun x : R¹ => x 0) := by fun_prop
  have hD : IsOpen {x : R¹ | 0 < x 0} := isOpen_lt continuous_const hc
  refine ⟨hD, hD.isOpenMap_subtype_val, fun hall => ?_⟩
  let one : R¹ := WithLp.toLp 2 (fun _ : Fin 1 => 1)
  let x : {x : R¹ | 0 < x 0} := ⟨one, by
    change (0 : ℝ) < 1
    exact zero_lt_one⟩
  let y : ℕ → R¹ := fun k => if k = 0 then 0 else one
  have hy : Tendsto y atTop (𝓝 (x : R¹)) := by
    have hconst : Tendsto (fun _ : ℕ => one) atTop (𝓝 (x : R¹)) := tendsto_const_nhds
    apply hconst.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk0 : k ≠ 0 := by omega
    simp [y, hk0]
  obtain ⟨u, _, heq⟩ := hall x y hy
  have hu : 0 < (u 0).1 0 := (u 0).property
  have hzero : (u 0).1 = 0 := by simpa [y] using heq 0
  rw [hzero, PiLp.zero_apply] at hu
  exact (lt_irrefl _ hu)

end FacchineiPang.Chapter04
