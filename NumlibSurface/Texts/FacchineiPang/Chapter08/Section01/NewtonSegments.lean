/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 8.1. Inverse images of Newton segments
-/

open Metric Set
open scoped NNReal

namespace FacchineiPang.Chapter08

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U V : Set E}

/-- **Proposition 8.1.6** of [facchinei2003finite]. The inverse chart
lifts the truncated Newton segment uniquely and with a Lipschitz bound.
The target ball includes the truncated endpoint. -/
theorem proposition_8_1_6 (A : U ≃ₜ V) (x : U) {K : ℝ≥0} (hA : LipschitzWith K A.symm)
    {ε : ℝ} (_hε : 0 < ε) (hx : (A x : E) ≠ 0) (hV : closedBall (A x : E) ε ⊆ V) :
    let τ := min (ε / ‖(A x : E)‖) 1
    ∃! p : Icc (0 : ℝ) τ → U,
      (∃ L : ℝ≥0, LipschitzWith L p) ∧
      (∀ t : Icc (0 : ℝ) τ, (t : ℝ) = 0 → p t = x) ∧
      ∀ t : Icc (0 : ℝ) τ, (A (p t) : E) = (1 - (t : ℝ)) • (A x : E) := by
  let z : E := A x
  let τ := min (ε / ‖z‖) 1
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr hx
  have hq (t : Icc (0 : ℝ) τ) : (1 - (t : ℝ)) • z ∈ V := by
    apply hV
    rw [mem_closedBall, dist_eq_norm,
      show (1 - (t : ℝ)) • z - z = - ((t : ℝ) • z) by rw [sub_smul, one_smul]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (le_div_iff₀ hz).mp (t.property.2.trans (min_le_left _ _))
  let q (t : Icc (0 : ℝ) τ) : V := ⟨(1 - (t : ℝ)) • z, hq t⟩
  let p (t : Icc (0 : ℝ) τ) : U := A.symm (q t)
  let L : ℝ≥0 := ⟨‖z‖, norm_nonneg _⟩
  have hLip : LipschitzWith L q := LipschitzWith.of_dist_le_mul fun t s ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm]
    change ‖(1 - (t : ℝ)) • z - (1 - (s : ℝ)) • z‖ ≤ ‖z‖ * dist (t : ℝ) s
    rw [← sub_smul, show (1 - (t : ℝ)) - (1 - (s : ℝ)) = (s : ℝ) - t by ring,
      norm_smul, Real.norm_eq_abs, Real.dist_eq, abs_sub_comm (s : ℝ) (t : ℝ), mul_comm]
  change ∃! p : Icc (0 : ℝ) τ → U, _
  refine ⟨p, ⟨⟨K * L, hA.comp hLip⟩, ?_, ?_⟩, ?_⟩
  · intro t ht
    have he : q t = A x := by
      apply Subtype.ext
      change (1 - (t : ℝ)) • z = z
      simp [ht]
    simp [p, he]
  · intro t
    exact congrArg Subtype.val (A.apply_symm_apply (q t))
  · rintro k ⟨_, _, hk⟩
    funext t
    apply A.injective
    apply Subtype.ext
    simpa only [p, A.apply_symm_apply] using hk t

/-- The open target ball in the printed Proposition 8.1.6 can omit the
truncated segment endpoint even for the identity chart. -/
theorem counterexample_8_1_6_open_target :
    let U := ball (1 : ℝ) 1
    let x : U := ⟨1, mem_ball_self (by norm_num)⟩
    let A := Homeomorph.refl U
    (A x : ℝ) ≠ 0 ∧ LipschitzWith 1 A.symm ∧ ball (A x : ℝ) 1 ⊆ U ∧
    ¬ ∃ p : Icc (0 : ℝ) (min (1 / ‖(A x : ℝ)‖) 1) → U,
      ∀ t : Icc (0 : ℝ) (min (1 / ‖(A x : ℝ)‖) 1),
        (A (p t) : ℝ) = (1 - (t : ℝ)) • (A x : ℝ) := by
  dsimp only
  refine ⟨one_ne_zero, LipschitzWith.id, Subset.rfl, ?_⟩
  rintro ⟨p, hp⟩
  let t : Icc (0 : ℝ) (min (1 / ‖(1 : ℝ)‖) 1) := ⟨1, by norm_num⟩
  have he : (p t : ℝ) = 0 := by simpa [t] using hp t
  have hmem := (p t).property
  change (p t : ℝ) ∈ ball (1 : ℝ) 1 at hmem
  rw [he, mem_ball, Real.dist_eq] at hmem
  norm_num at hmem

end FacchineiPang.Chapter08
