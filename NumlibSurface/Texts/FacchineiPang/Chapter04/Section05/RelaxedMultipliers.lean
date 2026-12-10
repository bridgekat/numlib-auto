/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Mul
import Numlib.Analysis.InnerProductSpace.Projection.RelaxedMultipliers

/-!
# Relaxed projection KKT multipliers under the source CRCQ
-/

open Constrained Filter Set Topology

namespace FacchineiPang.Chapter04

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The nonemptiness claim in **Lemma 4.5.4** of [facchinei2003finite] when
original projection multipliers exist locally. -/
theorem lemma_4_5_4_nonempty_of_eventually_hasProjectionMultiplier
    (g : Fin m → E → ℝ) (x : E) (hM : ∀ᶠ y in 𝓝 x, HasProjectionMultiplier g y) :
    ∀ᶠ y in 𝓝 x, (relaxedProjectionMultiplierSet g x y).Nonempty :=
  eventually_nonempty_relaxedProjectionMultiplierSet g x hM

/-- The nonemptiness conclusion of **Lemma 4.5.4** of [facchinei2003finite]
can fail for the feasible-neighborhood CRCQ from Section 3.2. The
single squared-norm inequality has singleton feasible set. At every nonzero
input its normal residual is nonzero and its sole gradient is zero. -/
theorem relaxedProjectionMultiplierSet_empty_under_source_crcq :
    ∃ (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      (∀ j, ContDiff ℝ 2 (g j)) ∧ (∀ j, ConvexOn ℝ univ (g j)) ∧
      IsInequalityCRCQPoint g (bestApprox (inequalityFeasible g) x) ∧
      ¬ (∀ᶠ y in 𝓝 x, (relaxedProjectionMultiplierSet g x y).Nonempty) := by
  let V := EuclideanSpace ℝ (Fin 1)
  let g : Fin 1 → V → ℝ := fun _ y ↦ ‖y‖ ^ 2
  let x : V := WithLp.toLp 2 fun _ ↦ 1
  have hx : x ≠ 0 := by
    intro h
    have he := congrArg (fun y : V ↦ y 0) h
    norm_num [x] at he
  have hK : inequalityFeasible g = {(0 : V)} := by
    ext y
    constructor
    · intro hy
      have h : ‖y‖ ^ 2 ≤ 0 := hy 0
      exact mem_singleton_iff.mpr (norm_eq_zero.mp ((sq_eq_zero_iff).mp
        (le_antisymm h (sq_nonneg _))))
    · rintro (rfl : y = 0)
      intro j
      simp [g]
  have hp : bestApprox (inequalityFeasible g) x = 0 := by
    rw [hK]
    exact (bestApprox_eq_iff (singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)).mpr ⟨mem_singleton 0, by
        intro y hy
        rw [mem_singleton_iff.mp hy, sub_self, inner_zero_right]⟩
  have hgrad (j : Fin 1) : gradient (g j) 0 = 0 := by
    change gradient (fun y : V ↦ ‖y‖ ^ 2) 0 = 0
    rw [gradient, fderiv_norm_sq_apply]
    simp
  refine ⟨g, x, fun _ ↦ contDiff_norm_sq ℝ,
    fun _ ↦ (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2, ?_, ?_⟩
  · rw [hp]
    refine ⟨by rw [hK]; exact mem_singleton 0, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin (s := inequalityFeasible g) (a := 0)] with q hq
    change q ∈ inequalityFeasible g at hq
    rw [hK, mem_singleton_iff] at hq
    subst q
    exact fun _ _ ↦ rfl
  · intro h
    obtain ⟨l, hl⟩ := mem_of_mem_nhds h
    rw [relaxedProjectionMultiplierSet_self] at hl
    have hbalance := hl.2.2
    rw [hp, sub_zero] at hbalance
    exact hx (by simpa only [hgrad, smul_zero, Finset.sum_const_zero] using hbalance.symm)

end FacchineiPang.Chapter04
