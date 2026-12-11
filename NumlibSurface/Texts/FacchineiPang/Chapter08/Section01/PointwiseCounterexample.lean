/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Nonlinear.Newton.Model
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.NormNum

/-!
# Section 8.1. Pointwise model families and the path test
-/

open Bornology Filter Metric Set Topology
open scoped NNReal

namespace FacchineiPang.Chapter08

/-- Pointwise Newton approximation with a common inverse bound does
not imply the path descent claim of Lemma 8.1.7 or well-definedness in
Theorem 8.1.11. The identity residual has the reflection as its sole model
at the starting point, and has the identity model at all other points. -/
theorem counterexample_8_1_7_pointwise_models :
    ∃ A : ℝ → Set (ℝ → ℝ),
      (∀ a, Newton.ApproximationAt id A a) ∧
      (∀ a, ∀ M ∈ A a, Newton.HasModelChart M 1 1) ∧
      ∃ M ∈ A 1, ∀ γ > (0 : ℝ), ∀ t > (0 : ℝ), ∀ z : ℝ,
        1 + M (z - 1) = 1 - t → (1 - γ * t) * ‖(1 : ℝ)‖ < ‖z‖ := by
  classical
  let M (x d : ℝ) := if x = 1 then -d else d
  let A (x : ℝ) : Set (ℝ → ℝ) := {M x}
  refine ⟨A, ?_, ?_, M 1, mem_singleton _, ?_⟩
  · intro a
    refine ⟨fun _ ↦ 0, continuousAt_const, rfl, fun _ ↦ le_rfl, ?_⟩
    by_cases ha : a = 1
    · subst a
      apply Eventually.of_forall
      intro x
      refine ⟨singleton_nonempty _, ?_⟩
      intro N hN
      obtain rfl : N = M x := hN
      by_cases hx : x = 1
      · simp [M, hx]
      · simp [M, hx]
    · have hnear : ∀ᶠ x in 𝓝 a, x ≠ 1 :=
        isClosed_singleton.isOpen_compl.mem_nhds ha
      filter_upwards [hnear] with x hx
      refine ⟨singleton_nonempty _, ?_⟩
      intro N hN
      obtain rfl : N = M x := hN
      simp [M, hx]
  · intro a N hN
    obtain rfl : N = M a := hN
    have hi : Function.Involutive (M a) := by
      intro z
      by_cases ha : a = 1 <;> simp [M, ha]
    have hd : Isometry (M a) := by
      apply Isometry.of_dist_eq
      intro x y
      by_cases ha : a = 1 <;> simp [M, ha]
    refine ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
      ?_, ⟨1, hd.lipschitzWith.lipschitzOnWith⟩, ?_⟩
    · exact ⟨mapsTo_univ _ _, hi.injective.injOn, hi.surjective.surjOn⟩
    · exact AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        rw [Subtype.dist_eq, hd.dist_eq, NNReal.coe_one, one_mul]
  · intro γ hγ t ht z hz
    have hz' : z = 1 + t := by
      simp only [M, ite_eq_left rfl] at hz
      linarith only [hz]
    rw [hz', Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + t by linarith only [ht])]
    norm_num
    nlinarith only [ht, mul_pos hγ ht]

/-- With the pointwise approximation and uniform chart hypotheses of
Theorem 8.1.11, a model can have no acceptable first path trial. The
initial residual sublevel of this example is bounded. -/
theorem counterexample_8_1_11_no_first_step {γ : ℝ} (hγ : 0 < γ) :
    ∃ A : ℝ → Set (ℝ → ℝ),
      (∀ a, Newton.ApproximationAt id A a) ∧
      (∀ a, ∀ M ∈ A a, Newton.HasModelChart M 1 1) ∧
      IsBounded {x : ℝ | ‖id x‖ ≤ ‖id (1 : ℝ)‖} ∧
      ∃ M ∈ A 1, ¬ ∃ t ∈ Ioc (0 : ℝ) 1, ∃ z : ℝ,
        1 + M (z - 1) = 1 - t ∧ ‖z‖ ≤ (1 - γ * t) * ‖(1 : ℝ)‖ := by
  obtain ⟨A, hA, hchart, M, hM, htest⟩ := counterexample_8_1_7_pointwise_models
  refine ⟨A, hA, hchart, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩, M, hM, ?_⟩
  · intro x hx
    change ‖id x‖ ≤ ‖id (1 : ℝ)‖ at hx
    simpa only [id_eq, norm_one] using hx
  · rintro ⟨t, ht, z, hEq, hArmijo⟩
    exact (htest γ hγ t ht.1 z hEq).not_ge hArmijo

end FacchineiPang.Chapter08
