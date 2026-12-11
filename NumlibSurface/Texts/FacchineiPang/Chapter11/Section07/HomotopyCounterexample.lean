/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter11.Section07.HomotopyAlgorithm

/-!
# Counterexample to the printed homotopy parameter upper bound
-/

open Set

namespace FacchineiPang.Chapter11

private noncomputable def halfHomotopy : HomotopyParameters where
  μ₀ := 1
  η := 10
  γ := 1 / 2
  γ' := 1 / 2
  ρ := 1 / 2
  ρ' := 1 / 2
  μ₀_pos := by norm_num
  η_pos := by norm_num
  γ_range := by norm_num
  γ'_range := by norm_num
  ρ_range := by norm_num
  ρ'_range := by norm_num

/-- The first parameter trial can be accepted with a zero Newton step.
The upper bound printed in Lemma 11.7.5 of [facchinei2003finite] is
then zero while the accepted parameter fraction is one. -/
theorem counterexample_11_7_5_printed_upper :
    let V := EuclideanSpace ℝ (Fin 1)
    ∃ (s : HomotopyParameters) (H : V × V × ℝ → WithLp 2 (V × ℝ)) (p : V × V × ℝ),
      homotopyInitialData s p ∧ homotopyStep s H p p p 1 (1 - s.γ') 0 ∧
        IsLeast {j | homotopyParameterAccepts s H p p 1 j} 0 := by
  let V := EuclideanSpace ℝ (Fin 1)
  let x : V := WithLp.toLp 2 (fun _ => 1)
  let p : V × V × ℝ := (x, x, 0)
  let H : V × V × ℝ → WithLp 2 (V × ℝ) := fun _ => 0
  have h₁ : smoothedMixedResidual H 1 p = 0 :=
    (smoothedMixedResidual_eq_zero_iff zero_le_one).mpr
      ⟨⟨fun _ => zero_le_one, fun _ => zero_le_one, mem_univ _⟩, fun _ => one_mul 1, rfl⟩
  have hp : smoothedComplementarityResidual 1 p = 0 :=
    congrArg (fun q : WithLp 2 (V × WithLp 2 (V × ℝ)) => q.fst) h₁
  have hterm : ¬ homotopyTermination H p := by
    intro ht
    have he : smoothedMixedResidual H 0 p = 0 := by
      unfold smoothedMixedResidual
      rw [WithLp.toLp_eq_zero]
      exact Prod.ext ht.2 ht.1
    have he' := (smoothedMixedResidual_eq_zero_iff le_rfl).mp he
    have he₀ := he'.2.1 0
    norm_num [p, x] at he₀
  have ha : homotopyParameterAccepts halfHomotopy H p p 1 0 := by
    have hvar := (le_abs_self _).trans (abs_smoothedMixedResidual_sq_sub_le H
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) zero_le_one p)
    rw [h₁] at hvar
    change ‖smoothedMixedResidual H (1 / 2) p‖ ^ 2 -
      ‖(0 : WithLp 2 (V × WithLp 2 (V × ℝ)))‖ ^ (2 : ℕ) ≤
      ((2 + 2 * Real.sqrt 2) * Fintype.card (Fin 1)) * |1 / 2 - 1| at hvar
    norm_num at hvar
    have hs : Real.sqrt (2 : ℝ) ≤ 2 := by norm_num
    unfold homotopyParameterAccepts
    change ‖smoothedMixedResidual H ((1 - 1 / 2 * (1 / 2) ^ (0 : ℕ)) * 1) p‖ ^ 2 ≤
      ‖(0 : WithLp 2 (V × ℝ))‖ ^ (2 : ℕ) + (1 - 1 / 2 * (1 / 2) ^ (0 : ℕ)) * 10 * 1
    norm_num
    linarith only [hs, hvar]
  have hj : IsLeast {j | homotopyParameterAccepts halfHomotopy H p p 1 j} 0 :=
    ⟨ha, fun _ _ => Nat.zero_le _⟩
  refine ⟨halfHomotopy, H, p, ?_, ⟨hterm, ⟨0, ?_, Or.inl ⟨h₁, rfl⟩, ?_⟩,
    0, hj, by simp⟩, hj⟩
  · unfold homotopyInitialData
    change ‖smoothedComplementarityResidual 1 p‖ ^ (2 : ℕ) ≤ 10 * 1
    simp [hp]
  · simp [h₁]
  · simp

end FacchineiPang.Chapter11
