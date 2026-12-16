/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section01.GrowthIrreducibility
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Ye, Section 9.1: Two-process von Neumann examples

Example 9.1 of [ye1997interior] has nonempty normalized feasible levels
above one but no strict points. The subsequent identity-matrix example
shows that positive optimal activity permits reducibility.
-/

open Matrix Set
open scoped Matrix

namespace Ye

/-- Output matrix in Example 9.1. The input matrix is the identity. -/
def growthExample91Output : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]

private theorem growthExample91_slack (γ : ℝ) (y : Fin 2 → ℝ) :
    ((growthExample91Output - γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ y) 0 =
      (2 - γ) * y 0 + y 1 ∧
    ((growthExample91Output - γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ y) 1 =
      (1 - γ) * y 1 := by
  constructor <;>
    simp [growthExample91Output, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- **Example 9.1** of [ye1997interior]. The optimum is two. Above factor
one and at most two, the normalized level consists solely of the first
process, so no strictly feasible intensities exist. -/
theorem example_9_1 :
    IsGreatest (growthFactors 1 growthExample91Output) 2 ∧
      ∀ γ : ℝ, 1 < γ → γ ≤ 2 → growthLevelSet 1 growthExample91Output γ = {![1, 0]} ∧
      ¬ (strictGrowthLevelSet 1 growthExample91Output γ).Nonempty := by
  let u : Fin 2 → ℝ := ![1, 0]
  have hu₀ : u 0 = 1 := rfl
  have hu₁ : u 1 = 0 := rfl
  have hu (γ : ℝ) (hγ : γ ≤ 2) : u ∈ growthLevelSet 1 growthExample91Output γ := by
    refine ⟨by simp only [Fin.sum_univ_two, hu₀, hu₁, add_zero], ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num [u]
    · intro i
      fin_cases i
      · change 0 ≤ ((growthExample91Output - γ • 1) *ᵥ u) (0 : Fin 2)
        rw [(growthExample91_slack γ u).1, hu₀, hu₁, mul_one, add_zero]
        exact sub_nonneg.mpr hγ
      · change 0 ≤ ((growthExample91Output - γ • 1) *ᵥ u) (1 : Fin 2)
        rw [(growthExample91_slack γ u).2, hu₁, mul_zero]
  have hzero₂ {γ : ℝ} (hγ : 1 < γ) {y : Fin 2 → ℝ}
      (hy : ∀ j, 0 ≤ y j)
      (hs : ∀ i, 0 ≤ ((growthExample91Output - γ • 1) *ᵥ y) i) : y 1 = 0 := by
    have hh := hs 1
    rw [(growthExample91_slack γ y).2] at hh
    exact le_antisymm (nonpos_of_mul_nonneg_right hh (sub_neg.mpr hγ)) (hy 1)
  refine ⟨⟨mem_growthFactors_iff_level_nonempty.mpr ⟨u, hu 2 le_rfl⟩, ?_⟩, ?_⟩
  · intro γ hγ
    by_contra! hg
    obtain ⟨y, hn, hy, hs⟩ := hγ
    have h₁ := hzero₂ (one_lt_two.trans hg) hy hs
    have hh := hs 0
    rw [(growthExample91_slack γ y).1, h₁, add_zero] at hh
    have h₀ : y 0 = 0 := le_antisymm (nonpos_of_mul_nonneg_right hh (sub_neg.mpr hg)) (hy 0)
    apply hn
    funext j
    fin_cases j
    · exact h₀
    · exact h₁
  · intro γ hg hg'
    have hsingleton : growthLevelSet 1 growthExample91Output γ = {u} := by
      ext y
      constructor
      · intro hy
        have h₁ := hzero₂ hg hy.2.1 hy.2.2
        have h₀ := hy.1
        rw [Fin.sum_univ_two, h₁, add_zero] at h₀
        apply mem_singleton_iff.mpr
        funext j
        fin_cases j
        · exact h₀
        · exact h₁
      · rintro rfl
        exact hu γ hg'
    refine ⟨hsingleton, ?_⟩
    rintro ⟨y, hy⟩
    exact (hy.2.1 1).ne' (hzero₂ hg (fun j => (hy.2.1 j).le) (fun i => (hy.2.2 i).le))

/-- For identity input and output, the maximum is one, positive optimal
activity holds, and the model is reducible even with a nonempty proper
row set in Assumption 9.3. -/
theorem growth_identity_reducible_positiveActivity :
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsGreatest (growthFactors I I) 1 ∧ growthPositiveOptimalActivity I I 1 ∧
      ¬ growthIrreducibleNonempty I I ∧ ∀ γ : ℝ, γ < 1 → (strictGrowthLevelSet I I γ).Nonempty := by
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y : Fin 2 → ℝ := fun _ => 1 / 2
  have hs (γ : ℝ) (u : Fin 2 → ℝ) : (I - γ • I) *ᵥ u = (1 - γ) • u := by
    rw [sub_mulVec, smul_mulVec, show I *ᵥ u = u from one_mulVec u, sub_smul, one_smul]
  have hsum : ∑ j, y j = 1 := by norm_num [y, Fin.sum_univ_two]
  have hy : y ∈ growthLevelSet I I 1 := by
    refine ⟨hsum, fun _ => by norm_num [y], ?_⟩
    rw [hs, sub_self, zero_smul]
    exact fun _ => le_rfl
  refine ⟨⟨mem_growthFactors_iff_level_nonempty.mpr ⟨y, hy⟩, ?_⟩, ⟨y, hy, ?_⟩, ?_, ?_⟩
  · intro γ hg
    by_contra! hgt
    obtain ⟨v, hne, hv, hvslack⟩ := hg
    rw [hs] at hvslack
    apply hne
    funext j
    exact le_antisymm (nonpos_of_mul_nonneg_right (hvslack j) (sub_neg.mpr hgt)) (hv j)
  · rw [add_mulVec, show I *ᵥ y = y from one_mulVec y]
    intro i
    norm_num [y]
  · intro h
    apply h
    refine ⟨{0}, {1}, ⟨0, rfl⟩, ?_, ?_, ?_⟩
    · intro he
      have hmem : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := he.symm ▸ mem_univ 1
      exact (by decide : (1 : Fin 2) ≠ 0) hmem
    · intro i hi j hj
      have hi' : i = 0 := hi
      have hj' : j = 1 := hj
      subst i
      subst j
      simp
    · intro i hi
      have hi' : i = 1 := by fin_cases i <;> simp_all
      subst i
      refine ⟨1, rfl, ?_⟩
      simp
  · intro γ hg
    refine ⟨y, hsum, fun _ => by norm_num [y], ?_⟩
    rw [hs]
    intro j
    exact mul_pos (sub_pos.mpr hg) (by norm_num [y])

end Ye
