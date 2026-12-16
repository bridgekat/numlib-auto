/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousCentralCap

/-!
# Ye, Section 5.3.2: Corollary 5.11 through a central cap

Corollary 5.11 of [ye1997interior] for the central-cap method of
`Ye.theorem_5_10_homogeneous_cap_selective`: the method returns an optimal pair of (LP) and (LD) or
a strict Farkas certificate, including the cost of normalization.

## Main results

* `Ye.corollary_5_11_homogeneous_cap_selective`: an optimal pair or a Farkas certificate.
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "R" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "V" => (m ⊕ Unit) ⊕ ((m ⊕ Unit) ⊕ ((n ⊕ Unit) ⊕ (n ⊕ Unit)))

open scoped Classical in
/-- The central-cap selective method returns an original primal–dual optimum
or a strict original Farkas witness, including the normalization cost. -/
theorem corollary_5_11_homogeneous_cap_selective (P : LinearProgram m n)
    (hA : LinearIndependent ℝ P.A) (J : Matrix n m ℝ) (hJ : P.A * J = 1) :
    let r := homogeneousSplitCapRadius P J
    let q₀ := homogeneousCappedStart P (homogeneousSplitCapRadius_pos P J)
    let hQ := homogeneousCappedStandard_linearIndependent P hA r
    let N := (Fintype.card (V ⊕ Unit) : ℝ)
    ∃ ε > 0,
      let B := rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)
      let run := finiteSelectiveRun hQ ε q₀
      ∃ k ≤ ⌈B⌉₊,
        let updates := ∑ i ∈ Finset.range k, ((selectivePotentialResetIndices
          (run i).1 (run (i + 1)).1.point).card : ℝ)
        rankOnePotentialArithmeticCharge (Fintype.card (R ⊕ Unit))
          (Fintype.card (V ⊕ Unit)) k updates 0 +
          (lpDenseCompatibleTryExactTermination (run k).2).2 + 8 * (Fintype.card n + 1) ≤
            404 * N ^ 3 * (max (B / Real.sqrt N) 0 + 1) ∧
        ∃ p, (lpDenseCompatibleTryExactTermination (run k).2).1 = some p ∧
          let q := homogeneousSplitPoint (p.1 ∘ Sum.inl)
          ((0 < q.tau ∧ q.tau⁻¹ • q.x ∈ P.primalOptimal ∧
            (q.tau⁻¹ • q.y, q.tau⁻¹ • q.s) ∈ P.dualOptimal) ∨
            (P.Aᵀ *ᵥ q.y ≤ 0 ∧ 0 < P.b ⬝ᵥ q.y) ∨
            (P.A *ᵥ q.x = 0 ∧ 0 ≤ q.x ∧ P.c ⬝ᵥ q.x < 0)) := by
  classical
  intro r q₀ hQ N
  obtain ⟨ε, hε, k, hk, hwork, p, hp, hs⟩ := theorem_5_10_homogeneous_cap_selective P hA J hJ
  refine ⟨ε, hε, k, hk, ?_, p, hp, ?_⟩
  · have hdim : (Fintype.card n : ℝ) + 1 ≤ N := by
      dsimp only [N]
      have h : Fintype.card n + 1 ≤ Fintype.card (V ⊕ Unit) := by
        simp only [Fintype.card_sum, Fintype.card_unit]
        omega
      exact_mod_cast h
    have hN : 1 ≤ N := by linarith only [hdim, Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
    let B := rankOnePotentialIterationBudget q₀ ε / (9 / 250 : ℝ)
    have hc₀ : 0 ≤ max (B / Real.sqrt N) 0 := le_max_right _ _
    have hc : 1 ≤ max (B / Real.sqrt N) 0 + 1 := by linarith only [hc₀]
    have hp : N ≤ N ^ 3 := le_self_pow₀ hN (by decide)
    have hw : (Fintype.card n : ℝ) + 1 ≤ N ^ 3 * (max (B / Real.sqrt N) 0 + 1) :=
      (hdim.trans hp).trans (le_mul_of_one_le_right (by positivity) hc)
    change _ ≤ 396 * N ^ 3 * (max (B / Real.sqrt N) 0 + 1) at hwork
    change _ + 8 * (Fintype.card n + 1) ≤ 404 * N ^ 3 * (max (B / Real.sqrt N) 0 + 1)
    linarith only [hwork, hw]
  · let q := homogeneousSplitPoint (p.1 ∘ Sum.inl)
    change IsHomogeneousTerminationSolution P q at hs
    by_cases ht : 0 < q.tau
    · exact Or.inl ⟨ht, homogeneousSelfDual_recover hs.1 hs.2.1 ht⟩
    · have hκ : 0 < q.kappa := by
        have h := hs.2.2 (Sum.inr ())
        change 0 < q.tau + q.kappa at h
        linarith only [h, le_of_not_gt ht]
      exact Or.inr (homogeneousSelfDual_certificate hs.1 hs.2.1 hκ)

end Ye
