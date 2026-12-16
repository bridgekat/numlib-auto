/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter05.Section03.HomogeneousIntegerCapSelective

/-!
# Ye, Section 5.3.2: Corollary 5.11 for integer data through a central cap

Corollary 5.11 of [ye1997interior] for integer data and the central-cap method: an optimal pair of
(LP) and (LD) or an infeasibility certificate, within an operation count computed from the input
width.

## Main results

* Corollary 5.11, `Ye.corollary_5_11_integer_homogeneous_cap_selective`: the integer operation
  count, including the normalization of an optimal pair.
-/

open Matrix

namespace Ye

variable {m n : Type*} [Fintype m] [Fintype n]

local notation "R" => (m ⊕ Unit) ⊕ (n ⊕ Unit)
local notation "V" => (m ⊕ Unit) ⊕ ((m ⊕ Unit) ⊕ ((n ⊕ Unit) ⊕ (n ⊕ Unit)))

open scoped Classical in
/-- **Corollary 5.11** of [ye1997interior], integer finite selective cap
variant. The operation bound includes normalization of an optimal pair.
The cutoff and count use the original integer input width. -/
theorem corollary_5_11_integer_homogeneous_cap_selective (I : IntegerLinearProgram m n)
    (hA : LinearIndependent ℝ I.toLinearProgram.A) :
    let P := I.toLinearProgram
    let L := 52 * I.bitSize + 40
    let r := (2 : ℝ) ^ (6 * I.bitSize + 3)
    let q₀ := homogeneousCappedStart P (by positivity : 0 < r)
    let hQ := homogeneousCappedStandard_linearIndependent P hA r
    let N := (Fintype.card (V ⊕ Unit) : ℝ)
    let B := (250 / 9 : ℝ) * ((10 * L + 5) * Real.log 2 + 1 / 24)
    let ε := ((2 : ℝ) ^ (9 * L + 5))⁻¹
    let run := finiteSelectiveRun hQ ε q₀
    ∃ k ≤ ⌈Real.sqrt N * B⌉₊,
      (run k).1.point.gap ≤ ε ∧ (∀ j < k, ε < (run j).1.point.gap) ∧
      let updates := ∑ i ∈ Finset.range k, ((selectivePotentialResetIndices
        (run i).1 (run (i + 1)).1.point).card : ℝ)
      rankOnePotentialArithmeticCharge (Fintype.card (R ⊕ Unit))
        (Fintype.card (V ⊕ Unit)) k updates 0 +
        (lpDenseCompatibleTryExactTermination (run k).2).2 + 8 * (Fintype.card n + 1) ≤
          404 * N ^ 3 * (B + 1) ∧
      ∃ p, (lpDenseCompatibleTryExactTermination (run k).2).1 = some p ∧
        let q := homogeneousSplitPoint (p.1 ∘ Sum.inl)
        ((0 < q.tau ∧ q.tau⁻¹ • q.x ∈ P.primalOptimal ∧
          (q.tau⁻¹ • q.y, q.tau⁻¹ • q.s) ∈ P.dualOptimal) ∨
          (P.Aᵀ *ᵥ q.y ≤ 0 ∧ 0 < P.b ⬝ᵥ q.y) ∨
          (P.A *ᵥ q.x = 0 ∧ 0 ≤ q.x ∧ P.c ⬝ᵥ q.x < 0)) := by
  classical
  intro P L r q₀ hQ N B ε run
  obtain ⟨k, hk, hgap, hfirst, hwork, p, hp, hs⟩ :=
    theorem_5_10_integer_homogeneous_cap_selective I hA
  -- `hfirst` carries the deep `positivity` proof term from the statement of
  -- `theorem_5_10_integer_homogeneous_cap_selective`; instantiating it exceeds the default depth.
  set_option maxRecDepth 4000 in
  refine ⟨k, hk, hgap, hfirst, ?_, p, hp, ?_⟩
  · have hdim : (Fintype.card n : ℝ) + 1 ≤ N := by
      dsimp only [N]
      have h : Fintype.card n + 1 ≤ Fintype.card (V ⊕ Unit) := by
        simp only [Fintype.card_sum, Fintype.card_unit]
        omega
      exact_mod_cast h
    have hN : 1 ≤ N := by linarith only [hdim, Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
    have hB : 0 ≤ B := by
      dsimp only [B]
      exact mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (by norm_num))
    have hw : (Fintype.card n : ℝ) + 1 ≤ N ^ 3 * (B + 1) :=
      (hdim.trans (le_self_pow₀ hN (by decide))).trans
        (le_mul_of_one_le_right (by positivity) (by linarith only [hB]))
    calc
      _ ≤ 396 * N ^ 3 * (B + 1) + 8 * (N ^ 3 * (B + 1)) :=
        add_le_add hwork (mul_le_mul_of_nonneg_left hw (by norm_num))
      _ = _ := by ring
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
