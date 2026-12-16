/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02
import NumlibSurface.Texts.Ye.Chapter09.Section03.Run

/-!
# Ye, Section 9.3.3: The row-sufficient LCP case

An exact KKT point is a complementarity solution. For a strictly
feasible start, the algorithm specializes to LCP without a third block.
-/

open Matrix

namespace Ye

variable {n : Type*} [Fintype n]

private theorem lcpAsGlcp_feasible_iff [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p : GlcpPotentialPoint n PEmpty} :
    p ∈ glcpFeasible M (-1) 0 (-q) ↔ LinearComplementarityFeasible M q p.1 p.2.1 := by
  rw [mem_glcpFeasible]
  simp only [neg_mulVec, one_mulVec, zero_mulVec, add_zero, ← sub_eq_add_neg]
  constructor
  · rintro ⟨ha, hx, hs, _⟩
    refine ⟨?_, hx, hs⟩
    ext i
    have hi := congrFun ha i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢
    linarith
  · rintro ⟨ha, hx, hs⟩
    refine ⟨?_, hx, hs, fun i ↦ PEmpty.elim i⟩
    ext i
    have hi := congrFun ha i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢
    linarith

/-- **Corollary 9.25** of [ye1997interior], exact stationarity clause.
For a row-sufficient matrix, an exact stationary point of the LCP gap
formulation is a complementarity solution. -/
theorem corollary_9_25_exact [DecidableEq n] {M : Matrix n n ℝ} {q π : n → ℝ}
    {p : GlcpPotentialPoint n PEmpty} (hM : IsRowSufficient M)
    (hkkt : IsGlcpKKTPoint M (-1) 0 (-q) p π) :
    LinearComplementaritySolution M q p.1 p.2.1 := by
  change _ ∧ 0 ≤ p.2.1 - Mᵀ *ᵥ π ∧
    0 ≤ p.1 - (-1 : Matrix n n ℝ)ᵀ *ᵥ π ∧ _ ∧
    p.1 ⬝ᵥ (p.2.1 - Mᵀ *ᵥ π) = 0 ∧
    p.2.1 ⬝ᵥ (p.1 - (-1 : Matrix n n ℝ)ᵀ *ᵥ π) = 0 ∧ _ at hkkt
  simp only [transpose_neg, transpose_one, neg_mulVec, one_mulVec, sub_neg_eq_add] at hkkt
  obtain ⟨hf, hw₁, hw₂, _, hcomp₁, hcomp₂, _⟩ := hkkt
  have hp := lcpAsGlcp_feasible_iff.mp hf
  have hx (i : n) : 0 ≤ p.1 i := hp.2.1 i
  have hs (i : n) : 0 ≤ p.2.1 i := hp.2.2 i
  have hslack (i : n) : (Mᵀ *ᵥ π) i ≤ p.2.1 i := sub_nonneg.mp (hw₁ i)
  have hslack' (i : n) : 0 ≤ p.1 i + π i := hw₂ i
  have hrel₁ (i : n) : p.1 i * (p.2.1 i - (Mᵀ *ᵥ π) i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hx j) (hw₁ j))).mp hcomp₁ i (Finset.mem_univ i)
  have hrel₂ (i : n) : p.2.1 i * (p.1 i + π i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hs j) (hw₂ j))).mp hcomp₂ i (Finset.mem_univ i)
  have hnonpos (i : n) : π i * (Mᵀ *ᵥ π) i ≤ 0 := by
    rcases lt_trichotomy (π i) 0 with hπ | hπ | hπ
    · have hxi : 0 < p.1 i := by linarith only [hπ, hslack' i]
      have he := (mul_eq_zero.mp (hrel₁ i)).resolve_left hxi.ne'
      exact mul_nonpos_of_nonpos_of_nonneg hπ.le (by linarith only [he, hs i])
    · rw [hπ, zero_mul]
    · have hsum : 0 < p.1 i + π i := add_pos_of_nonneg_of_pos (hx i) hπ
      have he := (mul_eq_zero.mp (hrel₂ i)).resolve_right hsum.ne'
      exact mul_nonpos_of_nonneg_of_nonpos hπ.le (by linarith only [he, hslack i])
  have hzero := hM π hnonpos
  refine ⟨hp, fun i ↦ ?_⟩
  by_contra hi
  have hxi : p.1 i ≠ 0 := fun h ↦ hi (by rw [h, zero_mul])
  have hsi : p.2.1 i ≠ 0 := fun h ↦ hi (by rw [h, mul_zero])
  have he₁ := sub_eq_zero.mp ((mul_eq_zero.mp (hrel₁ i)).resolve_left hxi)
  have he₂ := (mul_eq_zero.mp (hrel₂ i)).resolve_left hsi
  have hπ : π i = -p.1 i := by linarith only [he₂]
  have hz := hzero i
  rw [hπ, ← he₁, neg_mul, neg_eq_zero] at hz
  exact hi hz

/-- **Corollary 9.25** of [ye1997interior], interior-start iteration
clause. Specializing the GLCP algorithm gives the absolute or relative
gap guarantee for a strictly feasible LCP. -/
theorem corollary_9_25_interior [Nonempty n] [DecidableEq n] {M : Matrix n n ℝ}
    {q : n → ℝ} {p₀ : GlcpPotentialPoint n PEmpty} {ε : ℝ}
    (hp₀ : LinearComplementarityFeasible M q p₀.1 p₀.2.1)
    (hx₀ : ∀ i, 0 < p₀.1 i) (hs₀ : ∀ i, 0 < p₀.2.1 i)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    let N : ℝ := 2 * Fintype.card n
    let ρ : ℝ := (N + Real.sqrt N) / ε - Fintype.card n
    let p := glcpPotentialIterate M (-1) (0 : Matrix n PEmpty ℝ) p₀ ρ
    ∃ k ≤ glcpPotentialIterationBound p₀ ρ 1 ε,
      LinearComplementarityFeasible M q (p k).1 (p k).2.1 ∧
        (glcpObjective (p k) < ε ∨ IsApproxGlcpKKTPoint M (-1) 0 (-q) (p k)
          (glcpPotentialMultiplier M (-1) 0 (p k) ρ) ε) := by
  let N : ℝ := 2 * Fintype.card n
  let ρ : ℝ := (N + Real.sqrt N) / ε - Fintype.card n
  have hstart : glcpInteriorStart M (-1) (0 : Matrix n PEmpty ℝ) (-q) p₀ :=
    ⟨lcpAsGlcp_feasible_iff.mpr hp₀, hx₀, hs₀, fun i ↦ PEmpty.elim i⟩
  have hbound : glcpFreeBlockBound M (-1) (0 : Matrix n PEmpty ℝ) (-q) 1 :=
    fun _ _ j ↦ PEmpty.elim j
  have hparameter : (Fintype.card n : ℝ) + ρ =
      (2 * Fintype.card n + (Fintype.card PEmpty : ℝ) +
        Real.sqrt (2 * Fintype.card n + (Fintype.card PEmpty : ℝ))) / ε := by
    simp only [Fintype.card_pempty, Nat.cast_zero, add_zero, ρ, N]
    ring
  obtain ⟨k, hk, hp, hstop, _⟩ := theorem_9_23 hstart hbound hε hε' hparameter
  exact ⟨k, hk, lcpAsGlcp_feasible_iff.mp hp.1, hstop.imp_right fun hs ↦ hs.2.2.2.2⟩

end Ye
