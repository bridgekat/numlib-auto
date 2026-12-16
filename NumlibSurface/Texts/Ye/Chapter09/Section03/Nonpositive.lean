/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.SmallResidual

/-!
# Ye, Section 9.3.2: The nonpositive GLCP case

A nonpositive quadratic form for $BA^T$ rules out the small residual
branch at the parameter in Theorem 9.24.

## Proof outline

The printed proof uses $-(z^k)^T C^T \pi^k > 0$; only its nonnegativity is needed, which also
covers an empty third block.
-/

open Matrix WithLp

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

private theorem objective_lt_linearizedGap [Nonempty n]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q π : m → ℝ} {p : GlcpPotentialPoint n d}
    (hp : glcpInteriorStart A B C q p)
    (hBAt : ∀ y : m → ℝ, y ⬝ᵥ ((B * Aᵀ) *ᵥ y) ≤ 0)
    (hw₁ : ∀ i, 0 < (glcpLinearizedDualSlacks A B C p.1 p.2.1 π).1 i)
    (hw₂ : ∀ i, 0 < (glcpLinearizedDualSlacks A B C p.1 p.2.1 π).2.1 i)
    (hw₃ : ∀ i, 0 < (glcpLinearizedDualSlacks A B C p.1 p.2.1 π).2.2 i) :
    glcpObjective p < glcpLinearizedGap A B C p π := by
  let w := glcpLinearizedDualSlacks A B C p.1 p.2.1 π
  have hcomp : 0 < w.2.1 ⬝ᵥ w.1 :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hw₂ i) (hw₁ i)) Finset.univ_nonempty
  have hz : 0 ≤ p.2.2 ⬝ᵥ w.2.2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.2.2.2 i).le (hw₃ i).le
  have hquad : (Bᵀ *ᵥ π) ⬝ᵥ (Aᵀ *ᵥ π) = π ⬝ᵥ ((B * Aᵀ) *ᵥ π) := by
    rw [dotProduct_comm (Bᵀ *ᵥ π), dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose, mulVec_mulVec, dotProduct_comm]
  change 0 < (p.1 - Bᵀ *ᵥ π) ⬝ᵥ (p.2.1 - Aᵀ *ᵥ π) at hcomp
  simp only [sub_dotProduct, dotProduct_sub, hquad] at hcomp
  rw [dotProduct_comm (Bᵀ *ᵥ π) p.2.1] at hcomp
  change glcpObjective p < p.1 ⬝ᵥ (p.2.1 - Aᵀ *ᵥ π) +
    p.2.1 ⬝ᵥ (p.1 - Bᵀ *ᵥ π) + p.2.2 ⬝ᵥ w.2.2
  rw [glcpObjective, dotProduct_sub, dotProduct_sub, dotProduct_comm p.2.1 p.1]
  linarith only [hcomp, hz, hBAt π]

/-- **Theorem 9.24** of [ye1997interior]. A nonpositive quadratic form
for $BA^T$ forces a projected gradient norm of at least one when
$n+ρ$ is at least $2n+d+\sqrt{2n+d}$. -/
theorem glcpProjectedGradient_norm_ge_one_of_nonpositive [Nonempty n]
    [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p : GlcpPotentialPoint n d} {ρ : ℝ}
    (hp : glcpInteriorStart A B C q p)
    (hBAt : ∀ y : m → ℝ, y ⬝ᵥ ((B * Aᵀ) *ᵥ y) ≤ 0)
    (hρ : let N : ℝ := 2 * Fintype.card n + Fintype.card d
      N + Real.sqrt N ≤ (Fintype.card n : ℝ) + ρ) :
    1 ≤ ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ := by
  let N : ℝ := 2 * Fintype.card n + Fintype.card d
  let ν : ℝ := Fintype.card n + ρ
  let Δ := glcpObjective p
  let π := glcpPotentialMultiplier A B C p ρ
  have hN : 0 < N := by
    have hn : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    have hd : 0 ≤ (Fintype.card d : ℝ) := Nat.cast_nonneg _
    dsimp [N]
    linarith
  have hν : 0 < ν := (add_pos_of_pos_of_nonneg hN (Real.sqrt_nonneg N)).trans_le hρ
  by_contra! hsmall
  obtain ⟨hw₁, hw₂, hw₃, _, hupper⟩ := lemma_9_22 hp hν hsmall
  have hscale : (N + Real.sqrt N) / ν ≤ 1 := (div_le_one hν).2 hρ
  have hΔ : 0 < Δ := glcpObjective_pos hp.2.1 hp.2.2.1
  have hupper' : glcpLinearizedGap A B C p π < Δ := hupper.trans_le (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale hΔ.le)
  exact hupper'.not_gt (objective_lt_linearizedGap hp hBAt hw₁ hw₂ hw₃)

end Ye
