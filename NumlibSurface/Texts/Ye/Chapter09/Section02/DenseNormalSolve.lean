/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Direct.DensePositiveSolve
import NumlibSurface.Texts.Ye.Chapter09.Section02.ProjectedStep

/-!
# Ye, Section 9.2.1: Counting the LCP normal solve

Column scaling forms $MX$, and a dense Gram product and a diagonal
addition form the positive definite normal matrix. The normal solve
has a single right-hand side.
-/

open Matrix

namespace Ye

private noncomputable def lcpDenseScaledPrimal {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ M i j * x j

private theorem lcpDenseScaledPrimal_eq {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    lcpDenseScaledPrimal M x = M * diagonal x := by
  ext i j
  rw [mul_diagonal]
  rfl

private noncomputable def lcpDenseGram {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let U := lcpDenseScaledPrimal M p.1
  diagonal (fun i ↦ p.2 i * p.2 i) + U * Uᵀ

private noncomputable def lcpDenseRhs {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (ρ : ℝ) :
    Matrix (Fin n) (Fin 1) ℝ :=
  let U := lcpDenseScaledPrimal M p.1
  let μ := (p.1 ⬝ᵥ p.2) / ((n : ℝ) + ρ)
  let b := (diagonal p.2 - U) *ᵥ (fun i ↦ p.1 i * p.2 i - μ)
  fun i _ ↦ b i

/-- **Theorem 9.10** of [ye1997interior]. Compute the multiplier via
positive-pivot elimination and count normal-system preparation operations.
The bound includes column scaling, the matrix product and diagonal
addition, formation of the centered gap vector, and the right-hand side. -/
noncomputable def lcpDensePotentialMultiplier {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (ρ : ℝ) :
    Option (Fin n → ℝ) × ℕ :=
  let out := densePositiveSolve 1 n (lcpDenseGram M p) (lcpDenseRhs M p ρ)
  (out.1.map (fun Y i ↦ Y i 0), out.2 + (2 * n ^ 3 + 5 * n ^ 2 + 5 * n + 2))

private theorem lcpDenseGram_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : lcpDenseGram M p = lcpProjectionGram M p := by
  simp only [lcpDenseGram, lcpProjectionGram, diagonal_mul_diagonal, lcpDenseScaledPrimal_eq]

/-- **Equation (9.14)** of [ye1997interior]. The dense solve returns the
same multiplier as the actual projected-gradient algorithm. -/
theorem lcpDensePotentialMultiplier_eq {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (ρ : ℝ)
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2 i) (hν : 0 < (n : ℝ) + ρ) :
    (lcpDensePotentialMultiplier M p ρ).1 = some (lcpPotentialMultiplier M p ρ) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G := lcpDenseGram M p
  let rhs := lcpDenseRhs M p ρ
  have hG : G = lcpProjectionGram M p := lcpDenseGram_eq M p
  have hpos : G.PosDef := hG ▸ lcpProjectionGram_posDef M p hs
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp
    ((densePositiveSolve_isSome_iff hpos.1.isSymm rhs).mpr hpos)
  let y : Fin n → ℝ := fun i ↦ Y i 0
  have hsolve : G *ᵥ y = fun i ↦ rhs i 0 := by
    funext i
    exact congrFun (congrFun (densePositiveSolve_correct hY) i) 0
  have hν' : 0 < (Fintype.card (Fin n) : ℝ) + ρ := by simpa only [Fintype.card_fin] using hν
  have he : lcpPotentialMultiplier M p ρ = G⁻¹ *ᵥ (fun i ↦ rhs i 0) := by
    rw [lcpPotentialMultiplier_eq_solve M p ρ hx hs hν', ← hG]
    simp only [rhs, lcpDenseRhs, Fintype.card_fin, lcpDenseScaledPrimal_eq]
  have hunit : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hpos.isUnit
  have hy : y = lcpPotentialMultiplier M p ρ := by
    rw [he, ← hsolve, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
  unfold lcpDensePotentialMultiplier
  dsimp only
  change (densePositiveSolve 1 n G rhs).1.map _ = _
  rw [hY]
  exact congrArg some hy

/-- **Theorem 9.10** of [ye1997interior], arithmetic clause. Preparing
and solving the normal equations costs at most twenty-eight cubic units
in the finite dense arithmetic model. -/
theorem theorem_9_10_arithmetic {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (ρ : ℝ) :
    (lcpDensePotentialMultiplier M p ρ).2 ≤ 28 * n ^ 3 := by
  have h := densePositiveSolve_operations_le_cubic le_rfl (by omega : 1 ≤ n + 1) hn
    (lcpDenseGram M p) (lcpDenseRhs M p ρ)
  have h₂ : n ^ 2 ≤ n ^ 3 := calc
    _ = n ^ 2 * 1 := (mul_one _).symm
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  have h₁ : n ≤ n ^ 2 := calc
    _ = n * 1 := (mul_one _).symm
    _ ≤ n * n := Nat.mul_le_mul_left _ hn
    _ = _ := by ring
  have h₀ : 1 ≤ n ^ 3 := hn.trans (h₁.trans h₂)
  change (densePositiveSolve 1 n (lcpDenseGram M p) (lcpDenseRhs M p ρ)).2 +
    (2 * n ^ 3 + 5 * n ^ 2 + 5 * n + 2) ≤ _
  linarith only [h, h₂, h₁, h₀]

end Ye
