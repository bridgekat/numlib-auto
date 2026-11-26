/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.TridiagonalToeplitz
import Numlib.Variational.AdvectionDiffusion
import NumlibSurface.ElmanSilvesterWathen.Chapter07.ReuskenTensorApproximation

/-! # The constant-diffusion, fully upwind semicoarsening pair -/

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace ElmanSilvesterWathen.Chapter07

noncomputable section

/-- The diagonal scale of the unit-speed upwind horizontal operator in
Reusken's (2.5). -/
def reuskenUpwindScale (ε h : ℝ) : ℝ :=
  2 * (ε / h ^ 2) + 1 / h

/-- The normalized upper off-diagonal weight of the positive unit-speed,
fully upwind horizontal operator. -/
def reuskenUpwindWeight (ε h : ℝ) : ℝ :=
  (ε / h ^ 2) / reuskenUpwindScale ε h

/-- Central diffusion and a backward unit-speed first difference, with
boundary values eliminated from the interior coefficient system. -/
def reuskenUpwindHorizontal (n : ℕ) (ε h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 2 * (ε / h ^ 2) + 1 / h
    else if i.val + 1 = j.val then -(ε / h ^ 2)
    else if j.val + 1 = i.val then -(ε / h ^ 2 + 1 / h) else 0

/-- Positive diffusion and grid width give the horizontal weight
in Reusken's upwind range. -/
theorem reuskenUpwindWeight_pos_lt_half {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    0 < reuskenUpwindWeight ε h ∧ reuskenUpwindWeight ε h < 1 / 2 := by
  have hα : 0 < reuskenUpwindScale ε h := by
    unfold reuskenUpwindScale
    positivity
  unfold reuskenUpwindWeight
  refine ⟨div_pos (by positivity) hα, (div_lt_iff₀ hα).2 ?_⟩
  dsimp only [reuskenUpwindScale]
  linarith [one_div_pos.mpr hh]

/-- Reusken's choice of scale and weight is the exact physical upwind
stencil, including the first and last interior rows. -/
theorem reuskenUpwindHorizontal_eq (n : ℕ) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    reuskenUpwindHorizontal n ε h =
      reuskenUpwindScale ε h • reuskenTridiagonal (reuskenUpwindWeight ε h) n := by
  let α := reuskenUpwindScale ε h
  let γ := reuskenUpwindWeight ε h
  have ha : α ≠ 0 := by dsimp only [α, reuskenUpwindScale]; positivity
  have hγ : α * γ = ε / h ^ 2 := by
    change α * ((ε / h ^ 2) / α) = _
    field_simp
  have hγ' : α * (1 - γ) = ε / h ^ 2 + 1 / h := by
    rw [mul_sub, mul_one, hγ]
    change 2 * (ε / h ^ 2) + 1 / h - ε / h ^ 2 = _
    ring
  ext i j
  change reuskenUpwindHorizontal n ε h i j = (α • reuskenTridiagonal γ n) i j
  simp only [reuskenUpwindHorizontal, reuskenTridiagonal, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · simp [α, reuskenUpwindScale]
  · rw [mul_neg, hγ]
  · rw [mul_neg, hγ']
  · exact (mul_zero α).symm

/-- For the constant-diffusion, unit-speed upwind finite difference
operator on the physical unit square, the actual semicoarsening inverse
defect is at most $2h_x^2/(2epsilon+h_x)$. The fine horizontal interior
has $2n+1$ nodes and the coarse horizontal interior has $n$ nodes.
Both grids keep the same transverse nodes and transverse diffusion. -/
theorem reuskenUpwindSemicoarsening_approximation (n m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let hx := AdvectionDiffusion.meshWidth (2 * n + 2)
    let hy := AdvectionDiffusion.meshWidth (m + 1)
    let α := reuskenUpwindScale ε hx
    let γ := reuskenUpwindWeight ε hx
    let β := ε / hy ^ 2
    let Ay := symmTridiagonalToeplitz m (-1) 2
    let A := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ reuskenUpwindHorizontal (2 * n + 1) ε hx +
      β • (Ay ⊗ₖ 1)
    let Ac := semicoarseningCoarseOperator n γ α β Ay
    let (R, P) := semicoarseningConvectionDiffusion (y := Fin m) n γ
    IsUnit A ∧ IsUnit Ac ∧ ‖A⁻¹ - P * Ac⁻¹ * R‖ ≤ 2 * hx ^ 2 / (2 * ε + hx) := by
  intro hx hy α γ β Ay A Ac
  let R := (semicoarseningConvectionDiffusion (y := Fin m) n γ).1
  let P := (semicoarseningConvectionDiffusion (y := Fin m) n γ).2
  change IsUnit A ∧ IsUnit Ac ∧ ‖A⁻¹ - P * Ac⁻¹ * R‖ ≤ _
  have hh : 0 < hx := AdvectionDiffusion.meshWidth_pos (by omega)
  have hhy : 0 < hy := AdvectionDiffusion.meshWidth_pos (by omega)
  have hα : 0 < α := by dsimp only [α, reuskenUpwindScale]; positivity
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨hg₀, hg₁⟩ := reuskenUpwindWeight_pos_lt_half hε hh
  have hnorm := semicoarseningConvectionDiffusion_approximation n hg₀.le
    (hg₁.le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) hα hβ Ay
    (posDef_symmTridiagonalToeplitz_neg_one_two m)
  have hA : A =
      α • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ reuskenTridiagonal γ (2 * n + 1)) +
        β • (Ay ⊗ₖ 1) := by
    dsimp only [A]
    rw [reuskenUpwindHorizontal_eq _ hε hh, kronecker_smul]
  have hscale : 2 / α = 2 * hx ^ 2 / (2 * ε + hx) := by
    dsimp only [α, reuskenUpwindScale]
    field_simp [hh.ne']
  rw [hA, ← hscale]
  exact hnorm

/-- The physical upwind two-grid step in the unit square with a
half-damped block Jacobi presmoother has a common quantitative reduction
factor for every positive diffusivity and both grid dimensions. -/
theorem reuskenUpwindSemicoarsening_twoGrid (n m k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let hx := AdvectionDiffusion.meshWidth (2 * n + 2)
    let hy := AdvectionDiffusion.meshWidth (m + 1)
    let α := reuskenUpwindScale ε hx
    let γ := reuskenUpwindWeight ε hx
    let β := ε / hy ^ 2
    let Ay := symmTridiagonalToeplitz m (-1) 2
    let A := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ reuskenUpwindHorizontal (2 * n + 1) ε hx +
      β • (Ay ⊗ₖ 1)
    let Ac := semicoarseningCoarseOperator n γ α β Ay
    let W := α • (1 : Matrix (Fin m × Fin (2 * n + 1)) (Fin m × Fin (2 * n + 1)) ℝ) +
      β • (Ay ⊗ₖ 1)
    let S := 1 - (1 / 2 : ℝ) • (W⁻¹ * A)
    let (R, P) := semicoarseningConvectionDiffusion (y := Fin m) n γ
    IsUnit W ∧ ‖(1 - P * Ac⁻¹ * R * A) * S ^ k‖ ≤ 12 / Real.sqrt (k + 1) := by
  intro hx hy α γ β Ay A Ac W S
  let R := (semicoarseningConvectionDiffusion (y := Fin m) n γ).1
  let P := (semicoarseningConvectionDiffusion (y := Fin m) n γ).2
  change IsUnit W ∧
    ‖(1 - P * Ac⁻¹ * R * A) * (1 - (1 / 2 : ℝ) • (W⁻¹ * A)) ^ k‖ ≤ _
  have hh : 0 < hx := AdvectionDiffusion.meshWidth_pos (by omega)
  have hhy : 0 < hy := AdvectionDiffusion.meshWidth_pos (by omega)
  have hα : 0 < α := by dsimp only [α, reuskenUpwindScale]; positivity
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨hg₀, hg₁⟩ := reuskenUpwindWeight_pos_lt_half hε hh
  have hA : A =
      α • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ reuskenTridiagonal γ (2 * n + 1)) +
        β • (Ay ⊗ₖ 1) := by
    dsimp only [A]
    rw [reuskenUpwindHorizontal_eq _ hε hh, kronecker_smul]
  rw [hA]
  exact semicoarseningConvectionDiffusion_twoGrid n k hg₀.le
    (hg₁.le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) hα hβ Ay
    (posDef_symmTridiagonalToeplitz_neg_one_two m)

end

end ElmanSilvesterWathen.Chapter07
