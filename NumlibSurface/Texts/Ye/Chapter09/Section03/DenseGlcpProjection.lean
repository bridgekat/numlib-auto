/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalLinearAlgebra.Direct.DenseCompatibleSolve
import NumlibSurface.Texts.Ye.Chapter09.Section03.ProjectedStep

/-!
# Ye, Section 9.3.2: Computing the projected gradient with a compatible Gram solve
-/

open Matrix
open scoped Matrix

namespace Ye

variable {m i : Type*} [Fintype m] [Fintype i]

/-- The Gram equations compute the normal component of the projected
gradient, even if the original constraints contain redundant rows. -/
noncomputable def denseScaledKernelProjector (F : Matrix m i ℝ) (g : i → ℝ) :
    Option ((m → ℝ) × (i → ℝ)) × ℕ :=
  let D := max (Fintype.card m) (Fintype.card i)
  let out := denseCompatibleSolve (F * Fᵀ) (F *ᵥ g)
  (out.1.map (fun v ↦ (v, g - Fᵀ *ᵥ v)), out.2 + (2 * D ^ 3 + 4 * D ^ 2 + D))

/-- For the dense solve, the normal component is the Moore–Penrose
projection and thus yields the reference projected gradient. -/
theorem denseScaledKernelProjector_spec [DecidableEq m] (F : Matrix m i ℝ) (g : i → ℝ) :
    ∃ v, (denseScaledKernelProjector F g).1 = some (v, g - Fᵀ *ᵥ (Fᵀ.pinv *ᵥ g)) ∧
      Fᵀ *ᵥ v = Fᵀ *ᵥ (Fᵀ.pinv *ᵥ g) := by
  classical
  let c := F *ᵥ g
  let H := F * Fᵀ
  have h := denseCompatibleMinNormSolve_eq F c ⟨g, rfl⟩
  have he : (denseCompatibleMinNormSolve F c).1.isSome := by simp [h]
  have he' : (denseCompatibleSolve H c).1.isSome := by
    change ((denseCompatibleSolve H c).1.map _).isSome at he
    simpa only [Option.isSome_map] using he
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he'
  have he'' : Fᵀ *ᵥ v = F.pinv *ᵥ c := by
    change (denseCompatibleSolve H c).1.map _ = some _ at h
    rw [hv] at h
    exact Option.some.inj h
  have hi : F.pinv * F = Fᵀ * Fᵀ.pinv := by
    rw [← conjTranspose_eq_transpose_of_trivial, pinv_conjTranspose,
      ← conjTranspose_mul, F.isHermitian_pinv_mul.eq]
  have hv' : Fᵀ *ᵥ v = Fᵀ *ᵥ (Fᵀ.pinv *ᵥ g) := by
    rw [he'', show c = F *ᵥ g from rfl, mulVec_mulVec, hi, ← mulVec_mulVec]
  refine ⟨v, ?_, hv'⟩
  change (denseCompatibleSolve H c).1.map _ = _
  rw [hv]
  exact congrArg (fun u ↦ some (v, g - u)) hv'

/-- The normal component and the projected gradient are computed in cubic
dense arithmetic work in the larger of the row and column dimensions. -/
theorem denseScaledKernelProjector_operations_le (F : Matrix m i ℝ) (g : i → ℝ)
    (hD : 1 ≤ max (Fintype.card m) (Fintype.card i)) :
    (denseScaledKernelProjector F g).2 ≤ 31 * (max (Fintype.card m) (Fintype.card i)) ^ 3 := by
  let D := max (Fintype.card m) (Fintype.card i)
  have h := denseCompatibleSolve_operations_le (F * Fᵀ) (F *ᵥ g)
    (le_max_left (Fintype.card m) (Fintype.card i)) (le_max_left _ _) hD
  change 1 ≤ D at hD
  have hD₁ : D ≤ D ^ 2 := by nlinarith only [Nat.mul_le_mul_left D hD]
  have hD₂ : D ^ 2 ≤ D ^ 3 := by nlinarith only [Nat.mul_le_mul_left (D ^ 2) hD]
  change _ ≤ 24 * D ^ 3 at h
  change (denseCompatibleSolve (F * Fᵀ) (F *ᵥ g)).2 +
    (2 * D ^ 3 + 4 * D ^ 2 + D) ≤ _
  change _ ≤ 31 * D ^ 3
  linarith only [h, hD₁, hD₂]

end Ye
