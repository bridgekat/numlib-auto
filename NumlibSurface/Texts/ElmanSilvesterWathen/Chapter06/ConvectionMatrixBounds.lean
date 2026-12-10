/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter06.Section05
import Mathlib.Analysis.Matrix.Order
import Numlib.LinearAlgebra.Matrix.Decomposition.SVD

/-!
# Elman, Silvester and Wathen, Chapter 6: Spectral bounds for stiffness-scaled convection

This module accompanies Chapter 6 of [elman2014finite]. Problem 6.11. The Euclidean operator norm of
the stiffness-scaled convection matrix is bounded by the product of the wind norm and the Poincaré
constant. The inverse half-power is the inverse of the positive square root.
-/

open Matrix MeasureTheory SobolevMultiIndex TopologicalSpace WithLp
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ENNReal

namespace ElmanSilvesterWathen.Chapter06

noncomputable section

variable {n : ℕ} {Ω : Opens (FlowSpace n)} {ι : Type*} [Fintype ι]

local notation "V" => FlowSpace n
local notation "H" => SobolevEuclidean n 1 2 Ω
local notation "μ" => volume.restrict (Ω : Set V)
local notation "Wind" => Lp V ⊤ μ

private theorem dotProduct_mulVec_of_symm {S : Matrix ι ι ℝ} (hS : Sᵀ = S)
    (x y : ι → ℝ) : y ⬝ᵥ (S *ᵥ x) = (S *ᵥ y) ⬝ᵥ x := by
  calc
    _ = y ⬝ᵥ (Sᵀ *ᵥ x) := by rw [hS]
    _ = _ := by rw [dotProduct_transpose_mulVec, dotProduct_comm]

private theorem norm_toLp_eq_sqrt_dotProduct (v : ι → ℝ) :
    Real.sqrt (v ⬝ᵥ v) = ‖toLp 2 v‖ := by
  calc
    _ = Real.sqrt ⟪toLp 2 v, toLp 2 v⟫_ℝ := by
      rw [EuclideanSpace.real_inner_eq_sum]
      rfl
    _ = _ := by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

variable [DecidableEq ι]

/-- Problem 6.11. The Euclidean operator norm of the stiffness-scaled
convection matrix is bounded by the product of the wind norm and the
Poincaré constant. The inverse half-power is the inverse of the positive
square root. -/
theorem scaledConvectionMatrix_norm_le (w : Wind) (φ : ι → H) {L : ℝ} (hL : 0 ≤ L)
    (hP : ∀ y : ι → ℝ, ‖fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 Ω volume
      (∑ j, y j • φ j)‖ ≤ L * gradNorm (∑ j, y j • φ j))
    (hA : ((Elliptic.dirichletForm Ω).gramMatrix φ).PosDef) :
    let A := (Elliptic.dirichletForm Ω).gramMatrix φ
    let S := (CFC.sqrt A)⁻¹
    ‖S * convectionMatrix w φ * S‖ ≤ ‖w‖ * L := by
  intro A S
  let R := CFC.sqrt A
  let N := convectionMatrix w φ
  have hR₂ : R * R = A := by
    rw [← pow_two]
    exact CFC.sq_sqrt A hA.posSemidef.nonneg
  have hRt : Rᵀ = R :=
    Matrix.isHermitian_iff_isSymm.1 (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).1
  have hRu : IsUnit R := isUnit_of_mul_isUnit_right (show IsUnit (R * R) by
    rw [hR₂]
    exact hA.isUnit)
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).1 hRu
  have hSt : Sᵀ = S := by
    change R⁻¹ᵀ = R⁻¹
    rw [transpose_nonsing_inv, hRt]
  have henergy : S * A * S = 1 := by
    change R⁻¹ * A * R⁻¹ = 1
    rw [← hR₂, ← Matrix.mul_assoc R⁻¹ R R, nonsing_inv_mul _ hRdet, Matrix.one_mul,
      mul_nonsing_inv _ hRdet]
  have hsqrt (x : ι → ℝ) : Real.sqrt ((S *ᵥ x) ⬝ᵥ (A *ᵥ (S *ᵥ x))) = ‖toLp 2 x‖ := by
    have h : x ⬝ᵥ (S *ᵥ (A *ᵥ (S *ᵥ x))) = x ⬝ᵥ x := by
      rw [mulVec_mulVec, mulVec_mulVec, henergy, one_mulVec]
    rw [dotProduct_mulVec_of_symm hSt] at h
    rw [h, norm_toLp_eq_sqrt_dotProduct]
  have hpair (x y : ι → ℝ) : |y ⬝ᵥ ((S * N * S) *ᵥ x)| ≤
      ‖w‖ * L * ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
    have h := convectionMatrix_pairing_le w φ (S *ᵥ x) (S *ᵥ y) L (hP (S *ᵥ y))
    change |(S *ᵥ y) ⬝ᵥ (N *ᵥ (S *ᵥ x))| ≤ _ at h
    rw [hsqrt, hsqrt] at h
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec_of_symm hSt]
    exact h
  let M := S * N * S
  change ‖M‖ ≤ _
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hL)
  intro x
  let y := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) M x
  change ‖y‖ ≤ _
  by_cases hzero : ‖y‖ = 0
  · simp only [hzero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) hL) (norm_nonneg _)
  have hyp := hpair (ofLp x) (ofLp y)
  have he : ofLp y ⬝ᵥ (M *ᵥ ofLp x) = ‖y‖ ^ 2 := by
    rw [show M *ᵥ ofLp x = ofLp y from rfl, ← real_inner_self_eq_norm_sq]
    rw [EuclideanSpace.real_inner_eq_sum]
    rfl
  rw [he, abs_of_nonneg (sq_nonneg _)] at hyp
  rw [pow_two] at hyp
  exact le_of_mul_le_mul_right hyp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))

/-- Largest singular value form of the same stiffness-scaled estimate. -/
theorem scaledConvectionMatrix_singularValue_le (w : Wind) (φ : ι → H) {L : ℝ} (hL : 0 ≤ L)
    (hP : ∀ y : ι → ℝ, ‖fnL ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis 1 2 Ω volume
      (∑ j, y j • φ j)‖ ≤ L * gradNorm (∑ j, y j • φ j))
    (hA : ((Elliptic.dirichletForm Ω).gramMatrix φ).PosDef) :
    let A := (Elliptic.dirichletForm Ω).gramMatrix φ
    let S := (CFC.sqrt A)⁻¹
    (S * convectionMatrix w φ * S).sortedSingularValues 0 ≤ ‖w‖ * L := by
  intro A S
  rw [Matrix.sortedSingularValues_zero_eq_l2_opNorm]
  exact scaledConvectionMatrix_norm_le w φ hL hP hA

end
end ElmanSilvesterWathen.Chapter06
