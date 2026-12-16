/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section02.ProjectedStep

/-!
# Ye, Section 9.2.1: The LCP condition matrix

The condition matrix is the compression of the tangent projector to
equal primal and slack blocks.
-/

open Matrix WithLp

namespace Ye

variable {n : Type*} [Fintype n]

/-- **§9.2.1** of [ye1997interior]. The matrix $H(x,s)$ in the squared
projected-gradient norm. -/
noncomputable def lcpPotentialConditionMatrix [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) : Matrix n n ℝ :=
  let D := M * diagonal p.1 - diagonal p.2
  (2 : ℝ) • (1 : Matrix n n ℝ) - Dᵀ * (lcpProjectionGram M p)⁻¹ * D

private theorem lcpRepeatedBlock_projection_sq [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (hs : ∀ i, 0 < p.2 i) (g : n → ℝ) :
    let F := glcpPotentialScaledConstraint M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p)
    let u : n ⊕ n ⊕ PEmpty.{1} → ℝ := Sum.elim g (Sum.elim g 0)
    let r := u - Fᵀ *ᵥ ((lcpProjectionGram M p)⁻¹ *ᵥ (F *ᵥ u))
    ‖(toLp 2 r : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ ^ 2 =
      g ⬝ᵥ (lcpPotentialConditionMatrix M p *ᵥ g) := by
  let F := glcpPotentialScaledConstraint M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p)
  let u : n ⊕ n ⊕ PEmpty.{1} → ℝ := Sum.elim g (Sum.elim g 0)
  let G := lcpProjectionGram M p
  let D := M * diagonal p.1 - diagonal p.2
  let w := G⁻¹ *ᵥ (F *ᵥ u)
  let r := u - Fᵀ *ᵥ w
  have hG : F * Fᵀ = G := lcpScaledConstraint_gram M p
  have hunt := lcpProjectionGram_isUnit M p hs
  have hik : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hunt
  have hker : F *ᵥ r = 0 := by
    change F *ᵥ (u - Fᵀ *ᵥ (G⁻¹ *ᵥ (F *ᵥ u))) = 0
    rw [mulVec_sub, mulVec_mulVec, hG, mulVec_mulVec, mul_nonsing_inv _ hik,
      one_mulVec, sub_self]
  have hpair : r ⬝ᵥ r = u ⬝ᵥ r := by
    change (u - Fᵀ *ᵥ w) ⬝ᵥ r = _
    rw [sub_dotProduct, dotProduct_comm (Fᵀ *ᵥ w), dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose, hker, zero_dotProduct, sub_zero]
  have huu : u ⬝ᵥ u = 2 * (g ⬝ᵥ g) := by
    simp [u, dotProduct, Fintype.sum_sum_type, two_mul]
  have hFu : F *ᵥ u = D *ᵥ g := by
    change glcpPotentialScaledConstraint M (-1) (0 : Matrix n PEmpty.{1} ℝ)
      (lcpPotentialPoint p) *ᵥ _ = _
    rw [lcpScaledConstraint_eq]
    simp [u, D, sub_eq_add_neg, add_mulVec]
  change ‖(toLp 2 r : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ ^ 2 = _
  rw [← dotProduct_self_eq_norm_sq, hpair]
  have hForm : lcpPotentialConditionMatrix M p *ᵥ g =
      (2 : ℝ) • g - Dᵀ *ᵥ (G⁻¹ *ᵥ (D *ᵥ g)) := by
    change ((2 : ℝ) • (1 : Matrix n n ℝ) - Dᵀ * G⁻¹ * D) *ᵥ g = _
    simp only [sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec]
    rw [Matrix.mul_assoc]
  have hDot : g ⬝ᵥ (Dᵀ *ᵥ (G⁻¹ *ᵥ (D *ᵥ g))) = (D *ᵥ g) ⬝ᵥ (G⁻¹ *ᵥ (D *ᵥ g)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  change u ⬝ᵥ (u - Fᵀ *ᵥ w) = g ⬝ᵥ (lcpPotentialConditionMatrix M p *ᵥ g)
  rw [dotProduct_sub, huu, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hFu,
    hForm, dotProduct_sub, dotProduct_smul, smul_eq_mul, hDot]
  change _ - _ ⬝ᵥ (G⁻¹ *ᵥ (F *ᵥ u)) = _
  rw [hFu]

/-- **§9.2.1** of [ye1997interior]. The condition matrix is positive
semidefinite when the slack block is strictly positive. -/
theorem lcpPotentialConditionMatrix_posSemidef [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (hs : ∀ i, 0 < p.2 i) :
    (lcpPotentialConditionMatrix M p).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    have hG : (lcpProjectionGram M p)ᵀ = lcpProjectionGram M p := by
      rw [← lcpScaledConstraint_gram M p, transpose_mul, transpose_transpose]
    simp only [lcpPotentialConditionMatrix, transpose_sub, transpose_smul, transpose_one,
      transpose_mul, transpose_nonsing_inv, transpose_transpose, hG, Matrix.mul_assoc]
  · intro g
    rw [star_trivial, ← lcpRepeatedBlock_projection_sq M p hs g]
    positivity

/-- **§9.2.1** of [ye1997interior]. The projected-gradient norm squared
equals the common block paired with the condition matrix. -/
theorem lcpScaledGradient_norm_sq_eq [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) (hs : ∀ i, 0 < p.2 i) :
    let g := lcpPotentialGradientBlock p ρ
    ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖ ^ 2 =
      g ⬝ᵥ (lcpPotentialConditionMatrix M p *ᵥ g) := by
  let F := glcpPotentialScaledConstraint M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p)
  let g := lcpPotentialGradientBlock p ρ
  let u : n ⊕ n ⊕ PEmpty.{1} → ℝ := Sum.elim g (Sum.elim g 0)
  have hu : glcpPotentialScaledGradient (lcpPotentialPoint p) ρ = u := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · change _ * (p.2 i * p.1 i) - 1 = g i
      rw [mul_comm (p.2 i) (p.1 i)]
      rfl
    · exact PEmpty.elim i
  have hG : F * Fᵀ = lcpProjectionGram M p := lcpScaledConstraint_gram M p
  have hunit : IsUnit (Fᵀᴴ * Fᵀ) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hG]
    exact lcpProjectionGram_isUnit M p hs
  have hp : lcpScaledGradient M p ρ = u - Fᵀ *ᵥ ((lcpProjectionGram M p)⁻¹ *ᵥ (F *ᵥ u)) := by
    change glcpPotentialScaledGradient (lcpPotentialPoint p) ρ -
      Fᵀ *ᵥ (Fᵀ.pinv *ᵥ glcpPotentialScaledGradient (lcpPotentialPoint p) ρ) = _
    rw [hu, pinv_eq_inv_conjTranspose_mul_self_mul_conjTranspose_of_isUnit hunit,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose, hG, ← mulVec_mulVec]
  rw [hp]
  exact lcpRepeatedBlock_projection_sq M p hs g

end Ye
