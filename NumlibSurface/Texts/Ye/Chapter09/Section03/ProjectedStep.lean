/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.Decomposition.SVD
import Numlib.Analysis.Normed.Lp.PiLp
import NumlibSurface.Texts.Ye.Chapter09.Section03

/-!
# Ye, Section 9.3.1: The projected GLCP step

The projected potential gradient gives a scaled tangent direction.
The multiplier is recovered from the transpose of the scaled matrix,
with the printed normal-equation inverse when its Gram matrix is invertible.

## Deviations from the source

* **§9.3.1, the ellipsoidal problem and $p^k$** (typo). The source prints "maximize" and garbled
  factors $(n+\rho)/(\Delta\rho)$, $(n+\rho)/(\Delta\Delta^k)$. See
  `Ye.glcpPotentialProjectedGradient`.
-/

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

namespace Ye

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- The three coordinate blocks in the GLCP gradient projection. -/
abbrev GlcpPotentialPoint (n d : Type*) := (n → ℝ) × (n → ℝ) × (d → ℝ)

/-- **§9.3.1** of [ye1997interior]. Stack the coordinates in the order
of the constraint matrix. -/
def glcpPotentialCoordinates (p : GlcpPotentialPoint n d) : n ⊕ n ⊕ d → ℝ :=
  Sum.elim p.1 (Sum.elim p.2.1 p.2.2)

private def unpackPotentialCoordinates (v : n ⊕ n ⊕ d → ℝ) : GlcpPotentialPoint n d :=
  (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr (Sum.inl i)), fun i ↦ v (Sum.inr (Sum.inr i)))

omit [Fintype m] [Fintype n] [Fintype d] in
@[simp] private theorem pack_unpackPotentialCoordinates (v : n ⊕ n ⊕ d → ℝ) :
    glcpPotentialCoordinates (unpackPotentialCoordinates v) = v := by
  funext i
  rcases i with i | i
  · rfl
  · cases i <;> rfl

/-- **§9.3.1** of [ye1997interior]. The combined GLCP constraint matrix. -/
def glcpPotentialConstraint (A B : Matrix m n ℝ) (C : Matrix m d ℝ) : Matrix m (n ⊕ n ⊕ d) ℝ :=
  Matrix.fromCols A (Matrix.fromCols B C)

/-- **§9.3.1** of [ye1997interior]. The scaled constraint matrix
$(AX, BS, CZ)$ at the current point. -/
def glcpPotentialScaledConstraint [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) : Matrix m (n ⊕ n ⊕ d) ℝ :=
  glcpPotentialConstraint A B C * diagonal (glcpPotentialCoordinates p)

private def linearCost (p : GlcpPotentialPoint n d) : n ⊕ n ⊕ d → ℝ :=
  Sum.elim p.2.1 (Sum.elim p.1 0)

/-- **§9.3.1** of [ye1997interior]. The scaled GLCP gradient has first
two blocks $(n+ρ)Xs/Δ-e$ and $(n+ρ)Sx/Δ-e$ and third block $-e$. -/
noncomputable def glcpPotentialScaledGradient (p : GlcpPotentialPoint n d) (ρ : ℝ) :
    n ⊕ n ⊕ d → ℝ :=
  let ν : ℝ := Fintype.card n + ρ
  fun i ↦ (ν / glcpObjective p) * (glcpPotentialCoordinates p i * linearCost p i) - 1

/-- **§9.3.1** of [ye1997interior]. The minimum-norm multiplier of the
scaled gradient projection, expressed in objective-gradient units. -/
noncomputable def glcpPotentialMultiplier [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ) : m → ℝ :=
  let F := glcpPotentialScaledConstraint A B C p
  (glcpObjective p / (Fintype.card n + ρ)) • (Fᵀ.pinv *ᵥ glcpPotentialScaledGradient p ρ)

/-- **§9.3.1** of [ye1997interior]. The orthogonal projection of the scaled gradient onto the kernel
of $(AX, BS, CZ)$.

**Typo.** The source prints "maximize" in the ellipsoidal problem of §9.3.1, although its minimal
solution $-\alpha p^k/\|p^k\|$ is used as the descent direction, and it prints the factors
$(n+\rho)/(\Delta\rho)$ and $(n+\rho)/(\Delta\Delta^k)$ in the first two blocks of $p^k$. The
intended problem minimizes the gradient pairing, and all three blocks have the factor
$(n+\rho)/\Delta^k$. -/
noncomputable def glcpPotentialProjectedGradient [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ) : n ⊕ n ⊕ d → ℝ :=
  let F := glcpPotentialScaledConstraint A B C p
  let g := glcpPotentialScaledGradient p ρ
  g - Fᵀ *ᵥ (Fᵀ.pinv *ᵥ g)

/-- **§9.3.1** of [ye1997interior]. When the scaled Gram matrix is
invertible, the multiplier is given by the printed inverse formula. -/
theorem glcpPotentialMultiplier_eq_inv [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ)
    (hF : IsUnit (glcpPotentialScaledConstraint A B C p *
      (glcpPotentialScaledConstraint A B C p)ᵀ)) :
    let F := glcpPotentialScaledConstraint A B C p
    glcpPotentialMultiplier A B C p ρ =
      (glcpObjective p / (Fintype.card n + ρ)) •
        ((F * Fᵀ)⁻¹ *ᵥ (F *ᵥ glcpPotentialScaledGradient p ρ)) := by
  dsimp only [glcpPotentialMultiplier]
  let F := glcpPotentialScaledConstraint A B C p
  have hunit : IsUnit ((Fᵀ)ᴴ * Fᵀ) := by
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  change (_ : ℝ) • (Fᵀ.pinv *ᵥ _) = _
  rw [pinv_eq_inv_conjTranspose_mul_self_mul_conjTranspose_of_isUnit hunit,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose, ← mulVec_mulVec]

/-- **§9.3.1** of [ye1997interior]. The projected gradient solves the
homogeneous scaled constraint. -/
theorem glcpPotentialProjectedGradient_kernel [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ) :
    glcpPotentialScaledConstraint A B C p *ᵥ glcpPotentialProjectedGradient A B C p ρ = 0 := by
  let F := glcpPotentialScaledConstraint A B C p
  let g := glcpPotentialScaledGradient p ρ
  have he := conjTranspose_mul_mul_pinv Fᵀ
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at he
  change F *ᵥ (g - Fᵀ *ᵥ (Fᵀ.pinv *ᵥ g)) = 0
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, he, sub_self]

/-- **§9.3.1** of [ye1997interior]. Projection preserves the pairing
of the gradient with any tangent scaled displacement. -/
theorem glcpPotentialProjectedGradient_pairing [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ)
    {t : n ⊕ n ⊕ d → ℝ} (ht : glcpPotentialScaledConstraint A B C p *ᵥ t = 0) :
    glcpPotentialScaledGradient p ρ ⬝ᵥ t = glcpPotentialProjectedGradient A B C p ρ ⬝ᵥ t := by
  let F := glcpPotentialScaledConstraint A B C p
  let g := glcpPotentialScaledGradient p ρ
  change g ⬝ᵥ t = (g - Fᵀ *ᵥ (Fᵀ.pinv *ᵥ g)) ⬝ᵥ t
  rw [sub_dotProduct, dotProduct_comm (Fᵀ *ᵥ _), dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose, ht, zero_dotProduct, sub_zero]

omit [Fintype n] [Fintype d] in
private theorem packedDualSlacks_eq (A B : Matrix m n ℝ) (C : Matrix m d ℝ)
    (p : GlcpPotentialPoint n d) (π : m → ℝ) :
    glcpPotentialCoordinates (glcpLinearizedDualSlacks A B C p.1 p.2.1 π) =
      linearCost p - (glcpPotentialConstraint A B C)ᵀ *ᵥ π := by
  funext i
  rcases i with i | (i | i) <;>
    simp [glcpLinearizedDualSlacks, glcpPotentialCoordinates, glcpPotentialConstraint,
      Matrix.fromCols, Matrix.mulVec, dotProduct, linearCost, Function.swap]

/-- **§9.3.1** of [ye1997interior]. The projected gradient subtracts the
all-ones vector from the rescaled componentwise primal-dual products. -/
theorem glcpPotentialProjectedGradient_eq_slacks [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ)
    (hΔ : glcpObjective p ≠ 0) (hν : (Fintype.card n : ℝ) + ρ ≠ 0) (i : n ⊕ n ⊕ d) :
    let ν : ℝ := Fintype.card n + ρ
    let π := glcpPotentialMultiplier A B C p ρ
    let w := glcpPotentialCoordinates (glcpLinearizedDualSlacks A B C p.1 p.2.1 π)
    glcpPotentialProjectedGradient A B C p ρ i =
      (ν / glcpObjective p) * (glcpPotentialCoordinates p i * w i) - 1 := by
  dsimp only
  let ν : ℝ := Fintype.card n + ρ
  let Δ := glcpObjective p
  let F := glcpPotentialScaledConstraint A B C p
  let G := glcpPotentialConstraint A B C
  let x := glcpPotentialCoordinates p
  let projectedMultiplier := Fᵀ.pinv *ᵥ glcpPotentialScaledGradient p ρ
  have he : Fᵀ *ᵥ projectedMultiplier = diagonal x *ᵥ (Gᵀ *ᵥ projectedMultiplier) := by
    change (G * diagonal x)ᵀ *ᵥ projectedMultiplier = _
    rw [transpose_mul, diagonal_transpose, ← mulVec_mulVec]
  change ((ν / Δ) * (x i * linearCost p i) - 1) - (Fᵀ *ᵥ projectedMultiplier) i =
    (ν / Δ) * (x i * glcpPotentialCoordinates (glcpLinearizedDualSlacks A B C p.1 p.2.1
      ((Δ / ν) • projectedMultiplier)) i) - 1
  rw [packedDualSlacks_eq, he, mulVec_diagonal, mulVec_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  let w := (Gᵀ *ᵥ projectedMultiplier) i
  change (ν / Δ) * (x i * linearCost p i) - 1 - x i * w =
    (ν / Δ) * (x i * (linearCost p i - Δ / ν * w)) - 1
  have hscale : (ν / Δ) * (Δ / ν) = 1 := by
    have hΔ' : Δ ≠ 0 := hΔ
    have hν' : ν ≠ 0 := hν
    field_simp
  calc
    _ = (ν / Δ) * (x i * linearCost p i) - 1 - ((ν / Δ) * (Δ / ν)) * (x i * w) := by
      rw [hscale, one_mul]
    _ = _ := by ring

/-- **Equation (9.16)** of [ye1997interior], as used in §9.3.1.
The GLCP radius is capped at the reciprocal of $n+ρ+2$. -/
noncomputable def glcpPotentialRadius [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ) : ℝ :=
  let G := ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
    EuclideanSpace ℝ (n ⊕ n ⊕ d))‖
  min (G / (Fintype.card n + ρ + 2)) (1 / (Fintype.card n + ρ + 2))

/-- **§9.3.1** of [ye1997interior]. The negative projected gradient
normalized to the selected radius. It vanishes at a zero projected gradient. -/
noncomputable def glcpPotentialScaledStep [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ) : n ⊕ n ⊕ d → ℝ :=
  let g := glcpPotentialProjectedGradient A B C p ρ
  (-glcpPotentialRadius A B C p ρ / ‖(toLp 2 g : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖) • g

/-- **§9.3.1** of [ye1997interior]. Apply the scaled tangent displacement
to the three primal blocks. -/
noncomputable def glcpPotentialStep [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ) :
    GlcpPotentialPoint n d :=
  let w := glcpPotentialCoordinates p
  let t := glcpPotentialScaledStep A B C p ρ
  unpackPotentialCoordinates (fun i ↦ w i * (1 + t i))

/-- **§9.3.1** of [ye1997interior]. The update multiplies each packed
coordinate by one plus the scaled displacement. -/
theorem glcpPotentialStep_coordinates [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ) :
    glcpPotentialCoordinates (glcpPotentialStep A B C p ρ) =
      fun i ↦ glcpPotentialCoordinates p i * (1 + glcpPotentialScaledStep A B C p ρ i) := by
  simp only [glcpPotentialStep, pack_unpackPotentialCoordinates]

/-- The scaled displacement has norm at most the chosen radius. -/
theorem glcpPotentialScaledStep_norm_le [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ)
    (hα : 0 ≤ glcpPotentialRadius A B C p ρ) :
    ‖(toLp 2 (glcpPotentialScaledStep A B C p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ≤
      glcpPotentialRadius A B C p ρ := by
  unfold glcpPotentialScaledStep
  rw [toLp_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hα,
    abs_of_nonneg (norm_nonneg _)]
  by_cases h : ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ = 0
  · simp [h, hα]
  · rw [div_mul_cancel₀ _ h]

/-- The prescribed GLCP radius lies between zero and one half for a nonnegative
logarithm coefficient. -/
theorem glcpPotentialRadius_mem_Icc [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ)
    (hν : 0 ≤ (Fintype.card n : ℝ) + ρ) :
    glcpPotentialRadius A B C p ρ ∈ Set.Icc 0 (1 / 2) := by
  have hden : 0 < (Fintype.card n : ℝ) + ρ + 2 := by linarith
  refine ⟨le_min (div_nonneg (norm_nonneg _) hden.le) (div_nonneg zero_le_one hden.le), ?_⟩
  exact (min_le_right _ _).trans ((div_le_iff₀ hden).2 (by linarith))

/-- The normalized displacement satisfies the scaled homogeneous constraint. -/
theorem glcpPotentialScaledStep_kernel [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ) :
    glcpPotentialScaledConstraint A B C p *ᵥ glcpPotentialScaledStep A B C p ρ = 0 := by
  unfold glcpPotentialScaledStep
  rw [mulVec_smul, glcpPotentialProjectedGradient_kernel, smul_zero]

/-- The directional linear term of the selected step attains minus the product of
the radius and projected-gradient norm. -/
theorem glcpPotentialScaledStep_pairing [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ) :
    glcpPotentialScaledGradient p ρ ⬝ᵥ glcpPotentialScaledStep A B C p ρ =
      -glcpPotentialRadius A B C p ρ *
        ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ := by
  rw [glcpPotentialProjectedGradient_pairing A B C p ρ
    (glcpPotentialScaledStep_kernel A B C p ρ)]
  unfold glcpPotentialScaledStep
  rw [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq, pow_two, ← mul_assoc]
  by_cases h : ‖(toLp 2 (glcpPotentialProjectedGradient A B C p ρ) :
      EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ = 0
  · simp [h]
  · rw [div_mul_cancel₀ _ h]

/-- **§9.3.1** of [ye1997interior]. The actual scaled displacement minimizes
the gradient pairing on the tangent ball of the chosen radius. -/
theorem glcpPotentialScaledStep_minimizes [DecidableEq m] [DecidableEq n] [DecidableEq d]
    (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) (ρ : ℝ)
    {t : n ⊕ n ⊕ d → ℝ} (ht : glcpPotentialScaledConstraint A B C p *ᵥ t = 0)
    (htnorm : ‖(toLp 2 t : EuclideanSpace ℝ (n ⊕ n ⊕ d))‖ ≤ glcpPotentialRadius A B C p ρ) :
    glcpPotentialScaledGradient p ρ ⬝ᵥ glcpPotentialScaledStep A B C p ρ ≤
      glcpPotentialScaledGradient p ρ ⬝ᵥ t := by
  rw [glcpPotentialScaledStep_pairing, glcpPotentialProjectedGradient_pairing A B C p ρ ht]
  let g := glcpPotentialProjectedGradient A B C p ρ
  let gv : EuclideanSpace ℝ (n ⊕ n ⊕ d) := toLp 2 g
  let tv : EuclideanSpace ℝ (n ⊕ n ⊕ d) := toLp 2 t
  have h := abs_real_inner_le_norm tv gv
  change -glcpPotentialRadius A B C p ρ * ‖gv‖ ≤ g ⬝ᵥ t
  have hC : |g ⬝ᵥ t| ≤ ‖tv‖ * ‖gv‖ := by
    simpa only [gv, tv, EuclideanSpace.inner_toLp_toLp, star_trivial] using h
  have hprod := mul_le_mul_of_nonneg_right htnorm (norm_nonneg gv)
  linarith only [(abs_le.mp hC).1, hprod]

omit [Fintype m] in
private theorem packed_affine (A B : Matrix m n ℝ) (C : Matrix m d ℝ) (p : GlcpPotentialPoint n d) :
    glcpPotentialConstraint A B C *ᵥ glcpPotentialCoordinates p =
      A *ᵥ p.1 + B *ᵥ p.2.1 + C *ᵥ p.2.2 := by
  ext i
  simp [glcpPotentialConstraint, glcpPotentialCoordinates, Matrix.fromCols, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, add_assoc]

omit [Fintype n] [Fintype d] [Fintype m] in
/-- The three coordinate blocks are strictly positive exactly when the packed vector is. -/
theorem glcpPotentialCoordinates_pos_iff (p : GlcpPotentialPoint n d) :
    (∀ i, 0 < glcpPotentialCoordinates p i) ↔
      (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2.1 i) ∧ ∀ i, 0 < p.2.2 i := by
  constructor
  · intro h
    exact ⟨fun i ↦ h (Sum.inl i), fun i ↦ h (Sum.inr (Sum.inl i)),
      fun i ↦ h (Sum.inr (Sum.inr i))⟩
  · rintro ⟨hx, hs, hz⟩ (i | (i | i))
    · exact hx i
    · exact hs i
    · exact hz i

/-- **§9.3.1** of [ye1997interior]. The projected step preserves strict
feasibility whenever its chosen radius is nonnegative and below one. -/
theorem glcpPotentialStep_interior [DecidableEq m] [DecidableEq n] [DecidableEq d]
    {A B : Matrix m n ℝ} {C : Matrix m d ℝ} {q : m → ℝ} {p : GlcpPotentialPoint n d} {ρ : ℝ}
    (hp : glcpInteriorStart A B C q p)
    (hα : 0 ≤ glcpPotentialRadius A B C p ρ) (hα' : glcpPotentialRadius A B C p ρ < 1) :
    glcpInteriorStart A B C q (glcpPotentialStep A B C p ρ) := by
  let t := glcpPotentialScaledStep A B C p ρ
  let x := glcpPotentialCoordinates p
  let F := glcpPotentialConstraint A B C
  let trial := glcpPotentialStep A B C p ρ
  have htx : glcpPotentialCoordinates trial = x + diagonal x *ᵥ t := by
    rw [show trial = glcpPotentialStep A B C p ρ from rfl, glcpPotentialStep_coordinates]
    funext i
    change x i * (1 + t i) = (x + diagonal x *ᵥ t) i
    rw [Pi.add_apply, mulVec_diagonal]
    ring
  have hker : (F * diagonal x) *ᵥ t = 0 := by
    change glcpPotentialScaledConstraint A B C p *ᵥ glcpPotentialScaledStep A B C p ρ = 0
    exact glcpPotentialScaledStep_kernel A B C p ρ
  have haf : F *ᵥ glcpPotentialCoordinates trial = q := by
    rw [htx, mulVec_add, mulVec_mulVec, hker, add_zero]
    rw [show F *ᵥ x = _ from packed_affine A B C p]
    exact hp.1.1
  have htpos : ∀ i, 0 < glcpPotentialCoordinates trial i := by
    have hx := (glcpPotentialCoordinates_pos_iff p).mpr hp.2
    intro i
    rw [show trial = glcpPotentialStep A B C p ρ from rfl, glcpPotentialStep_coordinates]
    have hi := (PiLp.norm_apply_le (toLp 2 t) i).trans
      (glcpPotentialScaledStep_norm_le A B C p ρ hα)
    exact mul_pos (hx i) (by linarith only [(abs_le.mp hi).1, hα'])
  obtain ⟨hx, hs, hz⟩ := (glcpPotentialCoordinates_pos_iff trial).mp htpos
  exact ⟨⟨(packed_affine A B C trial).symm ▸ haf,
    fun i ↦ (hx i).le, fun i ↦ (hs i).le, fun i ↦ (hz i).le⟩, hx, hs, hz⟩

end Ye
