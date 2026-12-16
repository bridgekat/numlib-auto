/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter09.Section03.Descent

/-!
# Ye, Section 9.2.1: The projected LCP potential step

The LCP affine constraint is the GLCP system with matrices $(M,-I,0)$
and right-hand side $-q$. The LCP multiplier has the opposite sign to
the GLCP multiplier because the LCP source writes $s+M^T\pi$.

## Deviations from the source

* **Equation (9.13)** (typo). The first block prints the factor $(n+\rho)/(\Delta n)$ for
  $(n+\rho)/\Delta^k$. See `Ye.lcpScaledGradient`.
-/

open Matrix WithLp

namespace Ye

variable {n : Type*} [Fintype n]

/-- **§9.2** of [ye1997interior]. The strictly feasible LCP pairs. -/
def lcpPotentialInterior (M : Matrix n n ℝ) (q : n → ℝ) :
    Set ((n → ℝ) × (n → ℝ)) :=
  {p | LinearComplementarityFeasible M q p.1 p.2 ∧ (∀ i, 0 < p.1 i) ∧ ∀ i, 0 < p.2 i}

omit [Fintype n] in
/-- **§9.2.1** of [ye1997interior]. View the two LCP blocks as a GLCP
point with an empty third block. -/
def lcpPotentialPoint (p : (n → ℝ) × (n → ℝ)) : GlcpPotentialPoint n PEmpty.{1} :=
  (p.1, p.2, 0)

/-- **§9.2.1** of [ye1997interior]. The two formulations express the same
strictly feasible affine pairs. -/
theorem lcpPotentialInterior_iff_glcp [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p : (n → ℝ) × (n → ℝ)} :
    p ∈ lcpPotentialInterior M q ↔
      glcpInteriorStart M (-1) (0 : Matrix n PEmpty.{1} ℝ) (-q) (lcpPotentialPoint p) := by
  change (p.2 = M *ᵥ p.1 + q ∧ 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ _ ↔
    (M *ᵥ p.1 + (-1 : Matrix n n ℝ) *ᵥ p.2 +
      (0 : Matrix n PEmpty.{1} ℝ) *ᵥ (0 : PEmpty.{1} → ℝ) = -q ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        0 ≤ (0 : PEmpty.{1} → ℝ)) ∧ _
  simp only [neg_mulVec, one_mulVec, zero_mulVec, add_zero, le_refl, and_true]
  constructor
  · rintro ⟨⟨h, hx, hs⟩, hx', hs'⟩
    refine ⟨⟨?_, hx, hs⟩, hx', hs', fun i ↦ PEmpty.elim i⟩
    rw [h, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  · rintro ⟨⟨h, hx, hs⟩, hx', hs', _⟩
    refine ⟨⟨?_, hx, hs⟩, hx', hs'⟩
    rw [← sub_eq_add_neg] at h
    have he : p.2 - M *ᵥ p.1 = q := by
      simpa only [neg_sub, neg_neg] using congrArg Neg.neg h
    simpa only [add_comm] using eq_add_of_sub_eq he

/-- **§9.2.1** of [ye1997interior]. Both scaled gradient blocks have
entries $(n+ρ)x_i s_i/\Delta-1$. -/
noncomputable def lcpPotentialGradientBlock (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) : n → ℝ :=
  fun i ↦ ((Fintype.card n : ℝ) + ρ) / (p.1 ⬝ᵥ p.2) * (p.1 i * p.2 i) - 1

/-- **Equations (9.13)–(9.14)** of [ye1997interior]. The orthogonal projection of the packed scaled
gradient on the scaled tangent space.

**Typo.** The source prints the factor $(n+\rho)/(\Delta n)$ in the first block of (9.13) and
$(n+\rho)/\Delta^k$ in the second. The factor is $(n+\rho)/\Delta^k$ in both blocks, as in the
gradient $\nabla\psi_x$. -/
noncomputable def lcpScaledGradient [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) : n ⊕ n ⊕ PEmpty.{1} → ℝ :=
  glcpPotentialProjectedGradient M (-1) 0 (lcpPotentialPoint p) ρ

/-- **Equation (9.14)** of [ye1997interior]. The scaled normal matrix
$S^2 + M X^2 M^T$, written as the sum of two Gram products. -/
def lcpProjectionGram [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) : Matrix n n ℝ :=
  diagonal p.2 * diagonal p.2 + (M * diagonal p.1) * (M * diagonal p.1)ᵀ

/-- The scaled constraint has blocks $MX$ and $-S$. -/
theorem lcpScaledConstraint_eq [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) :
    glcpPotentialScaledConstraint M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p) =
      fromCols (M * diagonal p.1) (fromCols (-diagonal p.2) 0) := by
  ext i j
  rw [glcpPotentialScaledConstraint, mul_diagonal]
  rcases j with j | (j | j)
  · simp [glcpPotentialConstraint, glcpPotentialCoordinates, lcpPotentialPoint]
  · by_cases hij : i = j
    · subst j
      simp [glcpPotentialConstraint, glcpPotentialCoordinates, lcpPotentialPoint]
    · simp [glcpPotentialConstraint, glcpPotentialCoordinates, lcpPotentialPoint, hij]
  · exact PEmpty.elim j

/-- Its two scaled blocks give the normal matrix in Equation (9.14). -/
theorem lcpScaledConstraint_gram [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) :
    let F := glcpPotentialScaledConstraint M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p)
    F * Fᵀ = lcpProjectionGram M p := by
  dsimp only
  rw [lcpScaledConstraint_eq, transpose_fromCols, fromCols_mul_fromRows,
    transpose_fromCols, fromCols_mul_fromRows]
  simp [lcpProjectionGram, add_comm]

/-- **Equation (9.14)** of [ye1997interior]. The strictly positive slack
block makes the normal matrix positive definite. -/
theorem lcpProjectionGram_posDef [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (hs : ∀ i, 0 < p.2 i) : (lcpProjectionGram M p).PosDef := by
  have hps : (diagonal p.2 * diagonal p.2).PosDef := by
    rw [diagonal_mul_diagonal]
    exact posDef_diagonal_iff.mpr fun i ↦ mul_pos (hs i) (hs i)
  have hmx := posSemidef_self_mul_conjTranspose (M * diagonal p.1)
  rw [conjTranspose_eq_transpose_of_trivial] at hmx
  exact hps.add_posSemidef hmx

/-- The normal matrix in Equation (9.14) is invertible at any positive slack. -/
theorem lcpProjectionGram_isUnit [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (hs : ∀ i, 0 < p.2 i) : IsUnit (lcpProjectionGram M p) :=
  (lcpProjectionGram_posDef M p hs).isUnit

/-- **Equation (9.14)** of [ye1997interior]. The equality multiplier in
the LCP sign convention. -/
noncomputable def lcpPotentialMultiplier [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) : n → ℝ :=
  -glcpPotentialMultiplier M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p) ρ

private theorem lcpScaledGradient_input [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) :
    let g := lcpPotentialGradientBlock p ρ
    glcpPotentialScaledConstraint M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p) *ᵥ
      glcpPotentialScaledGradient (lcpPotentialPoint p) ρ =
      (M * diagonal p.1 - diagonal p.2) *ᵥ g := by
  let g := lcpPotentialGradientBlock p ρ
  have hg : glcpPotentialScaledGradient (lcpPotentialPoint p) ρ = Sum.elim g (Sum.elim g 0) := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · change _ * (p.2 i * p.1 i) - 1 = g i
      rw [mul_comm (p.2 i) (p.1 i)]
      rfl
    · exact PEmpty.elim i
  rw [lcpScaledConstraint_eq, hg, fromCols_mulVec_sumElim, fromCols_mulVec_sumElim]
  simp [add_mulVec, sub_eq_add_neg, g]

/-- **Equation (9.14)** of [ye1997interior]. The LCP multiplier is recovered
by solving its printed normal system. -/
theorem lcpPotentialMultiplier_eq_solve [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2 i)
    (hν : 0 < (Fintype.card n : ℝ) + ρ) [Nonempty n] :
    lcpPotentialMultiplier M p ρ = (lcpProjectionGram M p)⁻¹ *ᵥ
      ((diagonal p.2 - M * diagonal p.1) *ᵥ
        (fun i ↦ p.1 i * p.2 i - (p.1 ⬝ᵥ p.2) / (Fintype.card n + ρ))) := by
  let F := glcpPotentialScaledConstraint M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p)
  have hF : IsUnit (F * Fᵀ) := by
    rw [lcpScaledConstraint_gram M p]
    exact lcpProjectionGram_isUnit M p hs
  have hΔ : 0 < glcpObjective (lcpPotentialPoint p) := glcpObjective_pos hx hs
  unfold lcpPotentialMultiplier
  rw [glcpPotentialMultiplier_eq_inv _ _ _ _ _ hF, lcpScaledConstraint_gram,
    lcpScaledGradient_input]
  let ν : ℝ := Fintype.card n + ρ
  let Δ := p.1 ⬝ᵥ p.2
  have he : (Δ / ν) • lcpPotentialGradientBlock p ρ = fun i ↦ p.1 i * p.2 i - Δ / ν := by
    funext i
    change (Δ / ν) * ((ν / Δ) * (p.1 i * p.2 i) - 1) = _
    have hΔ' : 0 < Δ := hΔ
    have hν' : 0 < ν := hν
    field_simp [hΔ'.ne', hν'.ne']
  change -((Δ / ν) • _) = _
  rw [← mulVec_smul, ← mulVec_smul, he, ← mulVec_neg, ← mulVec_neg, mulVec_neg,
    ← neg_mulVec, neg_sub]

/-- **Equation (9.13)** of [ye1997interior]. Both projected blocks are
given by positive-coordinate scaling of the corresponding trial slacks. -/
theorem lcpScaledGradient_blocks [Nonempty n] [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2 i)
    (hν : 0 < (Fintype.card n : ℝ) + ρ) (i : n) :
    let π := lcpPotentialMultiplier M p ρ
    let c := ((Fintype.card n : ℝ) + ρ) / (p.1 ⬝ᵥ p.2)
    lcpScaledGradient M p ρ (Sum.inl i) = c * (p.1 i * (p.2 + Mᵀ *ᵥ π) i) - 1 ∧
    lcpScaledGradient M p ρ (Sum.inr (Sum.inl i)) = c * (p.2 i * (p.1 - π) i) - 1 := by
  have hΔ : 0 < glcpObjective (lcpPotentialPoint p) := glcpObjective_pos hx hs
  have h (j : n ⊕ n ⊕ PEmpty.{1}) := glcpPotentialProjectedGradient_eq_slacks
    M (-1) (0 : Matrix n PEmpty.{1} ℝ) (lcpPotentialPoint p) ρ hΔ.ne' hν.ne' j
  constructor
  · simpa [lcpScaledGradient, lcpPotentialPoint, lcpPotentialMultiplier,
      glcpPotentialCoordinates, glcpLinearizedDualSlacks, glcpObjective, mulVec_neg,
      sub_eq_add_neg] using h (Sum.inl i)
  · simpa [lcpScaledGradient, lcpPotentialPoint, lcpPotentialMultiplier,
      glcpPotentialCoordinates, glcpLinearizedDualSlacks, glcpObjective, transpose_neg,
      neg_mulVec] using h (Sum.inr (Sum.inl i))

/-- **Algorithm 9.2** of [ye1997interior]. Apply the negative normalized
projected step with the radius of (9.16). -/
noncomputable def lcpPotentialStep [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) : (n → ℝ) × (n → ℝ) :=
  let trial := glcpPotentialStep M (-1) 0 (lcpPotentialPoint p) ρ
  (trial.1, trial.2.1)

private theorem lcpPotentialPoint_step [DecidableEq n] (M : Matrix n n ℝ)
    (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) :
    lcpPotentialPoint (lcpPotentialStep M p ρ) =
      glcpPotentialStep M (-1) 0 (lcpPotentialPoint p) ρ := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact Subsingleton.elim _ _

/-- **Algorithm 9.2** of [ye1997interior]. The projected step preserves
the strict LCP feasible region. -/
theorem lcpPotentialStep_interior [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p : (n → ℝ) × (n → ℝ)} {ρ : ℝ}
    (hp : p ∈ lcpPotentialInterior M q) (hν : 0 ≤ (Fintype.card n : ℝ) + ρ) :
    lcpPotentialStep M p ρ ∈ lcpPotentialInterior M q := by
  apply lcpPotentialInterior_iff_glcp.mpr
  rw [lcpPotentialPoint_step]
  have hα := glcpPotentialRadius_mem_Icc M (-1) 0 (lcpPotentialPoint p) ρ hν
  exact glcpPotentialStep_interior (lcpPotentialInterior_iff_glcp.mp hp) hα.1
    (hα.2.trans_lt (by norm_num))

private theorem lcpPotentialPoint_potential (p : (n → ℝ) × (n → ℝ)) (ρ : ℝ) :
    glcpPotential ρ (lcpPotentialPoint p) = lpPrimalDualPotential ρ p.1 p.2 := by
  simp [glcpPotential, lcpPotentialPoint]

/-- **Equation (9.17)** of [ye1997interior]. The printed decrement holds
for the two-block LCP potential. -/
theorem lcpPotentialStep_decrease [Nonempty n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : n → ℝ} {p : (n → ℝ) × (n → ℝ)} {ρ : ℝ}
    (hp : p ∈ lcpPotentialInterior M q) (hν : 0 ≤ (Fintype.card n : ℝ) + ρ) :
    let D : ℝ := Fintype.card n + ρ + 2
    let G := ‖(toLp 2 (lcpScaledGradient M p ρ) : EuclideanSpace ℝ (n ⊕ n ⊕ PEmpty.{1}))‖
    lpPrimalDualPotential ρ (lcpPotentialStep M p ρ).1 (lcpPotentialStep M p ρ).2 -
        lpPrimalDualPotential ρ p.1 p.2 ≤ -min (G ^ 2 / (2 * D)) (1 / (2 * D)) := by
  simp only [← lcpPotentialPoint_potential, lcpPotentialPoint_step, lcpScaledGradient]
  exact glcpPotentialStep_decrease (lcpPotentialInterior_iff_glcp.mp hp) hν

end Ye
