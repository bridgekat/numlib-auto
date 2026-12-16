/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.Ye.Chapter01.Section03.ComplementarityExtensions
import NumlibSurface.Texts.Ye.Chapter02.Section04

/-!
# Ye, Section 9.3.1: The generalized complementarity potential

Bounding the third block gives a potential threshold that guarantees an
objective gap below tolerance.
-/

namespace Ye

open Matrix

variable {n d : Type*} [Fintype n] [Fintype d]

/-- **§9.3.1** of [ye1997interior]. The generalized complementarity potential adds the
logarithmic barrier of the third block to the primal-dual potential of the first two blocks. -/
noncomputable def glcpPotential (ρ : ℝ) (p : (n → ℝ) × (n → ℝ) × (d → ℝ)) : ℝ :=
  lpPrimalDualPotential ρ p.1 p.2.1 - ∑ j, Real.log (p.2.2 j)

/-- **§9.3.1** of [ye1997interior]. The arithmetic-geometric mean bound for the
potential isolates the logarithm of the complementarity gap. -/
theorem glcpPotential_lower [Nonempty n] {ρ : ℝ} {p : (n → ℝ) × (n → ℝ) × (d → ℝ)}
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2.1 i) :
    (Fintype.card n : ℝ) * Real.log (Fintype.card n : ℝ) +
      ρ * Real.log (glcpObjective p) - ∑ j, Real.log (p.2.2 j) ≤ glcpPotential ρ p := by
  rw [glcpPotential, lpPrimalDualPotential_eq]
  exact sub_le_sub_right (add_le_add (analyticPrimalDualPotential_min hx hs).1 le_rfl) _

/-- **Equation (9.28)** of [ye1997interior]. If the strictly positive third block
is bounded by $R$, a potential below the stated threshold gives objective gap below $\epsilon$. -/
theorem glcpObjective_lt_of_potential_lt [Nonempty n]
    {p : (n → ℝ) × (n → ℝ) × (d → ℝ)} {ρ R ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε)
    (hx : ∀ i, 0 < p.1 i) (hs : ∀ i, 0 < p.2.1 i)
    (hz : ∀ j, 0 < p.2.2 j) (hupper : ∀ j, p.2.2 j ≤ R)
    (hpot : glcpPotential ρ p < (Fintype.card n : ℝ) * Real.log (Fintype.card n : ℝ) -
      (Fintype.card d : ℝ) * Real.log R + ρ * Real.log ε) :
    glcpObjective p < ε := by
  have hzlog : ∑ j, Real.log (p.2.2 j) ≤ (Fintype.card d : ℝ) * Real.log R := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset d)) ↦
        Real.log_le_log (hz j) (hupper j))
  have hlow := glcpPotential_lower (ρ := ρ) hx hs
  by_contra! hgap
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hε hgap) hρ.le
  linarith only [hpot, hzlog, hlow, hlog]

end Ye
