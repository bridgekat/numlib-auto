/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.PrincipalSchurSigns
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03.BasicMatrix

/-!
# Principal signs of the nonlinear complementarity Jacobian

The condition in Corollary 5.3.20(c) concerns determinant signs.
The printed determinant equality to a fixed unit is stronger and need
not hold even for a one-dimensional nonsingular Jacobian.
-/

open Matrix

namespace FacchineiPang.Chapter05

open FacchineiPang.Chapter01 FacchineiPang.Chapter03

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private theorem ncpSupport_disjoint_ncpDegenerate (F : E → E) (x : E) :
    Disjoint (ncpSupport x) (ncpDegenerate F x) := by
  apply Finset.disjoint_left.mpr
  intro i hg hb
  have hp : 0 < x i := by simpa [ncpSupport] using hg
  have hz : x i = 0 ∧ F x i = 0 := by simpa [ncpDegenerate] using hb
  exact hp.ne' hz.1

/-- The equivalence of **Corollary 5.3.20(b) and (c)** of [facchinei2003finite]
with the sign in clause (c) made explicit. The P test uses determinants of
the principal restrictions of the Schur complement. -/
theorem corollary_5_3_20_b_iff_c (F : E → E) (x : E) :
    let γ := ncpSupport x
    let β := ncpDegenerate F x
    let A := ncpJacobian F x
    (IsUnit (ncpBasicMatrix F x) ∧ ∀ t ⊆ β, 0 < (A.principalSchur γ t).det) ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s : Finset (Fin n), γ ⊆ s → s ⊆ γ ∪ β →
        0 < σ * (A.submatrix (Subtype.val : s → Fin n) Subtype.val).det :=
  principalSchur_positive_iff_principalSigns _ _ _ (ncpSupport_disjoint_ncpDegenerate F x)

/-- **Proposition 5.3.21(b) ⇒ (c)** of [facchinei2003finite]. The common
strict sign of the selected principal blocks gives their nonsingularity. -/
theorem proposition_5_3_21_b_implies_c (F : E → E) (x : E) (hx : definition_1_1_5 F x)
    (hs : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s : Finset (Fin n), ncpSupport x ⊆ s →
      s ⊆ ncpSupport x ∪ ncpDegenerate F x →
      0 < σ * ((ncpJacobian F x).submatrix (Subtype.val : s → Fin n) Subtype.val).det) :
    definition_3_3_10 F x := by
  obtain ⟨σ, _, hh⟩ := hs
  exact ⟨hx, fun s h₁ h₂ => (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (hh s h₁ h₂).ne'))⟩

/-- **Proposition 5.3.21(b) ⇔ (c)** of [facchinei2003finite] under the
P₀ basic-block hypothesis. -/
theorem proposition_5_3_21_b_iff_c_of_pZero (F : E → E) (x : E) (hx : definition_1_1_5 F x)
    (hP : let S := ncpSupport x ∪ ncpDegenerate F x
      let A := (ncpJacobian F x).submatrix (Subtype.val : S → Fin n) Subtype.val
      A.HasNonnegPrincipalMinors) :
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s : Finset (Fin n), ncpSupport x ⊆ s →
      s ⊆ ncpSupport x ∪ ncpDegenerate F x →
        0 < σ * ((ncpJacobian F x).submatrix (Subtype.val : s → Fin n) Subtype.val).det) ↔
      definition_3_3_10 F x := by
  refine ⟨proposition_5_3_21_b_implies_c F x hx, fun hb => ⟨1, Or.inl rfl, fun s h₁ h₂ => ?_⟩⟩
  have hns := ((Matrix.isUnit_iff_isUnit_det _).mp (hb.2 s h₁ h₂)).ne_zero
  have hs := (hasNonnegPrincipalMinors_submatrix_iff _ _).mp hP s h₂
  rw [one_mul]
  exact lt_of_le_of_ne hs hns.symm

end FacchineiPang.Chapter05
