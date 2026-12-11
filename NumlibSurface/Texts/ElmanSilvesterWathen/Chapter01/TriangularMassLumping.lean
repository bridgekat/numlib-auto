/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.ElmanSilvesterWathen.Chapter01.Section06

/-!
# Elman, Silvester and Wathen, Chapter 1: Mass lumping on a physical linear triangle

This module accompanies Chapter 1 of [elman2014finite]. Lump the physical linear-element mass by
summing its rows.
-/

open Matrix
open scoped Matrix RealInnerProductSpace

namespace ElmanSilvesterWathen.Chapter01

noncomputable section

local notation "V" => FlowSpace 2

/-- Lump the physical linear-element mass by summing its rows. -/
def triangleP1LumpedMass (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A]) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal (triangleP1Mass A B C h *ᵥ (1 : Fin 3 → ℝ))

/-- The lumped mass at every vertex is one third of its physical triangle's area. -/
theorem triangleP1LumpedMass_eq (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A]) :
    triangleP1LumpedMass A B C h =
      (|(triangleJacobian A B C).det| / 6) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hr : triangleP1Mass A B C h *ᵥ (1 : Fin 3 → ℝ) =
      fun _ => |(triangleJacobian A B C).det| / 6 := by
    funext i
    fin_cases i <;> simp [triangleP1Mass_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      <;> ring
  rw [triangleP1LumpedMass, hr]
  ext i j
  simp [Matrix.diagonal, Matrix.one_apply]

/-- The (P_1) mass-lumping defect is the sum of the bilinear difference
pairings on the three sides of the physical triangle. -/
theorem triangleP1LumpedMass_defect (A B C : V) (h : LinearIndependent ℝ ![B - A, C - A])
    (x y : Fin 3 → ℝ) :
    (((triangleP1LumpedMass A B C h - triangleP1Mass A B C h) *ᵥ x) ⬝ᵥ y) =
      |(triangleJacobian A B C).det| / 24 *
        ((x 0 - x 1) * (y 0 - y 1) + (x 1 - x 2) * (y 1 - y 2) +
          (x 2 - x 0) * (y 2 - y 0)) := by
  rw [triangleP1LumpedMass_eq, sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct,
    smul_dotProduct, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num [triangleP1Mass_apply]
  ring

/-- For affine trial and test data, the element mass-lumping error is
quadratic in the element diameter and bounded by the product of gradients. -/
theorem triangleP1LumpedMass_defect_le (A B C : V)
    (h : LinearIndependent ℝ ![B - A, C - A]) (x y : Fin 3 → ℝ)
    (gx gy : V) {d : ℝ} (hd : 0 ≤ d)
    (hdiam : ∀ i j : Fin 3, ‖(![A, B, C] : Fin 3 → V) i - ![A, B, C] j‖ ≤ d)
    (hx : ∀ i j : Fin 3, x i - x j = inner ℝ gx (![A, B, C] i - ![A, B, C] j))
    (hy : ∀ i j : Fin 3, y i - y j = inner ℝ gy (![A, B, C] i - ![A, B, C] j)) :
    |((triangleP1LumpedMass A B C h - triangleP1Mass A B C h) *ᵥ x) ⬝ᵥ y| ≤
      |(triangleJacobian A B C).det| / 8 * d ^ 2 * ‖gx‖ * ‖gy‖ := by
  have hprod (i j : Fin 3) :
      |(x i - x j) * (y i - y j)| ≤ (‖gx‖ * d) * (‖gy‖ * d) := by
    rw [abs_mul, hx i j, hy i j]
    exact mul_le_mul
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hdiam i j) (norm_nonneg gx)))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hdiam i j) (norm_nonneg gy)))
      (abs_nonneg _) (mul_nonneg (norm_nonneg gx) hd)
  rw [triangleP1LumpedMass_defect, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ |(triangleJacobian A B C).det| / 24)]
  calc
    _ ≤ (|(triangleJacobian A B C).det| / 24) * (3 * ((‖gx‖ * d) * (‖gy‖ * d))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_add_le _ _).trans ?_
      have hab := (abs_add_le ((x 0 - x 1) * (y 0 - y 1))
        ((x 1 - x 2) * (y 1 - y 2))).trans (add_le_add (hprod 0 1) (hprod 1 2))
      linarith only [hab, hprod 2 0]
    _ = _ := by ring

end
end ElmanSilvesterWathen.Chapter01
