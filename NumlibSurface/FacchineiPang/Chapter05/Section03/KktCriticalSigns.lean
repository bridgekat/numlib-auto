/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.LinearAlgebra.Matrix.BorderedSchurSigns
import Numlib.LinearAlgebra.Matrix.PrincipalSchurSigns

/-!
# Signs in the critical KKT system

The free-block stationarity equation has the form B x + E y = 0;
hence x = -B⁻¹ E y. The Schur complement D B⁻¹ E in Corollary
5.3.22 uses the positive inequality-gradient block D. This makes the
corrected products in clause (c) nonnegative.
-/

open Matrix

namespace FacchineiPang.Chapter05

variable {κ ι ν : Type*} [Fintype κ] [Fintype ι] [Fintype ν]
  [DecidableEq κ] [DecidableEq ι]

/-- The algebraic **Corollary 5.3.22(b) ⇔ (c)** of [facchinei2003finite].
Clause (c) uses the corrected nonnegative coordinate product. -/
theorem corollary_5_3_22_b_iff_corrected_c
    (B : Matrix κ κ ℝ) (D : Matrix ι κ ℝ) (E : Matrix κ ι ℝ) :
    (IsUnit B ∧ ∀ S : Finset ι,
        0 < (((D * B⁻¹ * E).submatrix (Subtype.val : S → ι) Subtype.val)).det) ↔
      ∀ (x : κ → ℝ) (y : ι → ℝ), B *ᵥ x + E *ᵥ y = 0 →
        (∀ i, 0 ≤ y i * (D *ᵥ x) i) → x = 0 ∧ y = 0 := by
  rw [hasPositivePrincipalMinors_iff_mulVec_sign]
  exact isUnit_and_schur_sign_iff B D E

/-- For the scalar constraint g(x) = x and field F(x) = x at the origin,
all three blocks in Corollary 5.3.22(b) are unit matrices. The direction
(-1, 1) contradicts the printed nonpositive test in clause (c). -/
theorem counterexample_5_3_22_c_printed :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let E : Matrix (Fin 1) (Fin 1) ℝ := 1
    (IsUnit B ∧ ∀ S : Finset (Fin 1),
      0 < (((D * B⁻¹ * E).submatrix (Subtype.val : S → Fin 1) Subtype.val)).det) ∧
      ∃ (x y : Fin 1 → ℝ), B *ᵥ x + E *ᵥ y = 0 ∧
        (∀ i, y i * (D *ᵥ x) i ≤ 0) ∧ (x ≠ 0 ∨ y ≠ 0) := by
  dsimp only
  refine ⟨⟨isUnit_one, fun S => ?_⟩, fun _ => -1, fun _ => 1, ?_, ?_, Or.inr ?_⟩
  · simp only [inv_one, mul_one]
    have he : (1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix (Subtype.val : S → Fin 1) Subtype.val =
        (1 : Matrix S S ℝ) := by
      ext i j
      simp [Matrix.one_apply]
    rw [he, Matrix.det_one]
    exact zero_lt_one
  · funext i
    simp
  · intro i
    simp
  · intro hy
    have he := congrFun hy (0 : Fin 1)
    norm_num at he

omit [DecidableEq κ] [DecidableEq ι] in
/-- The corrected **Corollary 5.3.22(c)** of [facchinei2003finite] forces
linear independence of the mandatory and degenerate active gradients. -/
theorem corollary_5_3_22_corrected_c_implies_licq
    (Q : Matrix κ κ ℝ) (T : Matrix ι κ ℝ) (U : Matrix ν κ ℝ)
    (h : ∀ (v : κ → ℝ) (μ : ι → ℝ) (ell : ν → ℝ),
      Q *ᵥ v + Tᵀ *ᵥ μ + Uᵀ *ᵥ ell = 0 → T *ᵥ v = 0 →
      (∀ i, 0 ≤ ell i * (U *ᵥ v) i) → v = 0 ∧ μ = 0 ∧ ell = 0) :
    Function.Injective (fun p : (ι → ℝ) × (ν → ℝ) => Tᵀ *ᵥ p.1 + Uᵀ *ᵥ p.2) :=
  active_rows_independent_of_bordered_sign_condition Q T U h

omit [DecidableEq κ] [DecidableEq ι] in
/-- The linear algebra implication used for the sufficiency in
**Corollary 5.3.23** of [facchinei2003finite]. The nullspace positivity
and gradient independence imply the corrected homogeneous KKT test. -/
theorem corollary_5_3_23_nullspace_positive {Q : Matrix κ κ ℝ} {T : Matrix ι κ ℝ}
    {U : Matrix ν κ ℝ}
    (hInd : Function.Injective (fun p : (ι → ℝ) × (ν → ℝ) => Tᵀ *ᵥ p.1 + Uᵀ *ᵥ p.2))
    (hQ : ∀ v, T *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)) :
    ∀ (v : κ → ℝ) (μ : ι → ℝ) (ell : ν → ℝ),
      Q *ᵥ v + Tᵀ *ᵥ μ + Uᵀ *ᵥ ell = 0 → T *ᵥ v = 0 →
      (∀ i, 0 ≤ ell i * (U *ᵥ v) i) → v = 0 ∧ μ = 0 ∧ ell = 0 :=
  fun _ _ _ => bordered_sign_condition_of_nullspace_positive hInd hQ

end FacchineiPang.Chapter05
