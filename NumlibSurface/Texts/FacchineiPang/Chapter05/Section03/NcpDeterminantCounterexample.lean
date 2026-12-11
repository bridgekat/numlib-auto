/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section03.NcpStrongStability

/-!
# Determinant magnitude in the printed NCP stability test
-/

open Complementarity Matrix

namespace FacchineiPang.Chapter05

open FacchineiPang.Chapter03

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "J" => Matrix (Fin 1) (Fin 1) ℝ

/-- With the field $F(x)=2x$ and base point zero, the NCP is strongly
stable. The full selected determinant is 2, which contradicts the literal
determinant equality in **Corollary 5.3.20(c)** of [facchinei2003finite]. -/
theorem counterexample_5_3_20_c_printed :
    let F : E → E := fun x => (2 : ℝ) • x
    IsNonlinearSolution F 0 ∧ IsVIStronglyStableSolution (nonnegOrthant (Fin 1)) F 0 ∧
      ¬ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s : Finset (Fin 1), ncpSupport (0 : E) ⊆ s →
        s ⊆ ncpSupport (0 : E) ∪ ncpDegenerate F 0 →
          ((ncpJacobian F 0).submatrix (Subtype.val : s → Fin 1) Subtype.val).det = σ := by
  dsimp only
  let L : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E
  let F : E → E := fun x => (2 : ℝ) • x
  have hx : IsNonlinearSolution F 0 := isNonlinearSolution_iff.mpr fun i => by simp [F]
  have hF : ContDiffAt ℝ 1 F 0 := L.contDiff.contDiffAt
  have hC : Continuous F := L.continuous
  have hA : ncpJacobian F 0 = (2 : ℝ) • (1 : J) := by
    change Matrix.toEuclideanLin.symm (fderiv ℝ L 0).toLinearMap = _
    rw [L.fderiv]
    change Matrix.toEuclideanLin.symm ((2 : ℝ) • LinearMap.id) = _
    rw [map_smul]
    congr 1
    apply Matrix.toEuclideanLin.injective
    rw [LinearEquiv.apply_symm_apply]
    ext x i
    simp
  have hdet (s : Finset (Fin 1)) :
      ((ncpJacobian F 0).submatrix (Subtype.val : s → Fin 1) Subtype.val).det =
        (2 : ℝ) ^ s.card := by
    have he : (ncpJacobian F 0).submatrix (Subtype.val : s → Fin 1) Subtype.val =
        (2 : ℝ) • (1 : Matrix s s ℝ) := by
      rw [hA]
      ext i j
      simp [Matrix.one_apply]
    rw [he, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_coe]
  have hpos := (corollary_5_3_20 hC hF hx).2.mpr
    ⟨1, Or.inl rfl, fun s _ _ => by rw [one_mul, hdet]; positivity⟩
  refine ⟨hx, (corollary_5_3_20 hC hF hx).1.mpr hpos, ?_⟩
  rintro ⟨σ, hσ, hs⟩
  have hβ : ncpDegenerate F 0 = Finset.univ := by ext i; simp [ncpDegenerate, F]
  have hh := hs Finset.univ (Finset.subset_univ _) (by rw [hβ]; exact Finset.subset_union_right)
  rw [hdet, Finset.card_univ, Fintype.card_fin, pow_one] at hh
  rcases hσ with rfl | rfl <;> norm_num at hh

end FacchineiPang.Chapter05
