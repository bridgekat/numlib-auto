/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.MinRows
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section03
import NumlibSurface.Texts.FacchineiPang.Chapter07.Section02.MinBased

/-!
# Matrix form of the minimum Newton condition

Equation (7.2.18) of [facchinei2003finite] fixes the rows of the representative
matrix at coordinates with a strict positive value in the other branch.
-/

open Set Filter Metric Topology Matrix Complementarity
open scoped NNReal

namespace FacchineiPang.Chapter07

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S" => Matrix (Fin n) (Fin n) ℝ
local notation "matrixAction" => Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)

/-- **Equation (7.2.18)** of [facchinei2003finite]. At a complementary pair, the
active row condition is the ordinary row-representative condition with the two
printed row restrictions. -/
theorem isActiveMinRowRepresentative_iff_equation_7_2_18
    {F G : E → E} {JF JG : E → E →L[ℝ] E} {a : E} {M : S}
    (haCP : ∀ i, 0 ≤ F a i ∧ 0 ≤ G a i ∧ F a i * G a i = 0) :
    let A := (matrixAction).symm (JF a)
    let B := (matrixAction).symm (JG a)
    IsActiveMinRowRepresentative F G JF JG a (matrixAction M) ↔
      Chapter03.definition_3_3_23_row A B M ∧
        (∀ i, F a i = 0 → 0 < G a i → M i = A i) ∧
        (∀ i, G a i = 0 → 0 < F a i → M i = B i) := by
  dsimp only
  rw [isActiveMinRowRepresentative_toEuclideanCLM_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ (h i).imp And.right And.right, ?_, ?_⟩
    · intro i hF hG
      obtain ⟨_, he⟩ | ⟨hge, _⟩ := h i
      · exact he
      · exact (not_le_of_gt (hF ▸ hG) hge).elim
    · intro i hG hF
      obtain ⟨hle, _⟩ | ⟨_, he⟩ := h i
      · exact (not_le_of_gt (hG ▸ hF) hle).elim
      · exact he
  · rintro ⟨hrow, hF, hG⟩ i
    obtain hr | hr := hrow i
    · by_cases hab : F a i ≤ G a i
      · exact Or.inl ⟨hab, hr⟩
      · have hlt : G a i < F a i := lt_of_not_ge hab
        have hfpos : 0 < F a i := (haCP i).2.1.trans_lt hlt
        have hg0 := (mul_eq_zero.mp (haCP i).2.2).resolve_left hfpos.ne'
        exact Or.inr ⟨hlt.le, hG i hg0 hfpos⟩
    · by_cases hab : G a i ≤ F a i
      · exact Or.inr ⟨hab, hr⟩
      · have hlt : F a i < G a i := lt_of_not_ge hab
        have hgpos : 0 < G a i := (haCP i).1.trans_lt hlt
        have hf0 := (mul_eq_zero.mp (haCP i).2.2).resolve_right hgpos.ne'
        exact Or.inl ⟨hlt.le, hF i hf0 hgpos⟩

/-- **Theorem 7.2.18** of [facchinei2003finite], with the printed condition
on the determinant of every admissible matrix row representative. -/
theorem theorem_7_2_18_matrix {F G : E → E} {Ω : Set E} {a : E}
    (hΩ : IsOpen Ω) (haΩ : a ∈ Ω) (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω)
    (haCP : ∀ i, 0 ≤ F a i ∧ 0 ≤ G a i ∧ F a i * G a i = 0)
    (hreg : let A := (matrixAction).symm (fderiv ℝ F a)
      let B := (matrixAction).symm (fderiv ℝ G a)
      ∀ M : S, Chapter03.definition_3_3_23_row A B M →
        (∀ i, F a i = 0 → 0 < G a i → M i = A i) →
        (∀ i, G a i = 0 → 0 < F a i → M i = B i) → M.det ≠ 0) :
    ∃ δ > 0, ball a δ ⊆ Ω ∧
      (∀ x₀ ∈ ball a δ, (∃ x, algorithm_7_2_17 F G x₀ x) ∧
        (∀ x, algorithm_7_2_17 F G x₀ x →
          (∀ j, x j ∈ ball a δ) ∧ ConvergesSuperlinearly x a ∧
          ((∃ U ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ F) U) →
            (∃ U ∈ 𝓝 a, ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ G) U) →
            ConvergesWithOrder x a 2) ∧
          ((∃ L₁ L₂ : E →L[ℝ] E, ∃ c₁ c₂ : E,
            EqOn F (fun y ↦ L₁ y + c₁) Ω ∧ EqOn G (fun y ↦ L₂ y + c₂) Ω) →
            ∃ j, x j = a))) ∧
      (∀ T : ℕ → E → E →L[ℝ] E, (∀ j x, x ∈ ball a δ →
        IsActiveMinRowRepresentative F G (fderiv ℝ F) (fderiv ℝ G) x (T j x)) →
        ∀ x₀ ∈ ball a δ, ∃! x, Newton.IsLinearModelTrajectoryFor (minResidual F G) T x₀ x) := by
  apply theorem_7_2_18 hΩ haΩ hF hG haCP
  intro M hM
  let A := (matrixAction).symm M
  have hA : matrixAction A = M := StarAlgEquiv.apply_symm_apply _ _
  have hr' : IsActiveMinRowRepresentative F G (fderiv ℝ F) (fderiv ℝ G) a
      (matrixAction A) := by rwa [hA]
  obtain ⟨hrow, hFrow, hGrow⟩ := (isActiveMinRowRepresentative_iff_equation_7_2_18 haCP).mp hr'
  have hd := hreg A hrow hFrow hGrow
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hOp : IsUnit (matrixAction A) := hunit.map (matrixAction).toMonoidHom
  rwa [hA] at hOp

end FacchineiPang.Chapter07
