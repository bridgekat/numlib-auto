/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Box.QiDifferential
import Numlib.Analysis.Variational.Inequality.Box.QiMerit
import Numlib.LinearAlgebra.Matrix.PrincipalSchur
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Nonsingularity of Qi box residual models
-/

open Matrix Set

namespace BoxVI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- A Qi residual model chooses one scalar row per coordinate and
applies it to the derivative of that coordinate pair. -/
def IsQiBoxResidualModel (T : ι → Pair → Set Row) (F : E → E) (x : E) (A : E →L[ℝ] E) : Prop :=
  ∃ J : ι → Row, (∀ i, J i ∈ T i (x i, F x i)) ∧
    ∀ i y, A y i = J i (y i, fderiv ℝ F x y i)

private theorem scalar_row_apply (J : Row) (p : Pair) :
    J p = p.1 * J (1, 0) + p.2 * J (0, 1) := by
  conv_lhs =>
    rw [show p = p.1 • ((1, 0) : Pair) + p.2 • ((0, 1) : Pair) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]

/-- Under the block assumptions, every Qi rowwise model with scalar
selections in the Clarke Jacobians is nonsingular. -/
theorem isUnit_qiBoxResidualModel_of_blockRegularity
    {l u : E} (hlu : ∀ i, l i < u i) {F : E → E} {x : E} {A : E →L[ℝ] E}
    {T : ι → Pair → Set Row}
    (hT : ∀ i p, T i p ⊆ clarkeJacobianWithin (qiResidual (l i) (u i)) univ p)
    (hA : IsQiBoxResidualModel T F x A)
    (hM : let α := Finset.univ.filter (fun i ↦
            (x i = l i ∧ 0 < F x i) ∨ (x i = u i ∧ F x i < 0))
          let β := Finset.univ.filter (fun i ↦ (x i = l i ∨ x i = u i) ∧ F x i = 0)
          let γ := Finset.univ.filter (fun i ↦ l i < x i ∧ x i < u i ∧ F x i = 0)
          (Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap).HasComplementarityBlockRegularity
            α β γ) :
    IsUnit A := by
  obtain ⟨J, hJ, hEq⟩ := hA
  have hsign (i : ι) := hasQiResidualRowSigns (hlu i) (hT i _ (hJ i))
  let a (i : ι) := J i (1, 0)
  let b (i : ι) := J i (0, 1)
  let M := Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap
  let N := Matrix.diagonal a + Matrix.diagonal b * M
  have hunit : IsUnit N := by
    apply Matrix.HasComplementarityBlockRegularity.isUnit_diagonal_add_diagonal_mul hM
    · exact fun i ↦ (hsign i).1
    · exact fun i ↦ (hsign i).2.1
    · exact fun i hi ↦ (hsign i).2.2.1 (Finset.mem_filter.mp hi).2
    · exact fun i hi ↦ (hsign i).2.2.2.1 (Finset.mem_filter.mp hi).2
    · intro i hi
      obtain ⟨hl, hu, hz⟩ := (hsign i).2.2.2.2.1 hi
      by_cases hlo : l i < x i
      · by_cases hup : x i < u i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hup, hz⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr (le_antisymm hu (not_lt.mp hup)), hz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (le_antisymm (not_lt.mp hlo) hl), hz⟩)
    · exact fun i ↦ (hsign i).2.2.2.2.2
  have he (w : E) : M *ᵥ WithLp.ofLp w = WithLp.ofLp (fderiv ℝ F x w) :=
    congrArg WithLp.ofLp (LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) w)
  have hN : Matrix.toEuclideanLin N = A.toLinearMap := by
    ext w i
    change (N *ᵥ WithLp.ofLp w) i = A w i
    rw [show N = Matrix.diagonal a + Matrix.diagonal b * M from rfl, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, he, hEq, scalar_row_apply]
    simp [Matrix.mulVec_diagonal, a, b, mul_comm]
  have hAlg : Matrix.toLinAlgEquiv (EuclideanSpace.basisFun ι ℝ).toBasis N = A.toLinearMap := hN
  have hEnd : IsUnit A.toLinearMap := hAlg ▸ hunit.map
    (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun ι ℝ).toBasis).toRingEquiv
  exact ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr hEnd

end BoxVI
