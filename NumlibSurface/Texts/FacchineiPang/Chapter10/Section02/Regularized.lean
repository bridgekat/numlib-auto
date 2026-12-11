/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Gap.Derivative
import NumlibSurface.Texts.FacchineiPang.Chapter01.Section01

/-!
# The regularized gap function
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter10

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Definition 10.2.2** of [facchinei2003finite]. The quadratic regularization has
metric `G` and coefficient `c`. -/
noncomputable abbrev definition_10_2_2 (K : Set E) (F : E → E) (c : ℝ) (G : Mat) (x : E) : ℝ :=
  RegularizedGap.value K (c • G.toEuclideanLin) F x

/-- **Theorem 10.2.3** of [facchinei2003finite]. The skewed projection specifies the
maximizer, the gap is continuous with the required feasible zero set, and its gradient
is explicit for a continuously differentiable field. Nonemptiness of the feasible set
makes the maximizer and the projection well defined. -/
theorem theorem_10_2_3 {K Ω : Set E} {F : E → E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (hΩ : IsOpen Ω) (_hKΩ : K ⊆ Ω) (hF : ContinuousOn F Ω)
    {c : ℝ} (hc : 0 < c) {G : Mat} (hG : G.PosDef) :
    let A := c • G.toEuclideanLin
    let hA := RegularizedGap.isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc
    let y := RegularizedGap.maximizer hne hcl hcv hA F
    (∀ x ∈ Ω, y x =
        RegularizedGap.weightedProjection hne hcl hcv hG.isSymmetricCoercive_toEuclideanLin.2
          (x - c⁻¹ • (G⁻¹).toEuclideanLin (F x))) ∧
      (ContinuousOn (definition_10_2_2 K F c G) Ω ∧
        ∀ x ∈ K, 0 ≤ definition_10_2_2 K F c G x) ∧
      (∀ x, (x ∈ K ∧ definition_10_2_2 K F c G x = 0) ↔ definition_1_1_1 K F x) ∧
      (ContDiffOn ℝ 1 F Ω → ContDiffOn ℝ 1 (definition_10_2_2 K F c G) Ω ∧
        ∀ x ∈ Ω, HasGradientAt (definition_10_2_2 K F c G)
          (F x + (fderiv ℝ F x).adjoint (x - y x) - A (x - y x)) x) := by
  dsimp only
  let hco := hG.isSymmetricCoercive_toEuclideanLin.2
  let hA := RegularizedGap.isCoercive_smul hco hc
  let hS := RegularizedGap.isSymmetric_smul hG.isSymmetricCoercive_toEuclideanLin.1 c
  refine ⟨?_, ⟨RegularizedGap.continuousOn_value hne hcl hcv hA hS hF,
    fun x hx => RegularizedGap.value_nonneg hne hcl hcv hA hS F hx⟩,
    RegularizedGap.value_eq_zero_iff hne hcl hcv hA hS F,
    fun hd => ⟨RegularizedGap.contDiffOn_value hne hcl hcv hA hS hd, ?_⟩⟩
  · intro x _
    rw [RegularizedGap.maximizer_eq_weightedProjection_smul hne hcl hcv hco hc]
    have hi : (RegularizedGap.linearEquivOfCoercive G.toEuclideanLin hco).symm (F x) =
        (G⁻¹).toEuclideanLin (F x) := by
      apply (RegularizedGap.linearEquivOfCoercive G.toEuclideanLin hco).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (Matrix.toEuclideanLin_mul_nonsing_inv_apply hG.isUnit (F x)).symm
    rw [hi]
  · intro x hx
    have hd' : DifferentiableAt ℝ F x :=
      (hd.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)
    exact RegularizedGap.hasGradientAt_value hne hcl hcv hA hS hd'.hasFDerivAt

/-- **Remark 10.2.4** of [facchinei2003finite]. A VI solution gives a zero of the
regularized gap even when the feasible set is nonconvex. -/
theorem remark_10_2_4 {K : Set E} {F : E → E} {c : ℝ} (hc : 0 < c) {G : Mat} (hG : G.PosDef)
    {x : E} (hx : definition_1_1_1 K F x) : definition_10_2_2 K F c G x = 0 := by
  obtain ⟨hx, hvi⟩ := isVariationalInequalitySolution_zero_zero_iff.mp hx
  let A := c • G.toEuclideanLin
  obtain ⟨a, ha, hA⟩ := RegularizedGap.isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc
  change sSup (RegularizedGap.objective A F x '' K) = 0
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, hx, by simp [RegularizedGap.objective]⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hquad : 0 ≤ inner ℝ (A (x - y)) (x - y) :=
    (mul_nonneg ha.le (sq_nonneg ‖x - y‖)).trans (hA (x - y))
  have hp := hvi y hy
  rw [← neg_sub x y, inner_neg_right] at hp
  change inner ℝ (F x) (x - y) - (1 / 2 : ℝ) * inner ℝ (A (x - y)) (x - y) ≤ 0
  linarith only [hp, hquad]

end FacchineiPang.Chapter10
