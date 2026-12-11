/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.Stationarity
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section02.Regularized

/-!
# Stationarity and the regularized gap program
-/

open Set FacchineiPang.Chapter01 RegularizedGap
open scoped Topology

namespace FacchineiPang.Chapter10

variable {n : ℕ} {K Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c : ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
  (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K) (hΩ : IsOpen Ω)
  (hKΩ : K ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω) (hc : 0 < c) (hG : G.PosDef)

include hΩ hKΩ hF in
/-- **Theorem 10.2.5** of [facchinei2003finite]. At a stationary point of the regularized
gap program, the VI and the two pair-cone orthogonality tests are equivalent. -/
theorem theorem_10_2_5 (hx : IsStationary K (c • G.toEuclideanLin) F x) :
    let hA := isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc
    let T := pairCone K (F x) x (maximizer hne hcl hcv hA F x)
    let D := fderiv ℝ F x
    let Tdual := PointedCone.dual (innerₗ (EuclideanSpace ℝ (Fin n))) T
    (definition_1_1_1 K F x ↔ ∀ d ∈ T, inner ℝ (F x) d = 0) ∧
      ((∀ d ∈ T, inner ℝ (F x) d = 0) ↔
        ∀ d ∈ T, -ContinuousLinearMap.adjoint D d ∈ Tdual → inner ℝ (F x) d = 0) := by
  have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  have hd := (hF.contDiffAt (hΩ.mem_nhds (hKΩ hxK))).differentiableAt (by norm_num)
  exact stationarity_criteria hne hcl hcv
    (isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc)
    (isSymmetric_smul hG.isSymmetricCoercive_toEuclideanLin.1 c) hd.hasFDerivAt hx

include hΩ hKΩ hF in
/-- **Corollary 10.2.6** of [facchinei2003finite]. A solution is equivalent to a stationary
point satisfying the negative-adjoint pair-cone criterion. -/
theorem corollary_10_2_6 (hx : x ∈ K) :
    let hA := isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc
    let T := pairCone K (F x) x (maximizer hne hcl hcv hA F x)
    let D := fderiv ℝ F x
    let Tdual := PointedCone.dual (innerₗ (EuclideanSpace ℝ (Fin n))) T
    definition_1_1_1 K F x ↔ IsStationary K (c • G.toEuclideanLin) F x ∧
      (∀ d ∈ T, -ContinuousLinearMap.adjoint D d ∈ Tdual → inner ℝ (F x) d = 0) := by
  have hd := (hF.contDiffAt (hΩ.mem_nhds (hKΩ hx))).differentiableAt (by norm_num)
  exact isSolution_iff_stationary_and_adjoint_criterion hne hcl hcv
    (isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc)
    (isSymmetric_smul hG.isSymmetricCoercive_toEuclideanLin.1 c) hd.hasFDerivAt

include hΩ hKΩ hF in
/-- **Corollary 10.2.7** of [facchinei2003finite]. Copositivity and the complementarity
kernel give tests for a solution. Strict copositivity on the specified tangent directions
makes the solution isolated. -/
theorem corollary_10_2_7 (hx : IsStationary K (c • G.toEuclideanLin) F x) :
    let hA := isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc
    let T := pairCone K (F x) x (maximizer hne hcl hcv hA F x)
    let D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ F x
    (D.IsCopositiveOn T →
      (definition_1_1_1 K F x ↔ ∀ d ∈ AffineVI.cpKernel T D, inner ℝ (F x) d = 0)) ∧
    (D.IsCopositiveOn T → AffineVI.IsRZero T D → definition_1_1_1 K F x) ∧
    (D.IsStrictlyCopositiveOn {d ∈ posTangentConeAt K x | inner ℝ (F x) d ≤ 0} →
      definition_1_1_1 K F x ∧ ∃ U ∈ 𝓝 x, solutionSet K F ∩ U = {x}) := by
  have hxK := (isVariationalInequalitySolution_zero_zero_iff.mp hx).1
  exact copositive_stationarity_criteria hne hcl hcv
    (isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc)
    (isSymmetric_smul hG.isSymmetricCoercive_toEuclideanLin.1 c)
    (hF.contDiffAt (hΩ.mem_nhds (hKΩ hxK))) hx

/-- **Remark 10.2.8** of [facchinei2003finite]. Kernel orthogonality can be expressed
as membership of the field value in the dual of the kernel. -/
theorem remark_10_2_8 :
    let hA := isCoercive_smul hG.isSymmetricCoercive_toEuclideanLin.2 hc
    let T := pairCone K (F x) x (maximizer hne hcl hcv hA F x)
    let D := fderiv ℝ F x
    (∀ d ∈ AffineVI.cpKernel T D, inner ℝ (F x) d = 0) ↔
      F x ∈ PointedCone.dual (innerₗ (EuclideanSpace ℝ (Fin n))) (AffineVI.cpKernel T D) := by
  intro hA T D
  rw [PointedCone.mem_dual]
  constructor
  · intro h d hd
    rw [innerₗ_apply_apply, real_inner_comm _ d, h d hd]
  · intro h d hd
    have hn := h hd
    rw [innerₗ_apply_apply, real_inner_comm _ d] at hn
    have hm : d ∈ T := (Complementarity.isSolution_iff.mp hd).1
    exact le_antisymm hm.2.2 hn

end FacchineiPang.Chapter10
