/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGapStationarity
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section03.Merit

/-!
# Stationary points of the D-gap
-/

open Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Theorem 10.3.4** of [facchinei2003finite]. At a stationary point, both
pair-cone orthogonality tests characterize VI solutions. Copositivity gives the
corresponding kernel and R-zero tests. Differentiability at the reference point
makes the Jacobian in the statement and the gradient formula well defined. -/
theorem theorem_10_3_4 {K : Set E} {F : E → E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (_hF : Continuous F) {G : Mat} (hG : G.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : E} (hDiff : DifferentiableAt ℝ F x)
    (hx : gradient (definition_10_3_1 K F a b G) x = 0) :
    let hG' := hG.isSymmetricCoercive_toEuclideanLin
    let yₐ := DGap.point hne hcl hcv hG'.isCoercive ha F x
    let yᵦ := DGap.point hne hcl hcv hG'.isCoercive (ha.trans hab) F x
    let T := RegularizedGap.pairCone K (F x) yᵦ yₐ
    let D := fderiv ℝ F x
    ((definition_1_1_1 K F x ↔ ∀ d ∈ T, inner ℝ (F x) d = 0) ∧
      ((∀ d ∈ T, inner ℝ (F x) d = 0) ↔
        ∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ E) T → inner ℝ (F x) d = 0)) ∧
    (((D : E →ₗ[ℝ] E).IsCopositiveOn T →
      (definition_1_1_1 K F x ↔ ∀ d ∈ AffineVI.cpKernel T D, inner ℝ (F x) d = 0)) ∧
      ((D : E →ₗ[ℝ] E).IsCopositiveOn T → AffineVI.IsRZero T D → definition_1_1_1 K F x)) :=
  ⟨DGap.stationarity_criteria hne hcl hcv hG.isSymmetricCoercive_toEuclideanLin.isCoercive
      hG.isSymmetricCoercive_toEuclideanLin.isSymmetric ha hab hDiff.hasFDerivAt hx,
    DGap.copositive_stationarity_criteria hne hcl hcv
      hG.isSymmetricCoercive_toEuclideanLin.isCoercive
      hG.isSymmetricCoercive_toEuclideanLin.isSymmetric ha hab hDiff.hasFDerivAt hx⟩

end FacchineiPang.Chapter10
