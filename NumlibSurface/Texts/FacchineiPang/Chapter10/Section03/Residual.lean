/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGapResidual
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section03.Merit

/-!
# Scaled natural residual estimates
-/

open Set

namespace FacchineiPang.Chapter10

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Proposition 10.3.6** of [facchinei2003finite]. The usual scaled natural
residual norm decreases with the weight, while the weighted norm increases. -/
theorem proposition_10_3_6 {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    DGap.residualNorm K F b x ≤ DGap.residualNorm K F a x ∧
      a * DGap.residualNorm K F a x ≤ b * DGap.residualNorm K F b x :=
  DGap.residualNorm_comparison hne hcl hcv ha hab F x

/-- **Proposition 10.3.7** of [facchinei2003finite]. In the usual metric the D-gap
has sharp two-sided residual estimates and bounds the distance to feasibility. -/
theorem proposition_10_3_7 {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : E → E) (x : E) :
    let ρₐ := DGap.residualNorm K F a x
    let ρᵦ := DGap.residualNorm K F b x
    let θ := DGap.value K LinearMap.id F a b x
    ((b - a) / 2 * ρᵦ ^ 2 ≤ θ ∧ θ ≤ (b - a) / 2 * ρₐ ^ 2) ∧
    (a * (b - a) / (2 * b) * ρₐ ^ 2 ≤ θ ∧ θ ≤ b * (b - a) / (2 * a) * ρᵦ ^ 2) ∧
    (b - a) / 2 * ‖x - bestApprox K x‖ ^ 2 ≤ θ :=
  DGap.value_residualNorm_bounds hne hcl hcv ha hab F x

/-- **Remark 10.3.8** of [facchinei2003finite]. At a feasible point the regularized
gap bounds the squared scaled natural residual from below. -/
theorem remark_10_3_8 {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) {a : ℝ} (ha : 0 < a) (F : E → E) {x : E} (hx : x ∈ K) :
    a / 2 * DGap.residualNorm K F a x ^ 2 ≤ RegularizedGap.value K (a • LinearMap.id) F x :=
  DGap.half_mul_residualNorm_sq_le_regularizedValue hne hcl hcv ha F hx

end FacchineiPang.Chapter10
