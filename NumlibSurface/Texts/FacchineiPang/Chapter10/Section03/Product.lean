/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Gap.DGapProduct
import NumlibSurface.Texts.FacchineiPang.Chapter10.Section03.Merit

/-!
# The D-gap on Cartesian products
-/

open Set

namespace FacchineiPang.Chapter10

variable {N : ℕ} {n : Fin N → ℕ}
local notation "V" => PiLp 2 (fun i : Fin N => EuclideanSpace ℝ (Fin (n i)))

/-- **Theorem 10.3.5** of [facchinei2003finite]. For a Cartesian product with
block-diagonal metric, the stationarity criteria use nonpositivity of the field
pairing in each block. The field has a derivative at the stationary point so that
the Jacobian in the criterion is defined. -/
theorem theorem_10_3_5
    {K : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {F : V → V}
    (hne : (ProductVI.feasible K).Nonempty) (hcl : ∀ i, IsClosed (K i))
    (hcv : ∀ i, Convex ℝ (K i)) (_hF : Continuous F)
    {G : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ} (hG : ∀ i, (G i).PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {x : V} (hDiff : DifferentiableAt ℝ F x)
    (hx : gradient (DGap.value (ProductVI.feasible K)
      (DGap.blockDiagonal fun i => (G i).toEuclideanLin) F a b) x = 0) :
    let P := ProductVI.feasible K
    let B := DGap.blockDiagonal fun i => (G i).toEuclideanLin
    let hKcl := ProductVI.isClosed_feasible hcl
    let hKcv := ProductVI.convex_feasible hcv
    let hB : B.IsCoercive := (DGap.isSymmetricCoercive_blockDiagonal fun i =>
      (hG i).isSymmetricCoercive_toEuclideanLin).isCoercive
    let yₐ := DGap.point hne hKcl hKcv hB ha F x
    let yᵦ := DGap.point hne hKcl hKcv hB (ha.trans hab) F x
    let T : Set V := {d | d ∈ posTangentConeAt P yᵦ ∧ -d ∈ posTangentConeAt P yₐ ∧
      ∀ i, inner ℝ (F x i) (d i) ≤ 0}
    let D := fderiv ℝ F x
    (IsVariationalInequalitySolution F 0 0 P x ↔ ∀ d ∈ T, inner ℝ (F x) d = 0) ∧
      ((∀ d ∈ T, inner ℝ (F x) d = 0) ↔
        ∀ d ∈ T, -D.adjoint d ∈ PointedCone.dual (innerₗ V) T → inner ℝ (F x) d = 0) :=
  DGap.block_stationarity_criteria hne hcl hcv (fun i => (hG i).isSymmetricCoercive_toEuclideanLin)
    ha hab hDiff.hasFDerivAt hx

end FacchineiPang.Chapter10
