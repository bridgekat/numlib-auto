/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Matrix.ToEuclideanLin
import Numlib.Analysis.Variational.Inequality.Sensitivity.CompositeErrorBound

/-!
# Linearly constrained strongly monotone composite VIs

Section 6.2.3 of [facchinei2003finite] concerns the shifts $b$ for which
$F(x)=A^T G(Ax)+b$ defines a solvable VI. The shift belongs to the ambient
space $\mathbb R^n$, consistent with the displayed field. The feasible
minimizers of the corresponding linear objective satisfy the nonlinear
VI after their image under $A$ is fixed to the common solution image.
-/

open ConvexAnalysis Metric Set

namespace FacchineiPang.Chapter06

variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin n) ℝ
local notation "T(" A ")" => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

/-- The matrix field in Section 6.2.3 of [facchinei2003finite] is the
adjoint-composite field. -/
theorem compositeField_6_2_eq (A : Mat) (G : H → H) (b x : E) :
    CompositeVI.field T(A) G b x = A.transpose.toEuclideanLin (G (A.toEuclideanLin x)) + b := by
  rw [CompositeVI.field]
  congr 1
  exact congrArg (fun T : H →ₗ[ℝ] E => T (G (A.toEuclideanLin x)))
    A.toEuclideanLin_transpose_eq_adjoint.symm

/-- Lemma 6.2.9 of [facchinei2003finite]. The solvable shifts admit
bounded solution representatives, form a closed set, and have continuous
common solution images and field values. -/
theorem lemma_6_2_9 {K : Set E} (hK : Polyhedral K) (A : Mat) (G : H → H)
    (hGc : ContinuousOn G (range A.toEuclideanLin))
    (hG : IsStronglyMonotoneOn G (range A.toEuclideanLin)) :
    let R := CompositeVI.solvabilityRange K T(A) G
    (∃ η₁ > (0 : ℝ), ∃ η₂ > (0 : ℝ), ∀ b : R,
      ∃ x, IsVariationalInequalitySolution (CompositeVI.field T(A) G b) 0 0 K x ∧
        ‖x‖ ≤ η₁ * (‖(b : E)‖ + ‖CompositeVI.solutionImage b‖) + η₂) ∧
      IsClosed R ∧ Continuous (CompositeVI.solutionImage (K := K) (A := T(A)) (G := G)) ∧
      Continuous (CompositeVI.solutionFieldValue (K := K) (A := T(A)) (G := G)) := by
  refine ⟨?_, CompositeVI.isClosed_solvabilityRange hK hGc hG,
    CompositeVI.continuous_solutionImage hK hG, CompositeVI.continuous_solutionFieldValue hK hGc hG⟩
  obtain ⟨L, hL, C, hC, hrep⟩ :=
    CompositeVI.exists_solution_norm_le (A := T(A)) hK
      (CompositeVI.strictlyMonotone_of_strong (A := T(A)) hG)
  refine ⟨L, hL, C, hC, fun b => ?_⟩
  obtain ⟨x, hx, hb⟩ := hrep b
  exact ⟨x, hx, hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg (b : E))) hL.le) le_rfl)⟩

/-- Lemma 6.2.10 of [facchinei2003finite]. The local estimate uses the
natural residual and the error in the common linear solution image. -/
theorem lemma_6_2_10 {K : Set E} (hK : Polyhedral K) (A : Mat) (G : H → H)
    (hG : IsStronglyMonotoneOn G (range A.toEuclideanLin))
    {L : NNReal} (hL : LipschitzOnWith L G (range A.toEuclideanLin))
    (b : CompositeVI.solvabilityRange K T(A) G) :
    let F := CompositeVI.field T(A) G b
    let r := variationalInequalityNaturalMap K F
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : E, ‖r x‖ ≤ δ →
      infDist x {z | IsVariationalInequalitySolution F 0 0 K z} ≤
        η * (‖r x‖ + ‖A.toEuclideanLin x - CompositeVI.solutionImage b‖) :=
  CompositeVI.exists_infDist_le_norm_naturalMap_add_norm_image hK hG hL b

/-- Theorem 6.2.8 of [facchinei2003finite]. The natural residual gives a local
linear error bound for every solvable shift, and the VI is semistable. -/
theorem theorem_6_2_8 {K : Set E} (hK : Polyhedral K) (A : Mat) (G : H → H)
    (hG : IsStronglyMonotoneOn G (range A.toEuclideanLin))
    {L : NNReal} (hL : LipschitzOnWith L G (range A.toEuclideanLin))
    (b : CompositeVI.solvabilityRange K T(A) G) :
    HasLocalNaturalErrorBound K (CompositeVI.field T(A) G b) ∧
      IsVariationalInequalitySemistable K (CompositeVI.field T(A) G b) := by
  have hb := CompositeVI.hasLocalNaturalErrorBound hK hG hL b
  have hne : K.Nonempty :=
    ⟨_, (isVariationalInequalitySolution_zero_zero_iff.mp b.property.choose_spec).1⟩
  exact ⟨hb, isVariationalInequalitySemistable_of_hasLocalNaturalErrorBound hne
    hK.isClosed hK.convex (CompositeVI.continuous_field hL.continuousOn _) hb⟩

/-- Corollary 6.2.11 of [facchinei2003finite]. The common solution image and
common field value satisfy a pointwise Lipschitz estimate in the solvable shift.
Both shifts lie in the domain of these functions. -/
theorem corollary_6_2_11 {K : Set E} (hK : Polyhedral K) (A : Mat) (G : H → H)
    (hG : IsStronglyMonotoneOn G (range A.toEuclideanLin))
    {L : NNReal} (hL : LipschitzOnWith L G (range A.toEuclideanLin))
    (b : CompositeVI.solvabilityRange K T(A) G) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ b' : CompositeVI.solvabilityRange K T(A) G,
      ‖(b' : E) - b‖ ≤ δ →
      max ‖CompositeVI.solutionImage b' - CompositeVI.solutionImage b‖
        ‖CompositeVI.solutionFieldValue b' - CompositeVI.solutionFieldValue b‖ ≤
        η * ‖(b' : E) - b‖ :=
  CompositeVI.exists_pointwise_lipschitz_solution_values hK hG hL b

end FacchineiPang.Chapter06
