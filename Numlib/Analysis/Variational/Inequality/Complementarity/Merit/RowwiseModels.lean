/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.Merit.General

/-!
# Rowwise models for complementarity residuals
-/

open Set

namespace Complementarity

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "Pair" => ℝ × ℝ
local notation "Row" => Pair →L[ℝ] ℝ

/-- The coordinate pair of a complementarity residual. -/
def residualCoordinate (F : E → E) (i : ι) (x : E) : Pair := (x i, F x i)

/-- The derivative of the coordinate pair. -/
noncomputable def residualCoordinateModel (F : E → E) (i : ι) (x : E) : E →L[ℝ] Pair :=
  (EuclideanSpace.proj i).prod ((EuclideanSpace.proj i).comp (fderiv ℝ F x))

set_option linter.unusedFintypeInType false in
/-- The smooth coordinate pair has the displayed derivative. -/
theorem hasFDerivAt_residualCoordinate {F : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (i : ι) : HasFDerivAt (residualCoordinate F i) (residualCoordinateModel F i x) x :=
  (EuclideanSpace.proj i).hasFDerivAt.prodMk
    ((EuclideanSpace.proj i).hasFDerivAt.comp x hF.hasFDerivAt)

/-- Assemble a family of continuous linear rows into a Euclidean model. -/
noncomputable def assembleResidualRows (B : ι → E →L[ℝ] ℝ) : E →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi B)

omit [Fintype ι] in
/-- Evaluating an assembled model in coordinate `i` gives its `i`-th row. -/
@[simp]
theorem assembleResidualRows_apply (B : ι → E →L[ℝ] ℝ) (v : E) (i : ι) :
    assembleResidualRows B v i = B i v := rfl

/-- Each residual model is obtained by choosing a scalar model in each
coordinate and composing with the derivative of the corresponding pair. -/
def residualNewtonModels (T : Pair → Set Row) (F : E → E) (x : E) : Set (E →L[ℝ] E) :=
  {A | ∃ J : ι → Row, (∀ i, J i ∈ T (residualCoordinate F i x)) ∧
    ∀ i v, A v i = J i (residualCoordinateModel F i x v)}

omit [Fintype ι] in
/-- The rowwise schemes from Clarke scalar derivatives give the familiar
Clarke residual model predicate. -/
theorem residualNewtonModels_clarke_eq (ψ : Pair → ℝ) (F : E → E) (x : E) :
    residualNewtonModels (clarkeJacobianWithin ψ univ) F x = {A | IsClarkeResidualModel ψ F x A} :=
  rfl

omit [Fintype ι] in
/-- Rowwise models are exactly the image of the independent scalar selections. -/
theorem residualNewtonModels_eq_image (T : Pair → Set Row) (F : E → E) (x : E) :
    residualNewtonModels T F x =
      (fun J : ι → Row ↦ assembleResidualRows
        (fun i ↦ (J i).comp (residualCoordinateModel F i x))) ''
        (Set.pi univ fun i ↦ T (residualCoordinate F i x)) := by
  ext A
  constructor
  · rintro ⟨J, hJ, hA⟩
    refine ⟨J, fun i _ ↦ hJ i, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    ext i
    exact (hA i v).symm
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, fun i ↦ hJ i (mem_univ i), fun _ _ ↦ rfl⟩

end Complementarity
