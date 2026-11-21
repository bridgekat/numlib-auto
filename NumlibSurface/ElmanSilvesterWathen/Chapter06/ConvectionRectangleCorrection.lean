/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter06.RectangleEfficiency
import NumlibSurface.ElmanSilvesterWathen.Chapter01.RectangularBubbleEstimator

/-! # The physical rectangular Poisson correction for convection -/

open MeasureTheory Set SobolevMultiIndex TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ElmanSilvesterWathen.Chapter06

open Chapter01

noncomputable section

local notation "V" => FlowSpace 2
local notation "H[" T "]" => SobolevEuclidean 2 1 2 T
local notation "μ[" T "]" => volume.restrict (T : Set V)
local notation "L²[" T "]" => Lp ℝ 2 μ[T]

variable {Ω : Opens V} {I : Type*} (M : PoissonRectangleQ1Mesh Ω I)
variable (D : Finset (I × Fin 4)) (R : PoissonRectangleSideRefinement M)

local notation "T[" i "]" => PoissonRectangle.cell (M.cells i)
local notation "ΓD" => M.essentialSides D
local notation "ΓN" => (frontier (Ω : Set V) \ ΓD)

/-- The rectangular correction space in (6.64) uses the cell bubble and
the edge bubbles on the interior and natural sides, as in (1.96). -/
abbrev convectionCorrectionBubbleSpace (i : I) : Submodule ℝ H[T[i]] :=
  poissonRectangleBubbleSpace (M.cells i) (poissonRectangleActiveBubbleSides D i)

local notation "Q[" i "]" => convectionCorrectionBubbleSpace M D i
local notation "rep[" i "]" =>
  poissonRectangleBubbleRep (M.cells i) (poissonRectangleActiveBubbleSides D i)

/-- Each essential side has zero trace, and each active side has the
single quadratic trace shape of the rectangular correction space. -/
theorem convectionCorrectionBubbleSpace_sideTrace
    (i : I) (v : Q[i]) :
    (∀ a : Fin 4, (i, a) ∈ D → EqOn (rep[i] v) 0 ((M.cells i).edge a)) ∧
    (∀ a ∈ poissonRectangleActiveBubbleSides D i, ∃ c : ℝ,
      EqOn (rep[i] v) (fun x => c * poissonRectangleBubble (M.cells i) (some a) x)
        ((M.cells i).edge a)) ∧
    Module.finrank ℝ (Q[i]) = 1 + (poissonRectangleActiveBubbleSides D i).card := by
  refine ⟨fun a ha => poissonRectangleBubbleRep_zero_on_essential M D i v ha, ?_, ?_⟩
  · intro a ha
    exact ⟨_, poissonRectangleBubbleRep_on_active_side _ _ v ha⟩
  ·   exact poissonRectangleBubbleSpace_finrank (M.cells i) (poissonRectangleActiveBubbleSides D i)

private theorem rectangleConvectionResidualMean_eq (ε : ℝ) (f : L²[Ω])
    (w : Lp V ⊤ μ[Ω]) (uh : M.q1Space) (i : I) :
    poissonRectangleResidualMean M (convectionDiffusionPoissonSource ε f w (uh : H[Ω])) i =
      ε⁻¹ * elementResidualMean (convectionDiffusionRectangleResidual M f w uh i) := by
  unfold poissonRectangleResidualMean convectionDiffusionPoissonSource
    convectionDiffusionRectangleResidual
  change elementResidualMean ((Lp.monoMeasureL
    (Measure.restrict_mono (M.cell_le i) le_rfl) : L²[Ω] →L[ℝ] L²[T[i]])
      (ε⁻¹ • (f - windDerivative Ω w uh))) = _
  rw [map_smul]
  change elementResidualMean
    (ε⁻¹ • poissonRectangleCellResidual M (f - windDerivative Ω w (uh : H[Ω])) i) = _
  unfold elementResidualMean
  rw [← average_const_mul]
  apply average_congr
  filter_upwards [Lp.coeFn_smul ε⁻¹
    (poissonRectangleCellResidual M (f - windDerivative Ω w (uh : H[Ω])) i)] with x hx
  simpa only [Pi.smul_apply, smul_eq_mul] using hx

/-- The rectangular correction (6.64) is the Poisson correction for the
volume residual divided by diffusivity and the original derivative jumps. -/
def convectionRectangleCorrection (ε : ℝ) (f : L²[Ω]) (w : Lp V ⊤ μ[Ω])
    (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN)) (uh : M.q1Space) (i : I) :
    Q[i] :=
  poissonRectangleBubbleCorrection M D R (convectionDiffusionPoissonSource ε f w uh)
    gN uh i

set_option maxHeartbeats 1200000 in
-- The volume and face integrals use the representative of the same Sobolev bubble.
/-- The constructed solution satisfies the physical correction equations.
Their volume term is the mean of the actual convection residual.
Their face terms use the derivative jumps and Neumann mismatch. -/
theorem convectionRectangleCorrection_eq (ε : ℝ) (hε : 0 < ε) (f : L²[Ω])
    (w : Lp V ⊤ μ[Ω]) (gN : Lp ℝ 2 (M.triangulation.boundaryMeasure.restrict ΓN))
    (uh : M.q1Space) (i : I) (v : Q[i]) :
    ε * Elliptic.dirichletForm T[i]
        (convectionRectangleCorrection M D R ε f w gN uh i : H[T[i]]) v =
      (∫ x, elementResidualMean (convectionDiffusionRectangleResidual M f w uh i) *
        rep[i] v x ∂μ[T[i]]) -
      ε * ∑ a : Fin 4, ∫ x, poissonRectangleEdgeResidual M R ΓD gN uh (i, a) x *
        rep[i] v x ∂poissonRectangleSideMeasure M (i, a) := by
  let fP := convectionDiffusionPoissonSource ε f w (uh : H[Ω])
  have he := (existsUnique_poissonRectangleBubbleCorrection M R D fP uh i gN).exists.choose_spec v
  change Elliptic.dirichletForm T[i]
      (convectionRectangleCorrection M D R ε f w gN uh i : H[T[i]]) v =
      poissonRectangleBubbleLoad M D R fP gN uh i v at he
  rw [he, poissonRectangleBubbleLoad_apply]
  have hm : poissonRectangleResidualMean M fP i =
      ε⁻¹ * elementResidualMean (convectionDiffusionRectangleResidual M f w uh i) :=
    rectangleConvectionResidualMean_eq M ε f w uh i
  simp only [hm, mul_assoc, integral_const_mul, mul_sub]
  rw [← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε.ne', one_mul]

end
end ElmanSilvesterWathen.Chapter06
