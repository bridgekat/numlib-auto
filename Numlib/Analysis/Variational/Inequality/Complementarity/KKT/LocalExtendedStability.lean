/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.ContDiff.LocalExtension
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.ShiftModelNecessity
import Numlib.Analysis.Variational.Inequality.Sensitivity.NormalStability

/-!
# Strong stability from local mixed complementarity data
-/

open Filter Topology

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

/-- A mixed complementarity solution satisfying the extended determinant
test is strongly stable. The mixed functions need only be C¹ near the solution. -/
theorem isVIStronglyStableSolution_of_hasExtendedStrongStabilityAt
    {G : X → U} {H : X → V} {z : X} (hG : ContDiffAt ℝ 1 G z) (hH : ContDiffAt ℝ 1 H z)
    (hz : mixedFischerBurmeisterResidual G H z = 0) (hS : hasExtendedStrongStabilityAt G H z) :
    IsVIStronglyStableSolution mixedComplementarityOrthant (mixedComplementarityField G H) z := by
  obtain ⟨G', hG', hG₀⟩ := hG.exists_contDiff_eventuallyEq
  obtain ⟨H', hH', hH₀⟩ := hH.exists_contDiff_eventuallyEq
  have he : mixedComplementarityField G' H' =ᶠ[𝓝 z] mixedComplementarityField G H := by
    filter_upwards [hG₀, hH₀] with y hy₁ hy₂
    simp only [mixedComplementarityField, hy₁, hy₂]
  have hz' : mixedFischerBurmeisterResidual G' H' z = 0 := by
    simpa only [mixedFischerBurmeisterResidual, hG₀.eq_of_nhds, hH₀.eq_of_nhds] using hz
  have hS' : hasExtendedStrongStabilityAt G' H' z := by
    simpa only [hasExtendedStrongStabilityAt, mixedFieldJacobian, hG₀.fderiv_eq,
      hH₀.fderiv_eq, hH₀.eq_of_nhds] using hS
  have hs := isVIStronglyStableSolution_of_fischerBurmeisterModels_isUnit hG' hH' z hz'
    (fun _ hA => isUnit_model_of_extendedStrongStabilityAt hS' hA)
  have hc := (contDiff_mixedComplementarityField hG' hH').continuous
  exact (hs.isVIStronglyRegularSolution hc).isVIStronglyStableSolution_of_eventuallyEq hc he

end Complementarity.KKT
