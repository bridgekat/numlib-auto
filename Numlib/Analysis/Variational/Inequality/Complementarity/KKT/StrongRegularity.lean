/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.KKT.LocalExtendedStability
import Numlib.Analysis.Variational.Inequality.Sensitivity.StrongRegularityGerm

/-!
# Strong regularity of mixed complementarity systems
-/

open Filter Numlib.Optimization Topology

namespace Complementarity.KKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
local notation "X" => EuclideanSpace ℝ (κ ⊕ ι)
local notation "U" => EuclideanSpace ℝ κ
local notation "V" => EuclideanSpace ℝ ι

/-- Strong regularity of the mixed complementarity solution is equivalent
to the extended determinant test on the original field derivatives. -/
theorem isVIStronglyRegularSolution_iff_hasExtendedStrongStabilityAt
    {G : X → U} {H : X → V} {z : X} (hG : ContDiffAt ℝ 1 G z) (hH : ContDiffAt ℝ 1 H z)
    (hz : mixedFischerBurmeisterResidual G H z = 0) :
    IsVIStronglyRegularSolution mixedComplementarityOrthant (mixedComplementarityField G H) z ↔
      hasExtendedStrongStabilityAt G H z := by
  obtain ⟨G', hG', hG₀⟩ := hG.exists_contDiff_eventuallyEq
  obtain ⟨H', hH', hH₀⟩ := hH.exists_contDiff_eventuallyEq
  have he : mixedComplementarityField G' H' =ᶠ[𝓝 z] mixedComplementarityField G H := by
    filter_upwards [hG₀, hH₀] with y hy₁ hy₂
    simp only [mixedComplementarityField, hy₁, hy₂]
  have hz' : mixedFischerBurmeisterResidual G' H' z = 0 := by
    simpa only [mixedFischerBurmeisterResidual, hG₀.eq_of_nhds, hH₀.eq_of_nhds] using hz
  have hEq : hasExtendedStrongStabilityAt G' H' z ↔ hasExtendedStrongStabilityAt G H z := by
    simp only [hasExtendedStrongStabilityAt, mixedFieldJacobian, hG₀.fderiv_eq,
      hH₀.fderiv_eq, hH₀.eq_of_nhds]
  have hcomp (i : ι) : fischerBurmeister (z (Sum.inr i)) (H' z i) = 0 :=
    congrArg (fun v : X => v (Sum.inr i)) hz'
  constructor
  · intro hs
    have hs' := hs.congr_of_eventuallyEq he.symm
    exact hEq.mp (extendedStrongStabilityAt_of_all_models_isUnit hcomp
      (fun _ hA => fischerBurmeisterModels_isUnit_of_isVIStronglyRegularSolution hG' hH' hs' hA))
  · intro hs
    have hs' := isVIStronglyStableSolution_of_fischerBurmeisterModels_isUnit hG' hH' z hz'
      (fun _ hA => isUnit_model_of_extendedStrongStabilityAt (hEq.mpr hs) hA)
    exact (hs'.isVIStronglyRegularSolution
      (contDiff_mixedComplementarityField hG' hH').continuous).congr_of_eventuallyEq he

end Complementarity.KKT
