/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticArcReduction
import NumlibSurface.Texts.FacchineiPang.Chapter06.Section07.Identification

/-!
# The logarithmic identification threshold using proved curve selection

The threshold theorem retains bounded planar subanalytic complementation
and the standing Section 6.7 KKT and smoothness hypotheses.
-/

open Constrained Filter Optimization RealAnalyticGeometry
open scoped Topology

namespace FacchineiPang.Chapter06

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

/-- **Proposition 6.7.3(b)** of [facchinei2003finite] under bounded planar
subanalytic complementation. The standing MFCQ and smoothness assumptions
of Section 6.7 apply at the isolated analytic KKT point. -/
theorem proposition_6_7_3_b_of_bounded_subanalytic_complement
    {F : E → E} {h : ι → E → ℝ} {g : κ → E → ℝ} {a : E}
    (hKKT : (kktMultiplierSet_6_2 F h g a).Nonempty) (hq : IsMFCQPoint h g a)
    (hF : ContDiff ℝ 1 F) (hh : ∀ i, ContDiff ℝ 2 (h i)) (hg : ∀ j, ContDiff ℝ 2 (g j))
    (hFa : AnalyticAt ℝ F a) (hha : ∀ i, AnalyticAt ℝ (h i) a)
    (hga : ∀ j, AnalyticAt ℝ (g j) a)
    (hIso : ∀ᶠ x in 𝓝 a, (∃ μ lam, IsVIKKTPoint F h g x μ lam) → x = a)
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ)) :
    IsIdentificationFunction a (kktMultiplierSet_6_2 F h g a)
      (fun z ↦ logIdentificationScale (kktResidual_6_2 F h g z.1 z.2)) :=
  proposition_6_7_3_b_of_planar_subanalytic_geometry hKKT hq hF hh hg hFa hha hga hIso
    hplanar hasPlanarSubanalyticCurveSelection

end FacchineiPang.Chapter06
