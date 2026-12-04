/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.CompactPlanarImages
import Numlib.Analysis.Analytic.PlanarFiberMinima
import Numlib.Analysis.Analytic.SubanalyticGraphs

/-!
# Compact power comparison of continuous subanalytic functions
-/

open Set

namespace RealAnalyticGeometry

/-- Continuous scalar functions with subanalytic graphs on a compact
finite-dimensional domain admit a positive power comparison from
inclusion of their zero sets. -/
theorem exists_compact_power_comparison_subanalytic_graphOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} {f g : E → ℝ} (hT : IsCompact T)
    (hf : ContinuousOn f T) (hg : ContinuousOn g T)
    (hfs : IsSubanalytic (T.graphOn f)) (hgs : IsSubanalytic (T.graphOn g))
    (hzero : ∀ x ∈ T, f x = 0 → g x = 0) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ T, ρ * |g x| ^ N ≤ |f x| := by
  have hpc := hT.image_of_continuousOn (hg.abs.prodMk hf.abs)
  have hps := isSubanalytic_image_of_compact_graph hT (hg.abs.prodMk hf.abs)
    (isSubanalytic_graph_pair (isSubanalytic_graph_abs hgs) (isSubanalytic_graph_abs hfs))
  exact exists_compact_power_comparison_of_semianalytic_joint_image hT hf hg hzero
    (hps.isSemianalytic_of_isCompact_plane hpc)

end RealAnalyticGeometry
