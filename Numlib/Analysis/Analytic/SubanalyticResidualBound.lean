/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticDistance
import Numlib.Analysis.Analytic.SubanalyticGraphOperations

/-!
# Compact power comparisons of subanalytic residuals and distance
-/

open Bornology Metric Set

namespace RealAnalyticGeometry

/-- Bounded subanalytic complements in a fixed ambient space. -/
def HasBoundedSubanalyticComplement (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ Q : Set E, IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ

/-- Planar analytic curve selection for subanalytic sets at the origin. -/
def HasPlanarSubanalyticCurveSelection : Prop :=
  ∀ A : Set (ℝ × ℝ), IsSubanalytic A → (0, 0) ∈ closure A → (0, 0) ∉ A →
    ∃ ε > (0 : ℝ), ∃ σ τ : ℝ → ℝ,
      AnalyticOnNhd ℝ σ (Icc 0 ε) ∧ AnalyticOnNhd ℝ τ (Icc 0 ε) ∧ σ 0 = 0 ∧ τ 0 = 0 ∧
      ∀ t ∈ Ioc 0 ε, (σ t, τ t) ∈ A

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two continuous scalar subanalytic graphs on a compact domain admit
power comparison from bounded planar complementation and curve selection. -/
theorem exists_compact_power_comparison_of_subanalytic_graphOn
    {T : Set E} {f g : E → ℝ} (hT : IsCompact T)
    (hf : ContinuousOn f T) (hg : ContinuousOn g T)
    (hfs : IsSubanalytic (T.graphOn f)) (hgs : IsSubanalytic (T.graphOn g))
    (hzero : ∀ x ∈ T, f x = 0 → g x = 0)
    (hcomp : HasBoundedSubanalyticComplement (ℝ × ℝ))
    (hselect : HasPlanarSubanalyticCurveSelection) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ T, ρ * |g x| ^ N ≤ |f x| := by
  have hEnv := isSubanalytic_powerComparisonLowerEnvelope_of_complement hT hf hg hfs hgs hcomp
  have hpos : IsSubanalytic {p : ℝ × ℝ | 0 < p.1} :=
    (isSemianalytic_setOf_lt analyticOnNhd_const analyticOnNhd_fst).isSubanalytic
  apply exists_compact_power_comparison_of_lowerEnvelope_analyticCurve hT hf hg hzero
  intro hOrigin
  exact hselect _ (hEnv.inter hpos) hOrigin (fun he ↦ lt_irrefl (0 : ℝ) he.2)

/-- A nonnegative scalar residual controls distance on a compact domain when
its graph and the closed target set are subanalytic. -/
theorem exists_compact_distance_power_comparison_of_subanalytic_graphOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {S T : Set H} {r : H → ℝ} (hS : IsClosed S) (hne : S.Nonempty) (hSs : IsSubanalytic S)
    (hT : IsCompact T) (hr : ContinuousOn r T) (hrs : IsSubanalytic (T.graphOn r))
    (hrnonneg : ∀ x ∈ T, 0 ≤ r x) (hzero : ∀ x ∈ T, r x = 0 → x ∈ S)
    (hcomp : HasBoundedSubanalyticComplement (H × ℝ))
    (hplanar : HasBoundedSubanalyticComplement (ℝ × ℝ))
    (hselect : HasPlanarSubanalyticCurveSelection) :
    ∃ ρ > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ x ∈ T, ρ * infDist x S ^ N ≤ r x := by
  have hGraph : IsCompact (T.graphOn r) :=
    hT.image_of_continuousOn (continuousOn_id.prodMk hr)
  have hTs : IsSubanalytic T := by
    simpa only [hGraph.isClosed.closure_eq, graphOn, image_image, image_id'] using
      hrs.image_fst_of_isCompact_closure (by rw [hGraph.isClosed.closure_eq]; exact hGraph)
  have hd : IsSubanalytic (univ.graphOn (fun x ↦ infDist x S)) := by
    rw [graphOn_univ_eq_range]
    exact isSubanalytic_graph_infDist_of_bounded_complement hne hS hSs hcomp
  obtain ⟨ρ, hρ, N, hN, hbound⟩ := exists_compact_power_comparison_of_subanalytic_graphOn
    hT hr (continuous_infDist_pt _).continuousOn hrs
    (isSubanalytic_graphOn_restrict hTs (subset_univ _) hd)
    (fun x hx hz ↦ infDist_zero_of_mem (hzero x hx hz)) hplanar hselect
  exact ⟨ρ, hρ, N, hN, fun x hx ↦ by
    simpa only [abs_of_nonneg infDist_nonneg, abs_of_nonneg (hrnonneg x hx)] using hbound x hx⟩

end RealAnalyticGeometry
