/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.LocallyAnalyticConvexProjection
import Numlib.Analysis.Analytic.ProductProjection
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.SubanalyticTrajectory

/-!
# Tikhonov trajectories for locally analytic convex products
-/

open Bornology Filter Metric RealAnalyticGeometry Set
open scoped Topology

namespace FacchineiPang.Chapter12

variable {N : ℕ} {d : Fin N → ℕ}
local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Theorem 12.2.8** of [facchinei2003finite] when the feasible product has
local convex analytic inequality descriptions in the product space. The
projector graph follows from these descriptions and planar curve selection
is the only additional geometric hypothesis. -/
theorem theorem_12_2_8_of_locally_analytic_feasible
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hlocal : ∀ p ∈ equation_12_2_1 K, ∃ R > (0 : ℝ), ∃ k : ℕ, ∃ g : Fin k → Profile → ℝ,
      (∀ i, AnalyticOnNhd ℝ (g i) (ball p R)) ∧ (∀ i, ConvexOn ℝ (ball p R) (g i)) ∧
      ∀ y ∈ ball p R, y ∈ equation_12_2_1 K ↔ ∀ i, g i y ≤ 0)
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
    (hcurve : ∀ Q : Set (ℝ × ℝ), IsBounded Q → IsSubanalytic Q → (0, 0) ∈ closure Q →
      (0, 0) ∉ Q → ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧
        γ 0 = (0, 0) ∧ MapsTo γ (Ioc 0 1) Q) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  have hne : (equation_12_2_1 K).Nonempty := ⟨u 1, hu.mem one_pos⟩
  have hPs := isSubanalytic_graph_bestApprox_of_local_analytic_convex_descriptions hne
    (ProductVI.isClosed_feasible hcl) (ProductVI.convex_feasible hc) hlocal
  exact theorem_12_2_8_of_subanalytic_projector_and_planar_curve_selection
    hcl hc hPs hF hFg hP hu hcurve

/-- **Theorem 12.2.8** of [facchinei2003finite] with local convex analytic
inequality descriptions on each block. The blocks may have lower affine
dimension, and the charts may vary along each block. -/
theorem theorem_12_2_8_of_locally_analytic_blocks
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hlocal : ∀ j p, p ∈ K j → ∃ R > (0 : ℝ), ∃ k : ℕ, ∃ g : Fin k → Blocks j → ℝ,
      (∀ i, AnalyticOnNhd ℝ (g i) (ball p R)) ∧ (∀ i, ConvexOn ℝ (ball p R) (g i)) ∧
      ∀ y ∈ ball p R, y ∈ K j ↔ ∀ i, g i y ≤ 0)
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
    (hcurve : ∀ Q : Set (ℝ × ℝ), IsBounded Q → IsSubanalytic Q → (0, 0) ∈ closure Q →
      (0, 0) ∉ Q → ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧
        γ 0 = (0, 0) ∧ MapsTo γ (Ioc 0 1) Q) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  have hfeas := hu.mem one_pos
  have hne : (ProductVI.feasible K).Nonempty := ⟨u 1, hfeas⟩
  have hPs := isSubanalytic_graph_bestApprox_feasible hne hcl hc fun i =>
    isSubanalytic_graph_bestApprox_of_local_analytic_convex_descriptions
      ⟨u 1 i, hfeas i⟩ (hcl i) (hc i) (hlocal i)
  exact theorem_12_2_8_of_subanalytic_projector_and_planar_curve_selection
    hcl hc hPs hF hFg hP hu hcurve

end FacchineiPang.Chapter12
