/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticArcReduction
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.LocallyAnalyticTrajectory
import Numlib.Analysis.Analytic.SubanalyticComplement

/-!
# Subanalytic Tikhonov trajectories with analytic curve selection
-/

open Bornology Filter Metric RealAnalyticGeometry Set
open scoped Topology

namespace FacchineiPang.Chapter12

variable {N : ℕ} {d : Fin N → ℕ}
local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

private theorem subanalytic_continuous_curve_selection (Q : Set (ℝ × ℝ)) (_hQb : IsBounded Q)
    (hQ : IsSubanalytic Q) (hcl : (0, 0) ∈ closure Q) (hmiss : (0, 0) ∉ Q) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = (0, 0) ∧
      MapsTo γ (Ioc 0 1) Q := by
  obtain ⟨γ, hγ, hγ₀, hγQ⟩ :=
    (hQ.hasAnalyticArcWithinAt hcl hmiss).exists_analyticOnNhd_unitInterval
  exact ⟨γ, hγ.continuousOn, hγ₀, hγQ⟩

/-- A subanalytic projector graph gives the full conclusion of
**Theorem 12.2.8** of [facchinei2003finite]. -/
theorem theorem_12_2_8_of_subanalytic_projector
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hPs : IsSubanalytic (range (fun x => (x, bestApprox (equation_12_2_1 K) x))))
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
:
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) :=
  theorem_12_2_8_of_subanalytic_projector_and_planar_curve_selection
    hcl hc hPs hF hFg hP hu subanalytic_continuous_curve_selection

/-- **Theorem 12.2.8** of [facchinei2003finite] under bounded subanalytic
complementation for the feasible product and its Euclidean projector. -/
theorem theorem_12_2_8_of_bounded_complement
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hK : ∀ i x, x ∈ K i → IsSubanalyticAt (K i) x)
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
    (hcomp : ∀ Q : Set (Profile × Profile), IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ)
:
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) :=
  theorem_12_2_8_of_bounded_complement_and_planar_curve_selection
    hcl hc hK hF hFg hP hu hcomp subanalytic_continuous_curve_selection

/-- **Theorem 12.2.8** of [facchinei2003finite] for a feasible product with local
convex analytic inequality descriptions. -/
theorem theorem_12_2_8_for_locally_analytic_feasible
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hlocal : ∀ p ∈ equation_12_2_1 K, ∃ R > (0 : ℝ), ∃ k : ℕ, ∃ g : Fin k → Profile → ℝ,
      (∀ i, AnalyticOnNhd ℝ (g i) (ball p R)) ∧ (∀ i, ConvexOn ℝ (ball p R) (g i)) ∧
      ∀ y ∈ ball p R, y ∈ equation_12_2_1 K ↔ ∀ i, g i y ≤ 0)
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
:
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) :=
  theorem_12_2_8_of_locally_analytic_feasible
    hcl hc hlocal hF hFg hP hu subanalytic_continuous_curve_selection

/-- **Theorem 12.2.8** of [facchinei2003finite] for products of convex sets with
local analytic convex inequality descriptions on each block. -/
theorem theorem_12_2_8_for_locally_analytic_blocks
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hlocal : ∀ j p, p ∈ K j → ∃ R > (0 : ℝ), ∃ k : ℕ, ∃ g : Fin k → Blocks j → ℝ,
      (∀ i, AnalyticOnNhd ℝ (g i) (ball p R)) ∧ (∀ i, ConvexOn ℝ (ball p R) (g i)) ∧
      ∀ y ∈ ball p R, y ∈ K j ↔ ∀ i, g i y ≤ 0)
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
:
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) :=
  theorem_12_2_8_of_locally_analytic_blocks
    hcl hc hlocal hF hFg hP hu subanalytic_continuous_curve_selection

section

/-- **Theorem 12.2.8** of [facchinei2003finite]. For a continuous subanalytic
$P_0$ field on the ambient space and a product of closed convex subanalytic
blocks, the Tikhonov trajectory converges exactly when it is bounded as
the parameter tends to zero from above. A nonempty bounded solution set
then guarantees convergence to a solution. -/
theorem theorem_12_2_8
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hK : ∀ i x, x ∈ K i → IsSubanalyticAt (K i) x)
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F univ)
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  have hPK : ProductVI.IsPZeroOn F (equation_12_2_1 K) := by
    intro x hx y hy hxy
    exact hP (mem_univ x) (mem_univ y) hxy
  exact theorem_12_2_8_of_bounded_complement hcl hc hK hF hFg hPK hu
    (hasBoundedSubanalyticComplement (Profile × Profile))

end

end FacchineiPang.Chapter12
