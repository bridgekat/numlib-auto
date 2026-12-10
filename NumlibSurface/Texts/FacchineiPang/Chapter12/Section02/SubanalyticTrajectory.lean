/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.SubanalyticProjection
import Numlib.Analysis.Analytic.TrajectoryGraph
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.PlanarDistanceTrajectory

/-!
# Subanalytic Tikhonov trajectory convergence
-/

open Bornology Filter Metric RealAnalyticGeometry Set Topology
open scoped Topology

namespace FacchineiPang.Chapter12

variable {N : ℕ} {d : Fin N → ℕ}
local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

private theorem isSubanalytic_product {K : ∀ i, Set (Blocks i)}
    (hK : ∀ i, IsSubanalytic (K i)) : IsSubanalytic (equation_12_2_1 K) := by
  classical
  have hpre (i : Fin N) : IsSubanalytic ((fun x : Profile => x i) ⁻¹' K i) :=
    (hK i).preimage ((PiLp.proj (𝕜 := ℝ) 2 Blocks i).analyticOnNhd univ)
  have he : equation_12_2_1 K = ⋂ i, ((fun x : Profile => x i) ⁻¹' K i) := by
    ext x
    simp [equation_12_2_1, Chapter03.equation_3_5_1, ProductVI.feasible]
  rw [he]
  exact IsSubanalytic.iInter_finite hpre

/-- **Theorem 12.2.8** of [facchinei2003finite] with a subanalytic projector
graph. Planar curve selection is applied to the squared distance from the
trajectory to a cluster point. -/
theorem theorem_12_2_8_of_subanalytic_projector_and_planar_curve_selection
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hPs : IsSubanalytic (range (fun x => (x, bestApprox (equation_12_2_1 K) x))))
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
  dsimp only
  let C := equation_12_2_1 K
  have hCne : C.Nonempty := ⟨u 1, hu.mem one_pos⟩
  have hCcl : IsClosed C := ProductVI.isClosed_feasible hcl
  have hCcv : Convex ℝ C := ProductVI.convex_feasible hc
  have hgraph : (range fun x => (x, F x)) = F.graph := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨z, hz⟩
      have hx : z = x := congrArg Prod.fst hz
      subst z
      exact congrArg Prod.snd hz
    · intro hy
      exact ⟨x, Prod.ext rfl hy⟩
  have hFcl : IsClosed (range fun x => (x, F x)) := by rw [hgraph]; exact hF.isClosed_graph
  have hFs : IsSubanalytic (range fun x => (x, F x)) := hFcl.isSubanalytic_iff.mpr hFg
  have hfixed (t : ℝ) (ht : 0 < t) (x : Profile) :
      bestApprox C (x - (F x + t • x)) = x ↔ x = u t := by
    have hs := (hP.isPOn_regularization ht).subsingleton_solutions
    have he : IsVariationalInequalitySolution (fun y => F y + t • y) 0 0 C x ↔
        bestApprox C (x - (F x + t • x)) = x := by
      rw [isVariationalInequalitySolution_iff_naturalMap_eq_zero hCne hCcl hCcv,
        variationalInequalityNaturalMap, sub_eq_zero, eq_comm]
    refine ⟨fun hp => hs (he.mpr hp) (hu t ht), ?_⟩
    rintro rfl
    exact he.mp (hu t ht)
  apply theorem_12_2_8_of_planar_distance_graph_arcs hcl hc hF.continuousOn hP hu
  intro R z _ Q hb hcl hn
  exact hcurve Q hb (isSubanalytic_truncated_squaredDistanceGraph hF hFs hPs hfixed R z) hcl hn

/-- **Theorem 12.2.8** of [facchinei2003finite] from bounded subanalytic
complementation and planar curve selection. Curve selection is applied to the
squared distance to a cluster point, so the ambient dimension for that step is two. -/
theorem theorem_12_2_8_of_bounded_complement_and_planar_curve_selection
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hK : ∀ i x, x ∈ K i → IsSubanalyticAt (K i) x)
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
    (hcomp : ∀ Q : Set (Profile × Profile), IsBounded Q → IsSubanalytic Q → IsSubanalytic Qᶜ)
    (hcurve : ∀ Q : Set (ℝ × ℝ), IsBounded Q → IsSubanalytic Q → (0, 0) ∈ closure Q →
      (0, 0) ∉ Q → ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧
        γ 0 = (0, 0) ∧ MapsTo γ (Ioc 0 1) Q) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  have hne : (equation_12_2_1 K).Nonempty := ⟨u 1, hu.mem one_pos⟩
  have hKs : IsSubanalytic (equation_12_2_1 K) := isSubanalytic_product fun i =>
    (hcl i).isSubanalytic_iff.mpr (hK i)
  have hPs := isSubanalytic_graph_bestApprox_of_bounded_complement hne
    (ProductVI.isClosed_feasible hcl) (ProductVI.convex_feasible hc) hKs hcomp
  exact theorem_12_2_8_of_subanalytic_projector_and_planar_curve_selection
    hcl hc hPs hF hFg hP hu hcurve

end FacchineiPang.Chapter12
