/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Regularization.PolyhedralAffine
import Numlib.Analysis.Variational.Inequality.Sensitivity.ProductCriticalCone
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.Trajectory

/-!
# Convergence of polyhedral affine Tikhonov trajectories
-/

open Bornology ConvexAnalysis Filter Metric Set Topology
open scoped Topology

namespace FacchineiPang.Chapter12

variable {N : ℕ} {d : Fin N → ℕ}
local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Theorem 12.2.8** of [facchinei2003finite] for polyhedral blocks and an
affine field. Polynomial coordinate equations give convergence directly. -/
theorem theorem_12_2_8_polyhedral_affine {K : ∀ i, Set (Blocks i)}
    (hK : ∀ i, Polyhedral (K i)) (A : Profile →L[ℝ] Profile) (a : Profile)
    {u : ℝ → Profile} (hP : ProductVI.IsPZeroOn (fun x => A x + a) (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K)
      (fun x => A x + a) id u) :
    let S := {z | IsVariationalInequalitySolution (fun x => A x + a) 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  dsimp only
  have hcl (i : Fin N) := (hK i).isClosed
  have hc (i : Fin N) := (hK i).convex
  have hF : ContinuousOn (fun x : Profile => A x + a) (equation_12_2_1 K) :=
    (A.continuous.add continuous_const).continuousOn
  have hpos : ContinuousOn u (Ioi 0) :=
    hP.continuousOn_tikhonovTrajectory ⟨u 1, hu.mem one_pos⟩ hcl hc hF hu
  have hbdd (hb : limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤) :
      ∃ z, IsVariationalInequalitySolution (fun x => A x + a) 0 0 (equation_12_2_1 K) z ∧
        Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    obtain ⟨R, hR⟩ := IsVariationalInequalityRegularizationTrajectory.limsup_norm_lt_top_iff.mp hb
    have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ closedBall 0 R := by
      simpa only [mem_closedBall, dist_zero_right] using hR
    obtain ⟨z, hz⟩ := hu.tendsto_of_polyhedral_affine_of_eventually_bounded
      (ProductVI.polyhedral_feasible hK) A a hpos hball
    exact ⟨z, hu.solution_of_mapClusterPt_zero (ProductVI.isClosed_feasible hcl) hF
      continuousOn_id hz.mapClusterPt, hz⟩
  refine ⟨⟨fun hb => ?_, fun ⟨z, hz⟩ => ?_⟩, fun hne hb => ?_⟩
  · obtain ⟨z, _, hz⟩ := hbdd hb
    exact ⟨z, hz⟩
  · exact IsVariationalInequalityRegularizationTrajectory.limsup_norm_lt_top_of_tendsto hz
  · exact hbdd (theorem_12_2_7 hcl hc hF hP hu hne hb)

end FacchineiPang.Chapter12
