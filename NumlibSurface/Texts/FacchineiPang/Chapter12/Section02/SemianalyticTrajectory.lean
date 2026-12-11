/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.PreparedCurveSelection
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.PlanarDistanceTrajectory

/-!
# Tikhonov convergence for semianalytic planar distance graphs
-/

open Bornology Filter Metric RealAnalyticGeometry Set
open scoped Topology

namespace FacchineiPang.Chapter12

private theorem interior_eq_empty_of_subgraph {S : Set (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : ∀ p ∈ S, p.2 = f p.1) : interior S = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hpe := h p (interior_subset hp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hq : (p.1, p.2 + ε / 2) ∈ ball p ε := by
    rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hε)]
    exact ⟨hε, half_lt_self hε⟩
  have hqe := h _ (hball hq)
  change p.2 + ε / 2 = f p.1 at hqe
  linarith only [hqe, hpe, hε]

variable {N : ℕ} {d : Fin N → ℕ}
local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- The trajectory conclusion of **Theorem 12.2.8** of [facchinei2003finite]
follows if the truncated planar squared-distance graphs are semianalytic.
These graphs have empty interior, so their analytic curve selection follows
from the prepared-plane theorem. -/
theorem theorem_12_2_8_of_semianalytic_distance_graphs
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_12_2_1 K))
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
    (hgraphs : ∀ R z, z ∈ closedBall (0 : Profile) R →
      IsSemianalytic ((fun t => (t, ‖u t - z‖ ^ 2)) ''
        {t ∈ Ioo (0 : ℝ) 1 | u t ∈ closedBall 0 R})) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  apply theorem_12_2_8_of_planar_distance_graph_arcs hcl hc hF hP hu
  intro R z hz Q _ h0 hnot
  have hInt : interior Q = ∅ := by
    apply interior_eq_empty_of_subgraph (f := fun t => ‖u t - z‖ ^ 2)
    rintro _ ⟨t, -, rfl⟩
    rfl
  obtain ⟨ε, hε, γ, hγ, hγ0, hγQ⟩ :=
    (hgraphs R z hz).hasAnalyticArcWithinAt_of_emptyInterior hInt h0 hnot
  let φ (t : ℝ) := ε * t
  have hφ : Continuous φ := continuous_const.mul continuous_id
  have hφ_le {t : ℝ} (ht : t ≤ 1) : φ t ≤ ε := by
    simpa only [φ, mul_one] using mul_le_mul_of_nonneg_left ht hε.le
  have hφIcc : MapsTo φ (Icc 0 1) (Icc 0 ε) :=
    fun _ ht => ⟨mul_nonneg hε.le ht.1, hφ_le ht.2⟩
  have hφIoc : MapsTo φ (Ioc 0 1) (Ioc 0 ε) :=
    fun _ ht => ⟨mul_pos hε ht.1, hφ_le ht.2⟩
  refine ⟨γ ∘ φ, hγ.continuousOn.comp hφ.continuousOn hφIcc, ?_, hγQ.comp hφIoc⟩
  simpa only [Function.comp_apply, φ, mul_zero] using hγ0

end FacchineiPang.Chapter12
