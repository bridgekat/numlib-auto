/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.IntermediateValue
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.Trajectory

/-!
# Convergence of a trajectory from a curve in its graph
-/

open Bornology Filter Metric Set Topology
open scoped Topology

namespace FacchineiPang.Chapter12

/-- A continuous arc into the positive-parameter graph gives a right limit.
The first coordinate of any initial segment covers a whole right neighborhood
of zero by the intermediate value theorem. -/
theorem tendsto_of_positive_graph_arc {X : Type*} [MetricSpace X] {u : ℝ → X} {z : X}
    {γ : ℝ → ℝ × X} (hγ : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = (0, z))
    (hg : MapsTo γ (Ioc 0 1) ((fun t => (t, u t)) '' Ioi 0)) :
    Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨η, hη, hnear⟩ := Metric.continuousWithinAt_iff.mp
    (hγ.snd.continuousWithinAt hzero) ε hε
  let r := min (η / 2) 1
  have hr : 0 < r := lt_min (half_pos hη) zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrη : r < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hγpos : 0 < (γ r).1 := by
    obtain ⟨s, hs, he⟩ := hg ⟨hr, hr1⟩
    exact (congrArg Prod.fst he) ▸ hs
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (γ r).1 := Ioo_mem_nhdsGT hγpos
  filter_upwards [hsmall] with t ht
  have hit : t ∈ Icc (γ 0).1 (γ r).1 := by
    rw [hγ0]
    exact ⟨ht.1.le, ht.2.le⟩
  have hsubset : Icc (0 : ℝ) r ⊆ Icc 0 1 := Icc_subset_Icc_right hr1
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hr.le (hγ.fst.mono hsubset) hit
  have hspos : 0 < s := by
    apply lt_of_le_of_ne hs.1
    intro hzero'
    subst s
    exact ht.1.ne' (by simpa only [hγ0] using hst.symm)
  obtain ⟨q, _, he⟩ := hg ⟨hspos, hs.2.trans hr1⟩
  have hq : q = t := (congrArg Prod.fst he).trans hst
  have hEq : u t = (γ s).2 := by simpa only [hq] using congrArg Prod.snd he
  have hsr : dist s 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt hrη
  simpa only [hEq, hγ0] using hnear (hsubset hs) hsr

section Product

variable {N : ℕ} {d : Fin N → ℕ}
local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Theorem 12.2.8** of [facchinei2003finite] with the curve-selection
property of the positive-parameter graph stated as a hypothesis. -/
theorem theorem_12_2_8_of_curve_selection {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    {u : ℝ → Profile} (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_12_2_1 K)) (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u)
    (harc : ∀ z, MapClusterPt z (𝓝[>] (0 : ℝ)) u →
      ∃ γ : ℝ → ℝ × Profile, ContinuousOn γ (Icc 0 1) ∧ γ 0 = (0, z) ∧
        MapsTo γ (Ioc 0 1) ((fun t => (t, u t)) '' Ioi 0)) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  dsimp only
  have hbounded (hb : limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤) :
      ∃ z, IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z ∧
        Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    obtain ⟨R, hR⟩ := IsVariationalInequalityRegularizationTrajectory.limsup_norm_lt_top_iff.mp hb
    have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ closedBall 0 R := by
      simpa only [mem_closedBall, dist_zero_right] using hR
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : Profile) R).exists_mapClusterPt_of_frequently
      hball.frequently
    obtain ⟨γ, hγ, hγ0, hg⟩ := harc z hz
    exact ⟨z, hu.solution_of_mapClusterPt_zero (ProductVI.isClosed_feasible hcl) hF
      continuousOn_id hz, tendsto_of_positive_graph_arc hγ hγ0 hg⟩
  refine ⟨⟨fun hb => ?_, fun ⟨z, hz⟩ => ?_⟩, fun hne hb => ?_⟩
  · obtain ⟨z, _, hz⟩ := hbounded hb
    exact ⟨z, hz⟩
  · exact IsVariationalInequalityRegularizationTrajectory.limsup_norm_lt_top_of_tendsto hz
  · exact hbounded (theorem_12_2_7 hcl hc hF hP hu hne hb)

end Product

section SingleBlock

variable {d : Fin 1 → ℕ}
local notation "Blocks" => (fun i : Fin 1 => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- Theorem 12.2.8 for a single block. In this case P₀ gives monotonicity,
which yields the convergence statement directly. -/
theorem theorem_12_2_8_singleBlock {K : ∀ i, Set (Blocks i)} {F : Profile → Profile}
    {u : ℝ → Profile} (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (equation_12_2_1 K)) (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  have hm : IsMonotoneOperatorOn F (equation_12_2_1 K) := by
    apply isMonotoneOperatorOn_iff.mpr
    intro x hx y hy
    by_cases he : x = y
    · simp [he]
    obtain ⟨i, _, hi⟩ := hP hx hy he
    rw [← ProductVI.sum_blockPairing, Fintype.sum_unique]
    rwa [Subsingleton.elim default i]
  obtain ⟨hAB, hBS, _⟩ := hu.convergence_iff_of_monotone (ProductVI.isClosed_feasible hcl)
    (ProductVI.convex_feasible hc) hF continuousOn_id hm
    (isStronglyMonotoneOn_id (equation_12_2_1 K))
  refine ⟨hAB.symm, fun hne => ?_⟩
  obtain ⟨z, hz⟩ := hAB.mpr (hBS.mpr hne)
  exact ⟨z, hu.solution_of_mapClusterPt_zero (ProductVI.isClosed_feasible hcl) hF
    continuousOn_id hz.mapClusterPt, hz⟩

end SingleBlock

end FacchineiPang.Chapter12
