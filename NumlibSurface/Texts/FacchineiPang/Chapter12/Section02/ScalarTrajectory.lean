/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.ScalarProjection
import NumlibSurface.Texts.FacchineiPang.Chapter12.Section02.UnconditionalCurveTrajectory

/-!
# Tikhonov convergence for scalar convex blocks
-/

open Bornology Filter RealAnalyticGeometry Set
open scoped Topology

namespace FacchineiPang.Chapter12

variable {N : ℕ} {d : Fin N → ℕ}
local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Theorem 12.2.8** of [facchinei2003finite] for products of scalar blocks.
The Tikhonov trajectory converges if and only if it is bounded at zero.
A nonempty bounded solution set guarantees convergence to a solution. -/
theorem theorem_12_2_8_scalar_blocks
    {K : ∀ i, Set (Blocks i)} {F : Profile → Profile} {u : ℝ → Profile}
    (hd : ∀ i, d i = 1) (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hK : ∀ i x, x ∈ K i → IsSubanalyticAt (K i) x)
    (hF : Continuous F) (hFg : ∀ p ∈ range (fun x => (x, F x)),
      IsSubanalyticAt (range (fun x => (x, F x))) p)
    (hP : ProductVI.IsPZeroOn F (equation_12_2_1 K))
    (hu : IsVariationalInequalityRegularizationTrajectory (equation_12_2_1 K) F id u) :
    let S := {z | IsVariationalInequalitySolution F 0 0 (equation_12_2_1 K) z}
    let B := limsup (fun t => ((‖u t‖ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) < ⊤
    (B ↔ ∃ z, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (S.Nonempty → IsBounded S → ∃ z ∈ S, Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 z)) := by
  have hu₁ := hu.mem one_pos
  have hne : (equation_12_2_1 K).Nonempty := ⟨u 1, hu₁⟩
  have hPs := isSubanalytic_graph_bestApprox_feasible hne hcl hc fun i ↦
    (isSemianalytic_graph_bestApprox_of_finrank_eq_one
      (by simpa only [finrank_euclideanSpace_fin] using hd i)
      ⟨u 1 i, hu₁ i⟩ (hcl i) (hc i) ((hcl i).isSubanalytic_iff.mpr (hK i))).isSubanalytic
  exact theorem_12_2_8_of_subanalytic_projector hcl hc hPs hF hFg hP hu

end FacchineiPang.Chapter12
