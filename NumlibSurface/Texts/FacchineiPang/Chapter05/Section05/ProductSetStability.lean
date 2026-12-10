/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.NeighborhoodStability

/-!
# Stability of bounded product VI solution sets
-/

open Bornology Metric ProductVI Set

namespace FacchineiPang.Chapter05

variable {N : ℕ} {n : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (n i)))
local notation "V" => PiLp 2 Blocks

/-- **Proposition 5.5.16** of [facchinei2003finite]. Perturbations have a
solution in the prescribed neighborhood, and the excess of their localized
solution sets over the original solution set tends uniformly to zero. -/
theorem proposition_5_5_16 {K : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {F : V → V} (hcl : ∀ i, IsClosed (K i)) (hc : ∀ i, Convex ℝ (K i))
    (hF : ContinuousOn F (feasible K)) (hP : IsPZeroOn F (feasible K))
    (hne : {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}.Nonempty)
    (hb : IsBounded {x | IsVariationalInequalitySolution F 0 0 (feasible K) x})
    {U : Set V} (ho : IsOpen U)
    (hU : {x | IsVariationalInequalitySolution F 0 0 (feasible K) x} ⊆ U) :
    let S := {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}
    ∃ ε₀ > (0 : ℝ),
      (∀ G : V → V, ContinuousOn G (feasible K) →
        (∀ x ∈ feasible K ∩ closure U, ‖G x - F x‖ < ε₀) →
        ∃ x ∈ U, IsVariationalInequalitySolution G 0 0 (feasible K) x) ∧
      (∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ ε₀ ∧ ∀ G : V → V,
        (∀ x ∈ feasible K ∩ closure U, ‖G x - F x‖ < δ) →
        ∀ x ∈ U, IsVariationalInequalitySolution G 0 0 (feasible K) x →
          infDist x S < η) := by
  obtain ⟨ε₀, hε₀, hex⟩ := hP.exists_uniform_perturbation_of_isBounded_solutions
    hF hcl hc hne hb ho hU
  refine ⟨ε₀, hε₀, hex, fun η hη ↦ ?_⟩
  let S := {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}
  obtain ⟨δ, hδ, hloc⟩ := hP.exists_small_shift_solutions_subset
    hF hcl hc hne hb (U := thickening η S) isOpen_thickening (self_subset_thickening hη S)
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, min_le_left _ _, fun G hGF x hxU hxs ↦ ?_⟩
  have hx := isVariationalInequalitySolution_zero_zero_iff.mp hxs
  let q := G x - F x
  have hq : ‖q‖ < δ :=
    (hGF x ⟨hx.1, subset_closure hxU⟩).trans_le (min_le_right _ _)
  have hxs' : IsVariationalInequalitySolution (fun y ↦ F y + q) 0 0 (feasible K) x := by
    refine isVariationalInequalitySolution_zero_zero_iff.mpr ⟨hx.1, fun y hy ↦ ?_⟩
    have he : F x + q = G x := by dsimp [q]; abel
    simpa only [he] using hx.2 y hy
  exact (mem_thickening_iff_infDist_lt hne).mp (hloc q hq hxs')

end FacchineiPang.Chapter05
