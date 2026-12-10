/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.StrictFeasibility
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section05.PFunctions

/-!
# Strict feasibility and compact solution sets

The P* inequality yields existence and compactness for strictly feasible
product complementarity problems.
-/

open Complementarity ConvexAnalysis Set

namespace FacchineiPang.Chapter03

variable {N : ℕ} {d : Fin N → ℕ}

local notation "Blocks" => (fun i : Fin N => EuclideanSpace ℝ (Fin (d i)))
local notation "Profile" => PiLp 2 Blocks

/-- **Theorem 3.5.12(b)** of [facchinei2003finite]. Strict feasibility of
a continuous P* complementarity problem on a closed product cone gives a
nonempty compact solution set. -/
theorem theorem_3_5_12_b {K : ∀ i, PointedCone ℝ (Blocks i)} {F : Profile → Profile}
    {σ : ℝ} (hcl : ∀ i, IsClosed (K i : Set (Blocks i)))
    (hF : ContinuousOn F (ProductVI.feasibleCone K : Set Profile))
    (hP : definition_3_5_8_b (fun i => (K i : Set (Blocks i))) F σ)
    (hfeas : ∃ u ∈ (ProductVI.feasibleCone K : Set Profile), F u ∈
      interior (PointedCone.dual (innerₗ Profile) (ProductVI.feasibleCone K : Set Profile) :
        Set Profile)) :
    {x | IsSolution (ProductVI.feasibleCone K : Set Profile) F x}.Nonempty ∧
      IsCompact {x | IsSolution (ProductVI.feasibleCone K : Set Profile) F x} := by
  obtain ⟨u, hu, hdual⟩ := hfeas
  have ht := ProductVI.IsPStarOnWith.compact_nonempty_solutions_of_mem_interior_dual
    hP hcl hF hu hdual
  have hS : {x | IsVariationalInequalitySolution F 0 0 (ProductVI.feasibleCone K : Set Profile) x} =
      {x | IsSolution (ProductVI.feasibleCone K : Set Profile) F x} := by
    ext x
    exact isVariationalInequalitySolution_iff
      (isCone_coe_pointedCone (ProductVI.feasibleCone K)) (ProductVI.feasibleCone K).zero_mem
  dsimp only at ht
  rwa [hS] at ht

end FacchineiPang.Chapter03
