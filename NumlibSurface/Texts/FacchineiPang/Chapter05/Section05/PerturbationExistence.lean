/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.ExistenceStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section05.Semistability

/-!
# Localized existence under field and affine perturbations
-/

open Bornology Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Proposition 5.5.3** of [facchinei2003finite]. Weighted perturbation
existence implies uniform perturbation existence. The converse holds when
the solution set is bounded. -/
theorem proposition_5_5_3 (K : Set E) (F : E → E) :
    let A := HasVariationalInequalityPerturbationExistence K F (fun x => 1 + ‖x‖)
    let B := HasVariationalInequalityPerturbationExistence K F 1
    (A → B) ∧ (IsBounded (solutionSet K F) → B → A) :=
  ⟨fun h => h.uniform_of_weighted, fun hb h => h.weighted_of_uniform_of_isBounded hb⟩

/-- **Corollary 5.5.4** of [facchinei2003finite]. For a stable affine VI
with bounded solution set, sufficiently small perturbations of the vector
and matrix give a solution in the prescribed open neighborhood. -/
theorem corollary_5_5_4 {K U : Set E} (q : E) (M : Mat)
    (h : definition_5_5_1_stable K (equation_1_1_6 q M))
    (hb : IsBounded (solutionSet K (equation_1_1_6 q M)))
    (ho : IsOpen U) (hs : solutionSet K (equation_1_1_6 q M) ⊆ U) :
    ∃ ε > (0 : ℝ), ∀ q' : E, ∀ M' : Mat,
      ‖q - q'‖ + ‖(M.toEuclideanLin - M'.toEuclideanLin).toContinuousLinearMap‖ < ε →
        (solutionSet K (equation_1_1_6 q' M') ∩ U).Nonempty := by
  let A := M.toEuclideanLin.toContinuousLinearMap
  have hA : IsVariationalInequalityStable K (fun y => q + A y) := h
  obtain ⟨ε, hε, h⟩ := hA.exists_affine_perturbation_solution hb ho hs
  refine ⟨ε, hε, fun q' M' hclose => ?_⟩
  let A' := M'.toEuclideanLin.toContinuousLinearMap
  have he : (M.toEuclideanLin - M'.toEuclideanLin).toContinuousLinearMap = A - A' := by
    ext x
    rfl
  obtain ⟨x, hx, hsol⟩ := h q' A' (by rwa [← he])
  exact ⟨x, hsol, hx⟩

end FacchineiPang.Chapter05
