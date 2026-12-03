/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.NeighborhoodStability
import Numlib.Analysis.Variational.Inequality.Product.PerturbationNecessity
import Numlib.Analysis.Variational.Inequality.Sensitivity.Polyhedral
import Numlib.Analysis.Variational.Inequality.Sensitivity.ProductCriticalCone

/-!
# Stability of affine product variational inequalities
-/

open Bornology Set

namespace ProductVI

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "V" => PiLp 2 E

/-- An affine product VI with a P₀ linear part is stable exactly when the
solution set is nonempty and bounded. -/
theorem affine_stable_iff_nonempty_isBounded_solutions
    {K : ∀ i, Set (E i)} (hK : ∀ i, ConvexAnalysis.Polyhedral (K i))
    (q : V) (M : V →ₗ[ℝ] V) (hM : IsPZeroOn M univ) :
    let F := fun x ↦ q + M x
    IsVariationalInequalityStable (feasible K) F ↔
      {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}.Nonempty ∧
        IsBounded {x | IsVariationalInequalitySolution F 0 0 (feasible K) x} := by
  let F := fun x ↦ q + M x
  let S := {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}
  change IsVariationalInequalityStable (feasible K) F ↔ S.Nonempty ∧ IsBounded S
  have hF : Continuous F := continuous_const.add M.continuous_of_finiteDimensional
  have hP : IsPZeroOn F (feasible K) :=
    fun x _ y _ hxy ↦ (hM.add_const q) (mem_univ x) (mem_univ y) hxy
  have hcl (i : ι) := (hK i).isClosed
  have hc (i : ι) := (hK i).convex
  constructor
  · intro hs
    have he : HasVariationalInequalityPerturbationExistence (feasible K) F 1 := by
      simpa only [HasVariationalInequalityPerturbationExistence, Pi.one_apply, mul_one] using hs.2
    obtain ⟨ε, hε, hf⟩ := hs.2 univ isOpen_univ (subset_univ _)
    have hself (y : V) (_ : y ∈ feasible K ∩ closure univ) : ‖F y - F y‖ < ε := by
      simpa only [sub_self, norm_zero] using hε
    obtain ⟨x, _, hx⟩ := hf F hF hself
    exact ⟨⟨x, hx⟩, hP.isBounded_solutions_of_perturbationExistence hF hcl hc he⟩
  · rintro ⟨hne, hb⟩
    have hKn : (feasible K).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      change IsVariationalInequalitySolution F 0 0 (feasible K) x at hx
      exact ⟨x, (isVariationalInequalitySolution_zero_zero_iff.mp hx).1⟩
    have hPoly : ConvexAnalysis.Polyhedral (feasible K) := polyhedral_feasible hK
    have hsemi : IsVariationalInequalitySemistable (feasible K) F :=
      hPoly.isVariationalInequalitySemistable_affine M q hKn
    refine ⟨hsemi, ?_⟩
    intro U ho hU
    obtain ⟨ε, hε, hloc⟩ :=
      hP.exists_uniform_perturbation_of_isBounded_solutions hF.continuousOn hcl hc hne hb ho hU
    exact ⟨ε, hε, fun G hG hclose ↦ hloc G hG.continuousOn hclose⟩

end ProductVI
