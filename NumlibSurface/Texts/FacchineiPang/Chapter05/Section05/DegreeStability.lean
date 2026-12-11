/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Sensitivity.DegreeStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section05.Polyhedral

/-!
# Stability of the solution set from nonzero degree
-/

open Bornology ConvexAnalysis Set FacchineiPang.Chapter01

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- **Theorem 5.5.10** of [facchinei2003finite]. If the normal-map degree
on a bounded open set containing all its zeros is nonzero, sufficiently
small weighted field perturbations have a solution in any open
neighborhood of the original solution set. -/
theorem theorem_5_5_10 (d : BrouwerDegree E) {K Ω : Set E} {F : E → E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (hF : Continuous F) (hne : (solutionSet K F).Nonempty)
    (ho : IsOpen Ω) (hb : IsBounded Ω) (hsub : (variationalInequalityNormalMap K F) ⁻¹' {0} ⊆ Ω)
    (hdeg : d.value (variationalInequalityNormalMap K F) Ω 0 ≠ 0) :
    HasVariationalInequalityPerturbationExistence K F (fun x => 1 + ‖x‖) :=
  hasVariationalInequalityPerturbationExistence_of_normalMap_degree_ne_zero d
    (hne.mono fun _ hx => (isVariationalInequalitySolution_zero_zero_iff.mp hx).1)
    hcl hK hF.continuousOn ho hb hsub hdeg

/-- **Corollary 5.5.11** of [facchinei2003finite]. A solvable affine VI on a
polyhedron is stable if its normal-map degree is nonzero on a bounded open
set containing the entire zero set. -/
theorem corollary_5_5_11 (d : BrouwerDegree E) {K Ω : Set E} (hK : Polyhedral K)
    (q : E) (M : Mat) (hne : (solutionSet K (equation_1_1_6 q M)).Nonempty)
    (ho : IsOpen Ω) (hb : IsBounded Ω) : let F := equation_1_1_6 q M
    (variationalInequalityNormalMap K F) ⁻¹' {0} ⊆ Ω →
    d.value (variationalInequalityNormalMap K F) Ω 0 ≠ 0 → definition_5_5_1_stable K F := by
  dsimp only
  intro hsub hdeg
  have hF : Continuous (equation_1_1_6 q M) := continuous_const.add
    M.toEuclideanLin.continuous_of_finiteDimensional
  have hx := (theorem_5_5_10 d hK.isClosed hK.convex hF hne ho hb hsub hdeg).uniform_of_weighted
  refine ⟨corollary_5_5_9 hK q M, ?_⟩
  simpa only [HasVariationalInequalityPerturbationExistence, Pi.one_apply, mul_one] using hx

/-- **Corollary 5.5.14** of [facchinei2003finite]. A semistable VI with a
nonempty finite solution set is stable if its normal-map zeros have a common
nonzero index sign. One such root suffices for the perturbation existence
part of stability. -/
theorem corollary_5_5_14 (d : BrouwerDegree E) {K : Set E} {F : E → E}
    (hcl : IsClosed K) (hK : Convex ℝ K) (_hF : Continuous F)
    (hne : (solutionSet K F).Nonempty) (hs : definition_5_5_1_semistable K F)
    (_hfin : (solutionSet K F).Finite)
    (hi : ∃ s : ℤ, s ≠ 0 ∧ ∀ z, variationalInequalityNormalMap K F z = 0 →
      Int.sign (d.index (variationalInequalityNormalMap K F) z) = s) :
    definition_5_5_1_stable K F := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨s, hs0, hi⟩ := hi
  have hKne : K.Nonempty := ⟨a, (isVariationalInequalitySolution_zero_zero_iff.mp ha).1⟩
  have hZ : a - F a ∈ (variationalInequalityNormalMap K F) ⁻¹' {0} := by
    rw [variationalInequalityNormalMap_zeroSet_eq_image_solutions hKne hcl hK]
    exact ⟨a, ha, rfl⟩
  apply hs.isStable_of_normalMap_index_ne_zero d hcl hK ha
  have hsgn := hi (a - F a) hZ
  intro hz
  simp only [hz, Int.sign_zero] at hsgn
  exact hs0 hsgn.symm

end FacchineiPang.Chapter05
