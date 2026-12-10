/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Product.DegreeStability
import Numlib.Analysis.Variational.Inequality.Product.PerturbationNecessity
import Numlib.Analysis.Variational.Inequality.Sensitivity.MonotoneStability

/-!
# Perturbation solvability for partitioned P₀ variational inequalities
-/

open Bornology Set ProductVI

namespace FacchineiPang.Chapter05

variable {N : ℕ} {n : Fin N → ℕ}
local notation "V" => PiLp 2 (fun i : Fin N => EuclideanSpace ℝ (Fin (n i)))

/-- **Theorem 5.5.15** of [facchinei2003finite]. For a continuous P₀ field on
a closed convex product with nonempty solutions, localized solvability under
weighted perturbations, boundedness of the solution set, and nonzero normal
degree are equivalent. For a monotone field, localized solvability under
constant shifts gives an equivalent condition. -/
theorem theorem_5_5_15 (d : BrouwerDegree V)
    {K : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {F : V → V}
    (hcl : ∀ i, IsClosed (K i)) (hK : ∀ i, Convex ℝ (K i))
    (hF : Continuous F) (hP : IsPZeroOn F (feasible K))
    (hne : {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}.Nonempty) :
    let S := {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}
    let M := variationalInequalityNormalMap (feasible K) F
    let A := HasVariationalInequalityPerturbationExistence (feasible K) F (fun x => 1 + ‖x‖)
    let B := IsBounded S
    let C := ∃ Ω : Set V, IsOpen Ω ∧ IsBounded Ω ∧ M ⁻¹' {0} ⊆ Ω ∧ d.value M Ω 0 ≠ 0
    let D := ∀ U : Set V, IsOpen U → S ⊆ U →
      ∃ ε > (0 : ℝ), ∀ q : V, ‖q‖ < ε →
        ∃ x ∈ U, IsVariationalInequalitySolution (fun y => q + F y) 0 0 (feasible K) x
    List.TFAE [A, B, C] ∧
      (IsMonotoneOperatorOn F (feasible K) → List.TFAE [A, B, C, D]) := by
  dsimp only
  have hab (h : HasVariationalInequalityPerturbationExistence (feasible K) F (fun x => 1 + ‖x‖)) :=
    hP.isBounded_solutions_of_perturbationExistence hF hcl hK h.uniform_of_weighted
  have hbc (h : IsBounded {x | IsVariationalInequalitySolution F 0 0 (feasible K) x}) :
      ∃ Ω : Set V, IsOpen Ω ∧ IsBounded Ω ∧
        (variationalInequalityNormalMap (feasible K) F) ⁻¹' {0} ⊆ Ω ∧
        d.value (variationalInequalityNormalMap (feasible K) F) Ω 0 ≠ 0 := by
    obtain ⟨Ω, ho, hb, hΩ, hd⟩ :=
      hP.exists_normalMap_degree_eq_one_of_isBounded_solutions hF.continuousOn hcl hK d hne h
    exact ⟨Ω, ho, hb, hΩ, hd ▸ one_ne_zero⟩
  have hca (h : ∃ Ω : Set V, IsOpen Ω ∧ IsBounded Ω ∧
        (variationalInequalityNormalMap (feasible K) F) ⁻¹' {0} ⊆ Ω ∧
        d.value (variationalInequalityNormalMap (feasible K) F) Ω 0 ≠ 0) :
      HasVariationalInequalityPerturbationExistence (feasible K) F (fun x => 1 + ‖x‖) := by
    obtain ⟨Ω, ho, hb, hΩ, hd⟩ := h
    exact hasVariationalInequalityPerturbationExistence_of_normalMap_degree_ne_zero d
      (hne.mono fun _ hx => (isVariationalInequalitySolution_zero_zero_iff.mp hx).1)
      (isClosed_feasible hcl) (convex_feasible hK) hF.continuousOn ho hb hΩ hd
  constructor
  · tfae_have 1 → 2 := hab
    tfae_have 2 → 3 := hbc
    tfae_have 3 → 1 := hca
    tfae_finish
  · intro hm
    tfae_have 1 → 4 := by
      intro h U ho hU
      obtain ⟨ε, hε, hp⟩ := h.uniform_of_weighted U ho hU
      refine ⟨ε, hε, fun q hq => hp (fun y => q + F y) (continuous_const.add hF) ?_⟩
      intro x _
      simpa only [add_sub_cancel_right, Pi.one_apply, mul_one] using hq
    tfae_have 4 → 2 := by
      intro h
      obtain ⟨ε, hε, hshift⟩ := h univ isOpen_univ (subset_univ _)
      exact hm.isBounded_solutions_of_exists_small_shifts (isClosed_feasible hcl)
        (convex_feasible hK) hF.continuousOn hne
        ⟨ε, hε, fun q hq => (hshift q hq).imp (fun _ hx => hx.2)⟩
    tfae_have 2 → 3 := hbc
    tfae_have 3 → 1 := hca
    tfae_finish

end FacchineiPang.Chapter05
