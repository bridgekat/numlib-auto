/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Equation.BouligandStability
import NumlibSurface.Texts.FacchineiPang.Chapter05.Section02.RootBounds

/-!
# Stability characterized by the directional model
-/

open Bornology Metric Set Topology

namespace FacchineiPang.Chapter05

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 5.2.12** of [facchinei2003finite]. The five stability criteria
at a Bouligand-differentiable zero are equivalent under the nonvanishing
hypothesis. The translated directional model is defined on the whole space
for the global range and boundedness criterion. -/
theorem theorem_5_2_12 (d : BrouwerDegree E) {D : Set E} {H : E → E} {a : E}
    (hD : IsOpen D) (haD : a ∈ D) (hH : ContinuousOn H D) (ha : H a = 0)
    (hB : BouligandDifferentiableAt H a)
    (hNV : d.HasNonvanishingAt D (fun x => bouligandDerivative H a (x - a)) a) :
    let Γ := fun x => bouligandDerivative H a (x - a)
    let p := definition_5_2_3_stable univ Γ a
    let q := Function.Surjective Γ ∧ IsBounded (Γ ⁻¹' ball 0 1)
    let r := ∀ x, Γ x = 0 → x = a
    let s := definition_5_2_3_stable D H a
    let t := ∃ U, IsEquationRootNeighborhood D H a U ∧ ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ G, EquationPerturbationWithin D H (closure U) ε G →
        (∃ x ∈ U, G x = 0) ∧ ∀ x ∈ U, G x = 0 → ‖x - a‖ ≤ c * ‖H x‖
    (p ↔ q) ∧ (q ↔ r) ∧ (r ↔ s) ∧ (s ↔ t) :=
  hB.hasBouligandDerivativeAt.stability_equivalences d (hD.mem_nhds haD) hH ha hNV

/-- **Remark 5.2.13** of [facchinei2003finite]. The implications from
model stability to its global range and boundedness criterion, and from
that criterion or equation stability to uniqueness of the model zero,
hold without the nonvanishing hypothesis. -/
theorem remark_5_2_13 {D : Set E} {H : E → E} {a : E}
    (hH : ContinuousOn H D) (hB : BouligandDifferentiableAt H a) :
    let Γ := fun x => bouligandDerivative H a (x - a)
    let q := Function.Surjective Γ ∧ IsBounded (Γ ⁻¹' ball 0 1)
    (definition_5_2_3_stable univ Γ a → q) ∧
    (q → ∀ x, Γ x = 0 → x = a) ∧
    (definition_5_2_3_stable D H a → ∀ x, Γ x = 0 → x = a) := by
  have h := hB.hasBouligandDerivativeAt
  exact ⟨h.translatedModel_surjective_and_bounded_of_stable,
    fun hq x hx => sub_eq_zero.mp (h.kernel_eq_zero_of_bounded_model_preimage hq.2 _ hx),
    fun hs x hx => sub_eq_zero.mp (h.kernel_eq_zero_of_stable hH hs _ hx)⟩

end FacchineiPang.Chapter05
