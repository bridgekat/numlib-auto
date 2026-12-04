/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.FiniteFiberComplement

/-!
# Complementation for uniformly finite scalar fibers
-/

open Bornology Set Topology
open scoped ENat

namespace RealAnalyticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lower bounds on the cardinalities of the scalar fibers of a bounded
subanalytic set define subanalytic subsets of the base. -/
theorem isSubanalytic_atLeast_scalar_fiber_encard {S : Set (E × ℝ)}
    (hS : IsSubanalytic S) (hb : IsBounded S) (k : ℕ) :
    IsSubanalytic {x : E | (k : ℕ∞) ≤ ({y : ℝ | (x, y) ∈ S} : Set ℝ).encard} :=
  isSubanalytic_atLeast_fiber_encard hS hb k

/-- Complementation for bounded subanalytic sets in the base gives subanalytic
strata of prescribed finite scalar fiber cardinality. -/
theorem isSubanalytic_exact_scalar_fiber_encard {S : Set (E × ℝ)}
    (hS : IsSubanalytic S) (hb : IsBounded S)
    (hcompl : ∀ T : Set E, IsBounded T → IsSubanalytic T → IsSubanalytic Tᶜ) (k : ℕ) :
    IsSubanalytic {x : E | ({y : ℝ | (x, y) ∈ S} : Set ℝ).encard = k} :=
  isSubanalytic_exact_fiber_encard hS hb hcompl k

/-- For a bounded subanalytic set with uniformly finite scalar fibers,
complementation reduces to complementation of bounded subanalytic sets in the base. -/
theorem IsSubanalytic.compl_of_bounded_finite_scalar_fibers {S : Set (E × ℝ)}
    (hS : IsSubanalytic S) (hb : IsBounded S) (N : ℕ)
    (hN : ∀ x : E, ({y : ℝ | (x, y) ∈ S} : Set ℝ).encard ≤ (N : ℕ∞))
    (hcompl : ∀ T : Set E, IsBounded T → IsSubanalytic T → IsSubanalytic Tᶜ) :
    IsSubanalytic Sᶜ :=
  IsSubanalytic.compl_of_bounded_finite_fibers hS hb N hN hcompl

/-- Locally uniform bounds on scalar fiber cardinality suffice for
complementation from bounded subanalytic complementation in the base. -/
theorem IsSubanalytic.compl_of_locally_bounded_finite_scalar_fibers {S : Set (E × ℝ)}
    (hS : IsSubanalytic S)
    (hN : ∀ p : E × ℝ, ∃ U ∈ 𝓝 p, ∃ N : ℕ,
      ∀ x : E, ({y : ℝ | (x, y) ∈ S ∩ U} : Set ℝ).encard ≤ (N : ℕ∞))
    (hcompl : ∀ T : Set E, IsBounded T → IsSubanalytic T → IsSubanalytic Tᶜ) :
    IsSubanalytic Sᶜ :=
  IsSubanalytic.compl_of_locally_bounded_finite_fibers hS hN hcompl

end RealAnalyticGeometry
