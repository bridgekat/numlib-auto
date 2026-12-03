/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.InteriorPoint.Endpoint

/-!
# Boundedness and endpoint ranges for the nonlinear complementarity graph
-/

open Set Bornology
open Complementarity Complementarity.InteriorPoint

namespace FacchineiPang.Chapter11

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "K" => nonnegOrthant ι

/-- Lemma 11.5.5 of [facchinei2003finite]. A continuous strongly S field
monotone on the positive orthant has bounded positive graph sublevels. -/
theorem lemma_11_5_5 {F : V → V} (hF : ContinuousOn F K) (hS : IsStronglyS F)
    (hm : IsMonotoneOperatorOn F (interior K)) {η : ℝ} (_hη : 0 ≤ η) :
    IsBounded {p ∈ positivePairs ι | ‖p.2 - F p.1‖ ≤ η ∧ ∀ i, p.1 i * p.2 i ≤ η} :=
  isBounded_of_isStronglyS_of_monotoneOn hF hS hm η

/-- Lemma 11.5.7 of [facchinei2003finite]. Feasibility gives access to the
positive residuals, and strict feasibility also gives the nonnegative residuals. -/
theorem lemma_11_5_7 {F : V → V} (hF : ContinuousOn F K) :
    (0 ∈ nonnegativeGraphRange F → positivePairs ι ⊆ K ×ˢ positiveGraphRange F) ∧
    (0 ∈ positiveGraphRange F → nonnegPairs ι ⊆ K ×ˢ positiveGraphRange F) := by
  constructor
  · intro h p hp
    exact ⟨interior_subset hp.1, positiveOrthant_subset_positiveGraphRange hF h hp.2⟩
  · intro h p hp
    exact ⟨hp.1, nonnegOrthant_subset_positiveGraphRange h hp.2⟩

end FacchineiPang.Chapter11
