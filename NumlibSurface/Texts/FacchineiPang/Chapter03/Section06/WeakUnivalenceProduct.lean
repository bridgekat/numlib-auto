/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Topology.Degree.InvarianceOfDomain
import NumlibSurface.Texts.FacchineiPang.Chapter03.Section06.WeakUnivalence

/-!
# Weak univalence in Euclidean space
-/

open Bornology Metric Set
open scoped Pointwise

namespace FacchineiPang.Chapter03

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- Theorem 3.6.4. A compact relatively clopen subset of the zero fiber
in the interior of the domain is the entire zero fiber, which is connected
and has unit degree on each admissible isolating neighborhood. -/
theorem theorem_3_6_4 (d : BrouwerDegree E) (dW : BrouwerDegree W)
    {D A : Set E} {f : E → E} (hf : IsWeaklyUnivalentOn f D)
    (hne : A.Nonempty) (hc : IsCompact A) (hA : A ⊆ (D ∩ f ⁻¹' {0}) ∩ interior D)
    (ho : IsClopen ((Subtype.val : ↥(D ∩ f ⁻¹' {0}) → E) ⁻¹' A)) :
    let S := D ∩ f ⁻¹' {0}
    S = A ∧ (S.Nonempty ∧ IsConnected S ∧ IsCompact S) ∧
      ∀ U : Set E, IsOpen U → IsBounded U → S ⊆ U → closure U ⊆ D →
        d.value f U 0 = 1 ∨ d.value f U 0 = -1 :=
  theorem_3_6_4_of_unit_degree d (d.hasUnitValueOnInjective_of_product_degree dW) hf hne hc hA ho

/-- Corollary 3.6.5. Compact zero fibers of globally weakly univalent maps
are connected, and small weakly univalent perturbations preserve nonempty
connected zero fibers in any prescribed tube. An isolated zero is unique. -/
theorem corollary_3_6_5 (d : BrouwerDegree E) (dW : BrouwerDegree W)
    {f : E → E} (hf : IsWeaklyUnivalentOn f univ) (hne : (f ⁻¹' {0}).Nonempty) :
    let S := f ⁻¹' {0}
    (IsCompact S → IsConnected S) ∧
      (∀ a ∈ S, IsOpen ((Subtype.val : S → E) ⁻¹' {a}) → S = {a}) ∧
      (IsCompact S → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ h : E → E, IsWeaklyUnivalentOn h univ →
          (∀ x ∈ closure (S + ball 0 ε), ‖h x - f x‖ ≤ δ) →
          (h ⁻¹' {0}).Nonempty ∧ h ⁻¹' {0} ⊆ S + ball 0 ε ∧ IsConnected (h ⁻¹' {0})) ∧
        IsCompact {x | ‖f x‖ ≤ δ}) :=
  corollary_3_6_5_of_unit_degree d (d.hasUnitValueOnInjective_of_product_degree dW) hf hne

end FacchineiPang.Chapter03
