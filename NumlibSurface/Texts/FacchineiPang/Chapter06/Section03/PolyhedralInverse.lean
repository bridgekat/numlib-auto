/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.LipschitzMultifunction

/-!
# The open-map equivalence for polyhedral inverse relations
-/

open ConvexAnalysis Set

namespace FacchineiPang.Chapter06

/-- The multifunction extension in **Remark 6.3.20** of [facchinei2003finite].
A multifunction with a nonempty polyhedral graph maps open sets to open sets
exactly when it is surjective and the inverse fibers satisfy the global
Lipschitz excess estimate. -/
theorem remark_6_3_20 {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (hF : IsPolyhedralMultifunction F) (hne : ∃ x, (F x).Nonempty) :
    (∀ U, IsOpen U → IsOpen (⋃ x ∈ U, F x)) ↔
      (∀ q, ∃ x, q ∈ F x) ∧
      ∃ L > (0 : ℝ), ∀ q p x, q ∈ F x → ∃ y, p ∈ F y ∧ dist x y ≤ L * dist q p := by
  let Φ (q : EuclideanSpace ℝ (Fin m)) := {x | q ∈ F x}
  have hgraph : ∃ q, (Φ q).Nonempty := by
    obtain ⟨x, q, hq⟩ := hne
    exact ⟨q, x, hq⟩
  have hImage (U : Set (EuclideanSpace ℝ (Fin n))) :
      (⋃ x ∈ U, F x) = {q | (Φ q ∩ U).Nonempty} := by
    ext q
    simp only [mem_iUnion, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, Φ]
    exact ⟨fun ⟨x, hx, hq⟩ => ⟨x, hq, hx⟩, fun ⟨x, hq, hx⟩ => ⟨x, hx, hq⟩⟩
  simp_rw [hImage]
  rw [← lowerHemicontinuous_iff_isOpen_inter_nonempty]
  exact hF.inverse.lowerHemicontinuous_iff_lipschitz hgraph

end FacchineiPang.Chapter06
