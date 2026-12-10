/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.PiecewiseAffine.AffineInjectiveDegree
import Numlib.Analysis.Calculus.PiecewiseAffine.Inverse

/-!
# Global homeomorphisms among piecewise affine maps
-/

namespace FacchineiPang.Chapter04

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Theorem 4.2.11(a–e)** of [facchinei2003finite], for a supplied Brouwer
degree assignment. Coherent orientation ensures the index is well-defined. -/
theorem theorem_4_2_11 (d : BrouwerDegree E) {f : E → E} (hf : IsPiecewiseAffine f) :
    let I := IsHomeomorph f
    (I ↔ IsGloballyLipschitzHomeomorphism f) ∧
    (I ↔ Function.Injective f) ∧ (I ↔ Function.Bijective f) ∧
    (I ↔ IsCoherentlyOriented f ∧ ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ x, d.index f x = k) := by
  dsimp only
  have hb := hf.isHomeomorph_iff_bijective
  have hi : IsHomeomorph f ↔ Function.Injective f :=
    ⟨fun h => h.bijective.1, fun h => hb.mpr (hf.bijective_of_injective_of_degree h d)⟩
  refine ⟨hb.trans hf.isGloballyLipschitzHomeomorphism_iff_bijective.symm, hi, hb, ?_⟩
  exact ⟨fun h => ⟨hf.isCoherentlyOriented_of_injective_of_degree (hi.mp h) d,
    hf.exists_index_eq_unit_of_injective_of_degree (hi.mp h) d⟩,
    fun ⟨hc, k, hk, hidx⟩ => hc.isHomeomorph_of_constant_unit_index d hk hidx⟩

/-- The inverse clause in **Theorem 4.2.11** of [facchinei2003finite].
The inverse also satisfies the equivalent conditions by the preceding theorem. -/
theorem theorem_4_2_11_inverse {f : E → E} (hf : IsPiecewiseAffine f) (h : IsHomeomorph f) :
    ∃ g : E → E, IsPiecewiseAffine g ∧ IsGloballyLipschitzHomeomorphism g ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f := by
  obtain ⟨g, hg, hl, hr⟩ := hf.exists_inverse_of_bijective h.bijective
  exact ⟨g, hg, hg.isGloballyLipschitzHomeomorphism_iff_bijective.mpr
    ⟨hr.injective, hl.surjective⟩, hl, hr⟩

end FacchineiPang.Chapter04
