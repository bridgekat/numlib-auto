/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Convex.Polyhedral.Faces
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Optimal faces under linear objective perturbations

The feasible minimizers of a linear objective form a face. For each face
that contains a nonminimizer of the original objective, a fixed feasible
comparison excludes that face from the minimizers of all nearby objectives.
-/

open Filter Set
open scoped Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- The feasible minimizers of the linear objective paired with $w$. -/
def linearMinimizers (K : Set E) (w : E) : Set E :=
  {x ∈ K | IsMinOn (fun y => inner ℝ w y) K x}

/-- Feasible minimizers of a linear objective form a face of the feasible set. -/
theorem isFace_linearMinimizers (hK : Convex ℝ K) (w : E) :
    IsFace K (linearMinimizers K w) := by
  by_cases h : (linearMinimizers K w).Nonempty
  · obtain ⟨u, huK, hu⟩ := h
    let g : E →ₗ[ℝ] ℝ := -(innerₗ E).flip w
    have hmax (y : E) (hy : y ∈ K) : g y ≤ g u := by
      change -inner ℝ y w ≤ -inner ℝ u w
      simpa only [real_inner_comm _ w, neg_le_neg_iff] using (isMinOn_iff.mp hu) y hy
    have he : linearMinimizers K w = K ∩ {x | g x = g u} := by
      ext x
      simp only [linearMinimizers, mem_ofPred_eq, mem_inter_iff, isMinOn_iff]
      refine and_congr_right fun hx => ?_
      change (∀ y ∈ K, inner ℝ w x ≤ inner ℝ w y) ↔ -inner ℝ x w = -inner ℝ u w
      rw [neg_inj, ← real_inner_comm x w, ← real_inner_comm u w]
      exact ⟨fun hx' => le_antisymm (hx' u huK) ((isMinOn_iff.mp hu) x hx),
        fun hx' y hy => hx'.trans_le ((isMinOn_iff.mp hu) y hy)⟩
    rw [he]
    exact hK.isFace_inter_setOf_eq hmax
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact IsFace.empty

/-- For all objectives sufficiently close to $w$, each feasible minimizer
also minimizes the objective with coefficients $w$. -/
theorem Polyhedral.eventually_linearMinimizers_subset [FiniteDimensional ℝ E]
    (hK : Polyhedral K) (w : E) :
    ∀ᶠ q in 𝓝 w, linearMinimizers K q ⊆ linearMinimizers K w := by
  have hf : ∀ᶠ q in 𝓝 w, ∀ C ∈ {C : Set E | IsFace K C},
      C ⊆ linearMinimizers K q → C ⊆ linearMinimizers K w := by
    refine hK.finite_setOf_isFace.eventually_all.mpr fun C hC => ?_
    by_cases hs : C ⊆ linearMinimizers K w
    · exact Eventually.of_forall fun _ _ => hs
    · obtain ⟨x, hx, hx'⟩ := not_subset.mp hs
      have hxK : x ∈ K := hC.subset hx
      have hn : ¬ IsMinOn (fun y => inner ℝ w y) K x := fun h => hx' ⟨hxK, h⟩
      rw [isMinOn_iff] at hn
      push Not at hn
      obtain ⟨y, hy, hlt⟩ := hn
      have ho : IsOpen {q : E | inner ℝ q y < inner ℝ q x} :=
        isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      have hnear : ∀ᶠ q in 𝓝 w, inner ℝ q y < inner ℝ q x := ho.mem_nhds hlt
      exact hnear.mono fun q hq hsub =>
        (not_lt_of_ge (isMinOn_iff.mp (hsub hx).2 y hy) hq).elim
  exact hf.mono fun q hq => hq _ (isFace_linearMinimizers hK.convex q) Subset.rfl

end ConvexAnalysis
