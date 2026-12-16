/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Numlib.Analysis.InnerProductSpace.MonotoneRelation.Minty

/-!
# Adjoint pullback of monotone relations

A surjective linear map allows maximal monotonicity to be transferred
from the original graph to its adjoint pullback.
-/

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {M : E →L[ℝ] F} {G : SetRel F F}

/-- The graph of the composition of a relation with a linear operator
and its adjoint. -/
noncomputable def adjointPullbackRel (M : E →L[ℝ] F) (G : SetRel F F) : SetRel E E :=
  {p | ∃ z, (M p.1, z) ∈ G ∧ p.2 = M.adjoint z}

/-- Monotonicity is preserved under the adjoint pullback. -/
theorem IsMonotoneRel.adjointPullbackRel (hG : IsMonotoneRel (innerₗ F) G) :
    IsMonotoneRel (innerₗ E) (adjointPullbackRel M G) := by
  rintro ⟨x, u⟩ ⟨v, hv, rfl⟩ ⟨y, w⟩ ⟨z, hz, rfl⟩
  change 0 ≤ inner ℝ (x - y) (M.adjoint v - M.adjoint z)
  rw [← map_sub, ContinuousLinearMap.adjoint_inner_right, map_sub]
  exact hG (M x, v) hv (M y, z) hz

/-- The adjoint pullback of a maximal monotone relation by a surjective
linear map is maximal monotone. -/
theorem IsMaximalMonotoneRel.adjointPullbackRel [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hG : IsMaximalMonotoneRel (innerₗ F) G) (hM : Function.Surjective M) :
    IsMaximalMonotoneRel (innerₗ E) (adjointPullbackRel M G) := by
  refine ⟨hG.1.adjointPullbackRel, fun B hB hsub ↦ ?_⟩
  rintro ⟨x, u⟩ hp
  obtain ⟨⟨a, v⟩, hav, -⟩ := hG.surjOn_add_smul one_pos (mem_univ (0 : F))
  obtain ⟨y, hy⟩ := hM a
  have hz : u ∈ M.kerᗮ := by
    apply (Submodule.mem_orthogonal M.ker u).mpr
    intro k hk
    have hMk : M k = 0 := hk
    have hpair (t : ℝ) : 0 ≤ inner ℝ (x - (y + t • k)) (u - M.adjoint v) := by
      apply hB (x, u) hp (y + t • k, M.adjoint v)
      apply hsub
      exact ⟨v, by simpa only [map_add, map_smul, hMk, smul_zero, add_zero, hy] using hav, rfl⟩
    have he : inner ℝ k (u - M.adjoint v) = 0 := by
      by_contra hne
      let t := (inner ℝ (x - y) (u - M.adjoint v) + 1) / inner ℝ k (u - M.adjoint v)
      have ht := hpair t
      rw [show x - (y + t • k) = (x - y) - t • k by abel, inner_sub_left,
        real_inner_smul_left, div_mul_cancel₀ _ hne] at ht
      linarith only [ht]
    simpa only [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hMk,
      inner_zero_left, sub_zero] using he
  have hclosed : IsClosed (M.adjoint.range : Set E) := Submodule.isClosed_of_finiteDimensional _
  rw [M.orthogonal_ker] at hz
  change u ∈ closure (M.adjoint.range : Set E) at hz
  rw [hclosed.closure_eq] at hz
  obtain ⟨w, rfl⟩ := hz
  refine ⟨w, hG.mem_iff_forall_inner_nonneg.mpr ?_, rfl⟩
  rintro ⟨b, z⟩ hb
  obtain ⟨q, rfl⟩ := hM b
  have h := hB (x, M.adjoint w) hp (q, M.adjoint z) (hsub ⟨z, hb, rfl⟩)
  change 0 ≤ inner ℝ (x - q) (M.adjoint w - M.adjoint z) at h
  rw [← map_sub, ContinuousLinearMap.adjoint_inner_right, map_sub] at h
  exact h

/-- The unit-step resolvent of the adjoint pullback sends an input
to its difference with the adjoint of a compatible graph value. -/
theorem mem_resolventRel_adjointPullbackRel_iff {x y : E} :
    (y, x) ∈ resolventRel (adjointPullbackRel M G) 1 ↔
      ∃ z, (M x, z) ∈ G ∧ x = y - M.adjoint z := by
  constructor
  · rintro ⟨u, ⟨z, hz, rfl⟩, he⟩
    exact ⟨z, hz, by simpa only [one_smul] using (eq_sub_iff_add_eq.mpr he.symm)⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨M.adjoint z, ⟨z, hz, rfl⟩, by simpa only [one_smul] using
      (eq_sub_iff_add_eq.mp hx).symm⟩

end ConvexAnalysis
