/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Variational.Inequality.Complementarity.CriticalCone

/-!
# Consistency of linear inequalities with a varying right-hand side
-/

open Complementarity ConvexAnalysis Filter Set
open scoped Pointwise Topology

namespace FacchineiPang.Chapter04

variable {m n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)

/-- The consistent right-hand sides form the sum of the linear image of the domain
and the nonnegative orthant. This sum is polyhedral and closed. -/
theorem isClosed_consistent_inequality_rhs (A : X →ₗ[ℝ] Y) :
    IsClosed {b : Y | ∃ x : X, ∀ i, A x i ≤ b i} := by
  have he : {b : Y | ∃ x : X, ∀ i, A x i ≤ b i} =
      (A '' (univ : Set X)) + nonnegOrthant (Fin m) := by
    ext b
    change (∃ x : X, ∀ i, A x i ≤ b i) ↔ b ∈ (A '' univ) + nonnegOrthant (Fin m)
    constructor
    · rintro ⟨x, hx⟩
      refine Set.mem_add.mpr ⟨A x, mem_image_of_mem A trivial, b - A x, ?_, by abel⟩
      exact mem_nonnegOrthant_iff.mpr fun i => sub_nonneg.mpr (hx i)
    · intro hb
      obtain ⟨_, ⟨x, _, rfl⟩, r, hr, rfl⟩ := Set.mem_add.mp hb
      exact ⟨x, fun i => le_add_of_nonneg_right (mem_nonnegOrthant_iff.mp hr i)⟩
  rw [he]
  exact ((polyhedral_univ.image A).add polyhedral_nonnegOrthant).isClosed

/-- **Lemma 4.4.2** of [facchinei2003finite]. Consistency of a finite family of
inequalities with a fixed left-hand matrix persists at the limit of consistent right-hand sides. -/
theorem lemma_4_4_2 (A : Matrix (Fin m) (Fin n) ℝ) {b : ℕ → Y} {b₀ : Y}
    (hb : Tendsto b atTop (𝓝 b₀))
    (hfeas : ∀ k, ∃ x : X, ∀ i, A.toEuclideanLin x i ≤ b k i) :
    ∃ x : X, ∀ i, A.toEuclideanLin x i ≤ b₀ i :=
  (isClosed_consistent_inequality_rhs A.toEuclideanLin).mem_of_tendsto hb
    (Eventually.of_forall hfeas)

end FacchineiPang.Chapter04
