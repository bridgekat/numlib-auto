/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.NumericalAnalysis.LinearAlgebra.Projection.Basic

/-!
# Flexible generalized conjugate residual iteration

At each step add the current preconditioned residual to the entire previous trial space. The
preconditioner may change with the step. The next iterate minimizes the residual over the enlarged
affine trial space.
-/

namespace Krylov

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Full-memory flexible GCR in its minimum-residual formulation. The
direction map can be nonlinear and may vary at every step. -/
structure IsFlexibleGCR (A : E →ₗ[𝕜] E) (b x₀ : E) (Y : ℕ → E → E)
    (S : ℕ → Submodule 𝕜 E) (x : ℕ → E) : Prop where
  space_zero : S 0 = ⊥
  space_succ (n : ℕ) :
    S (n + 1) = S n ⊔ Submodule.span 𝕜 {Y n (b - A (x n))}
  minResidual (n : ℕ) : IsMinResidual A b x₀ (S n) (x n)

variable {A : E →ₗ[𝕜] E} {b x₀ : E} {Y : ℕ → E → E}
  {S : ℕ → Submodule 𝕜 E} {x : ℕ → E}

/-- Finite-dimensional flexible GCR has minimizing iterates at every
step, including when a generated direction is dependent or zero. -/
theorem exists_isFlexibleGCR [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] E)
    (b x₀ : E) (Y : ℕ → E → E) :
    ∃ S x, IsFlexibleGCR A b x₀ Y S x := by
  classical
  have hex (T : Submodule 𝕜 E) : ∃ u, IsMinResidual A b x₀ T u :=
    exists_isMinResidual (A := A) b x₀ T
  let pick (T : Submodule 𝕜 E) := (hex T).choose
  let S (n : ℕ) : Submodule 𝕜 E :=
    Nat.rec ⊥ (fun j T => T ⊔ Submodule.span 𝕜 {Y j (b - A (pick T))}) n
  refine ⟨S, fun n => pick (S n), rfl, fun _ => rfl, fun n => ?_⟩
  exact (hex (S n)).choose_spec

namespace IsFlexibleGCR

/-- The initial trial space fixes the initial iterate. -/
theorem initial_eq (h : IsFlexibleGCR A b x₀ Y S x) : x 0 = x₀ := by
  have hmem := (h.minResidual 0).mem
  rw [h.space_zero, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Full-memory residual minimization improves upon any step along the
newest preconditioned residual. -/
theorem residual_succ_le (h : IsFlexibleGCR A b x₀ Y S x) (n : ℕ) (a : 𝕜) :
    ‖b - A (x (n + 1))‖ ≤ ‖b - A (x n) - a • A (Y n (b - A (x n)))‖ := by
  let d := Y n (b - A (x n))
  have hmem : x n + a • d - x₀ ∈ S (n + 1) := by
    rw [h.space_succ, show x n + a • d - x₀ = (x n - x₀) + a • d by abel]
    have hd : d ∈ Submodule.span 𝕜 ({d} : Set E) :=
      Submodule.subset_span (Set.mem_singleton d)
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h.minResidual n).mem)
      (Submodule.smul_mem _ a (Submodule.mem_sup_right hd))
  simpa only [map_add, map_smul, sub_add_eq_sub_sub] using
    (h.minResidual (n + 1)).min (x n + a • d) hmem

/-- Strict residual decrease whenever the residual is nonzero implies
exact termination by the dimension of the trial vector space. -/
theorem apply_eq_at_finrank [FiniteDimensional 𝕜 E] (h : IsFlexibleGCR A b x₀ Y S x)
    (hstrict : ∀ n, b - A (x n) ≠ 0 → ‖b - A (x (n + 1))‖ < ‖b - A (x n)‖) :
    A (x (Module.finrank 𝕜 E)) = b := by
  let r (n : ℕ) := b - A (x n)
  have hmono (n : ℕ) : ‖r (n + 1)‖ ≤ ‖r n‖ := by simpa using h.residual_succ_le n 0
  have hspace (n : ℕ) : S n ≤ S (n + 1) := by rw [h.space_succ]; exact le_sup_left
  have hdim (n : ℕ) (hr : r n ≠ 0) :
      Module.finrank 𝕜 (S n) < Module.finrank 𝕜 (S (n + 1)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (hspace n) ?_
    intro hEq
    have hmem := (h.minResidual (n + 1)).mem
    rw [← hEq] at hmem
    exact (not_le_of_gt (hstrict n hr)) ((h.minResidual n).min _ hmem)
  have hcount (n : ℕ) (hr : r n ≠ 0) : n ≤ Module.finrank 𝕜 (S n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hr' : r n ≠ 0 := by
        intro hz
        exact (ne_of_gt (norm_pos_iff.mpr hr)) (le_antisymm
          ((hmono n).trans_eq (by rw [hz, norm_zero])) (norm_nonneg _))
      exact Nat.succ_le_of_lt ((ih hr').trans_lt (hdim n hr'))
  by_contra hne
  have hr : r (Module.finrank 𝕜 E) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  exact (not_lt_of_ge (Submodule.finrank_le _)) ((hcount _ hr).trans_lt (hdim _ hr))

end IsFlexibleGCR

end Krylov
