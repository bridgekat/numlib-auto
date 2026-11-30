/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Bounded linear lifts from a Hilbert space
-/

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- Projecting each preimage onto the orthogonal complement of the kernel
gives a unique preimage there. This defines a bounded linear right inverse
with the same bound as any family of controlled preimages. -/
theorem exists_rightInverse_norm_le_of_preimages
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ C * ‖y‖) :
    ∃ S : F →L[ℝ] E, Function.RightInverse S T ∧ ‖S‖ ≤ C := by
  let K := T.ker
  let : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  let U := Kᗮ
  let A : U →ₗ[ℝ] F := T.toLinearMap.comp U.subtype
  have hker : A.ker = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hK : (x : E) ∈ K := hx
    have hm : (x : E) ∈ K ⊓ Kᗮ := ⟨hK, x.property⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
    exact (Submodule.mem_bot ℝ).2 (Subtype.ext hm)
  have hpre (y : F) : ∃ x : U, A x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
    obtain ⟨w, hw, hn⟩ := h y
    let x : U := U.orthogonalProjectionOnto w
    refine ⟨x, ?_, (U.norm_orthogonalProjectionOnto_apply_le w).trans hn⟩
    have hP : T (K.starProjection w) = 0 := K.starProjection_apply_mem w
    change T (Kᗮ.starProjection w) = y
    rw [K.starProjection_orthogonal_val, map_sub, hw, hP, sub_zero]
  let e : U ≃ₗ[ℝ] F := LinearEquiv.ofBijective A
    ⟨LinearMap.ker_eq_bot.mp hker, fun y ↦ (hpre y).imp fun _ hy ↦ hy.1⟩
  let B := U.subtype.comp e.symm.toLinearMap
  have hB (y : F) : ‖B y‖ ≤ C * ‖y‖ := by
    obtain ⟨x, hx, hn⟩ := hpre y
    have he : e x = y := hx
    change ‖e.symm y‖ ≤ _
    calc
      _ = ‖x‖ := by rw [← he, e.symm_apply_apply]
      _ ≤ _ := hn
  refine ⟨B.mkContinuous C hB, fun y ↦ ?_, B.mkContinuous_norm_le hC hB⟩
  exact e.apply_symm_apply y

end ContinuousLinearMap
