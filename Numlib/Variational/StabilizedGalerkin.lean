/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Variational.MixedGalerkin

/-!
# Linear Galerkin approximation with stabilization

A stable discrete form gives a unique Galerkin solution for a continuous
load. The error is controlled by the best approximation in a trial space
where the stabilization vanishes.
-/

namespace NonlinearGalerkin

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A stable finite-dimensional linear Galerkin problem has a unique
solution for the load induced by a continuous solution. If the stabilization
vanishes on a subspace, its best approximation error controls the error. -/
theorem existsUnique_stabilized_linearGalerkin
    (A : X →L[ℝ] X →L[ℝ] ℝ) (V W : Submodule ℝ X) [FiniteDimensional ℝ V]
    (hWV : W ≤ V) (C : V →L[ℝ] V →L[ℝ] ℝ)
    (hC : ∀ w : V, (w : X) ∈ W → C w = 0) {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ v : V, γ * ‖v‖ ≤ ‖(A.bilinearComp V.subtypeL V.subtypeL - C) v‖)
    (x : X) :
    ∃ z : V, (∀ v : V, A z v - C z v = A x v) ∧
      ‖(z : X) - x‖ ≤ (1 + ‖A‖ / γ) * Metric.infDist x (W : Set X) ∧
      ∀ y : V, (∀ v : V, A y v - C y v = A x v) → y = z := by
  let B := A.bilinearComp V.subtypeL V.subtypeL - C
  obtain ⟨P, hm, hP, hrow⟩ := exists_bStable_galerkinMap A V B hγ hB
  have hEq (y z : V) (hyz : ∀ w : V, B y w = B z w) : y = z := by
    have he : B (y - z) = 0 := by
      ext w
      rw [map_sub, sub_apply, hyz, sub_self, zero_apply]
    have h := hB (y - z)
    change γ * ‖y - z‖ ≤ ‖B (y - z)‖ at h
    rw [he, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hγ))
  have hFixed (w : W) : P w = w := by
    have heq : (⟨P w, hm w⟩ : V) = ⟨w, hWV w.property⟩ := by
      apply hEq
      intro t
      rw [hrow]
      change A w t = A w t - C ⟨w, hWV w.property⟩ t
      rw [hC _ w.property, zero_apply, sub_zero]
    exact congrArg Subtype.val heq
  refine ⟨⟨P x, hm x⟩, hrow x, ?_, ?_⟩
  · exact (norm_mapDefect_le_infDist_of_fixed P W hFixed x).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hP) Metric.infDist_nonneg)
  · intro y hy
    apply hEq
    intro t
    rw [hrow]
    exact hy t

end
end NonlinearGalerkin
