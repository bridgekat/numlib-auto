/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand.Operations
import Numlib.Analysis.Variational.Inequality.Standard

/-!
# Linear differentiability from a weighted variational inequality model
-/

open InnerProductSpace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f D : E → E} {x : E} {C : Set E} {M : E →ₗ[ℝ] E}

/-- If the Bouligand derivative is the unique solution of a weighted VI in
each direction, Fréchet differentiability is equivalent to a linear VI set. -/
theorem HasBouligandDerivativeAt.differentiableAt_iff_submodule_of_weightedVI
    (hB : HasBouligandDerivativeAt f D x)
    (hVI : ∀ d u, IsVariationalInequalitySolution (fun y ↦ M y - d) 0 0 C u ↔ u = D d) :
    DifferentiableAt ℝ f x ↔ ∃ S : Submodule ℝ E, C = (S : Set E) := by
  have hmem (d : E) : D d ∈ C :=
    (isVariationalInequalitySolution_zero_zero_iff.mp ((hVI d (D d)).mpr rfl)).1
  have hrange (u : E) (hu : u ∈ C) : u = D (M u) := by
    apply (hVI (M u) u).mp
    exact isVariationalInequalitySolution_zero_zero_iff.mpr
      ⟨hu, fun _ _ ↦ by rw [sub_self, inner_zero_left]⟩
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨K, U, hU, hLip⟩ := hB.1
    have hL' := hL.hasBouligandDerivativeAt_of_lipschitzOnWith hU hLip
    have hD : D = L := hB.bouligandDerivative_eq.symm.trans hL'.bouligandDerivative_eq
    refine ⟨L.toLinearMap.range, ?_⟩
    ext u
    change u ∈ C ↔ ∃ d, L d = u
    refine ⟨fun hu ↦ ⟨M u, ?_⟩, fun ⟨d, hd⟩ ↦ ?_⟩
    · rw [← congrFun hD]
      exact (hrange u hu).symm
    · rw [← hd, ← congrFun hD]
      exact hmem d
  · rintro ⟨S, rfl⟩
    have horth (d : E) (u : E) (hu : u ∈ S) :
        inner ℝ (M (D d) - d) u = 0 := by
      have h := (isVariationalInequalitySolution_zero_zero_iff.mp ((hVI d (D d)).mpr rfl)).2
      have h₁ := h (u + D d) (S.add_mem hu (hmem d))
      have h₂ := h (-u + D d) (S.add_mem (S.neg_mem hu) (hmem d))
      rw [add_sub_cancel_right] at h₁ h₂
      rw [inner_neg_right] at h₂
      exact le_antisymm (neg_nonneg.mp h₂) h₁
    have hu (d u : E) (hum : u ∈ S) (ho : ∀ w ∈ S, inner ℝ (M u - d) w = 0) :
        u = D d := by
      apply (hVI d u).mp
      exact isVariationalInequalitySolution_zero_zero_iff.mpr
        ⟨hum, fun w hw ↦ (ho (w - u) (S.sub_mem hw hum)).symm.le⟩
    let L : E →ₗ[ℝ] E :=
      { toFun := D
        map_add' d e := by
          symm
          apply hu (d + e) _ (S.add_mem (hmem d) (hmem e))
          intro w hw
          rw [map_add, add_sub_add_comm, inner_add_left, horth d w hw, horth e w hw, add_zero]
        map_smul' a d := by
          symm
          apply hu (a • d) _ (S.smul_mem a (hmem d))
          intro w hw
          rw [map_smul, ← smul_sub, real_inner_smul_left, horth d w hw, mul_zero] }
    have hL : HasBouligandDerivativeAt f L.toContinuousLinearMap x := hB
    exact hL.hasFDerivAt.differentiableAt
