/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Calculus.FDeriv.Bouligand

/-!
# Linearity of directional derivatives represented by a fixed bordered system
-/

namespace Constrained

variable {E P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- A single linear bordered system with unique solutions in every
parameter direction makes the Bouligand derivative a linear map. -/
theorem HasBouligandDerivativeAt.differentiableAt_of_fixed_bordered_system
    {u D : P → E} {p : P} (hB : HasBouligandDerivativeAt u D p)
    (H : E × M →ₗ[ℝ] E × M) (R : P →ₗ[ℝ] E × M)
    (h : ∀ d : P, ∃ ell : M, H (D d, ell) = R d ∧
      ∀ z : E × M, H z = R d → z = (D d, ell)) : DifferentiableAt ℝ u p := by
  obtain ⟨ell, _, h₀⟩ := h 0
  have hker (z : E × M) (hz : H z = 0) : z = 0 :=
    (h₀ z (by simpa using hz)).trans (h₀ 0 (by simp)).symm
  have hinj : Function.Injective H := by
    intro x y hxy
    exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
  let e := LinearEquiv.ofInjectiveEndo H hinj
  let L : P →ₗ[ℝ] E := (LinearMap.fst ℝ E M).comp (e.symm.toLinearMap.comp R)
  have he : D = L := by
    funext d
    obtain ⟨μ, hμ, _⟩ := h d
    have hz : e (D d, μ) = R d := hμ
    have he := congrArg Prod.fst (e.symm_apply_eq.mpr hz.symm)
    exact he.symm
  rw [he] at hB
  exact hB.hasFDerivAt.differentiableAt

end Constrained
