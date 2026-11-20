/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumlibSurface.ElmanSilvesterWathen.Chapter03.MacroelementApproximation

/-! # Velocity-test residual orthogonality for stabilized Stokes -/

open ContinuousLinearMap TopologicalSpace

namespace ElmanSilvesterWathen.Chapter03

noncomputable section

/-- **Proposition 3.19** of [elman2014finite]. The jump-stabilized
method has zero mixed residual against discrete velocity-only tests. -/
theorem proposition_3_19 {Ω : Opens (FlowSpace 2)}
    (X Xh : Submodule ℝ (StokesVelocity Ω)) (hXh : Xh ≤ X)
    (Qh : Submodule ℝ (StokesPressure Ω))
    (c : StokesPressure Ω →L[ℝ] StokesPressure Ω →L[ℝ] ℝ)
    (ℓ : StokesVelocity Ω →L[ℝ] ℝ)
    (u uh : StokesVelocity Ω) (p ph : StokesPressure Ω)
    (h : ∀ (v : X) (q : StokesPressure Ω),
      stokesMixedForms Ω (u, p) (v, q) = stokesMixedLoad Ω ℓ (v, q))
    (hh : ∀ (v : Xh) (q : Qh),
      stabilizedStokesMixedForm Ω c (uh, ph) (v, q) = stokesMixedLoad Ω ℓ (v, q))
    (v : Xh) :
    stokesMixedForms Ω (u - uh, p - ph) (v, 0) = 0 := by
  have h₁ := h ⟨v, hXh v.property⟩ 0
  have h₂ := hh v 0
  rw [stabilizedStokesMixedForm_apply] at h₂
  change stokesMixedForms Ω (uh, ph) ((v : StokesVelocity Ω), 0) - c ph 0 =
    stokesMixedLoad Ω ℓ ((v : StokesVelocity Ω), 0) at h₂
  rw [map_zero, sub_zero] at h₂
  change stokesMixedForms Ω ((u, p) - (uh, ph)) ((v : StokesVelocity Ω), 0) = 0
  rw [map_sub, sub_apply, h₂]
  exact sub_eq_zero.mpr h₁


end
end ElmanSilvesterWathen.Chapter03
