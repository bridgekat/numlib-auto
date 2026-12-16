/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Numlib.Analysis.Analytic.AnalyticSubmersionCharts
import Numlib.Analysis.Analytic.RegularAnalyticEquations

/-!
# Tangent spaces of regular analytic levels
-/

open Filter Set Topology

namespace RealAnalyticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The derivative of an embedded chart on a regular analytic level has range
equal to the kernel of the derivative of the equations. -/
theorem RegularAnalyticEquationsOn.range_chart_fderiv_eq_ker_fderiv
    {S : Set E} {G : E → F} (hG : RegularAnalyticEquationsOn S G)
    {x : E} (hx : x ∈ S) {n : ℕ} {π : E →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → E} (hg : AnalyticAt ℝ g (π x))
    (hπ : ∀ᶠ y in 𝓝 (π x), π (g y) = y)
    (hc : ∀ᶠ z in 𝓝 x, z ∈ S ↔ g (π z) = z) :
    (fderiv ℝ g (π x)).range = (fderiv ℝ G x).ker := by
  let u := π x
  have hg₀ : g u = x := hc.self_of_nhds.mp hx
  have ht : Tendsto g (𝓝 u) (𝓝 x) := hg₀ ▸ hg.continuousAt.tendsto
  have hSg : ∀ᶠ y in 𝓝 u, g y ∈ S := by
    filter_upwards [ht.eventually hc, hπ] with y hy hπy
    exact hy.mpr (by rw [hπy])
  have hAG : AnalyticAt ℝ G x := hG.analyticOnNhd_closure x (subset_closure hx)
  have hDg : HasFDerivAt g (fderiv ℝ g u) u := hg.differentiableAt.hasFDerivAt
  apply le_antisymm
  · have hDG : HasFDerivAt G (fderiv ℝ G x) (g u) :=
      hg₀.symm ▸ hAG.differentiableAt.hasFDerivAt
    have h0 : (G ∘ g) =ᶠ[𝓝 u] fun _ => 0 :=
      hSg.mono fun y hy => hG.zero (g y) hy
    have hcomp := (hDG.comp u hDg).congr_of_eventuallyEq h0.symm
    have hz := hcomp.unique (hasFDerivAt_const _ _)
    rintro v ⟨w, rfl⟩
    exact congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] F => f w) hz
  · intro v hv
    let := FiniteDimensional.completeSpace ℝ E
    obtain ⟨γ, _, hγ₀, hγ', hΓ⟩ := hAG.exists_analytic_arc_in_level_of_mem_fderiv_ker
      (hG.surjective_fderiv x hx) hv
    have hγT : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := hγ₀ ▸ hγ'.continuousAt.tendsto
    have hγS : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S := by
      filter_upwards [hγT.eventually (hG.eventually_mem_iff x hx), hΓ] with t ht hγt
      exact ht.mpr (hγt.trans (hG.zero x hx))
    have hΓg : (g ∘ π ∘ γ) =ᶠ[𝓝 (0 : ℝ)] γ := by
      filter_upwards [hγT.eventually hc, hγS] with t ht hγt
      exact ht.mp hγt
    have hπγ : HasDerivAt (π ∘ γ) (π v) 0 :=
      π.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ' hγ₀.symm
    have hcomp : HasDerivAt (g ∘ π ∘ γ) (fderiv ℝ g u (π v)) 0 :=
      hDg.comp_hasDerivAt_of_eq 0 hπγ (congrArg π hγ₀.symm)
    exact ⟨π v, (hcomp.congr_of_eventuallyEq hΓg.symm).unique hγ'⟩

end RealAnalyticGeometry
